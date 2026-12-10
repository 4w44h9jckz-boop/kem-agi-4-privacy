import KemImpl.Isogeny.Curve

/-!
# The CSIDH class-group action in the constant-time language

A constant-time evaluation of `[𝔩₁^e₁ ⋯ 𝔩ₙ^eₙ] E_A` with secret exponents `eᵢ ∈ {−m, …, m}`,
following the two-point variant with dummy isogenies of Onuki, Aikawa, Yamazaki, Takagi
("A faster constant-time algorithm of CSIDH keeping two points", IWSEC 2019, ePrint 2019/353),
which builds on Meyer, Campos, Reith ("On Lions and Elligators: an efficient constant-time
implementation of CSIDH", PQCrypto 2019, ePrint 2018/1198):

* every prime `ℓᵢ` gets exactly `m` isogeny steps: `|eᵢ|` real ones and `m − |eᵢ|` dummy ones,
  whose result is computed and then discarded with a mask;
* each round draws, with Elligator 2 from a secret random `u`, a point `P₀` on the curve and a
  point `P₁` on its twist (`x = A/(C(u² − 1))` and `−x − A/C`; for `A = 0`, `x = ±u`);
* for each prime with steps left, the point of the direction `sign(eᵢ)` is moved into `P₀` by
  a masked swap, `K = [cofactor] P₀` is the kernel, and the isogeny is always computed.

The algorithm's one data-dependent decision is whether `K` is the point at infinity: then no
isogeny of degree `ℓᵢ` can be built from this round's point, and the step is retried in a later
round. This bit is published with `declassify` (variable `kz`), as the published constant-time
CSIDH algorithms above do. Why that is harmless (their argument): `K = ∞` exactly when the order
of the round's random point is not divisible by `ℓᵢ`. Whichever direction the secret sign
selects, the `ℓᵢ`-part of that point lies in a cyclic group of order `ℓᵢ` (on the curve or on
the twist, both of order `p + 1`), and for a random point it is trivial with probability about
`1/ℓᵢ`, whatever the private key and the current curve. The number of rounds and the remaining
step counts (`bud`, `rem`) are functions of these bits only. Elligator 2 does not give exactly
uniformly distributed points, and `u` is reduced from `bits(p)` random bits by one conditional
subtraction, so "independent of the key" is the same heuristic the papers rely on, not a proof.

Inputs: `inA` (public, the curve coefficient `A < p` in normal form, as words), `e` (secret,
one two's-complement word per prime), `rnd` (secret, `n` words per round). Output: `out`, the
resulting coefficient in normal form. `sampleKey` draws `e` from random bytes as the reference
implementation does, and `keygen` is `sampleKey` followed by the action on `E₀`. The shared
secret is the action on the peer's public key; its validation (supersingularity, §5 Algorithm 1)
works on public data only and is left to the specification.
-/

namespace KemImpl.CSIDH
open CT

/-- A parameter set for the program. `n` (words), `np` (number of primes), `m` and `rounds`
are literals so that the program's shape does not depend on evaluating `params`; the check
executable verifies they agree with `params`. -/
structure ActCfg where
  params : KemSpec.CSIDH.Params
  n : Nat
  np : Nat
  m : Nat
  /-- Bound on the rounds of the action. A prime `ℓ` needs `m` rounds in which the point's
  `ℓ`-part is non-trivial (probability `1 − 1/ℓ` each, heuristically): for CSIDH-512 the action
  is left unfinished with probability `2⁻⁷²` after 60 rounds and below `2⁻¹²⁸` from 98
  (CSIDH-1024: `2⁻⁸⁸`, and 86), by `analysis/bounds.py`. Unfinished, it returns a wrong curve. -/
  rounds : Nat
  /-- 64-byte random requests that private-key sampling always consumes (`sampleKey`). -/
  keyBufs : Nat

namespace ActCfg
def fp (a : ActCfg) : FpCfg := ⟨a.n, a.params.p⟩
def p (a : ActCfg) : Nat := a.params.p
/-- Mask for the top word of a random field element: `bits(p)` bits in all. -/
def topMask (a : ActCfg) : UInt64 :=
  let b := Nat.log2 a.p + 1 - 64 * (a.n - 1)
  if b ≥ 64 then 0xFFFFFFFFFFFFFFFF else ((1 <<< b) - 1 : Nat).toUInt64
end ActCfg

section
variable (a : ActCfg)

local notation "c" => a.fp

/-- `(A24 : C24) := (A + 2C : 4C)`. -/
def curve24 : Stmt := block [
  fadd c "cA24" "cA" "cC", fadd c "cA24" "cA24" "cC",
  fadd c "cC24" "cC" "cC", fadd c "cC24" "cC24" "cC24"]

/-- Constants and tables. -/
def actInit : Stmt :=
  let p := a.p
  let R := a.fp.R
  block <| [
    fpInit c,
    fset c "cOne" (R % p), fset c "cZero" 0, fset c "cR2" (R * R % p),
    fset c "cMinusOne" ((p - 1) * R % p), fset c "cUnit" 1] ++
    (List.range a.np).map (fun i =>
      block [st "ell" (.const i.toUInt64) (.const (a.params.primes[i]!).toUInt64),
             st "bud" (.const i.toUInt64) (.const a.m.toUInt64)]) ++
    ["rem" ::= .const (a.np * a.m).toUInt64, "roff" ::= 0]

/-- `lK := 4 ∏ {ℓᵢ | no steps left for i}`. -/
def roundScalar : Stmt := block [
  bigOne c "lK", bigMulSmall c "lK" 4,
  forR "ri" 0 (.const a.np.toUInt64) (block [
    ld "rb" "bud" (v "ri"),
    ifNZ (v "rb") .skip (block [ld "rl" "ell" (v "ri"), bigMulSmall c "lK" (v "rl")])]),
  bigBits c]

/-- `lK := ∏ {ℓⱼ | j < i, steps left for j}`. -/
def primeCofactor : Stmt := block [
  bigOne c "lK",
  forR "rj" 0 (v "i") (block [
    ld "rb" "bud" (v "rj"),
    ifNZ (v "rb") (block [ld "rl" "ell" (v "rj"), bigMulSmall c "lK" (v "rl")]) .skip]),
  bigBits c]

/-- Elligator 2: `P₀` on the curve, `P₁` on the twist, from `rnd[roff .. roff + n)`. -/
def elligator : Stmt :=
  let P0 := pt "p0"
  let P1 := pt "p1"
  block [
    forR "rj" 0 a.fp.N (block [ld "rx" "rnd" (v "roff" + v "rj"), st "eU" (v "rj") (v "rx")]),
    ld "rx" "eU" (.const (a.n - 1).toUInt64),
    st "eU" (.const (a.n - 1).toUInt64) (v "rx" &&& .const a.topMask),
    fadd c "eU" "eU" "cZero",                       -- u < p
    fmul c "eU2" "eU" "eU",
    fsub c "eT" "eU2" "cOne",
    fmul c P0.Z "cC" "eT",                          -- Z = C (u² − 1)
    fcopy c P0.X "cA",                              -- X₀ = A
    fmul c P1.X "cA" "eU2", fsub c P1.X "cZero" P1.X, -- X₁ = −A u²
    -- A = 0: x = ±u
    fisZero c "eaz" "cA",
    "eam" ::= (0 : Exp) - v "eaz",
    fsel c (v "eam") P0.X "eU" P0.X,
    fsub c "eT" "cZero" "eU", fsel c (v "eam") P1.X "eT" P1.X,
    fsel c (v "eam") P0.Z "cOne" P0.Z,
    fcopy c P1.Z P0.Z,
    -- Legendre symbol of x³ + (A/C) x² + x, as χ(C Z X (C X² + A X Z + C Z²))
    fmul c "eT" P0.X P0.X, fmul c "eT" "eT" "cC",
    fmul c "eV" P0.X P0.Z, fmul c "eV" "eV" "cA", fadd c "eT" "eT" "eV",
    fmul c "eV" P0.Z P0.Z, fmul c "eV" "eV" "cC", fadd c "eT" "eT" "eV",
    fmul c "eT" "eT" P0.X, fmul c "eT" "eT" P0.Z, fmul c "eT" "eT" "cC",
    fpow c "eT" "eT" ((a.p - 1) / 2) "exL" "cOne",
    fisEq c "ens" "eT" "cMinusOne",                 -- 1 if not a square
    pcswap c ((0 : Exp) - v "ens") P0 P1]

/-- One step for prime `i` (public), which has steps left. -/
def primeStep : Stmt :=
  let P0 := pt "p0"
  let P1 := pt "p1"
  let K := pt "k"
  let G0 := pt "g0"
  let G1 := pt "g1"
  let Q := pt "q"
  block [
    ld "ee" "e" (v "i"),
    "es" ::= v "ee" >>> 63,                          -- 1 if eᵢ < 0: use the twist point
    "er" ::= (1 : Exp) - isZero (v "ee"),            -- 1 if this step is a real isogeny
    "emr" ::= (0 : Exp) - v "er",
    pcswap c ((0 : Exp) - v "es") P0 P1,
    primeCofactor a,
    ladder c K P0 "cA24" "cC24",
    fisZero c "kzs" K.Z,
    .declassify "kz" (v "kzs"),
    ld "rl" "ell" (v "i"),
    ifNZ (v "kz")
      -- no point of order ℓᵢ this round: clear the ℓᵢ part of P₁ (P₀ has none)
      (block [scalarWord c (v "rl"), ladder c P1 P1 "cA24" "cC24"])
      (block [
        "gd" ::= v "rl" >>> 1,
        isogeny c K [P0, P1] [G0, G1],
        fsel c (v "emr") "cA" "gA" "cA", fsel c (v "emr") "cC" "gC" "cC",
        curve24 a,
        psel c (v "emr") P0 G0 P0, psel c (v "emr") P1 G1 P1,
        scalarWord c (v "rl"),
        ladder c Q P0 "cA24" "cC24",
        psel c (v "emr") P0 P0 Q,                    -- dummy: P₀ := [ℓᵢ] P₀
        ladder c P1 P1 "cA24" "cC24",
        st "e" (v "i") (v "ee" - v "er" + ((v "er" &&& v "es") <<< 1)),
        st "bud" (v "i") (v "bi" - 1),
        "rem" ::= v "rem" - 1]),
    pcswap c ((0 : Exp) - v "es") P0 P1]

def round : Stmt :=
  let P0 := pt "p0"
  let P1 := pt "p1"
  block [
    roundScalar a,
    elligator a,
    ladder c P0 P0 "cA24" "cC24",
    ladder c P1 P1 "cA24" "cC24",
    forR "ii" 0 (.const a.np.toUInt64) (block [
      "i" ::= .const (a.np - 1).toUInt64 - v "ii",
      ld "bi" "bud" (v "i"),
      ifNZ (v "bi") (primeStep a) .skip]),
    "roff" ::= v "roff" + a.fp.N]

/-- The group action: `out := [𝔩₁^e₁ ⋯ 𝔩ₙ^eₙ] E_inA`. -/
def action : Stmt := block [
  actInit a,
  fmul c "cA" "inA" "cR2",
  fcopy c "cC" "cOne",
  curve24 a,
  .whl (v "rem") a.rounds (round a),
  fpow c "nI" "cC" (a.p - 2) "exI" "cOne",
  fmul c "nA" "cA" "nI",
  fmul c "out" "nA" "cUnit"]

/-- Private exponents from random bytes, as the reference implementation draws them (see
`KemSpec.CSIDH.privateOfRandom`), without branching on them. The reference reads 64-byte
requests until it has kept `n` of the signed 4-bit values in `{−m, …, m}`; how many it reads
depends on the secret bytes. This program always reads `keyBufs` requests (`kr`, one byte per
word): every value is tested, and value number `t` is written to slot `cnt` (the number kept
before it) with a mask over all slots, if it is kept and `cnt < n`. When the reference needs at
most `keyBufs` requests the result is the same (later bytes are ignored); `kfull` is 1 if `n`
values were kept. With `keyBufs` = 2 for CSIDH-512 (256 values, 74 needed, each kept with
probability 11/16) or 8 for CSIDH-1024 (1024 values, 130 needed, probability 5/16), falling
short has probability `2⁻¹²⁹·⁷` and `2⁻¹⁴⁵·¹` (`analysis/bounds.py`). -/
def sampleKey : Stmt := block [
  forR "ki" 0 (.const a.np.toUInt64) (st "e" (v "ki") 0),
  "kcnt" ::= 0,
  forR "kt" 0 (.const (128 * a.keyBufs).toUInt64) (block [
    ld "kb" "kr" (v "kt" >>> 1),
    "kv" ::= (v "kb" >>> ((v "kt" &&& 1) <<< 2)) &&& 15,
    "ks" ::= (v "kv" ^^^ 8) - 8,                          -- sign-extended
    "ku" ::= v "ks" + .const a.m.toUInt64,                -- kept iff ku ≤ 2m (unsigned)
    "kacc" ::= borrowE (v "ku") (.const (2 * a.m + 1).toUInt64) (v "ku" - .const (2 * a.m + 1).toUInt64) &&&
      borrowE (v "kcnt") (.const a.np.toUInt64) (v "kcnt" - .const a.np.toUInt64),
    forR "ki" 0 (.const a.np.toUInt64) (block [
      ld "kx" "e" (v "ki"),
      "km" ::= (0 : Exp) - (v "kacc" &&& eqBit (v "kcnt") (v "ki")),
      st "e" (v "ki") (select (v "km") (v "ks") (v "kx"))]),
    "kcnt" ::= v "kcnt" + v "kacc"]),
  "kfull" ::= eqBit (v "kcnt") (.const a.np.toUInt64)]

/-- Key generation: the private key `sk` (a copy of `e`, which the action consumes) from the
random requests `kr`, then `out := [a] E₀` (with `inA = 0`). -/
def keygen : Stmt := block [
  sampleKey a,
  forR "ki" 0 (.const a.np.toUInt64) (block [ld "kx" "e" (v "ki"), st "sk" (v "ki") (v "kx")]),
  action a]

end

/-! ## Constant time -/

/-- Public: loop counters and public-scalar temporaries, the round and step counts (`rem`,
`roff`, `bud`) and the declassified `kz`, the constant tables and the input curve `inA`.
Secret: the exponents `e`, the randomness `rnd`, every field element computed from them, and
the output `out`. -/
def actPolicy : Policy :=
  ⟨["fi", "fj", "pwk", "pwi", "pwbit", "bj", "bx", "blo", "bs", "bc", "lN", "lj", "lq", "lw", "lm",
    "gd", "gk", "rem", "roff", "ri", "rb", "rl", "rj", "ii", "i", "bi", "kz"],
   ["cP", "cOne", "cZero", "cR2", "cMinusOne", "cUnit", "ell", "bud", "lK", "exL", "exI", "inA"]⟩

/-- The field operations: only the counters and the modulus are public; operands and results
are secret. -/
def fpPolicy : Policy := ⟨["fi", "fj"], ["cP"]⟩

/-- Inversion (`a^(p−2)`): the exponent `p − 2` and its bits are public. -/
def invPolicy : Policy := ⟨["fi", "fj", "pwk", "pwi", "pwbit"], ["cP", "exI", "cOne"]⟩

/-- Scalar multiplication by a public scalar (`lK`, `lN`) of a secret point on a secret curve. -/
def ladderPolicy : Policy :=
  ⟨["fi", "fj", "lN", "lj", "lq", "lw", "lm"], ["cP", "cOne", "cZero", "lK"]⟩

/-- An isogeny of public degree `2 gd + 1` with a secret kernel point, from a secret curve, on
two secret points. -/
def isogenyPolicy : Policy := ⟨["fi", "fj", "gd", "gk"], ["cP", "cOne", "cZero"]⟩

/-! ### Parameter sets -/

def csidh512Cfg : ActCfg := ⟨KemSpec.CSIDH.csidh512, 8, 74, 5, 100, 2⟩
def csidh1024Cfg : ActCfg := ⟨KemSpec.CSIDH.csidh1024, 16, 130, 2, 100, 8⟩
def toyCfg : ActCfg := ⟨KemSpec.CSIDH.toy, 2, 19, 2, 40, 2⟩

/-- Private-key sampling: the random bytes `kr`, the exponents and every temporary are secret. -/
def samplePolicy : Policy := ⟨["ki", "kt"], []⟩

/-! ### Theorems

The field operations, inversion, the ladder and the isogeny have no `declassify`: their traces
depend only on the public variables (`ConstantTime`). The group action declassifies `kz` (see
the module comment), so its theorem is `ct_sound`: from two states that agree on the public
inputs, the traces are equal and the public results agree, or the traces agree up to a
`declassify` whose published values differ. -/

theorem csidh512_fmul_ct : ConstantTime .std fpPolicy (fmul csidh512Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh512_fadd_ct : ConstantTime .std fpPolicy (fadd csidh512Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh512_fsub_ct : ConstantTime .std fpPolicy (fsub csidh512Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh512_finv_ct :
    ConstantTime .std invPolicy (fpow csidh512Cfg.fp "c" "a" (csidh512Cfg.p - 2) "exI" "cOne") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh1024_fmul_ct : ConstantTime .std fpPolicy (fmul csidh1024Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh1024_fadd_ct : ConstantTime .std fpPolicy (fadd csidh1024Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh1024_fsub_ct : ConstantTime .std fpPolicy (fsub csidh1024Cfg.fp "c" "a" "b") :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem csidh512_ladder_ct :
    ConstantTime .std ladderPolicy (ladder csidh512Cfg.fp (pt "k") (pt "p0") "cA24" "cC24") :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh512_isogeny_ct :
    ConstantTime .std isogenyPolicy
      (isogeny csidh512Cfg.fp (pt "k") [pt "p0", pt "p1"] [pt "g0", pt "g1"]) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem csidh512_sampleKey_ct : ConstantTime .std samplePolicy (sampleKey csidh512Cfg) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem csidh1024_sampleKey_ct : ConstantTime .std samplePolicy (sampleKey csidh1024Cfg) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Key generation (sampling, then the action on `E₀`), with `actPolicy` plus the sampling
counters public. -/
def keygenPolicy : Policy := ⟨actPolicy.pubVars ++ samplePolicy.pubVars, actPolicy.pubArrs⟩

theorem toy_keygen_ct : ∀ σ₁ σ₂, LowEq keygenPolicy σ₁ σ₂ →
    Related keygenPolicy (exec .std (keygen toyCfg) σ₁) (exec .std (keygen toyCfg) σ₂) :=
  ct_sound .std keygenPolicy _ (by decide +kernel)
theorem csidh512_keygen_ct : ∀ σ₁ σ₂, LowEq keygenPolicy σ₁ σ₂ →
    Related keygenPolicy (exec .std (keygen csidh512Cfg) σ₁) (exec .std (keygen csidh512Cfg) σ₂) :=
  ct_sound .std keygenPolicy _ (by decide +kernel)
theorem csidh1024_keygen_ct : ∀ σ₁ σ₂, LowEq keygenPolicy σ₁ σ₂ →
    Related keygenPolicy (exec .std (keygen csidh1024Cfg) σ₁) (exec .std (keygen csidh1024Cfg) σ₂) :=
  ct_sound .std keygenPolicy _ (by decide +kernel)

theorem toy_action_ct : ∀ σ₁ σ₂, LowEq actPolicy σ₁ σ₂ →
    Related actPolicy (exec .std (action toyCfg) σ₁) (exec .std (action toyCfg) σ₂) :=
  ct_sound .std actPolicy _ (by decide +kernel)
theorem csidh512_action_ct : ∀ σ₁ σ₂, LowEq actPolicy σ₁ σ₂ →
    Related actPolicy (exec .std (action csidh512Cfg) σ₁) (exec .std (action csidh512Cfg) σ₂) :=
  ct_sound .std actPolicy _ (by decide +kernel)
theorem csidh1024_action_ct : ∀ σ₁ σ₂, LowEq actPolicy σ₁ σ₂ →
    Related actPolicy (exec .std (action csidh1024Cfg) σ₁) (exec .std (action csidh1024Cfg) σ₂) :=
  ct_sound .std actPolicy _ (by decide +kernel)

/-- The action has exactly one `declassify` kind (`kz`); without it the checker would reject
the program, because `kz` decides a branch. -/
example : (action toyCfg).noDeclass = false := by decide +kernel

end KemImpl.CSIDH
