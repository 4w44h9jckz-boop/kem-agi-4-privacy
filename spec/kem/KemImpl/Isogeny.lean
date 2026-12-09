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
round. This bit is published with `declassify` (variable `kz`), as in the published constant-time
CSIDH algorithms. Publishing it is harmless: `K = ∞` exactly when the random point's order is not
divisible by `ℓᵢ`. `P₀` is uniform on a cyclic group of order divisible by `ℓᵢ` whichever direction
the secret sign selects, so the bit is 1 with probability `1/ℓᵢ` independently of the private
key and of the current curve; the number of rounds and the remaining step counts (`bud`, `rem`)
are functions of these bits only. (The random `u` is reduced from `bits(p)` random bits by one
conditional subtraction, so it is not exactly uniform; this changes the bit's distribution by a
negligible amount and does not involve the key.)

Inputs: `inA` (public, the curve coefficient `A < p` in normal form, as words), `e` (secret,
one two's-complement word per prime), `rnd` (secret, `n` words per round). Output: `out`, the
resulting coefficient in normal form. Public-key validation (supersingularity) works on public
data only and is left to the specification.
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
  rounds : Nat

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

def csidh512Cfg : ActCfg := ⟨KemSpec.CSIDH.csidh512, 8, 74, 5, 60⟩
def csidh1024Cfg : ActCfg := ⟨KemSpec.CSIDH.csidh1024, 16, 130, 2, 60⟩
def toyCfg : ActCfg := ⟨KemSpec.CSIDH.toy, 2, 19, 2, 40⟩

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
