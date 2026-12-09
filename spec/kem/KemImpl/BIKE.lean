import KemImpl.Keccak
import KemImpl.BIKE.Decode

/-!
# BIKE key generation, encapsulation and decapsulation in the constant-time language

Inputs and outputs are byte arrays, one byte per cell:

* `keygen`: reads `rand` (64 bytes), writes `pk` and `sk`;
* `encaps`: reads `pk` and `rand` (64 bytes), writes `ct` and `ss`;
* `decaps`: reads `ct` and `sk`, writes `ss`.

None of them declassifies anything. Algorithm 3 never rejects (§2.4, Remark 1): its only
secret-dependent decision, "is `pos` already in the list", is a masked select. Key generation
has no retry: `h0` has odd weight `d`, hence is invertible.

SHA3-384 is the Keccak sponge with rate 104 and the SHA-3 padding (`KemImpl.Keccak.sponge`);
`K` and `L` squeeze its first 32 bytes.
-/

namespace KemImpl.BIKE
open CT
open KemSpec.BIKE (Params)

def sha3_384 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat := 32) : Stmt :=
  KemImpl.Keccak.sponge pfx 104 0x06 inA inOff inLen outA outOff outLen

/-- `OUT[outOff + 4i + j]` := byte `j` of `W[i]`, `i < cnt`. -/
def wordsToLe32 (pfx : String) (OUT : Arr) (outOff : Nat) (W : Arr) (cnt : Nat) : Stmt :=
  forR (pfx ++ "i") 0 (c cnt) (block <|
    [ld (pfx ++ "x") W (v (pfx ++ "i"))] ++
    (List.range 4).map fun j =>
      st OUT (c (outOff + j) + (v (pfx ++ "i") <<< 2)) ((v (pfx ++ "x") >>> c (8 * j)) &&& 255))

/-! ## Key generation -/

/-- KeyGen (Table 3): `(h0, h1)` from Algorithm 3 twice on SHAKE256 of `rand[0..32)`,
`h = h1 · h0^-1`, `σ = rand[32..64)`. -/
def keygen (p : Params) : Stmt :=
  let n := nW p
  let d := p.d
  let rb := p.rBytes
  block [
    -- the seed of D, and 8d bytes of SHAKE256 stream
    copyW "kg_s" "kg_seed" 0 "rand" 0 32,
    KemImpl.Keccak.shake256 "kg_x" "kg_seed" 0 32 "kg_str" 0 (8 * d),
    -- line 1: (h0, h1) ← D
    sample "kg_a" "kg_W" "kg_str" 0 p.r d 0,
    sample "kg_b" "kg_W" "kg_str" d p.r d d,
    setBits "kg_c" p "kg_H0" 0 "kg_W" 0 d 0,
    setBits "kg_d" p "kg_H1" 0 "kg_W" d d 0,
    -- line 2: h ← h1 · h0^-1
    invert "kg_i" p "kg_inv" "kg_H0",
    zeroArr "kg_z" "kg_H" n,
    sparseMul "kg_m" p "kg_H" 0 "kg_W" (c d) d "kg_inv" 0 "kg_D" "kg_T",
    -- pk = h; sk = wlist(h0) ‖ wlist(h1) ‖ h0 ‖ h1 ‖ h ‖ σ
    polyToBytes "kg_p" p "pk" 0 "kg_H",
    wordsToLe32 "kg_w" "sk" 0 "kg_W" (2 * d),
    polyToBytes "kg_q" p "sk" (c (8 * d)) "kg_H0",
    polyToBytes "kg_r" p "sk" (c (8 * d + rb)) "kg_H1",
    polyToBytes "kg_t" p "sk" (c (8 * d + 2 * rb)) "kg_H",
    -- line 3: σ ← M
    copyW "kg_u" "sk" (c (8 * d + 3 * rb)) "rand" 32 32]

def keygenPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (keygen p)) ++ invertPubVars "kg_i", invertPubArrs "kg_i"⟩

/-! ## Encapsulation -/

/-- `(e0, e1) := H(m)`: SHAKE256 of the 32 bytes `M`, Algorithm 3 with `(len, wt) = (n, t)`,
positions below `r` into `E[0..n)`, the others into `E[n..2n)`. -/
def funH (pfx : String) (p : Params) (E : Arr) (M : Arr) : Stmt :=
  let n := nW p
  block [
    KemImpl.Keccak.shake256 (pfx ++ "x") M 0 32 (pfx ++ "str") 0 (4 * p.t),
    sample (pfx ++ "a") (pfx ++ "WL") (pfx ++ "str") 0 (2 * p.r) p.t,
    setBits (pfx ++ "b") p E 0 (pfx ++ "WL") 0 p.t 0,
    setBits (pfx ++ "c") p E n (pfx ++ "WL") 0 p.t p.r]

/-- `OUT[0..32) := L(e0, e1)`, the first 32 bytes of SHA3-384(e0 ‖ e1), for `E = e0 ‖ e1`. -/
def funL (pfx : String) (p : Params) (OUT : Arr) (E : Arr) : Stmt := block [
  polyToBytes (pfx ++ "a") p (pfx ++ "buf") 0 E 0,
  polyToBytes (pfx ++ "b") p (pfx ++ "buf") (c p.rBytes) E (c (nW p)),
  sha3_384 (pfx ++ "h") (pfx ++ "buf") 0 (2 * p.rBytes) OUT 0]

/-- Encaps (Table 3): `m = rand[0..32)`, `(e0, e1) = H(m)`, `c = (e0 + e1·h, m ⊕ L(e0, e1))`,
`K = K(m, c)`. -/
def encaps (p : Params) : Stmt :=
  let n := nW p
  let rb := p.rBytes
  block [
    -- line 1: m ← M
    copyW "en_m" "en_M" 0 "rand" 0 32,
    -- line 2
    funH "en_h" p "en_E" "en_M",
    -- line 3: c0 = e0 + e1·h. e1·h sums X^(j - r)·h over the positions j ≥ r of the error list.
    bytesToPoly "en_p" p "en_HP" "pk" 0,
    copyW "en_c" "en_C0" 0 "en_E" 0 n,
    sparseMul "en_s" p "en_C0" 0 "en_hWL" 0 p.t "en_HP" 0 "en_D" "en_T"
      (masked := some fun j => (j - c p.r, (1 : Exp) - ltBit j (c p.r))),
    funL "en_l" p "en_L" "en_E",
    polyToBytes "en_q" p "ct" 0 "en_C0",
    forR "en_i" 0 32 (block [
      ld "en_x" "en_M" (v "en_i"),
      ld "en_y" "en_L" (v "en_i"),
      st "ct" (c rb + v "en_i") (v "en_x" ^^^ v "en_y")]),
    -- line 4: K ← K(m, c)
    copyW "en_k" "en_KB" 0 "en_M" 0 32,
    copyW "en_j" "en_KB" 32 "ct" 0 p.ctBytes,
    sha3_384 "en_K" "en_KB" 0 (32 + p.ctBytes) "ss" 0]

def encapsPolicy (p : Params) : Policy := ⟨dedup (loopVars (encaps p)), ["pk"]⟩

/-! ## Decapsulation -/

def decArrs : DecArrs := ⟨"de_W", "de_C0", "de_E"⟩

/-- Decaps (Table 3). -/
def decaps (p : Params) : Stmt :=
  let n := nW p
  let d := p.d
  let rb := p.rBytes
  let sigmaOff := 8 * d + 3 * rb
  block [
    -- the positions of h0 and h1 from the secret key
    forR "de_i" 0 (c (2 * d)) (block <|
      (List.range 4).map (fun j => ld ("de_y" ++ toString j) "sk" ((v "de_i" <<< 2) + c j)) ++
      [st "de_W" (v "de_i") (v "de_y0" ||| (v "de_y1" <<< 8) ||| (v "de_y2" <<< 16) ||| (v "de_y3" <<< 24))]),
    bytesToPoly "de_p" p "de_C0" "ct" 0,
    -- line 1: e' ← decoder(c0·h0, h0, h1), (0, 0) on failure
    decoder "de_" p decArrs,
    -- line 2: m' ← c1 ⊕ L(e')
    funL "de_l" p "de_L" "de_E",
    forR "de_i" 0 32 (block [
      ld "de_x" "ct" (c rb + v "de_i"),
      ld "de_y" "de_L" (v "de_i"),
      st "de_M" (v "de_i") (v "de_x" ^^^ v "de_y")]),
    -- line 3: e' = H(m') ? K(m', c) : K(σ, c)
    funH "de_h" p "de_E2" "de_M",
    memEq "de_q" "de_ok" "de_E" "de_E2" (2 * n),
    "de_mk" ::= (0 : Exp) - v "de_ok",
    forR "de_i" 0 32 (block [
      ld "de_x" "de_M" (v "de_i"),
      ld "de_y" "sk" (c sigmaOff + v "de_i"),
      st "de_KB" (v "de_i") (select (v "de_mk") (v "de_x") (v "de_y"))]),
    copyW "de_k" "de_KB" 32 "ct" 0 p.ctBytes,
    sha3_384 "de_K" "de_KB" 0 (32 + p.ctBytes) "ss" 0]

def decapsPolicy (p : Params) : Policy :=
  ⟨dedup (loopVars (decaps p)) ++ decoderPubVars "de_", ["ct"]⟩

/-! ## Constant time

Policies (everything not listed is secret):

* `keygenPolicy`: the loop counters, and the public table of the inversion chain (`kg_isched`,
  constants that depend on `r` only) with the two scalars loaded from it. The randomness and
  every output are secret.
* `encapsPolicy`: the loop counters and the public key `pk`. The randomness, `ct` and `ss` are
  secret (the theorem does not need `ct` to be public).
* `decapsPolicy`: the loop counters, the decoder's slice count (a function of a loop counter)
  and the ciphertext `ct`. The secret key and `ss` are secret; so is everything derived from
  `ct` and the key, including the syndrome weight and the threshold.

No program declassifies. Under `LeakModel.mulVar` the three programs fail the check, as they
multiply secrets: Algorithm 3 computes `(len - i)·s_i` (all three), the threshold uses `mulhi`
(decapsulation), and the dense products use `mul` and `mulhi` (key generation). -/

theorem bike_l1_keygen_ct : ConstantTime .std (keygenPolicy KemSpec.BIKE.L1) (keygen KemSpec.BIKE.L1) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l1_encaps_ct : ConstantTime .std (encapsPolicy KemSpec.BIKE.L1) (encaps KemSpec.BIKE.L1) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l1_decaps_ct : ConstantTime .std (decapsPolicy KemSpec.BIKE.L1) (decaps KemSpec.BIKE.L1) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem bike_l3_keygen_ct : ConstantTime .std (keygenPolicy KemSpec.BIKE.L3) (keygen KemSpec.BIKE.L3) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l3_encaps_ct : ConstantTime .std (encapsPolicy KemSpec.BIKE.L3) (encaps KemSpec.BIKE.L3) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l3_decaps_ct : ConstantTime .std (decapsPolicy KemSpec.BIKE.L3) (decaps KemSpec.BIKE.L3) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem bike_l5_keygen_ct : ConstantTime .std (keygenPolicy KemSpec.BIKE.L5) (keygen KemSpec.BIKE.L5) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l5_encaps_ct : ConstantTime .std (encapsPolicy KemSpec.BIKE.L5) (encaps KemSpec.BIKE.L5) :=
  .of_check (by decide +kernel) (by decide +kernel)
theorem bike_l5_decaps_ct : ConstantTime .std (decapsPolicy KemSpec.BIKE.L5) (decaps KemSpec.BIKE.L5) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.BIKE
