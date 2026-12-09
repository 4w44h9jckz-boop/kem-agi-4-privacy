import KemSpec.Keccak

/-!
# ML-KEM (FIPS 203)

Module-Lattice-Based Key-Encapsulation Mechanism Standard, NIST FIPS 203 (August 2024),
written from the standard's pseudocode. Section and algorithm numbers refer to that document.

Integers modulo `m` are `Nat`s in `[0, m)`; arrays in `ℤ_m^256` are `Array Nat` of length 256.
Byte arrays are `ByteArray`. The functions take and return byte arrays, so other
specifications (for example X-Wing) can call them directly:

- `keyGenInternal p d z = (ek, dk)` (Algorithm 16), `keyGen` (Algorithm 19, with the 64 random
  bytes `d ‖ z` passed in);
- `encapsInternal p ek m = (K, c)` (Algorithm 17), `encaps` (Algorithm 20 with the
  encapsulation key check of §7.2);
- `decapsInternal p dk c = K` (Algorithm 18), `decaps` (Algorithm 21 with the input checks of
  §7.3).
-/

namespace KemSpec.MLKEM

/-! ## §2.3, §8: constants and parameter sets -/

def n : Nat := 256
def q : Nat := 3329
/-- `ζ = 17`, a primitive 256-th root of unity modulo `q`. -/
def ζ : Nat := 17

/-- The five parameters of Table 2. -/
structure Params where
  name : String
  k : Nat
  η₁ : Nat
  η₂ : Nat
  du : Nat
  dv : Nat
  deriving Repr

def mlkem512 : Params := { name := "ML-KEM-512", k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4 }
def mlkem768 : Params := { name := "ML-KEM-768", k := 3, η₁ := 2, η₂ := 2, du := 10, dv := 4 }
def mlkem1024 : Params := { name := "ML-KEM-1024", k := 4, η₁ := 2, η₂ := 2, du := 11, dv := 5 }

def allParams : List Params := [mlkem512, mlkem768, mlkem1024]

namespace Params
/-- Table 3: sizes in bytes. -/
def ekLen (p : Params) : Nat := 384 * p.k + 32
def dkLen (p : Params) : Nat := 768 * p.k + 96
def ctLen (p : Params) : Nat := 32 * (p.du * p.k + p.dv)
def ssLen (_ : Params) : Nat := 32
end Params

abbrev Poly := Array Nat

/-! ## §4.1 Cryptographic functions -/

/-- (4.3) `PRF_η(s, b) = SHAKE256(s ‖ b, 8·64·η)`. -/
def PRF (η : Nat) (s : Bytes) (b : UInt8) : Bytes := Keccak.shake256 (s.push b) (64 * η)

/-- (4.4) `H(s) = SHA3-256(s)`. -/
def H (s : Bytes) : Bytes := Keccak.sha3_256 s

/-- (4.4) `J(s) = SHAKE256(s, 8·32)`. -/
def J (s : Bytes) : Bytes := Keccak.shake256 s 32

/-- (4.5) `G(c) = SHA3-512(c)`, split into two 32-byte halves. -/
def G (c : Bytes) : Bytes × Bytes :=
  let o := Keccak.sha3_512 c
  (o.extract 0 32, o.extract 32 64)

/-- The XOF of §4.1: SHAKE128 through its incremental API. The context is the Keccak state
after absorbing (and padding) the input, and how many bytes of the current output block have
been squeezed. -/
structure XOF where
  s : Keccak.Lanes
  pos : Nat

/-- `XOF.Absorb(XOF.Init(), B)`; the input is absorbed in one call. -/
def XOF.absorb (B : Bytes) : XOF := ⟨Keccak.absorb 168 0x1F B, 0⟩

/-- `XOF.Squeeze(ctx, l)`: the next `l` output bytes. The first block of output is the state
right after absorbing; each later block follows one more Keccak-f permutation. -/
def XOF.squeeze (ctx : XOF) (l : Nat) : XOF × Bytes := Id.run do
  let mut s := ctx.s
  let mut pos := ctx.pos
  let mut out := ByteArray.emptyWithCapacity l
  for _ in [0:l] do
    if pos = 168 then
      s := Keccak.keccakF s
      pos := 0
    out := out.push (s[pos / 8]! >>> (8 * (pos % 8)).toUInt64).toUInt8
    pos := pos + 1
  return (⟨s, pos⟩, out)

/-! ## §4.2.1 Conversion and compression -/

/-- Algorithm 3, BitsToBytes. -/
def bitsToBytes (b : Array Bool) : Bytes := Id.run do
  let l := b.size / 8
  let mut B : Array UInt8 := Array.replicate l 0
  for i in [0:8 * l] do
    B := B.set! (i / 8) (B[i / 8]! + (if b[i]! then (1 : UInt8) <<< (i % 8).toUInt8 else 0))
  return ⟨B⟩

/-- Algorithm 4, BytesToBits. -/
def bytesToBits (B : Bytes) : Array Bool := Id.run do
  let mut C := B
  let mut b : Array Bool := Array.replicate (8 * B.size) false
  for i in [0:B.size] do
    for j in [0:8] do
      b := b.set! (8 * i + j) (C[i]! % 2 = 1)
      C := C.set! i (C[i]! / 2)
  return b

/-- (4.7) `Compress_d(x) = ⌈(2^d/q)·x⌋ mod 2^d`. Rounding is to the nearest integer, halves
up (§2.3): `⌈y⌋ = ⌊y + 1/2⌋`, so `⌈2^d·x/q⌋ = ⌊(2^(d+1)·x + q) / (2q)⌋`. -/
def compress (d x : Nat) : Nat := (2 ^ (d + 1) * x + q) / (2 * q) % 2 ^ d

/-- (4.8) `Decompress_d(y) = ⌈(q/2^d)·y⌋ = ⌊(2q·y + 2^d) / 2^(d+1)⌋`. -/
def decompress (d y : Nat) : Nat := (2 * q * y + 2 ^ d) / 2 ^ (d + 1)

/-- Algorithm 5, ByteEncode_d: 256 integers modulo `m` to `32d` bytes. -/
def byteEncode (d : Nat) (F : Poly) : Bytes := Id.run do
  let mut b : Array Bool := Array.replicate (256 * d) false
  for i in [0:256] do
    let mut a := F[i]!
    for j in [0:d] do
      b := b.set! (i * d + j) (a % 2 = 1)
      a := (a - a % 2) / 2
  return bitsToBytes b

/-- Algorithm 6, ByteDecode_d: `32d` bytes to 256 integers modulo `m`, where `m = 2^d` for
`d < 12` and `m = q` for `d = 12`. -/
def byteDecode (d : Nat) (B : Bytes) : Poly := Id.run do
  let m := if d < 12 then 2 ^ d else q
  let b := bytesToBits B
  let mut F : Poly := Array.replicate 256 0
  for i in [0:256] do
    let mut s := 0
    for j in [0:d] do
      s := s + (if b[i * d + j]! then 2 ^ j else 0)
    F := F.set! i (s % m)
  return F

/-! ## §4.2.2 Sampling -/

/-- Algorithm 7, SampleNTT. The input is the 32-byte seed followed by two index bytes. The loop
runs until 256 coefficients are accepted; it is not bounded (Appendix B recommends no bound). -/
def sampleNTT (B : Bytes) : Poly := Id.run do
  let mut ctx := XOF.absorb B
  let mut a : Poly := Array.replicate 256 0
  let mut j := 0
  while j < 256 do
    let (ctx', C) := ctx.squeeze 3
    ctx := ctx'
    let d₁ := C[0]!.toNat + 256 * (C[1]!.toNat % 16)
    let d₂ := C[1]!.toNat / 16 + 16 * C[2]!.toNat
    if d₁ < q then
      a := a.set! j d₁
      j := j + 1
    if d₂ < q ∧ j < 256 then
      a := a.set! j d₂
      j := j + 1
  return a

/-- Algorithm 8, SamplePolyCBD_η: `64η` bytes to a polynomial with coefficients in
`[-η, η]` modulo `q`. -/
def samplePolyCBD (η : Nat) (B : Bytes) : Poly := Id.run do
  let b := bytesToBits B
  let bit := fun i => if b[i]! then 1 else 0
  let mut f : Poly := Array.replicate 256 0
  for i in [0:256] do
    let x := ((List.range η).map fun j => bit (2 * i * η + j)).sum
    let y := ((List.range η).map fun j => bit (2 * i * η + η + j)).sum
    f := f.set! i ((x + q - y) % q)
  return f

/-! ## §4.3 The number-theoretic transform -/

/-- `BitRev7(r)`: reverse the 7 bits of `r` (§2.3). -/
def bitRev7 (r : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => acc + ((r / 2 ^ i) % 2) * 2 ^ (6 - i)) 0

/-- `ζ^e mod q`. -/
def zetaPow (e : Nat) : Nat := (List.range e).foldl (fun acc _ => acc * ζ % q) 1

/-- Algorithm 9, NTT. -/
def ntt (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut i := 1
  for len in [128, 64, 32, 16, 8, 4, 2] do
    for blk in [0:128 / len] do              -- start = 0, 2·len, 4·len, … < 256
      let start := 2 * len * blk
      let zeta := zetaPow (bitRev7 i)
      i := i + 1
      for j in [start:start + len] do
        let t := zeta * f[j + len]! % q
        f := f.set! (j + len) ((f[j]! + q - t) % q)
        f := f.set! j ((f[j]! + t) % q)
  return f

/-- Algorithm 10, NTT⁻¹. -/
def nttInv (f : Poly) : Poly := Id.run do
  let mut f := f
  let mut i := 127
  for len in [2, 4, 8, 16, 32, 64, 128] do
    for blk in [0:128 / len] do              -- start = 0, 2·len, 4·len, … < 256
      let start := 2 * len * blk
      let zeta := zetaPow (bitRev7 i)
      i := i - 1
      for j in [start:start + len] do
        let t := f[j]!
        f := f.set! j ((t + f[j + len]!) % q)
        f := f.set! (j + len) (zeta * (f[j + len]! + q - t) % q)
  return f.map fun x => x * 3303 % q

/-- Algorithm 12, BaseCaseMultiply: `(a₀ + a₁X)(b₀ + b₁X) mod (X² − γ)`. -/
def baseCaseMultiply (a₀ a₁ b₀ b₁ γ : Nat) : Nat × Nat :=
  ((a₀ * b₀ + a₁ * b₁ * γ) % q, (a₀ * b₁ + a₁ * b₀) % q)

/-- Algorithm 11, MultiplyNTTs. -/
def multiplyNTTs (f g : Poly) : Poly := Id.run do
  let mut h : Poly := Array.replicate 256 0
  for i in [0:128] do
    let (c₀, c₁) := baseCaseMultiply f[2 * i]! f[2 * i + 1]! g[2 * i]! g[2 * i + 1]!
      (zetaPow (2 * bitRev7 i + 1))
    h := h.set! (2 * i) c₀
    h := h.set! (2 * i + 1) c₁
  return h

/-! ## §2.4.5–2.4.7 Arithmetic on arrays, vectors and matrices -/

def polyAdd (f g : Poly) : Poly := Array.ofFn (n := 256) fun i => (f[i.val]! + g[i.val]!) % q
def polySub (f g : Poly) : Poly := Array.ofFn (n := 256) fun i => (f[i.val]! + q - g[i.val]!) % q
def polyZero : Poly := Array.replicate 256 0

/-- (2.14) `û^⊺ ∘ v̂ = Σ_j û[j] ×_Tq v̂[j]`. -/
def dot (u v : Array Poly) : Poly :=
  (List.range u.size).foldl (fun acc j => polyAdd acc (multiplyNTTs u[j]! v[j]!)) polyZero

/-- (2.12) `Â ∘ û`: entry `i` is `Σ_j Â[i, j] ×_Tq û[j]`. -/
def matVec (A : Array (Array Poly)) (u : Array Poly) : Array Poly := A.map fun row => dot row u

/-- (2.13) `Â^⊺ ∘ û`: entry `i` is `Σ_j Â[j, i] ×_Tq û[j]`. -/
def matTVec (A : Array (Array Poly)) (u : Array Poly) : Array Poly :=
  Array.ofFn (n := A.size) fun i => dot (A.map fun row => row[i.val]!) u

/-- `ByteEncode_d` run on each entry of a vector, outputs concatenated. -/
def encodeVec (d : Nat) (v : Array Poly) : Bytes := v.foldl (fun acc f => acc ++ byteEncode d f) .empty

/-- `ByteDecode_d` run on each `32d`-byte slice. -/
def decodeVec (d k : Nat) (B : Bytes) : Array Poly :=
  Array.ofFn (n := k) fun i => byteDecode d (B.extract (32 * d * i.val) (32 * d * (i.val + 1)))

/-- `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` (Algorithm 13 steps 3–7, Algorithm 14 steps 4–8). -/
def genMatrix (k : Nat) (ρ : Bytes) : Array (Array Poly) :=
  Array.ofFn (n := k) fun i => Array.ofFn (n := k) fun j =>
    sampleNTT ((ρ.push j.val.toUInt8).push i.val.toUInt8)

/-! ## §5 K-PKE -/

/-- Algorithm 13, K-PKE.KeyGen(d): returns `(ek_PKE, dk_PKE)`. -/
def kpkeKeyGen (p : Params) (d : Bytes) : Bytes × Bytes := Id.run do
  let (ρ, σ) := G (d.push p.k.toUInt8)                                  -- 1
  let mut N := 0                                                        -- 2
  let A := genMatrix p.k ρ                                              -- 3–7
  let mut s : Array Poly := #[]
  for _ in [0:p.k] do                                                   -- 8–11
    s := s.push (samplePolyCBD p.η₁ (PRF p.η₁ σ N.toUInt8))
    N := N + 1
  let mut e : Array Poly := #[]
  for _ in [0:p.k] do                                                   -- 12–15
    e := e.push (samplePolyCBD p.η₁ (PRF p.η₁ σ N.toUInt8))
    N := N + 1
  let sHat := s.map ntt                                                 -- 16
  let eHat := e.map ntt                                                 -- 17
  let tHat := (matVec A sHat).zipWith polyAdd eHat                      -- 18
  let ekPKE := encodeVec 12 tHat ++ ρ                                   -- 19
  let dkPKE := encodeVec 12 sHat                                        -- 20
  return (ekPKE, dkPKE)

/-- Algorithm 14, K-PKE.Encrypt(ek_PKE, m, r). -/
def kpkeEncrypt (p : Params) (ekPKE m r : Bytes) : Bytes := Id.run do
  let mut N := 0                                                        -- 1
  let tHat := decodeVec 12 p.k (ekPKE.extract 0 (384 * p.k))            -- 2
  let ρ := ekPKE.extract (384 * p.k) (384 * p.k + 32)                   -- 3
  let A := genMatrix p.k ρ                                              -- 4–8
  let mut y : Array Poly := #[]
  for _ in [0:p.k] do                                                   -- 9–12
    y := y.push (samplePolyCBD p.η₁ (PRF p.η₁ r N.toUInt8))
    N := N + 1
  let mut e₁ : Array Poly := #[]
  for _ in [0:p.k] do                                                   -- 13–16
    e₁ := e₁.push (samplePolyCBD p.η₂ (PRF p.η₂ r N.toUInt8))
    N := N + 1
  let e₂ := samplePolyCBD p.η₂ (PRF p.η₂ r N.toUInt8)                   -- 17
  let yHat := y.map ntt                                                 -- 18
  let u := ((matTVec A yHat).map nttInv).zipWith polyAdd e₁             -- 19
  let μ := (byteDecode 1 m).map (decompress 1)                          -- 20
  let v := polyAdd (polyAdd (nttInv (dot tHat yHat)) e₂) μ              -- 21
  let c₁ := encodeVec p.du (u.map fun f => f.map (compress p.du))       -- 22
  let c₂ := byteEncode p.dv (v.map (compress p.dv))                     -- 23
  return c₁ ++ c₂                                                       -- 24

/-- Algorithm 15, K-PKE.Decrypt(dk_PKE, c). -/
def kpkeDecrypt (p : Params) (dkPKE c : Bytes) : Bytes :=
  let c₁ := c.extract 0 (32 * p.du * p.k)                               -- 1
  let c₂ := c.extract (32 * p.du * p.k) (32 * (p.du * p.k + p.dv))      -- 2
  let u' := (decodeVec p.du p.k c₁).map fun f => f.map (decompress p.du)  -- 3
  let v' := (byteDecode p.dv c₂).map (decompress p.dv)                  -- 4
  let sHat := decodeVec 12 p.k dkPKE                                    -- 5
  let w := polySub v' (nttInv (dot sHat (u'.map ntt)))                  -- 6
  byteEncode 1 (w.map (compress 1))                                     -- 7

/-! ## §6 Internal algorithms -/

/-- Algorithm 16, ML-KEM.KeyGen_internal(d, z): returns `(ek, dk)`. -/
def keyGenInternal (p : Params) (d z : Bytes) : Bytes × Bytes :=
  let (ekPKE, dkPKE) := kpkeKeyGen p d                                  -- 1
  let ek := ekPKE                                                       -- 2
  let dk := dkPKE ++ ek ++ H ek ++ z                                    -- 3
  (ek, dk)

/-- Algorithm 17, ML-KEM.Encaps_internal(ek, m): returns `(K, c)`. -/
def encapsInternal (p : Params) (ek m : Bytes) : Bytes × Bytes :=
  let (K, r) := G (m ++ H ek)                                           -- 1
  let c := kpkeEncrypt p ek m r                                         -- 2
  (K, c)

/-- Algorithm 18, ML-KEM.Decaps_internal(dk, c). -/
def decapsInternal (p : Params) (dk c : Bytes) : Bytes :=
  let dkPKE := dk.extract 0 (384 * p.k)                                 -- 1
  let ekPKE := dk.extract (384 * p.k) (768 * p.k + 32)                  -- 2
  let h := dk.extract (768 * p.k + 32) (768 * p.k + 64)                 -- 3
  let z := dk.extract (768 * p.k + 64) (768 * p.k + 96)                 -- 4
  let m' := kpkeDecrypt p dkPKE c                                       -- 5
  let (K', r') := G (m' ++ h)                                           -- 6
  let Kbar := J (z ++ c)                                                -- 7
  let c' := kpkeEncrypt p ekPKE m' r'                                   -- 8
  if c != c' then Kbar else K'                                          -- 9–12

/-! ## §7 The ML-KEM key-encapsulation mechanism -/

/-- Algorithm 19, ML-KEM.KeyGen, with the two 32-byte random values `d` and `z` passed in
(steps 1–2). -/
def keyGen (p : Params) (d z : Bytes) : Option (Bytes × Bytes) :=
  if d.size ≠ 32 ∨ z.size ≠ 32 then none else some (keyGenInternal p d z)

/-- §7.2 encapsulation key check: type check and modulus check (7.1). -/
def checkEncapsKey (p : Params) (ek : Bytes) : Bool :=
  ek.size == p.ekLen &&
    (let t := ek.extract 0 (384 * p.k)
     encodeVec 12 (decodeVec 12 p.k t) == t)

/-- §7.3 decapsulation input check: ciphertext type check, decapsulation key type check and
hash check (7.2). -/
def checkDecapsInput (p : Params) (dk c : Bytes) : Bool :=
  c.size == p.ctLen && dk.size == p.dkLen &&
    H (dk.extract (384 * p.k) (768 * p.k + 32)) == dk.extract (768 * p.k + 32) (768 * p.k + 64)

/-- Algorithm 20, ML-KEM.Encaps, with the 32 random bytes `m` passed in (step 1), on an
encapsulation key that passes the check of §7.2. Returns `(K, c)`. -/
def encaps (p : Params) (ek m : Bytes) : Option (Bytes × Bytes) :=
  if checkEncapsKey p ek && m.size == 32 then some (encapsInternal p ek m) else none

/-- Algorithm 21, ML-KEM.Decaps, on inputs that pass the checks of §7.3. -/
def decaps (p : Params) (dk c : Bytes) : Option Bytes :=
  if checkDecapsInput p dk c then some (decapsInternal p dk c) else none

end KemSpec.MLKEM
