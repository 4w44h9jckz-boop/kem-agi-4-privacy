import KemSpec.Keccak
import KemSpec.HQC.Code

/-!
# HQC (specification of 22/08/2025)

*Hamming Quasi-Cyclic (HQC)*, 22/08/2025, P. Gaborit, C. Aguilar-Melchor, N. Aragon, S. Bettaieb,
L. Bidoux, O. Blazy, J.-C. Deneuville, E. Persichetti, G. Zémor et al.: HQC-PKE (Section 3.5) and
HQC-KEM (Section 3.6), with the XOF and hash functions of Section 3.1, the samplers of Section 3.2,
multiplication in `R = F_2[X]/(X^n − 1)` (Section 3.3) and the concatenated code (Section 3.4,
`KemSpec.HQC.Code`).

The document leaves byte-level details to its reference implementation; where they matter they
come from the reference implementation the known-answer vectors were produced with (see
`vectors/` and the README), and the vectors decide. Where the vectors and the document differ:

* `SampleFixedWeightVect` draws `rand(n − i)` as `⌊x (n − i) / 2^32⌋` from a 32-bit little-endian
  `x`, not `x mod (n − i)` as Section 3.2 writes, and the `i`-th 4-byte draw goes to position `i`
  in increasing `i` (the document's loop draws for `i = ω − 1` first).
* `SampleFixedWeightVect$`, which the document names but does not spell out, draws 24-bit
  little-endian integers, rejects those `≥ ⌊2^24/n⌋·n`, reduces the rest mod `n`, and rejects
  positions already drawn.
* `SampleVect` reads `⌈n/8⌉` bytes as a little-endian integer and drops the bits from `n` up.
* The domain separators (Table 1) are single bytes appended to the input: XOF 1, G 0, H 1, I 2, J 3.
* `C.Decode` never reports `⊥`; a wrong message is rejected by the re-encryption check.
* `u` and `s` are read from `⌈n/8⌉` bytes with the bits from `n` up dropped. (The reference
  implementation keeps such bits of a malformed key or ciphertext and folds them only once
  modulo `X^n − 1`; for a ciphertext the result is the same, since re-encryption then never
  matches.)
* `σ` has `k/8` bytes, as Section 4.2's `|dk_KEM|` says (Section 3.6 writes `|k|`).

Vectors in `R` are naturals below `2^n` (bit `i` the coefficient of `X^i`); byte strings encode
them little-endian.
-/

namespace KemSpec.HQC
open KemSpec.Keccak

/-! ## Byte strings and vectors -/

/-- A byte string as a little-endian natural number. -/
def natOfBytes (b : Bytes) : Nat := b.data.foldr (fun x acc => acc * 256 + x.toNat) 0

/-- The `len`-byte little-endian encoding of `v`. -/
def bytesOfNat (len : Nat) (v : Nat) : Bytes := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut w := v
  for _ in [0:len] do
    out := out.push (w % 256).toUInt8
    w := w / 256
  return out

/-! ## Multiplication in R = F_2[X]/(X^n − 1) (Section 2.1, Section 3.3)

`u · v = Σ_{i : u_i = 1} X^i v`, where `X^i v` is the cyclic shift of `v` by `i` places. The
document computes it with Toom–Cook and Karatsuba; the result is the same. -/

/-- `X^i · v` in `R`. -/
def rotate (n i v : Nat) : Nat := ((v <<< i) ||| (v >>> (n - i))) % 2 ^ n

/-- The positions of the nonzero coordinates of `u`, read byte by byte. -/
def support (n u : Nat) : List Nat := Id.run do
  let b := bytesOfNat ((n + 7) / 8) u
  let mut s : List Nat := []
  for j in [0:b.size] do
    let x := b[j]!.toNat
    if x ≠ 0 then
      for t in [0:8] do
        if x.testBit t then s := (8 * j + t) :: s
  return s

def mul (n u v : Nat) : Nat := (support n u).foldl (fun acc i => acc ^^^ rotate n i v) 0

/-- `Truncate(v, ℓ)`: keep the `n − ℓ = n1 n2` least significant coordinates. -/
def truncate (P : Params) (v : Nat) : Nat := v % 2 ^ P.n1n2

/-! ## XOF and hash functions (Section 3.1, Table 1) -/

/-- An XOF context: the Keccak state and the unread bytes of the current output block. -/
structure Xof where
  s : Lanes
  buf : Bytes

/-- `XOF.Init(seed)`: SHAKE256 absorbing `seed ‖ 1`. -/
def Xof.init (seed : Bytes) : Xof :=
  let s := absorb 136 0x1F (seed.push 1)
  ⟨s, lanesToBytes s 136⟩

/-- `XOF.GetBytes(ctx, len)`: the next `len` bytes of the SHAKE256 output. -/
def Xof.get (x : Xof) (len : Nat) : Bytes × Xof := Id.run do
  let mut out := ByteArray.emptyWithCapacity len
  let mut x := x
  for _ in [0:len] do
    if x.buf.size = 0 then
      let s := keccakF x.s
      x := ⟨s, lanesToBytes s 136⟩
    out := out.push x.buf[0]!
    x := { x with buf := x.buf.extract 1 x.buf.size }
  return (out, x)

def hashG (b : Bytes) : Bytes := sha3_512 (b.push 0)
def hashH (b : Bytes) : Bytes := sha3_256 (b.push 1)
def hashI (b : Bytes) : Bytes := sha3_512 (b.push 2)
def hashJ (b : Bytes) : Bytes := sha3_256 (b.push 3)

/-! ## Vector sampling (Section 3.2) -/

/-- `SampleVect`: `⌈n/8⌉` XOF bytes, bits from `n` up dropped. -/
def sampleVect (P : Params) (ctx : Xof) : Nat × Xof :=
  let (b, ctx) := ctx.get P.nBytes
  (natOfBytes b % 2 ^ P.n, ctx)

/-- The vector with support `pos`. -/
def ofSupport (pos : Array Nat) : Nat := pos.foldl (fun v p => v ||| (1 <<< p)) 0

/-- `⌊2^24 / n⌋ · n`: 24-bit candidates below this bound are uniform mod `n`. -/
def rejectionBound (P : Params) : Nat := (2 ^ 24 / P.n) * P.n

/-- Bound on the number of candidates `SampleFixedWeightVect$` draws before giving up. The
expected number is about `ω + 0.2`; needing `fuel` would take more than `fuel − ω` rejections,
each of probability below 1/100. -/
def rejectionFuel : Nat := 100000

/-- `SampleFixedWeightVect$`: `w` distinct uniform positions by rejection sampling. Returns the
positions in the order drawn. -/
def sampleFixedWeightRej (P : Params) (ctx : Xof) (w : Nat) : Array Nat × Xof := Id.run do
  let mut pos : Array Nat := #[]
  let mut ctx := ctx
  for _ in [0:rejectionFuel] do
    if pos.size = w then break
    let (b, ctx') := ctx.get 3
    ctx := ctx'
    let c := natOfBytes b
    if c < rejectionBound P then
      let c := c % P.n
      if !pos.contains c then pos := pos.push c
  return (pos, ctx)

/-- `SampleFixedWeightVect` (GenerateRandomSupport, following Sendrier's Algorithm 5): `w`
positions without rejection; `pos[i] = i + rand(n − i)`, replaced by `i` if it repeats a later
position. -/
def sampleFixedWeight (P : Params) (ctx : Xof) (w : Nat) : Array Nat × Xof := Id.run do
  let (b, ctx) := ctx.get (4 * w)
  let mut pos : Array Nat := (Array.range w).map fun i =>
    i + (natOfBytes (b.slice (4 * i) 4) * (P.n - i)) / 2 ^ 32
  for i' in [0:w] do
    let i := w - 1 - i'
    let later := (pos.extract (i + 1) w)
    if later.contains pos[i]! then pos := pos.set! i i
  return (pos, ctx)

/-! ## HQC-PKE (Section 3.5) -/

/-- `HQC-PKE.Keygen(seed_PKE)`: returns `ek_PKE = (seed_PKE.ek, s)` as bytes and
`dk_PKE = seed_PKE.dk`. -/
def pkeKeygen (P : Params) (seedPke : Bytes) : Bytes × Bytes :=
  -- 1
  let seeds := hashI seedPke
  let seedDk := seeds.slice 0 32
  let seedEk := seeds.slice 32 32
  -- 2–5
  let ctxDk := Xof.init seedDk
  let (y, ctxDk) := sampleFixedWeightRej P ctxDk P.omega
  let (x, _) := sampleFixedWeightRej P ctxDk P.omega
  -- 6–9
  let (h, _) := sampleVect P (Xof.init seedEk)
  let s := ofSupport x ^^^ mul P.n (ofSupport y) h
  (seedEk ++ bytesOfNat P.nBytes s, seedDk)

/-- `HQC-PKE.Encrypt(ek_PKE, m, θ)`: returns `(u, v)`. -/
def pkeEncrypt (P : Params) (ek : Bytes) (m : Bytes) (theta : Bytes) : Nat × Nat :=
  -- 1–4
  let (h, _) := sampleVect P (Xof.init (ek.slice 0 32))
  let s := natOfBytes (ek.slice 32 P.nBytes) % 2 ^ P.n
  -- 5–8
  let ctx := Xof.init theta
  let (r2, ctx) := sampleFixedWeight P ctx P.omegaR
  let (e, ctx) := sampleFixedWeight P ctx P.omegaE
  let (r1, _) := sampleFixedWeight P ctx P.omegaR
  let r2 := ofSupport r2
  -- 9–10
  let u := ofSupport r1 ^^^ mul P.n r2 h
  let v := codeEncode P (m.data.map (·.toNat)) ^^^ truncate P (mul P.n r2 s ^^^ ofSupport e)
  (u, v)

/-- `HQC-PKE.Decrypt(dk_PKE, c_PKE)` -/
def pkeDecrypt (P : Params) (dk : Bytes) (u v : Nat) : Bytes :=
  let (y, _) := sampleFixedWeightRej P (Xof.init (dk.slice 0 32)) P.omega
  let m := codeDecode P (v ^^^ truncate P (mul P.n (ofSupport y) u))
  ⟨m.map (·.toUInt8)⟩

def ctBytesOf (P : Params) (u v : Nat) (salt : Bytes) : Bytes :=
  bytesOfNat P.nBytes u ++ bytesOfNat P.n1n2Bytes v ++ salt

/-! ## HQC-KEM (Section 3.6) -/

/-- `HQC-KEM.Keygen()` with `seed_KEM` given (the randomness of step 1). -/
def keygen (P : Params) (seedKem : Bytes) : Bytes × Bytes :=
  let ctx := Xof.init seedKem
  let (seedPke, ctx) := ctx.get 32
  let (sigma, _) := ctx.get P.kBytes
  let (ek, dkPke) := pkeKeygen P seedPke
  (ek, ek ++ dkPke ++ sigma ++ seedKem)

/-- `HQC-KEM.Encaps(ek_KEM)` with `m` and `salt` given (steps 1 and 2). Returns `(c_KEM, K)`. -/
def encaps (P : Params) (ek : Bytes) (m salt : Bytes) : Bytes × Bytes :=
  let kt := hashG (hashH ek ++ m ++ salt)
  let (u, v) := pkeEncrypt P ek m (kt.slice 32 32)
  (ctBytesOf P u v salt, kt.slice 0 32)

/-- `HQC-KEM.Decaps(dk_KEM, c_KEM)` -/
def decaps (P : Params) (dk : Bytes) (c : Bytes) : Bytes :=
  -- 1–5
  let ek := dk.slice 0 P.pkBytes
  let dkPke := dk.slice P.pkBytes 32
  let sigma := dk.slice (P.pkBytes + 32) P.kBytes
  let u := natOfBytes (c.slice 0 P.nBytes) % 2 ^ P.n
  let v := natOfBytes (c.slice P.nBytes P.n1n2Bytes)
  let salt := c.slice (P.nBytes + P.n1n2Bytes) Params.saltBytes
  -- 6–9
  let m' := pkeDecrypt P dkPke u v
  let hek := hashH ek
  let kt := hashG (hek ++ m' ++ salt)
  let (u', v') := pkeEncrypt P ek m' (kt.slice 32 32)
  let c' := ctBytesOf P u' v' salt
  -- 10–13
  let kBar := hashJ (hek ++ sigma ++ c)
  if c' == c then kt.slice 0 32 else kBar

end KemSpec.HQC
