import KemSpec.Keccak

/-!
# BIKE (Bit Flipping Key Encapsulation), Round 4, specification version 5.1

Written from N. Aragon, P. S. L. M. Barreto, S. Bettaieb, L. Bidoux, O. Blazy,
J.-C. Deneuville, P. Gaborit, S. Ghosh, S. Gueron, T. Güneysu, C. Aguilar Melchor,
R. Misoczki, E. Persichetti, J. Richter-Brockmann, N. Sendrier, J.-P. Tillich, V. Vasseur and
G. Zémor, "BIKE: Bit Flipping Key Encapsulation", Round 4 submission, version 5.1,
10 October 2022 (`BIKE_Spec.2022.10.10.1.pdf`). Section and algorithm numbers below refer to it.

Elements of `R = F2[X]/(X^r - 1)` are coefficient vectors `Array Bool` of length `r` (index `i`
holds the coefficient of `X^i`). Byte strings follow the reference implementation's layout:
coefficient `i` is bit `i mod 8` of byte `i / 8`, and a 32-bit integer is 4 bytes,
least significant first.

## Where the document leaves a choice, or differs from the test vectors

The test vectors (which match the Round 4 known-answer tests) decide:

1. **Hash function of K and L.** §2.5 says "SHA384"; §4.3.8 says SHA3-384. The vectors use
   SHA3-384 (FIPS 202), truncated to its first 32 bytes ("the 256 least significant bits").
2. **Order of the 32-bit words in Algorithm 3.** Line 2 reads `s_0, …, s_{wt-1}` from the stream
   and line 3 runs `i` from `wt - 1` down to 0. The vectors use the stream in the order the
   loop consumes it: the first word goes with `i = wt - 1`, that is `s_i` is word `wt - 1 - i`.
3. **Two calls of Algorithm 3 in key generation** (§2.4, "Key Generation"). Both read one
   SHAKE256 stream of the seed: `h0` takes words `0 … d-1`, `h1` takes words `d … 2d-1`.
4. **Inversion.** §2.2 writes `h1 h0^{-1}` without fixing a method (§4.3.6 describes the
   Itoh–Tsujii-like method implementations use). The inverse is unique; this specification
   computes it with the extended Euclidean algorithm in `F2[X]`, so the constant-time
   implementation's exponentiation chain is checked against an independent method.
5. **Decoder failure.** Algorithm 1 returns ⊥ when `s ≠ eHᵀ` after `NbIter` iterations, and
   Decaps (Table 3) replaces ⊥ by `(0, 0)`. The reference code returns the decoder's last
   `e`; the two differ only when decoding fails and that `e` nevertheless equals
   `H(c1 ⊕ L(e))`.
   This specification follows the document.
6. **Encodings** (not fixed by the document, taken from the reference implementation):
   `pk = h` (`⌈r/8⌉` bytes); `ct = c0 ‖ c1`; `sk = wlist(h0) ‖ wlist(h1) ‖ h0 ‖ h1 ‖ h ‖ σ`,
   where `wlist` lists the `d` positions of Algorithm 3 as 32-bit integers, position `i`
   being the one chosen at loop step `i`. Decapsulation reads `(h0, h1)` from the two lists
   and `σ`; it ignores the dense copies and `h`. Bits of `c0` beyond `r` are ignored when
   decoding (the reference code does not specify them), and K hashes the ciphertext bytes as
   received.
7. **Randomness.** Key generation reads 64 bytes: the seed of Algorithm 3, then `σ`.
   Encapsulation reads 64 bytes and uses the first 32 as `m`.
8. **Threshold.** §2.6 gives `threshold(S) = max(⌊a·S + b⌋, m)` with decimal `a, b`; they are
   exact multiples of `10^-8`, so this specification computes `⌊(a'·S + b') / 10^8⌋` exactly.
-/

namespace KemSpec.BIKE

/-! ## Parameters (§2.6, Table 4) -/

structure Params where
  name : String
  /-- block length -/
  r : Nat
  /-- row weight; `d = w/2` -/
  w : Nat
  /-- error weight -/
  t : Nat
  /-- `threshold(S) = max(⌊(thrA·S + thrB) / 10^8⌋, thrMin)` -/
  thrA : Nat
  thrB : Nat
  thrMin : Nat
  nbIter : Nat := 5
  tau : Nat := 3

namespace Params
def d (p : Params) : Nat := p.w / 2
def n (p : Params) : Nat := 2 * p.r
def rBytes (p : Params) : Nat := (p.r + 7) / 8
/-- `ℓ = 256` bits for every parameter set. -/
def lBytes (_ : Params) : Nat := 32
def pkBytes (p : Params) : Nat := p.rBytes
def ctBytes (p : Params) : Nat := p.rBytes + 32
def skBytes (p : Params) : Nat := 8 * p.d + 3 * p.rBytes + 32
end Params

/-- Level 1: `threshold(S) = max(⌊0.0069722·S + 13.530⌋, 36)`. -/
def L1 : Params :=
  { name := "BIKE-L1", r := 12323, w := 142, t := 134, thrA := 697220, thrB := 1353000000, thrMin := 36 }
/-- Level 3: `threshold(S) = max(⌊0.005265·S + 15.2588⌋, 52)`. -/
def L3 : Params :=
  { name := "BIKE-L3", r := 24659, w := 206, t := 199, thrA := 526500, thrB := 1525880000, thrMin := 52 }
/-- Level 5: `threshold(S) = max(⌊0.00402312·S + 17.8785⌋, 69)`. -/
def L5 : Params :=
  { name := "BIKE-L5", r := 40973, w := 274, t := 264, thrA := 402312, thrB := 1787850000, thrMin := 69 }

def all : List Params := [L1, L3, L5]

/-! ## The ring `R = F2[X]/(X^r - 1)` (§1.1, Appendix A.1.2) -/

abbrev Poly := Array Bool

namespace Poly

def zero (r : Nat) : Poly := Array.replicate r false

def add (a b : Poly) : Poly := Array.zipWith (· ^^ ·) a b

/-- `X^k · a`: coefficient `i` is `a_{(i - k) mod r}`. -/
def mulX (a : Poly) (k : Nat) : Poly :=
  let r := a.size
  Array.ofFn (n := r) fun i => a[(i.val + r - k % r) % r]!

def weight (a : Poly) : Nat := a.foldl (fun c b => if b then c + 1 else c) 0

def support (a : Poly) : List Nat :=
  (List.range a.size).filter fun i => a[i]!

/-- The polynomial with the given support (positions taken mod `r`, repeated ones cancel). -/
def ofSupport (r : Nat) (supp : List Nat) : Poly :=
  supp.foldl (fun a k => a.modify (k % r) (!·)) (zero r)

/-- `a · b` with `a` given by its support: `Σ_{k ∈ supp a} X^k b`. -/
def mulSupp (supp : List Nat) (b : Poly) : Poly :=
  supp.foldl (fun acc k => acc.add (b.mulX k)) (zero b.size)

def mul (a b : Poly) : Poly := mulSupp a.support b

def isZero (a : Poly) : Bool := a.all (!·)

/-- Binary polynomials as natural numbers (bit `i` is the coefficient of `X^i`), for the
extended Euclidean algorithm. -/
def toNat (a : Poly) : Nat := a.foldr (fun b acc => 2 * acc + (if b then 1 else 0)) 0
def ofNat (r : Nat) (x : Nat) : Poly := Array.ofFn (n := r) fun i => x.testBit i.val

end Poly

/-- Extended Euclidean algorithm in `F2[X]`, polynomials as `Nat`. Returns `u` with
`u · a ≡ gcd(a, f) (mod f)` (`deg` is `Nat.log2`, addition is XOR). -/
def gf2xInvMod (a f : Nat) : Nat := Id.run do
  -- invariants: u ≡ g1·a, v ≡ g2·a (mod f)
  let mut u := a
  let mut v := f
  let mut g1 := 1
  let mut g2 := 0
  for _ in [0 : 2 * (f.log2 + 1)] do
    if u ≤ 1 then break
    if u.log2 < v.log2 then
      (u, v) := (v, u)
      (g1, g2) := (g2, g1)
    let j := u.log2 - v.log2
    u := u ^^^ (v <<< j)
    g1 := g1 ^^^ (g2 <<< j)
  return g1

/-- Reduction modulo `X^r - 1` of a polynomial given as a `Nat`. -/
def gf2xModXr1 (r : Nat) (x : Nat) : Nat := Id.run do
  let mut y := x
  for _ in [0 : y.log2 / r + 1] do
    y := (y % 2 ^ r) ^^^ (y >>> r)
  return y

/-- `a^{-1}` in `R`, for `a` of odd weight (invertible since 2 is primitive modulo `r`, §A.1.2). -/
def Poly.inv (a : Poly) : Poly :=
  let r := a.size
  Poly.ofNat r (gf2xModXr1 r (gf2xInvMod a.toNat (2 ^ r + 1)))

/-! ## Byte encodings -/

def Poly.toBytes (a : Poly) : Bytes :=
  let nb := (a.size + 7) / 8
  ⟨Array.ofFn (n := nb) fun k =>
    (List.range 8).foldl (fun acc b => if a[8 * k.val + b]?.getD false then acc ||| (1 <<< b.toUInt8) else acc) 0⟩

/-- The first `r` bits of `b` (further bits are ignored). -/
def Poly.ofBytes (r : Nat) (b : Bytes) (off : Nat := 0) : Poly :=
  Array.ofFn (n := r) fun i => (b[off + i.val / 8]! >>> (i.val % 8).toUInt8) &&& 1 == 1

def le32 (b : Bytes) (off : Nat) : Nat :=
  b[off]!.toNat + 256 * b[off + 1]!.toNat + 65536 * b[off + 2]!.toNat + 16777216 * b[off + 3]!.toNat

def u32le (x : Nat) : Bytes :=
  ⟨#[(x % 256).toUInt8, (x / 256 % 256).toUInt8, (x / 65536 % 256).toUInt8, (x / 16777216 % 256).toUInt8]⟩

/-! ## Pseudorandom bits (§2.4) -/

/-- SHAKE256-Stream(seed, 8·nbytes). -/
def shake256Stream (seed : Bytes) (nbytes : Nat) : Bytes := Keccak.shake256 seed nbytes

/-- Algorithm 3, WSHAKE256-PRF, on the 32-bit words of `stream` from word `off`. Entry `i` of
the result is the position chosen at step `i` of the loop; step `i` reads word
`off + (wt - 1 - i)` (see note 2). -/
def wshakeWords (stream : Bytes) (off len wt : Nat) : Array Nat := Id.run do
  let mut wlist : Array Nat := Array.replicate wt 0
  for k in [0 : wt] do
    let i := wt - 1 - k
    let s := le32 stream (4 * (off + k))
    -- line 4: pos ← i + ⌊(len − i)·s_i / 2^32⌋
    let pos := i + (len - i) * s / 2 ^ 32
    -- line 5: the positions already in wlist are those of steps i+1, …, wt-1
    let dup := (List.range (wt - i - 1)).any fun j => wlist[i + 1 + j]! == pos
    wlist := wlist.set! i (if dup then i else pos)
  return wlist

/-- Algorithm 3: `wt` distinct positions in `{0, …, len - 1}`. -/
def wshake256Prf (seed : Bytes) (len wt : Nat) : Array Nat :=
  wshakeWords (shake256Stream seed (4 * wt)) 0 len wt

/-! ## The functions H, K, L (§2.5) -/

def sha3_384 (m : Bytes) : Bytes := Keccak.sponge 104 0x06 m 48

/-- `H : M → E_t`: Algorithm 3 with `(len, wt) = (n, t)`; position `j < r` is coefficient `j` of
`e0`, position `j ≥ r` is coefficient `j - r` of `e1`. -/
def funH (p : Params) (m : Bytes) : Poly × Poly :=
  let wl := (wshake256Prf m p.n p.t).toList
  (Poly.ofSupport p.r (wl.filter (· < p.r)), Poly.ofSupport p.r ((wl.filter (· ≥ p.r)).map (· - p.r)))

/-- `L(e0, e1)`: the first 32 bytes of SHA3-384(e0 ‖ e1). -/
def funL (e0 e1 : Poly) : Bytes := (sha3_384 (e0.toBytes ++ e1.toBytes)).extract 0 32

/-- `K(m, c)`: the first 32 bytes of SHA3-384(m ‖ c0 ‖ c1), `c` given as its bytes. -/
def funK (m : Bytes) (ct : Bytes) : Bytes := (sha3_384 (m ++ ct)).extract 0 32

def xorBytes (a b : Bytes) : Bytes := ⟨Array.zipWith (· ^^^ ·) a.data b.data⟩

/-! ## The BGF decoder (§2.3, Algorithm 1) -/

/-- §2.6: `threshold(S, i) = max(⌊(thrA·S + thrB) / 10^8⌋, thrMin)`. -/
def threshold (p : Params) (S : Nat) : Nat := max ((p.thrA * S + p.thrB) / 10 ^ 8) p.thrMin

/-- `ctr(H, s, j)` for column `j` of the circulant block of `h` (given by its support): the
syndrome of a single error at `j` is `X^j h`, so the counter is
`|s ∧ X^j h| = #{k ∈ supp h | s_{(j+k) mod r} = 1}`. -/
def ctr (s : Poly) (h : List Nat) (j : Nat) : Nat :=
  h.foldl (fun c k => if s[(j + k) % s.size]! then c + 1 else c) 0

/-- The syndrome of `(e0, e1)`: `e0 h0 + e1 h1` (that is `eHᵀ`). -/
def syndrome (h0 h1 : List Nat) (e0 e1 : Poly) : Poly :=
  (Poly.mulSupp h0 e0).add (Poly.mulSupp h1 e1)

/-- BFIter (lines 12–19) on one block: returns `(e, black, gray)`. -/
def bfIter (tau : Nat) (s : Poly) (h : List Nat) (e : Poly) (T : Nat) : Poly × Poly × Poly :=
  let c := Array.ofFn (n := s.size) fun j => ctr s h j.val
  (Array.ofFn (n := s.size) fun j => e[j.val]! ^^ decide (c[j.val]! ≥ T),
   Array.ofFn (n := s.size) fun j => decide (c[j.val]! ≥ T),
   Array.ofFn (n := s.size) fun j => decide (c[j.val]! < T ∧ c[j.val]! + tau ≥ T))

/-- BFMaskedIter (lines 20–24) on one block. -/
def bfMaskedIter (s : Poly) (h : List Nat) (e mask : Poly) (T : Nat) : Poly :=
  Array.ofFn (n := s.size) fun j => e[j.val]! ^^ (mask[j.val]! && decide (ctr s h j.val ≥ T))

/-- Algorithm 1 (BGF). `s` is the syndrome, `(h0, h1)` the supports of the secret key. Returns
`none` for ⊥. -/
def decoder (p : Params) (s : Poly) (h0 h1 : List Nat) : Option (Poly × Poly) := Id.run do
  let r := s.size
  let mut e0 := Poly.zero r
  let mut e1 := Poly.zero r
  for i in [1 : p.nbIter + 1] do
    -- lines 3–4: the counters use s + eHᵀ, on both blocks with the same T
    let s' := s.add (syndrome h0 h1 e0 e1)
    let T := threshold p s'.weight
    let (f0, black0, gray0) := bfIter p.tau s' h0 e0 T
    let (f1, black1, gray1) := bfIter p.tau s' h1 e1 T
    e0 := f0
    e1 := f1
    if i = 1 then
      -- lines 6–7
      let T' := (p.d + 1) / 2 + 1
      let s' := s.add (syndrome h0 h1 e0 e1)
      e0 := bfMaskedIter s' h0 e0 black0 T'
      e1 := bfMaskedIter s' h1 e1 black1 T'
      let s' := s.add (syndrome h0 h1 e0 e1)
      e0 := bfMaskedIter s' h0 e0 gray0 T'
      e1 := bfMaskedIter s' h1 e1 gray1 T'
  -- lines 8–11
  if (s.add (syndrome h0 h1 e0 e1)).isZero then return some (e0, e1) else return none

/-! ## The KEM (§2.2, Table 3) -/

structure SecretKey where
  h0 : Array Nat
  h1 : Array Nat
  h : Poly
  sigma : Bytes

def encodeWlist (wl : Array Nat) : Bytes := wl.foldl (fun b x => b ++ u32le x) ByteArray.empty

def SecretKey.toBytes (p : Params) (sk : SecretKey) : Bytes :=
  encodeWlist sk.h0 ++ encodeWlist sk.h1 ++ (Poly.ofSupport p.r sk.h0.toList).toBytes ++
    (Poly.ofSupport p.r sk.h1.toList).toBytes ++ sk.h.toBytes ++ sk.sigma

/-- KeyGen. `rand` is the 64 bytes of randomness: the seed of the distribution `D` (two calls
of Algorithm 3 with `(len, wt) = (r, d)` on one stream), then `σ`. Returns `(pk, sk)`. -/
def keygen (p : Params) (rand : Bytes) : Bytes × Bytes :=
  let seed := rand.extract 0 32
  let sigma := rand.extract 32 64
  let stream := shake256Stream seed (8 * p.d)
  -- line 1: (h0, h1) ← D
  let w0 := wshakeWords stream 0 p.r p.d
  let w1 := wshakeWords stream p.d p.r p.d
  let h0 := Poly.ofSupport p.r w0.toList
  let h1 := Poly.ofSupport p.r w1.toList
  -- line 2: h ← h1 h0^{-1}
  let h := h1.mul h0.inv
  -- line 3: σ ← M
  (h.toBytes, SecretKey.toBytes p ⟨w0, w1, h, sigma⟩)

/-- Encaps. `rand` is 64 bytes; `m` is the first 32. Returns `(ct, K)`. -/
def encaps (p : Params) (pk : Bytes) (rand : Bytes) : Bytes × Bytes :=
  let h := Poly.ofBytes p.r pk
  -- line 1: m ← M
  let m := rand.extract 0 32
  -- line 2: (e0, e1) ← H(m)
  let (e0, e1) := funH p m
  -- line 3: c ← (e0 + e1 h, m ⊕ L(e0, e1))
  let c0 := e0.add (Poly.mulSupp e1.support h)
  let c1 := xorBytes m (funL e0 e1)
  let ct := c0.toBytes ++ c1
  -- line 4: K ← K(m, c)
  (ct, funK m ct)

/-- Decaps. -/
def decaps (p : Params) (sk : Bytes) (ct : Bytes) : Bytes :=
  let d := p.d
  let h0 := (List.range d).map fun i => le32 sk (4 * i)
  let h1 := (List.range d).map fun i => le32 sk (4 * (d + i))
  let sigma := sk.extract (8 * d + 3 * p.rBytes) (8 * d + 3 * p.rBytes + 32)
  let c0 := Poly.ofBytes p.r ct
  let c1 := ct.extract p.rBytes (p.rBytes + 32)
  -- line 1: e' ← decoder(c0 h0, h0, h1)
  let e' := (decoder p (Poly.mulSupp h0 c0) h0 h1).getD (Poly.zero p.r, Poly.zero p.r)
  -- line 2: m' ← c1 ⊕ L(e'), with ⊥ = (0, 0)
  let m' := xorBytes c1 (funL e'.1 e'.2)
  -- line 3
  if funH p m' == e' then funK m' ct else funK sigma ct

end KemSpec.BIKE
