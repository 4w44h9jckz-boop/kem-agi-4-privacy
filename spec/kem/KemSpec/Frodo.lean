import KemSpec.Keccak
import KemSpec.Frodo.AES

/-!
# FrodoKEM (draft-longa-cfrg-frodokem-04)

FrodoKEM and eFrodoKEM as specified in the IETF draft "FrodoKEM: key encapsulation from
learning with errors" (Longa, Bos, Ehlen, Stebila), revision 04, December 2026. Section and
table numbers below refer to that document. liboqs 0.16.0, which produced the test vectors,
cites the ISO preliminary standardization proposal of 2023-03-14; the draft defines the same
scheme (salted FrodoKEM with a doubled `seedSE`, and the unsalted ephemeral eFrodoKEM), and
this specification passes the liboqs vectors for all eight parameter sets checked.

Lengths are in bytes here; the draft gives them in bits (`lensec = 8 · lenSec`, and so on).

Matrices are row-major arrays of natural numbers: entry `[i, j]` of an `n1 × n2` matrix is at
index `i · n2 + j`. Matrices over `Z_q` hold values in `[0, q)`; sampled matrices hold
integers in `[-d, d]`.
-/

namespace KemSpec.Frodo

/-- The pseudorandom generator for `A` (Section 6.7). -/
inductive PRG where
  | aes
  | shake
  deriving DecidableEq, Repr

/-- A parameter set (Section 5, Tables 1 to 5). -/
structure Params where
  name : String
  /-- Matrix dimension `n`. -/
  n : Nat
  /-- Matrix dimension `nHat`. -/
  nbar : Nat
  /-- `q = 2^D`. -/
  D : Nat
  /-- Bits encoded per matrix entry. -/
  B : Nat
  /-- `lensec / 8`. -/
  lenSec : Nat
  /-- `lenSE / 8`. -/
  lenSE : Nat
  /-- `lensalt / 8`. -/
  lenSalt : Nat
  /-- The table `T_X = (T_X(0), ..., T_X(d))` (Table 5). -/
  T : List Nat
  prg : PRG
  /-- SHAKE256 for hashing (976 and 1344) or SHAKE128 (640), Table 1. -/
  shake256 : Bool

namespace Params

variable (p : Params)

def q : Nat := 2 ^ p.D
/-- The support of the error distribution is `[-d, d]`. -/
def d : Nat := p.T.length - 1
/-- `lenA / 8`: the seed for `A` is 128 bits. -/
def lenA (_ : Params) : Nat := 16
def c1Bytes : Nat := p.D * p.n * p.nbar / 8
def c2Bytes : Nat := p.D * p.nbar * p.nbar / 8
def pkBytes : Nat := p.lenA + p.D * p.n * p.nbar / 8
def skBytes : Nat := p.lenSec + p.pkBytes + 2 * p.n * p.nbar + p.lenSec
def ctBytes : Nat := p.c1Bytes + p.c2Bytes + p.lenSalt

/-- `SHAKE(x, 8 · len)`: the SHAKE variant of Table 1, `len` bytes of output. -/
def shake (x : Bytes) (len : Nat) : Bytes :=
  if p.shake256 then Keccak.shake256 x len else Keccak.shake128 x len

end Params

/-! ## Parameter sets (Section 9, Tables 1 to 5) -/

def T640 : List Nat := [4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745,
  32762, 32766, 32767]
def T976 : List Nat := [5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766, 32767]
def T1344 : List Nat := [9142, 23462, 30338, 32361, 32725, 32765, 32767]

/-- FrodoKEM (Table 2: `lenSE = lensalt = 2 · lensec`) or eFrodoKEM (Table 3: `lenSE = lensec`,
no salt). -/
def mk (ephemeral : Bool) (n D B lenSec : Nat) (T : List Nat) (prg : PRG) (s256 : Bool) : Params :=
  { name := s!"{if ephemeral then "e" else ""}FrodoKEM-{n}-{if prg = .aes then "AES" else "SHAKE"}"
    n, nbar := 8, D, B, lenSec
    lenSE := if ephemeral then lenSec else 2 * lenSec
    lenSalt := if ephemeral then 0 else 2 * lenSec
    T, prg, shake256 := s256 }

def frodo640 (e : Bool) (prg : PRG) : Params := mk e 640 15 2 16 T640 prg false
def frodo976 (e : Bool) (prg : PRG) : Params := mk e 976 16 3 24 T976 prg true
def frodo1344 (e : Bool) (prg : PRG) : Params := mk e 1344 16 4 32 T1344 prg true

/-! ## Bit strings (Sections 6.1 and 6.2) -/

/-- Section 6.1: bytes to bits, least significant bit of each byte first. -/
def bitsLE (b : Bytes) : Array Bool :=
  Array.ofFn (n := 8 * b.size) fun i => (b[i.val / 8]! >>> (i.val % 8).toUInt8) &&& 1 = 1

/-- Section 6.1: bits to bytes, zero-padded on the right to a multiple of 8. -/
def bytesOfBitsLE (bs : Array Bool) : Bytes :=
  ⟨Array.ofFn (n := (bs.size + 7) / 8) fun j => Id.run do
    let mut x : UInt8 := 0
    for k in [0:8] do
      if bs.getD (8 * j.val + k) false then x := x ||| ((1 : UInt8) <<< k.toUInt8)
    return x⟩

/-- Section 6.2 (Unpack): bytes to bits, most significant bit of each byte first. -/
def bitsMSB (b : Bytes) : Array Bool :=
  Array.ofFn (n := 8 * b.size) fun i => (b[i.val / 8]! >>> (7 - i.val % 8).toUInt8) &&& 1 = 1

/-- Section 6.2 (Pack): bits to bytes, most significant bit first; `|b|` is a multiple of 8. -/
def bytesOfBitsMSB (bs : Array Bool) : Bytes :=
  ⟨Array.ofFn (n := bs.size / 8) fun j => Id.run do
    let mut x : UInt8 := 0
    for k in [0:8] do
      if bs.getD (8 * j.val + k) false then x := x ||| ((1 : UInt8) <<< (7 - k).toUInt8)
    return x⟩

/-- The 16-bit strings `r^(i)` of a SHAKE output, little-endian (Section 7.1.1). -/
def words16 (b : Bytes) : Array Nat :=
  Array.ofFn (n := b.size / 2) fun i => b[2 * i.val]!.toNat + 256 * b[2 * i.val + 1]!.toNat

/-! ## Matrix encoding (Section 6.3) -/

/-- `ec(val) = val · q / 2^B`. -/
def ec (p : Params) (val : Nat) : Nat := val * p.q / 2 ^ p.B

/-- `dc(c) = ⌊c · 2^B / q⌉ mod 2^B`, rounding halves up (Section 4). -/
def dc (p : Params) (c : Nat) : Nat := ((c * 2 ^ p.B + p.q / 2) / p.q) % 2 ^ p.B

/-- `Encode(b)`: B-bit substrings, least significant first, into the `nHat × nHat` entries
row by row. -/
def encode (p : Params) (b : Array Bool) : Array Nat :=
  Array.ofFn (n := p.nbar * p.nbar) fun ij => Id.run do
    let mut val := 0
    for k in [0:p.B] do
      if b.getD (ij.val * p.B + k) false then val := val + 2 ^ k
    return ec p val

/-- `Decode(C)`: bit `k` of `dc(C[i, j])` is `b[(i · nHat + j) · B + k]`. -/
def decode (p : Params) (C : Array Nat) : Array Bool :=
  Array.ofFn (n := p.B * p.nbar * p.nbar) fun t =>
    (dc p C[t.val / p.B]! >>> (t.val % p.B)) % 2 = 1

/-! ## Packing (Section 6.4) -/

/-- `Pack(C, n1, n2)`: each entry's `D` bits, most significant first, then Section 6.2. -/
def pack (p : Params) (C : Array Nat) : Bytes :=
  bytesOfBitsMSB <| Array.ofFn (n := p.D * C.size) fun t =>
    let ij := t.val / p.D
    let k := t.val % p.D
    (C[ij]! >>> (p.D - 1 - k)) % 2 = 1

/-- `Unpack(o, n1, n2)` for `n1 · n2 = count` entries. -/
def unpack (p : Params) (o : Bytes) (count : Nat) : Array Nat :=
  let b := bitsMSB o
  Array.ofFn (n := count) fun ij => Id.run do
    let mut c := 0
    for k in [0:p.D] do
      if b.getD (ij.val * p.D + k) false then c := c + 2 ^ (p.D - 1 - k)
    return c

/-! ## Sampling (Sections 6.5 and 6.6) -/

/-- `Sample(r)`: inversion sampling with `T_X`, comparing `t` with every `T_X(i)`, `i < d`. -/
def sample (p : Params) (r : Nat) : Int := Id.run do
  let t := r / 2                    -- r[1] · 2^0 + ... + r[15] · 2^14
  let mut e : Nat := 0
  for i in [0:p.d] do
    if t > p.T[i]! then e := e + 1
  return if r % 2 = 1 then -(e : Int) else e     -- (-1)^(r[0]) · e

/-- `SampleMatrix((r^(off), ..., r^(off + n1 n2 - 1)), n1, n2)`. -/
def sampleMatrix (p : Params) (r : Array Nat) (off n1 n2 : Nat) : Array Int :=
  Array.ofFn (n := n1 * n2) fun ij => sample p r[off + ij.val]!

/-! ## Generating `A` (Section 6.7) -/

/-- Section 6.7.1: `A[i, j + k]` is the `k`-th little-endian 16-bit word of
`AES128(seedA, i || j || 0 ... 0)`, mod `q`. The key schedule is computed once. -/
def genAES (p : Params) (seedA : Bytes) : Array Nat := Id.run do
  let n := p.n
  let w := AES.keyExpansion seedA
  let mut A : Array Nat := Array.mkEmpty (n * n)
  for i in [0:n] do
    for j in [0:n:8] do
      let b : Bytes := ⟨#[(i % 256).toUInt8, (i / 256).toUInt8, (j % 256).toUInt8,
        (j / 256).toUInt8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
      let c := AES.cipher b 10 w
      for k in [0:8] do
        A := A.push ((c[2 * k]!.toNat + 256 * c[2 * k + 1]!.toNat) % p.q)
  return A

/-- Section 6.7.2: row `i` of `A` is `SHAKE128(i || seedA, 16 n)` read as little-endian 16-bit
words, mod `q`. -/
def genSHAKE (p : Params) (seedA : Bytes) : Array Nat := Id.run do
  let n := p.n
  let mut A : Array Nat := Array.mkEmpty (n * n)
  for i in [0:n] do
    let b : Bytes := ⟨#[(i % 256).toUInt8, (i / 256).toUInt8]⟩ ++ seedA
    let c := Keccak.shake128 b (2 * n)
    for j in [0:n] do
      A := A.push ((c[2 * j]!.toNat + 256 * c[2 * j + 1]!.toNat) % p.q)
  return A

def gen (p : Params) (seedA : Bytes) : Array Nat :=
  match p.prg with
  | .aes => genAES p seedA
  | .shake => genSHAKE p seedA

/-! ## Matrix arithmetic modulo `q` -/

def toZq (p : Params) (e : Int) : Nat := (e % (p.q : Int)).toNat

/-- `X · Y mod q` for `X` of size `n1 × n2` and `Y` of size `n2 × n3`. -/
def matMul (p : Params) (X Y : Array Nat) (n1 n2 n3 : Nat) : Array Nat :=
  Array.ofFn (n := n1 * n3) fun ij => Id.run do
    let i := ij.val / n3
    let j := ij.val % n3
    let mut acc := 0
    for k in [0:n2] do
      acc := acc + X[i * n2 + k]! * Y[k * n3 + j]!
    return acc % p.q

def matAdd (p : Params) (X Y : Array Nat) : Array Nat := Array.zipWith (fun a b => (a + b) % p.q) X Y
def matSub (p : Params) (X Y : Array Nat) : Array Nat :=
  Array.zipWith (fun a b => (a + p.q - b) % p.q) X Y

/-- The transpose of an `n1 × n2` matrix. -/
def transpose {α} [Inhabited α] (X : Array α) (n1 n2 : Nat) : Array α :=
  Array.ofFn (n := n2 * n1) fun ji => X[(ji.val % n1) * n2 + ji.val / n1]!

/-- `S^T` in the secret key: each entry a signed 16-bit integer, little-endian (Section 7.1.1). -/
def encodeST (ST : Array Int) : Bytes := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 * ST.size)
  for e in ST do
    let w := (e % 65536).toNat
    out := (out.push (w % 256).toUInt8).push (w / 256).toUInt8
  return out

def decodeST (b : Bytes) : Array Int :=
  (words16 b).map fun (w : Nat) => if w ≥ 32768 then (w : Int) - 65536 else (w : Int)

/-! ## FrodoKEM (Section 7) -/

/-- Key generation from the seeds (Section 7.1.1). Returns `(pk, sk)`. -/
def keyGenInternal (p : Params) (s seedSE z : Bytes) : Bytes × Bytes :=
  let n := p.n
  let nbar := p.nbar
  -- seedA = SHAKE(z, lenA)
  let seedA := p.shake z p.lenA
  -- A = Gen(seedA)
  let A := gen p seedA
  -- (r^(0), ..., r^(2 n nHat - 1)) = SHAKE(0x5F || seedSE, 32 n nHat)
  let r := words16 (p.shake (⟨#[0x5F]⟩ ++ seedSE) (4 * n * nbar))
  -- S^T = SampleMatrix(r^(0..n nHat - 1), nHat, n)
  let ST := sampleMatrix p r 0 nbar n
  -- E = SampleMatrix(r^(n nHat..2 n nHat - 1), n, nHat)
  let E := sampleMatrix p r (n * nbar) n nbar
  -- B = A S + E
  let S := (transpose ST nbar n).map (toZq p)
  let Bm := matAdd p (matMul p A S n n nbar) (E.map (toZq p))
  -- b = Pack(B, n, nHat)
  let b := pack p Bm
  -- pkh = SHAKE(seedA || b, lensec)
  let pkh := p.shake (seedA ++ b) p.lenSec
  let pk := seedA ++ b
  let sk := s ++ seedA ++ b ++ encodeST ST ++ pkh
  (pk, sk)

/-- Key generation (Section 7.1) from its random input `s || seedSE || z`, the order of the
three draws. -/
def keyGen (p : Params) (rand : Bytes) : Bytes × Bytes :=
  keyGenInternal p (rand.slice 0 p.lenSec) (rand.slice p.lenSec p.lenSE)
    (rand.slice (p.lenSec + p.lenSE) p.lenA)

/-- The steps that Encapsulation (Section 7.2) and Decapsulation (Section 7.3) share: from
`pkh || u || salt`, derive `seedSE || k`, sample `S'`, `E'`, `E''`, and compute
`B' = S' A + E'` and `C = S' B + E'' + Encode(u)`. Returns `(B', C, k)`. -/
def encryptFrom (p : Params) (seedA b pkh u salt : Bytes) : Array Nat × Array Nat × Bytes :=
  let n := p.n
  let nbar := p.nbar
  -- seedSE || k = SHAKE(pkh || u || salt, lenSE + lensec)
  let g := p.shake (pkh ++ u ++ salt) (p.lenSE + p.lenSec)
  let seedSE := g.slice 0 p.lenSE
  let k := g.slice p.lenSE p.lenSec
  -- (r^(0), ..., r^(2 n nHat + nHat^2 - 1)) = SHAKE(0x96 || seedSE, 16 (2 n nHat + nHat^2))
  let r := words16 (p.shake (⟨#[0x96]⟩ ++ seedSE) (2 * (2 * n * nbar + nbar * nbar)))
  -- S' = SampleMatrix(r^(0..), nHat, n), E' = SampleMatrix(r^(n nHat..), nHat, n)
  let Sp := (sampleMatrix p r 0 nbar n).map (toZq p)
  let Ep := (sampleMatrix p r (n * nbar) nbar n).map (toZq p)
  -- A = Gen(seedA); B' = S' A + E'
  let A := gen p seedA
  let Bp := matAdd p (matMul p Sp A nbar n n) Ep
  -- E'' = SampleMatrix(r^(2 n nHat..), nHat, nHat)
  let Epp := (sampleMatrix p r (2 * n * nbar) nbar nbar).map (toZq p)
  -- B = Unpack(b, n, nHat); V = S' B + E''; C = V + Encode(u)
  let Bm := unpack p b (n * nbar)
  let V := matAdd p (matMul p Sp Bm nbar n nbar) Epp
  let C := matAdd p V (encode p (bitsLE u))
  (Bp, C, k)

/-- Encapsulation (Section 7.2) from its random input `u || salt`. Returns `(ct, ss)`. -/
def encaps (p : Params) (pk : Bytes) (rand : Bytes) : Bytes × Bytes :=
  let u := rand.slice 0 p.lenSec
  let salt := rand.slice p.lenSec p.lenSalt
  let seedA := pk.slice 0 p.lenA
  let b := pk.slice p.lenA (p.pkBytes - p.lenA)
  -- pkh = SHAKE(pk, lensec)
  let pkh := p.shake pk p.lenSec
  let (Bp, C, k) := encryptFrom p seedA b pkh u salt
  -- c1 = Pack(B', nHat, n); c2 = Pack(C, nHat, nHat)
  let c1 := pack p Bp
  let c2 := pack p C
  -- ss = SHAKE(c1 || c2 || salt || k, lensec)
  let ss := p.shake (c1 ++ c2 ++ salt ++ k) p.lenSec
  (c1 ++ c2 ++ salt, ss)

/-- Decapsulation (Section 7.3). -/
def decaps (p : Params) (sk ct : Bytes) : Bytes :=
  let n := p.n
  let nbar := p.nbar
  -- sk = s || seedA || b || S^T || pkh
  let s := sk.slice 0 p.lenSec
  let seedA := sk.slice p.lenSec p.lenA
  let b := sk.slice (p.lenSec + p.lenA) (p.pkBytes - p.lenA)
  let ST := decodeST (sk.slice (p.lenSec + p.pkBytes) (2 * n * nbar))
  let pkh := sk.slice (p.lenSec + p.pkBytes + 2 * n * nbar) p.lenSec
  -- ct = c1 || c2 || salt
  let c1 := ct.slice 0 p.c1Bytes
  let c2 := ct.slice p.c1Bytes p.c2Bytes
  let salt := ct.slice (p.c1Bytes + p.c2Bytes) p.lenSalt
  -- B' = Unpack(c1, nHat, n); C = Unpack(c2, nHat, nHat)
  let Bp := unpack p c1 (nbar * n)
  let C := unpack p c2 (nbar * nbar)
  -- M = C - B' S; u' = Decode(M)
  let S := (transpose ST nbar n).map (toZq p)
  let M := matSub p C (matMul p Bp S nbar n nbar)
  let u' := bytesOfBitsLE (decode p M)
  -- re-encrypt: B'' = S' A + E', C' = S' B + E'' + Encode(u')
  let (Bpp, C', k') := encryptFrom p seedA b pkh u' salt
  -- kHat = k' if B' = B'' and C = C', else s
  let kHat := if Bp == Bpp && C == C' then k' else s
  -- ss = SHAKE(c1 || c2 || salt || kHat, lensec)
  p.shake (c1 ++ c2 ++ salt ++ kHat) p.lenSec

end KemSpec.Frodo
