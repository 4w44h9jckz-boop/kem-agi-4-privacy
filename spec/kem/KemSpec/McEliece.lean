import KemSpec.Keccak
import KemSpec.McEliece.GF
import KemSpec.McEliece.Benes

/-!
# Classic McEliece (round-4 specification, 23 October 2022)

Executable specification of the Classic McEliece KEM, written from [spec] = "Classic McEliece:
conservative code-based cryptography: cryptosystem specification", 23 October 2022, by
Bernstein, Chou, Lange, von Maurich, Misoczki, Niederhagen, Persichetti, Peters, Schwabe,
Sendrier, Szefer and Wang. Section and step numbers below refer to it.

Bit vectors (`e`, `s`, `C`, matrix rows) are held as natural numbers: bit `i` is entry `i`.
Their byte representation ([spec] Section 6.2, "Vectors over F₂") is then the little-endian
encoding of that number. For the three parameter sets here `n`, `mt` and `k` are multiples of
8, so there are no padding bits and Simply and Narrowly Decoded Classic McEliece agree.

The randomized algorithms take their random bits as arguments: `keyGen` the 32-byte seed `δ`,
`encap` the list of `σ₁τ`-bit strings that successive FixedWeight attempts draw.
-/

namespace KemSpec.McEliece

open KemSpec

/-! ## Parameter sets ([spec] Section 7) -/

/-- 7.1: `m = 12, n = 3488, t = 64`, `f(z) = z¹² + z³ + 1`, `F(y) = y⁶⁴ + y³ + y + z`. -/
def mceliece348864 : Params :=
  { name := "Classic-McEliece-348864", m := 12, n := 3488, t := 64, f := 0x1009,
    F := [(3, 1), (1, 1), (0, 2)] }

/-- 7.2: as 7.1 with `(µ, ν) = (32, 64)`. -/
def mceliece348864f : Params := { mceliece348864 with name := "Classic-McEliece-348864f", mu := 32, nu := 64 }

/-- 7.3: `m = 13, n = 4608, t = 96`, `f(z) = z¹³ + z⁴ + z³ + z + 1`,
`F(y) = y⁹⁶ + y¹⁰ + y⁹ + y⁶ + 1`. -/
def mceliece460896 : Params :=
  { name := "Classic-McEliece-460896", m := 13, n := 4608, t := 96, f := 0x201B,
    F := [(10, 1), (9, 1), (6, 1), (0, 1)] }

/-! ## Bit vectors and bytes -/

/-- The `len`-byte representation of a bit vector ([spec] Section 6.2). -/
def natToBytes (x : Nat) (len : Nat) : Bytes :=
  ⟨(Array.range len).map fun i => ((x >>> (8 * i)) % 256).toUInt8⟩

def bytesToNat (b : Bytes) : Nat := b.data.foldr (fun x acc => acc * 256 + x.toNat) 0

def wordsToNat (ws : Array UInt64) : Nat := ws.foldr (fun w acc => (acc <<< 64) ||| w.toNat) 0

/-- Hamming weight. -/
def weight (x : Nat) : Nat := Id.run do
  let mut x := x
  let mut w := 0
  while x ≠ 0 do
    let c := (x % 2 ^ 64).toUInt64
    w := w + (List.range 64).foldl (fun s i => s + ((c >>> i.toUInt64) &&& 1).toNat) 0
    x := x >>> 64
  return w

def parity (x : Nat) : Bool := weight x % 2 = 1

/-- Little-endian field element of `⌈m/8⌉ = 2` bytes at offset `off`, keeping its low `m` bits. -/
def loadGF (p : Params) (b : Bytes) (off : Nat) : UInt64 :=
  (b[off]!.toUInt64 ||| (b[off + 1]!.toUInt64 <<< 8)) &&& p.gfMask

def storeGF (a : UInt64) : Bytes := ⟨#[a.toUInt8, (a >>> 8).toUInt8]⟩

/-- `H(x)`: the first 256 bits of SHAKE256(x) ([spec] Section 6.1). -/
def hash (x : Bytes) : Bytes := Keccak.shake256 x 32

/-! ## 4.1 Matrix reduction

Rows of a binary matrix are natural numbers (bit `j` = column `j`). -/

/-- Reduce `rows` (an `r`-row matrix) to `(µ, ν)`-semi-systematic form, if it has one: the
reduced row-echelon form with `r` nonzero rows, pivots `cᵢ = i` for `i < r − µ` and
`cᵢ ≤ i − µ + ν`. Returns the reduced matrix and the pivot columns `c₀ < c₁ < ⋯`.
Gauss–Jordan elimination; the pivot of row `i` is the first column after `c_{i−1}` with a 1
in rows `i, …, r − 1`, searched only up to the bound on `cᵢ`. With `(µ, ν) = (0, 0)` this is
reduction to systematic form. -/
def semiSystematic (rows : Array Nat) (mu nu : Nat) : Option (Array Nat × Array Nat) := Id.run do
  let r := rows.size
  let mut R := rows
  let mut cs : Array Nat := #[]
  let mut col := 0
  for i in [0:r] do
    let bound := if i + mu < r then i else i + nu - mu
    let mut found : Option (Nat × Nat) := none
    for c in [col:bound + 1] do
      if found.isNone then
        for k in [i:r] do
          if found.isNone && R[k]!.testBit c then found := some (c, k)
    match found with
    | none => return none
    | some (c, k) =>
      let rk := R[k]!
      R := R.set! k R[i]!
      R := R.set! i rk
      for k' in [0:r] do
        if k' ≠ i && R[k']!.testBit c then R := R.set! k' (R[k']! ^^^ rk)
      cs := cs.push c
      col := c + 1
  return some (R, cs)

/-- Swap columns `i` and `j` of a row. -/
def swapBits (x : Nat) (i j : Nat) : Nat :=
  if x.testBit i == x.testBit j then x else x ^^^ ((1 <<< i) ||| (1 <<< j))

/-! ## 4.2 Matrix generation for Goppa codes -/

/-- `MatGen(Γ)` for `Γ = (g, α₀, …, α_{n−1})` (`g` monic of degree `t`, given by its `t + 1`
coefficients). Returns `(T, c, (α'₀, …, α'_{n−1}))`: the rows of `T` (`k` bits each), the
pivot columns `c_{mt−µ}, …, c_{mt−1}`, and the reordered support. -/
def matGen (p : Params) (g : Array UInt64) (alpha : Array UInt64) :
    Option (Array Nat × Array Nat × Array UInt64) := Id.run do
  let (m, n, t, mt) := (p.m, p.n, p.t, p.mt)
  let W := (n + 63) / 64
  -- Step 1: h_{i,j} = α_j^i / g(α_j). Step 2: entry (i, j) becomes rows i·m, …, i·m + m − 1
  -- of column j, holding u₀, …, u_{m−1}.
  let mut words : Array (Array UInt64) := Array.replicate mt (Array.replicate W 0)
  for j in [0:n] do
    let a := alpha[j]!
    let mut h := p.inv (p.eval g a)
    for i in [0:t] do
      for b in [0:m] do
        if (h >>> b.toUInt64) &&& 1 = 1 then
          words := words.modify (i * m + b) fun row =>
            row.modify (j / 64) (· ||| ((1 : UInt64) <<< (j % 64).toUInt64))
      h := p.mul h a
  -- Step 3: reduce to (µ, ν)-semi-systematic form.
  match semiSystematic (words.map wordsToNat) p.mu p.nu with
  | none => return none
  | some (H, cs) =>
    let mut H := H
    -- Step 4: α' ← α. Step 5: for i = mt − µ, …, mt − 1 swap column i with column cᵢ in H
    -- and α'ᵢ with α'_{cᵢ}.
    let mut alpha' := alpha
    for i in [mt - p.mu:mt] do
      let c := cs[i]!
      H := H.map (swapBits · i c)
      let ai := alpha'[i]!
      alpha' := alpha'.set! i alpha'[c]!
      alpha' := alpha'.set! c ai
    -- Step 6: H = (I_mt | T).
    let T := H.map (· >>> mt)
    return some (T, (cs.extract (mt - p.mu) mt), alpha')

/-! ## 4.3 Encoding subroutine -/

/-- `Encode(e, T) = He` with `H = (I_mt | T)`: bit `i` is `eᵢ + Σⱼ T_{i,j} e_{mt+j}`. -/
def encode (p : Params) (e : Nat) (T : Array Nat) : Nat := Id.run do
  let tail := e >>> p.mt
  let mut C := 0
  for i in [0:p.mt] do
    if e.testBit i != parity (T[i]! &&& tail) then C := C ||| (1 <<< i)
  return C

/-! ## 4.4 Decoding subroutine

Step 2 asks for the codeword `c` within distance `t` of `v`. The code is the binary Goppa code
`Γ(g, α')`, which (for squarefree `g`) is also `Γ(g², α')`, with parity checks
`Sⱼ(x) = Σᵢ xᵢ α'ᵢ^j / g(α'ᵢ)²` for `j < 2t`; the kernel of `(I_mt | T)` is the same code,
since `MatGen` row-reduced the binary form of the `g` checks. The error `e = v + c` is found by
the Berlekamp–Massey algorithm on `S(v)` and the roots of the error locator among the `α'ᵢ`.
Step 4 then accepts `e` exactly when `wt(e) = t` and `He = C`, which is `S(e) = S(v)`
(`He = H(v + c) + Hv`, `Hv = C`, and `Hc = 0 ⟺ S(c) = 0`). The accepted `e` is unique (the
code has minimum distance at least `2t + 1`), so `Decode` does not depend on how it was found. -/

/-- `Sⱼ(x) = Σᵢ xᵢ α'ᵢ^j / g(α'ᵢ)²` for `j < 2t`. -/
def syndrome (p : Params) (g : Array UInt64) (alpha : Array UInt64) (x : Nat) : Array UInt64 := Id.run do
  let mut s := Array.replicate (2 * p.t) (0 : UInt64)
  for i in [0:p.n] do
    if x.testBit i then
      let a := alpha[i]!
      let ga := p.eval g a
      let mut u := p.inv (p.mul ga ga)
      for j in [0:2 * p.t] do
        s := s.set! j (s[j]! ^^^ u)
        u := p.mul u a
  return s

/-- The Berlekamp–Massey algorithm over `F_q`: the shortest linear recurrence
`C(x) = 1 + C₁x + ⋯ + C_L x^L` generating `s₀, …, s_{N−1}` (Massey 1969). Returns `C`
with `N + 1` coefficients. -/
def berlekampMassey (p : Params) (s : Array UInt64) : Array UInt64 := Id.run do
  let N := s.size
  let mut C := (Array.replicate (N + 1) (0 : UInt64)).set! 0 1
  let mut B := C
  let mut L := 0
  let mut sh := 1      -- B is multiplied by x^sh
  let mut b : UInt64 := 1
  for r in [0:N] do
    let mut d := s[r]!
    for i in [1:L + 1] do
      d := d ^^^ p.mul C[i]! s[r - i]!
    if d = 0 then
      sh := sh + 1
    else
      let coef := p.mul d (p.inv b)
      let T := C
      for i in [0:N + 1 - sh] do
        C := C.set! (i + sh) (C[i + sh]! ^^^ p.mul coef B[i]!)
      if 2 * L ≤ r then
        L := r + 1 - L
        B := T
        b := d
        sh := 1
      else
        sh := sh + 1
  return C

/-- `Decode(C, Γ')` for `Γ' = (g, α'₀, …, α'_{n−1})`. -/
def decode (p : Params) (C : Nat) (g : Array UInt64) (alpha : Array UInt64) : Option Nat := Id.run do
  let t := p.t
  -- Step 1: v = (C, 0, …, 0).
  let v := C % 2 ^ p.mt
  -- Step 2: the error locator x^t·Λ(1/x), Λ from Berlekamp–Massey on the syndrome of v; its
  -- roots among the α'ᵢ mark the positions where v and the codeword differ.
  let s := syndrome p g alpha v
  let lam := berlekampMassey p s
  let loc := (Array.range (t + 1)).map fun i => lam[t - i]!
  let mut e := 0
  for i in [0:p.n] do
    if p.eval loc alpha[i]! = 0 then e := e ||| (1 <<< i)
  -- Steps 3 and 4: e = v + c; accept it if wt(e) = t and He = C.
  if weight e = t && syndrome p g alpha e == s then return some e
  return none

/-! ## 5.1 Irreducible-polynomial generation -/

/-- `Irreducible(d)` on the `σ₁t = 16t` bits held in the `2t` bytes `d`. Returns the
coefficients `g₀, …, g_{t−1}` of `g = g₀ + ⋯ + g_{t−1}x^{t−1} + x^t`. -/
def irreducible (p : Params) (d : Bytes) : Option (Array UInt64) := Id.run do
  let t := p.t
  -- Steps 1–2: βⱼ from the first m bits of each 16-bit group; β = Σ βⱼ yʲ.
  let beta := (Array.range t).map fun j => loadGF p d (2 * j)
  -- Step 3: the minimal polynomial of β over F_q. Its degree is t exactly when
  -- 1, β, …, β^{t−1} are linearly independent over F_q; then g is the unique solution of
  -- Σ_{j<t} gⱼβʲ = β^t (characteristic 2). Solve by Gauss–Jordan elimination on the t × (t+1)
  -- matrix whose column j holds the coefficients of βʲ.
  let mut pw : Array (Array UInt64) := #[(Array.replicate t (0 : UInt64)).set! 0 1]
  for _ in [0:t] do
    pw := pw.push (p.mulF pw[pw.size - 1]! beta)
  -- rows: equation i (coefficient of yⁱ), entries j = 0..t
  let mut A : Array (Array UInt64) := (Array.range t).map fun i => (Array.range (t + 1)).map fun j => pw[j]![i]!
  for j in [0:t] do
    -- Step 4: fail if no pivot (degree below t).
    let mut piv := none
    for i in [j:t] do
      if piv.isNone && A[i]![j]! ≠ 0 then piv := some i
    match piv with
    | none => return none
    | some i =>
      let ri := A[i]!
      A := A.set! i A[j]!
      let inv := p.inv ri[j]!
      let rj := ri.map (p.mul · inv)
      A := A.set! j rj
      for k in [0:t] do
        if k ≠ j then
          let c := A[k]![j]!
          if c ≠ 0 then
            A := A.set! k ((Array.range (t + 1)).map fun l => A[k]![l]! ^^^ p.mul c rj[l]!)
  return some ((Array.range t).map fun i => A[i]![t]!)

/-! ## 5.2 Field-ordering generation -/

/-- `FieldOrdering` on the `σ₂q = 32q` bits held in the `4q` bytes `b`. Returns `π` (with
`αᵢ = Σⱼ π(i)ⱼ z^{m−1−j}`, so `αᵢ = bitrev(π(i))`). -/
def fieldOrdering (p : Params) (b : Bytes) : Option (Array Nat) := Id.run do
  let q := p.q
  -- Step 1: aᵢ is the little-endian 32-bit integer of bytes 4i, …, 4i + 3.
  let a : Array UInt64 := (Array.range q).map fun i =>
    b[4 * i]!.toUInt64 ||| (b[4 * i + 1]!.toUInt64 <<< 8) ||| (b[4 * i + 2]!.toUInt64 <<< 16) |||
      (b[4 * i + 3]!.toUInt64 <<< 24)
  -- Step 3: sort the pairs (aᵢ, i) lexicographically; as aᵢ < 2^32 and i < 2^32 this is the
  -- order of the integers aᵢ·2^32 + i.
  let keys : Array UInt64 := (Array.range q).map fun i => (a[i]! <<< (32 : UInt64)) ||| i.toUInt64
  let sorted := keys.qsort (· < ·)
  -- Step 2: fail if the aᵢ are not distinct (equal values are adjacent after sorting).
  for i in [1:q] do
    if sorted[i - 1]! >>> 32 = sorted[i]! >>> 32 then return none
  return some (sorted.map fun x => (x &&& 0xFFFFFFFF).toNat)

/-! ## 5.3 Key generation -/

/-- Byte lengths. -/
def Params.skBytes (p : Params) : Nat :=
  32 + (if p.mu = 0 && p.nu = 0 then 8 else (p.nu + 7) / 8) + 2 * p.t + (2 * p.m - 1) * 2 ^ (p.m - 4) + p.n / 8
def Params.pkBytes (p : Params) : Nat := p.mt * (p.k / 8)
def Params.ctBytes (p : Params) : Nat := p.mt / 8

/-- Length in bytes of `E = G(δ)`: `n + σ₂q + σ₁t + ℓ` bits. -/
def Params.eBytes (p : Params) : Nat := p.n / 8 + 4 * p.q + 2 * p.t + 32

/-- Representation of the column selections `c` ([spec] Section 6.2). -/
def encodeC (p : Params) (cs : Array Nat) : Bytes :=
  if p.mu = 0 && p.nu = 0 then natToBytes (2 ^ 32 - 1) 8
  else natToBytes (cs.foldl (fun acc c => acc ||| (1 <<< (c - (p.mt - p.mu)))) 0) ((p.nu + 7) / 8)

/-- Public key: `mt` rows of `⌈k/8⌉` bytes. -/
def encodePK (p : Params) (T : Array Nat) : Bytes :=
  T.foldl (fun acc row => acc ++ natToBytes row (p.k / 8)) ByteArray.empty

/-- Control bits as bytes: bit `i` is bit `i mod 8` of byte `⌊i/8⌋`. -/
def encodeBits (c : Array Bool) : Bytes :=
  ⟨(Array.range (c.size / 8)).map fun i =>
    (List.range 8).foldl (fun acc b => if c[8 * i + b]! then acc ||| (1 <<< b.toUInt8) else acc) 0⟩

/-- One pass of `SeededKeyGen(δ)` (steps 1–9): the keys, or the next seed `δ'` on failure. -/
def seededKeyGenStep (p : Params) (delta : Bytes) : Except Bytes (Bytes × Bytes) := Id.run do
  let n8 := p.n / 8
  -- Step 1: E = G(δ), the first n + σ₂q + σ₁t + ℓ bits of SHAKE256(64, δ).
  let E := Keccak.shake256 (ByteArray.mk #[64] ++ delta) p.eBytes
  -- Step 2: δ' = the last ℓ bits. Step 3: s = the first n bits.
  let delta' := E.slice (p.eBytes - 32) 32
  let s := E.slice 0 n8
  -- Step 4: FieldOrdering on the next σ₂q bits.
  let some pi := fieldOrdering p (E.slice n8 (4 * p.q)) | return .error delta'
  -- Step 5: Irreducible on the next σ₁t bits.
  let some g := irreducible p (E.slice (n8 + 4 * p.q) (2 * p.t)) | return .error delta'
  -- Step 6: Γ = (g, α₀, …, α_{n−1}).
  let alpha := pi.map fun x => (bitrev p.m x).toUInt64
  -- Step 7: MatGen.
  let some (T, cs, alpha') := matGen p (g.push 1) (alpha.extract 0 p.n) | return .error delta'
  -- Steps 8–9: private key (δ, c, g, α, s) with α = (α'₀, …, α'_{n−1}, α_n, …, α_{q−1}),
  -- the field ordering represented by the control bits of π with αᵢ = bitrev(π(i)).
  let alphaFull := alpha' ++ alpha.extract p.n p.q
  let piFull := alphaFull.map fun a => bitrev p.m a.toNat
  let cb := controlbits p.m piFull
  let sk := delta ++ encodeC p cs ++ g.foldl (fun acc x => acc ++ storeGF x) ByteArray.empty ++
    encodeBits cb ++ s
  return .ok (encodePK p T, sk)

/-- `SeededKeyGen(δ)`, restarting with `δ'` on failure, at most `fuel` times. Returns the
keys `(pk, sk)` and the number of passes. -/
def seededKeyGen (p : Params) (delta : Bytes) (fuel : Nat := 1000) : Option (Bytes × Bytes × Nat) :=
  go delta fuel 1
where
  go (delta : Bytes) : Nat → Nat → Option (Bytes × Bytes × Nat)
    | 0, _ => none
    | fuel + 1, i => match seededKeyGenStep p delta with
      | .ok (pk, sk) => some (pk, sk, i)
      | .error delta' => go delta' fuel (i + 1)

/-- `KeyGen` with the ℓ-bit seed `δ` as its random input. -/
def keyGen (p : Params) (delta : Bytes) : Option (Bytes × Bytes) :=
  (seededKeyGen p delta).map fun (pk, sk, _) => (pk, sk)

/-! ## 5.4 Fixed-weight-vector generation -/

/-- One attempt of `FixedWeight` on `σ₁τ` random bits (the `2τ` bytes `b`): `none` where the
algorithm restarts. -/
def fixedWeightAttempt (p : Params) (b : Bytes) : Option Nat := Id.run do
  -- Step 2: dⱼ from the first m bits of each 16-bit group.
  let d := (Array.range p.tau).map fun j => (loadGF p b (2 * j)).toNat
  -- Step 3: the first t entries in {0, …, n − 1}.
  let a := (d.filter (· < p.n)).extract 0 p.t
  if a.size < p.t then return none
  -- Step 4: all distinct.
  for i in [0:p.t] do
    for j in [0:i] do
      if a[i]! = a[j]! then return none
  -- Step 5: e with e_{aᵢ} = 1.
  return some (a.foldl (fun e x => e ||| (1 <<< x)) 0)

/-- `FixedWeight`, drawing the `σ₁τ` bits of each attempt from `rands` in order. -/
def fixedWeight (p : Params) : List Bytes → Option Nat
  | [] => none
  | r :: rs => match fixedWeightAttempt p r with
    | some e => some e
    | none => fixedWeight p rs

/-! ## 5.5 Encapsulation -/

/-- `Encap(T)`: returns `(C, K)` as bytes. -/
def encap (p : Params) (pk : Bytes) (rands : List Bytes) : Option (Bytes × Bytes) := do
  let k8 := p.k / 8
  let T := (Array.range p.mt).map fun i => bytesToNat (pk.slice (i * k8) k8)
  -- Step 1.
  let e ← fixedWeight p rands
  -- Step 2.
  let C := encode p e T
  let Cb := natToBytes C p.ctBytes
  -- Step 3: K = H(1, e, C).
  let K := hash (ByteArray.mk #[1] ++ natToBytes e (p.n / 8) ++ Cb)
  return (Cb, K)

/-! ## 5.6 Decapsulation -/

/-- `Decap(C, sk)`. -/
def decap (p : Params) (ct : Bytes) (sk : Bytes) : Bytes := Id.run do
  let cLen := if p.mu = 0 && p.nu = 0 then 8 else (p.nu + 7) / 8
  let gOff := 32 + cLen
  let cbOff := gOff + 2 * p.t
  let cbLen := (2 * p.m - 1) * 2 ^ (p.m - 4)
  let sOff := cbOff + cbLen
  -- Step 2: s and Γ' = (g, α'₀, …, α'_{n−1}) from the private key; αᵢ = bitrev(π(i)) with
  -- π the permutation of the Beneš network with the stored control bits.
  let s := bytesToNat (sk.slice sOff (p.n / 8))
  let g := ((Array.range p.t).map fun i => loadGF p sk (gOff + 2 * i)).push 1
  let cbits := bytesToNat (sk.slice cbOff cbLen)
  let pi := permutation p.m ((Array.range ((2 * p.m - 1) * 2 ^ (p.m - 1))).map cbits.testBit)
  let alpha := (pi.extract 0 p.n).map fun x => (bitrev p.m x).toUInt64
  -- Steps 1, 3: b ← 1; e ← Decode(C, Γ'), or e ← s and b ← 0 on failure.
  let (b, e) := match decode p (bytesToNat ct) g alpha with
    | some e => ((1 : UInt8), e)
    | none => (0, s)
  -- Step 4: K = H(b, e, C).
  return hash (ByteArray.mk #[b] ++ natToBytes e (p.n / 8) ++ ct)

end KemSpec.McEliece
