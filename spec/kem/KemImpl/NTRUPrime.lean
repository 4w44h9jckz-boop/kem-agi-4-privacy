import KemImpl.NTRU.Common
import KemImpl.SHA512
import KemSpec.NTRUPrime

/-!
# Streamlined NTRU Prime (sntrup761) in the constant-time language

Arrays hold one coefficient or one byte per cell. Elements of `R/q` and `R/3` are signed words
(two's complement) in `{-(q-1)/2, …, (q-1)/2}` and `{-1, 0, 1}`; `freeze` reduces without a
division instruction. Inversion in `R/3` and `R/q` is the fixed-iteration divstep algorithm
(`2p - 1` steps, swaps by masks). `Short` elements are drawn by sorting tagged random words with
the bitonic network of `KemImpl.NTRU.Common`. `Encode`/`Decode` (§3.1, Figures 1 and 2) are
unrolled level by level from the moduli, which are constants: the shape of the computation
depends only on `p` and `q`, so the same code is constant time on public values (the public
key and ciphertext) and on secret ones (the public key while key generation computes it).

Programs:
* `decaps`: inputs `sk`, `ct`; output `ss`.
* `encaps`: inputs `pk`, `rand` (the `4p` random bytes); outputs `ct`, `ss`.
* `keygen`: input `rand` (all key-generation randomness, concatenated); outputs `pk`, `sk`.
-/

namespace KemImpl.NTRUPrime
open CT KemImpl.NTRUCommon

variable (P : KemSpec.NTRUPrime.Params)

def cn (n : Nat) : Exp := .const n.toUInt64

/-! ## Small elements -/

/-- §3.1, encoding of small elements: `dst[i] := coefficient i` of the string at `src[off ..]`. -/
def smallDecode (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"
  forR i 0 (cn P.p) (block [
    ld (pfx ++ "x") src (off + (v i >>> 2)),
    st dst (v i) (((v (pfx ++ "x") >>> ((v i &&& 3) <<< 1)) &&& 3) - 1)])

/-- `dst[off ..] := ` the `⌈p/4⌉`-byte encoding of `src[0 .. p)`. -/
def smallEncode (pfx : String) (dst : Arr) (off : Exp) (src : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "x"; let y := pfx ++ "y"
  let byte (k : Exp) (cnt : Nat) : List Stmt :=
    [x ::= 0] ++ (List.range cnt).map (fun j => block [
      ld y src ((k <<< 2) + cn j),
      x ::= v x + ((v y + 1) <<< cn (2 * j))]) ++ [st dst (off + k) (v x)]
  block <|
    [forR i 0 (cn (P.p / 4)) (block (byte (v i) 4))] ++
    (if P.p % 4 = 0 then [] else byte (cn (P.p / 4)) (P.p % 4))

/-- Little-endian 32-bit word `i` of the bytes at `src[off ..]`. -/
def word32 (pfx : String) (dst : Var) (src : Arr) (off : Exp) : Stmt :=
  block <| [dst ::= 0] ++ (List.range 4).map fun b => block [
    ld (pfx ++ "b") src (off + cn b),
    dst ::= v dst ||| (v (pfx ++ "b") <<< cn (8 * b))]

/-- A uniform small element from `4p` random bytes at `src[off ..]`:
`⌊3 (L mod 2^30) / 2^30⌋ - 1` per coefficient. -/
def smallRandom (pfx : String) (dst src : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"; let L := pfx ++ "L"
  forR i 0 (cn P.p) (block [
    word32 pfx L src (off + (v i <<< 2)),
    st dst (v i) ((((v L &&& 0x3fffffff) * 3) >>> 30) - 1)])

/-- A uniform element of `Short` from `4p` random bytes at `src[off ..]`: tag, sort, keep
the tags (§3.3, HashShort). `L` is a work array. -/
def shortRandom (pfx : String) (dst src : Arr) (off : Exp) (L : Arr) : Stmt :=
  let i := pfx ++ "i"; let x := pfx ++ "w"
  block [
    forR i 0 (cn P.w) (block [
      word32 pfx x src (off + (v i <<< 2)),
      st L (v i) (v x &&& 0xFFFFFFFE)]),
    forR i (cn P.w) (cn P.p) (block [
      word32 pfx x src (off + (v i <<< 2)),
      st L (v i) ((v x &&& 0xFFFFFFFC) ||| 1)]),
    sort pfx L P.p,
    forR i 0 (cn P.p) (block [ld x L (v i), st dst (v i) ((v x &&& 3) - 1)])]

/-! ## Ring arithmetic -/

/-- `out := a · b` in `R/m` (`m ∈ {3, q}`): schoolbook product into `fg`, reduction by
`x^p = x + 1` from the top (§2.1), then `freeze`. Coefficients of `a` must be below `q/2`
and those of `b` small, so every sum stays below `2^26`. -/
def mulR (pfx : String) (m : Nat) (out a b fg : Arr) : Stmt :=
  let i := pfx ++ "i"; let p := P.p
  block [
    mulFull pfx fg a b p,
    forR i (cn p) (cn (2 * p - 1)) (block [
      ld (pfx ++ "t") fg (v i), ld (pfx ++ "s") fg (v i - cn p),
      st fg (v i - cn p) (v (pfx ++ "s") + v (pfx ++ "t"))]),
    forR i (cn p) (cn (2 * p - 1)) (block [
      ld (pfx ++ "t") fg (v i), ld (pfx ++ "s") fg (v i - cn (p - 1)),
      st fg (v i - cn (p - 1)) (v (pfx ++ "s") + v (pfx ++ "t"))]),
    forR i 0 (cn p) (block [
      ld (pfx ++ "t") fg (v i),
      freeze pfx (pfx ++ "z") m (v (pfx ++ "t")),
      st out (v i) (v (pfx ++ "z"))])]

/-- The divstep state: `f = x^p - x - 1` and `g = in`, both reversed; `v = 0`; `r = r0`. -/
def recipInit (pfx : String) (inA : Arr) (r0 : Exp) : Stmt :=
  let i := pfx ++ "i"; let p := P.p
  let f := pfx ++ "F"; let g := pfx ++ "G"; let vv := pfx ++ "V"; let r := pfx ++ "R"
  block [
    forR i 0 (cn (p + 1)) (block [st vv (v i) 0, st r (v i) 0, st f (v i) 0]),
    st r 0 r0,
    st f 0 1, st f (cn (p - 1)) ((0 : Exp) - 1), st f (cn p) ((0 : Exp) - 1),
    forR i 0 (cn p) (block [ld (pfx ++ "x") inA (v i), st g (cn (p - 1) - v i) (v (pfx ++ "x"))]),
    st g (cn p) 0,
    pfx ++ "delta" ::= 1]

/-- One divstep's common part: shift `v` up, update `delta`, swap `(f, g)` and `(v, r)` when
`delta > 0` and `g_0 ≠ 0`. -/
def divstepSwap (pfx : String) : Stmt :=
  let i := pfx ++ "i"; let p := P.p
  let f := pfx ++ "F"; let g := pfx ++ "G"; let vv := pfx ++ "V"; let r := pfx ++ "R"
  let delta := pfx ++ "delta"; let swap := pfx ++ "swap"
  let t := pfx ++ "t"; let a := pfx ++ "a"; let b := pfx ++ "b"
  block [
    forR i 0 (cn p) (block [ld t vv (cn (p - 1) - v i), st vv (cn p - v i) (v t)]),
    st vv 0 0,
    ld (pfx ++ "g0") g 0,
    swap ::= negMask ((0 : Exp) - v delta) &&& nonzeroMask (v (pfx ++ "g0")),
    delta ::= v delta ^^^ (v swap &&& (v delta ^^^ ((0 : Exp) - v delta))),
    delta ::= v delta + 1,
    forR i 0 (cn (p + 1)) (block [
      ld a f (v i), ld b g (v i), t ::= v swap &&& (v a ^^^ v b),
      st f (v i) (v a ^^^ v t), st g (v i) (v b ^^^ v t),
      ld a vv (v i), ld b r (v i), t ::= v swap &&& (v a ^^^ v b),
      st vv (v i) (v a ^^^ v t), st r (v i) (v b ^^^ v t)])]

/-- `out := 1/in` in `R/3`; `res` is all ones if `in` is not invertible, else zero. -/
def r3Recip (pfx : String) (out inA : Arr) (res : Var) : Stmt :=
  let i := pfx ++ "i"; let p := P.p
  let f := pfx ++ "F"; let g := pfx ++ "G"; let vv := pfx ++ "V"; let r := pfx ++ "R"
  let a := pfx ++ "a"; let b := pfx ++ "b"; let sign := pfx ++ "sign"; let z := pfx ++ "z"
  block [
    recipInit P pfx inA 1,
    forR (pfx ++ "loop") 0 (cn (2 * p - 1)) (block [
      ld (pfx ++ "f0") f 0, ld (pfx ++ "g0") g 0,
      sign ::= (0 : Exp) - v (pfx ++ "g0") * v (pfx ++ "f0"),
      divstepSwap P pfx,
      -- g := (g + sign f) / x, r := r + sign v
      forR i 0 (cn p) (block [
        ld a g (v i + 1), ld b f (v i + 1),
        freeze pfx z 3 (v a + v sign * v b), st g (v i) (v z)]),
      st g (cn p) 0,
      forR i 0 (cn (p + 1)) (block [
        ld a r (v i), ld b vv (v i),
        freeze pfx z 3 (v a + v sign * v b), st r (v i) (v z)])]),
    ld sign f 0,
    forR i 0 (cn p) (block [ld a vv (cn (p - 1) - v i), st out (v i) (v sign * v a)]),
    res ::= nonzeroMask (v (pfx ++ "delta"))]

/-- `1/3` in `Z/q`, as a centred representative. -/
def inv3 : Int := KemSpec.Poly.cmod (KemSpec.Poly.powMod 3 (P.q - 2) P.q) P.q

def wordOfInt (x : Int) : UInt64 := (x % 2 ^ 64).toNat.toUInt64

/-- `out := 1/(3 in)` in `R/q` (the inverse always exists: `R/q` is a field). -/
def rqRecip3 (pfx : String) (out inA : Arr) : Stmt :=
  let i := pfx ++ "i"; let p := P.p; let q := P.q
  let f := pfx ++ "F"; let g := pfx ++ "G"; let vv := pfx ++ "V"; let r := pfx ++ "R"
  let a := pfx ++ "a"; let b := pfx ++ "b"; let z := pfx ++ "z"
  let f0 := pfx ++ "f0"; let g0 := pfx ++ "g0"; let ai := pfx ++ "ai"
  block [
    recipInit P pfx inA (.const (wordOfInt (inv3 P))),
    forR (pfx ++ "loop") 0 (cn (2 * p - 1)) (block [
      divstepSwap P pfx,
      ld f0 f 0, ld g0 g 0,
      -- g := (f0 g - g0 f) / x, r := f0 r - g0 v
      forR i 0 (cn p) (block [
        ld a g (v i + 1), ld b f (v i + 1),
        freeze pfx z q (v f0 * v a - v g0 * v b), st g (v i) (v z)]),
      st g (cn p) 0,
      forR i 0 (cn (p + 1)) (block [
        ld a r (v i), ld b vv (v i),
        freeze pfx z q (v f0 * v a - v g0 * v b), st r (v i) (v z)])]),
    -- scale = 1/f0 = f0^(q-2)
    ld f0 f 0, ai ::= v f0,
    forR (pfx ++ "e") 1 (cn (q - 2)) (freeze pfx ai q (v f0 * v ai)),
    forR i 0 (cn p) (block [
      ld a vv (cn (p - 1) - v i),
      freeze pfx z q (v ai * v a), st out (v i) (v z)])]

/-! ## Encode and Decode (§3.1, Figures 1 and 2) -/

/-- Reduce a pair's modulus below `2^14`: the new modulus and the number of bytes emitted. -/
def reduceM (m : Nat) : Nat × Nat :=
  if m ≥ 16384 then
    let m1 := (m + 255) / 256
    if m1 ≥ 16384 then ((m1 + 255) / 256, 2) else (m1, 1)
  else (m, 0)

/-- One level of the recursion: `len` entries, all with modulus `m` except the last (`mt`),
and the position of the level's bytes in the encoding. -/
structure Level where
  len : Nat
  m : Nat
  mt : Nat
  pos : Nat

/-- Entries in the next level and its first byte position. -/
def Level.next (L : Level) : Level :=
  let (m2, k) := reduceM (L.m * L.m)
  let (m2', k') := reduceM (L.m * L.mt)
  if L.len % 2 = 0 then ⟨L.len / 2, m2, m2', L.pos + k * (L.len / 2 - 1) + k'⟩
  else ⟨L.len / 2 + 1, m2, L.mt, L.pos + k * (L.len / 2)⟩

/-- The levels with more than one entry, top first, then the last (single-entry) level. -/
def levels : Nat → Level → List Level × Level
  | 0, L => ([], L)
  | fuel + 1, L =>
    if L.len ≤ 1 then ([], L) else
    let (ls, base) := levels fuel L.next
    (L :: ls, base)

/-- Bytes of the single-entry level: as many as it takes to bring `m` down to 1. -/
def baseBytes (m : Nat) : Nat := if m ≤ 1 then 0 else if m ≤ 256 then 1 else 2

/-- Emit `k` little-endian bytes of `x` at `out[pos]`. -/
def emit (out : Arr) (pos : Exp) (x : Exp) (k : Nat) : List Stmt :=
  (List.range k).map fun b => st out (pos + cn b) ((x >>> cn (8 * b)) &&& 0xFF)

/-- `Encode(R[0 .. n), (m0, …, m0))` into `out[off ..]`; `R` is overwritten. -/
def encode (pfx : String) (R : Arr) (n m0 : Nat) (out : Arr) (off : Exp) : Stmt :=
  let i := pfx ++ "i"; let r := pfx ++ "r"; let a := pfx ++ "a"; let b := pfx ++ "b"
  let (ls, base) := levels 64 ⟨n, m0, m0, 0⟩
  let level (L : Level) : Stmt :=
    let (_, k) := reduceM (L.m * L.m)
    let (_, k') := reduceM (L.m * L.mt)
    let nreg := if L.len % 2 = 0 then L.len / 2 - 1 else L.len / 2
    block <| [
      forR i 0 (cn nreg) (block <|
        [ld a R (v i <<< 1), ld b R ((v i <<< 1) + 1), r ::= v a + v b * cn L.m] ++
        emit out (off + cn L.pos + v i * cn k) (v r) k ++
        [st R (v i) (v r >>> cn (8 * k))])] ++
      (if L.len % 2 = 0 then
        [ld a R (cn (2 * nreg)), ld b R (cn (2 * nreg + 1)), r ::= v a + v b * cn L.m] ++
        emit out (off + cn (L.pos + k * nreg)) (v r) k' ++
        [st R (cn nreg) (v r >>> cn (8 * k'))]
      else [ld a R (cn (L.len - 1)), st R (cn nreg) (v a)])
  block <| ls.map level ++
    [ld r R 0] ++ emit out (off + cn base.pos) (v r) (baseBytes base.mt)

/-- `R[0 .. n) := Decode(S[off ..], (m0, …, m0))`. Every entry is reduced modulo its
modulus, so the result is in range for any input bytes. -/
def decode (pfx : String) (R : Arr) (n m0 : Nat) (S : Arr) (off : Exp) : Stmt :=
  let j := pfx ++ "j"; let i := pfx ++ "i"; let r := pfx ++ "r"; let x := pfx ++ "x"
  let q1 := pfx ++ "q1"; let r0 := pfx ++ "r0"; let r1 := pfx ++ "r1"
  let (ls, base) := levels 64 ⟨n, m0, m0, 0⟩
  let bytes (pos : Exp) (k : Nat) : List Stmt :=
    [r ::= 0] ++ (List.range k).map fun b => block [
      ld x S (off + pos + cn b), r ::= v r ||| (v x <<< cn (8 * b))]
  -- `r` holds the bottom bytes; combine with `R2[idx]`, split modulo `(ma, mb)`
  let split (idx : Exp) (k ma mb : Nat) : List Stmt := [
    ld x R idx,
    r ::= v r + (v x <<< cn (8 * k)),
    divmodC (pfx ++ "v") q1 r0 ma (v r),
    modC (pfx ++ "v") r1 mb (v q1),
    st R (idx <<< 1) (v r0),
    st R ((idx <<< 1) + 1) (v r1)]
  let level (L : Level) : Stmt :=
    let (_, k) := reduceM (L.m * L.m)
    let (_, k') := reduceM (L.m * L.mt)
    let nreg := if L.len % 2 = 0 then L.len / 2 - 1 else L.len / 2
    block <|
      (if L.len % 2 = 0 then bytes (cn (L.pos + k * nreg)) k' ++ split (cn nreg) k' L.m L.mt
       else [ld x R (cn nreg), st R (cn (L.len - 1)) (v x)]) ++
      [forR j 0 (cn nreg) (block <|
        [i ::= cn (nreg - 1) - v j] ++ bytes (cn L.pos + v i * cn k) k ++ split (v i) k L.m L.m)]
  let baseCode : List Stmt :=
    if base.mt ≤ 1 then [st R 0 0] else
    bytes (cn base.pos) (baseBytes base.mt) ++ [modC (pfx ++ "v") r0 base.mt (v r), st R 0 (v r0)]
  block (baseCode ++ ls.reverse.map level)

/-- `decode`'s public index variable (it depends only on the loop counter). -/
def decodePub (pfx : String) : List Var := [pfx ++ "i"]

/-! ## Hashes (§3.1–§3.2) -/

/-- `dst[dOff .. dOff+32) := Hash_b(src[sOff .. sOff+len))`, using the buffer `X`. -/
def hashPrefix (pfx : String) (b : Exp) (src : Arr) (sOff : Exp) (len : Nat) (X : Arr)
    (dst : Arr) (dOff : Exp) : Stmt :=
  let i := pfx ++ "ci"
  block [
    st X 0 b,
    forR i 0 (cn len) (block [ld (pfx ++ "z") src (sOff + v i), st X (v i + 1) (v (pfx ++ "z"))]),
    KemImpl.SHA512.sha512 pfx X 0 (len + 1) dst dOff 32]

/-- `X[0 .. 1+32+len)` := `b ‖ Hash_3(y) ‖ z` for `HashConfirm` and `HashSession`, then hash
it into `dst[dOff ..]`. `y` is `⌈p/4⌉` bytes at `Y[0 ..]`, `z` is `len` bytes at `Z[zOff ..]`. -/
def hash2 (pfx : String) (b : Exp) (Y : Arr) (Z : Arr) (zOff : Exp) (len : Nat) (X : Arr)
    (dst : Arr) (dOff : Exp) : Stmt :=
  let i := pfx ++ "ci"
  block [
    hashPrefix pfx 3 Y 0 P.smallBytes (pfx ++ "buf") X 1,
    st X 0 b,
    forR i 0 (cn len) (block [ld (pfx ++ "z") Z (zOff + v i), st X (v i + 33) (v (pfx ++ "z"))]),
    KemImpl.SHA512.sha512 pfx X 0 (33 + len) dst dOff 32]

/-! ## The KEM -/

def ctBytes : Nat := 1007 + 32
def pkBytes : Nat := 1158

/-- Hide (§2.3.7): `renc := Small_encode(r)`; `C[0 ..] := Rounded_encode(Round(h r))` with `h`
decoded from `pkA[pkOff ..]`; `C[1007 ..] := HashConfirm(renc, cache)`. -/
def hide (pfx : String) (r : Arr) (pkA : Arr) (pkOff : Exp) (cache : Arr) (cacheOff : Exp)
    (C : Arr) : Stmt :=
  let i := pfx ++ "i"; let t := pfx ++ "t"; let z := pfx ++ "z"
  let rb := (P.q - 1) / 3 + 1
  let encLen := 1007
  block [
    smallEncode P pfx "renc" 0 r,
    decode (pfx ++ "d") "hW" P.p P.q pkA pkOff,
    forR i 0 (cn P.p) (block [ld t "hW" (v i), st "h" (v i) (v t - cn P.q12)]),
    mulR P (pfx ++ "m") P.q "hr" "h" r "fg",
    -- Round, then the rounded encoding's `(c + (q-1)/2) / 3`
    forR i 0 (cn P.p) (block [
      ld t "hr" (v i), freeze pfx z 3 (v t),
      st "cW" (v i) (((v t - v z + cn P.q12) * 10923) >>> 15)]),
    encode (pfx ++ "e") "cW" P.p rb C 0,
    -- HashConfirm(r, K) = Hash_2(Hash_3(r), Hash_4(K))
    hash2 P (pfx ++ "h") 2 "renc" cache cacheOff 32 "hx" C (cn encLen)]

/-- Decrypt (§2.3.4) of `c` (array `c`) with `f`, `v` (arrays `f`, `vv`) into `r`. -/
def decrypt (pfx : String) : Stmt :=
  let i := pfx ++ "i"; let t := pfx ++ "t"; let z := pfx ++ "z"; let wt := pfx ++ "wt"
  let mask := pfx ++ "mask"
  block [
    mulR P (pfx ++ "m") P.q "cf" "c" "f" "fg",
    forR i 0 (cn P.p) (block [
      ld t "cf" (v i), freeze pfx z P.q (v t * 3), freeze pfx z 3 (v z), st "e" (v i) (v z)]),
    mulR P (pfx ++ "m") 3 "ev" "e" "vv" "fg",
    wt ::= 0,
    forR i 0 (cn P.p) (block [ld t "ev" (v i), wt ::= v wt + (v t &&& 1)]),
    mask ::= nonzeroMask (v wt - cn P.w),
    forR i 0 (cn P.w) (block [
      ld t "ev" (v i), st "r" (v i) (((v t ^^^ 1) &&& ~~~(v mask)) ^^^ 1)]),
    forR i (cn P.w) (cn P.p) (block [
      ld t "ev" (v i), st "r" (v i) (v t &&& ~~~(v mask))])]

/-- §2.3.8 Decap. `sk = f ‖ v ‖ pk ‖ ρ ‖ Hash_4(pk)`. -/
def decaps : Stmt :=
  let sb := P.smallBytes
  let pkOff := 2 * sb; let rhoOff := 2 * sb + pkBytes; let cacheOff := 3 * sb + pkBytes
  let i := "di"; let t := "dt"; let u := "du"
  block [
    smallDecode P "sd" "f" "sk" 0,
    smallDecode P "sd" "vv" "sk" (cn sb),
    decode "dd" "cW" P.p ((P.q - 1) / 3 + 1) "ct" 0,
    forR i 0 (cn P.p) (block [ld t "cW" (v i), st "c" (v i) (v t * 3 - cn P.q12)]),
    decrypt P "dc",
    hide P "dh" "r" "sk" (cn pkOff) "sk" (cn cacheOff) "cnew",
    -- mask = 0 if the ciphertexts agree, all ones otherwise
    "dacc" ::= 0,
    forR i 0 (cn ctBytes) (block [ld t "ct" (v i), ld u "cnew" (v i),
      "dacc" ::= v "dacc" ||| (v t ^^^ v u)]),
    "dmask" ::= nonzeroMask (v "dacc"),
    forR i 0 (cn sb) (block [ld t "renc" (v i), ld u "sk" (v i + cn rhoOff),
      st "renc" (v i) (v t ^^^ (v "dmask" &&& (v t ^^^ v u)))]),
    hash2 P "ds" (1 + v "dmask") "renc" "ct" 0 ctBytes "hx" "ss" 0]

/-- §2.3.7 Encap. -/
def encaps : Stmt := block [
  hashPrefix "ec" 4 "pk" 0 pkBytes "eX" "cache" 0,
  shortRandom P "er" "r" "rand" 0 "eL",
  hide P "eh" "r" "pk" 0 "cache" 0 "ct",
  hash2 P "es" 1 "renc" "ct" 0 ctBytes "hx" "ss" 0]

/-- §2.3.6 KeyGen'. Candidates `g` are drawn until one is invertible in `R/3`; whether a
candidate was invertible is declassified (see `keygen_ct`). -/
def keygen : Stmt :=
  let sb := P.smallBytes; let p4 := 4 * P.p
  let i := "ki"; let t := "kt"
  block [
    "katt" ::= 0, "kagain" ::= 1,
    .whl (v "kagain") 16 (block [
      smallRandom P "kg" "g" "rand" (v "katt" * cn p4),
      r3Recip P "k3" "ginv" "g" "kres",
      .declassify "kagain" (v "kres" &&& 1),
      "katt" ::= v "katt" + v "kagain"]),
    shortRandom P "kf" "f" "rand" ((v "katt" + 1) * cn p4) "kL",
    rqRecip3 P "kq" "finv" "f",
    mulR P "km" P.q "h" "finv" "g" "fg",
    forR i 0 (cn P.p) (block [ld t "h" (v i), st "hW" (v i) (v t + cn P.q12)]),
    encode "ke" "hW" P.p P.q "pk" 0,
    smallEncode P "ks" "sk" 0 "f",
    smallEncode P "ks" "sk" (cn sb) "ginv",
    copyArr "kc" "sk" "pk" pkBytes (2 * sb) 0,
    forR i 0 (cn sb) (block [ld t "rand" ((v "katt" + 2) * cn p4 + v i),
      st "sk" (v i + cn (2 * sb + pkBytes)) (v t)]),
    hashPrefix "kh" 4 "pk" 0 pkBytes "kX" "sk" (cn (3 * sb + pkBytes))]

/-! ## Constant time -/

def sntrup761 := KemSpec.NTRUPrime.sntrup761

/-- Decapsulation: the ciphertext is public, the secret key and everything computed from it
is secret. -/
def decapsPolicy : Policy :=
  ⟨dedup (loopVars (decaps sntrup761)) ++ decodePub "dd" ++ decodePub "dhd", ["ct"]⟩

/-- Encapsulation: the public key (and its hash) is public; the randomness and everything
computed from it are secret. -/
def encapsPolicy : Policy :=
  ⟨dedup (loopVars (encaps sntrup761)) ++ sortPub "er" ++ decodePub "ehd", ["pk"]⟩

/-- Key generation: all randomness is secret; the attempt counter and the declassified
"candidate was not invertible" bit are public. -/
def keygenPolicy : Policy :=
  ⟨dedup (loopVars (keygen sntrup761)) ++ sortPub "kf" ++ ["katt", "kagain"], []⟩

theorem sntrup761_decaps_ct : ConstantTime .std decapsPolicy (decaps sntrup761) :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem sntrup761_encaps_ct : ConstantTime .std encapsPolicy (encaps sntrup761) :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- Key generation declassifies one bit per candidate `g`: whether it was invertible in `R/3`
(the reference declassifies the same bit). A rejected candidate is discarded and the next one
is drawn from fresh randomness, so the bit is independent of the key that is output; the
number of attempts reveals nothing else. Hence the statement of `ct_sound`: two runs from
low-equivalent states have equal traces, or traces that agree up to a declassified bit that
differs. -/
theorem sntrup761_keygen_ct :
    ∀ σ₁ σ₂, LowEq keygenPolicy σ₁ σ₂ →
      Related keygenPolicy (exec .std (keygen sntrup761) σ₁) (exec .std (keygen sntrup761) σ₂) :=
  ct_sound .std keygenPolicy (keygen sntrup761) (by decide +kernel)

end KemImpl.NTRUPrime
