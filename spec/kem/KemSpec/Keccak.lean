import KemSpec.Bytes

/-!
# SHA-3 and SHAKE (FIPS 202)

Keccak-f[1600] on 25 little-endian 64-bit lanes, lane `(x, y)` at index `x + 5y`, with the
ρ offsets and round constants computed as FIPS 202 Algorithms 2 and 5 define them rather than
copied from a table.
-/

namespace KemSpec.Keccak

abbrev Lanes := Array UInt64

def idx (x y : Nat) : Nat := (x % 5) + 5 * (y % 5)

def rotl (w : UInt64) (n : Nat) : UInt64 :=
  let n := n % 64
  if n = 0 then w else (w <<< n.toUInt64) ||| (w >>> (64 - n).toUInt64)

/-- ρ offsets, FIPS 202 Algorithm 2: `(x, y)` starts at `(1, 0)`; step `t` gets
`(t+1)(t+2)/2 mod 64` and moves to `(y, (2x + 3y) mod 5)`. -/
def rhoOffsets : Array Nat := Id.run do
  let mut r := Array.replicate 25 0
  let mut x := 1
  let mut y := 0
  for t in [0:24] do
    r := r.set! (idx x y) (((t + 1) * (t + 2) / 2) % 64)
    let x' := y
    y := (2 * x + 3 * y) % 5
    x := x'
  return r

/-- `rc(t)`, FIPS 202 Algorithm 5: an LFSR over GF(2)[x]/(x^8 + x^6 + x^5 + x^4 + 1). -/
def rcBit (t : Nat) : Bool := Id.run do
  if t % 255 = 0 then return true
  let mut r : Nat := 0x80  -- bits R[0..7] stored MSB-first: R[0] is bit 7
  for _ in [0:t % 255] do
    -- R = 0 || R; R[0] ^= R[8]; R[4] ^= R[8]; R[5] ^= R[8]; R[6] ^= R[8]; R = Trunc8(R)
    let r8 := r % 2
    r := r / 2
    if r8 = 1 then r := r ^^^ 0x80 ^^^ 0x08 ^^^ 0x04 ^^^ 0x02
  return r / 128 = 1

/-- The ι constant for round `ir`, FIPS 202 Algorithm 6 step 2. -/
def roundConstant (ir : Nat) : UInt64 := Id.run do
  let mut rc : UInt64 := 0
  for j in [0:7] do
    if rcBit (j + 7 * ir) then rc := rc ||| ((1 : UInt64) <<< (2 ^ j - 1).toUInt64)
  return rc

def theta (a : Lanes) : Lanes :=
  let c := fun x => a[idx x 0]! ^^^ a[idx x 1]! ^^^ a[idx x 2]! ^^^ a[idx x 3]! ^^^ a[idx x 4]!
  let d := fun x => c ((x + 4) % 5) ^^^ rotl (c ((x + 1) % 5)) 1
  Array.ofFn (n := 25) fun i => a[i.val]! ^^^ d (i.val % 5)

def rho (a : Lanes) : Lanes := Array.ofFn (n := 25) fun i => rotl a[i.val]! rhoOffsets[i.val]!

/-- π: `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def pi (a : Lanes) : Lanes :=
  Array.ofFn (n := 25) fun i => let x := i.val % 5; let y := i.val / 5; a[idx (x + 3 * y) x]!

/-- χ: `A'[x, y] = A[x, y] ⊕ (¬A[x+1, y] ∧ A[x+2, y])`. -/
def chi (a : Lanes) : Lanes :=
  Array.ofFn (n := 25) fun i =>
    let x := i.val % 5; let y := i.val / 5
    a[i.val]! ^^^ ((~~~a[idx (x + 1) y]!) &&& a[idx (x + 2) y]!)

def iota (ir : Nat) (a : Lanes) : Lanes := a.set! 0 (a[0]! ^^^ roundConstant ir)

def keccakF (a : Lanes) : Lanes := Id.run do
  let mut s := a
  for ir in [0:24] do
    s := iota ir (chi (pi (rho (theta s))))
  return s

/-- XOR a `rate`-byte block into the state, little-endian per lane. -/
def xorBlock (s : Lanes) (blk : Bytes) : Lanes := Id.run do
  let mut s := s
  for i in [0:blk.size] do
    s := s.set! (i / 8) (s[i / 8]! ^^^ (blk[i]!.toUInt64 <<< (8 * (i % 8)).toUInt64))
  return s

def lanesToBytes (s : Lanes) (n : Nat) : Bytes :=
  ⟨Array.ofFn (n := n) fun i => (s[i.val / 8]! >>> (8 * (i.val % 8)).toUInt64).toUInt8⟩

/-- pad10*1 after the domain-separation bits `ds` (0x06 for SHA-3, 0x1F for SHAKE). -/
def pad (rate : Nat) (ds : UInt8) (m : Bytes) : Bytes := Id.run do
  let q := rate - m.size % rate
  let mut p := m.push ds
  for _ in [1:q] do p := p.push 0
  p := p.set! (p.size - 1) (p[p.size - 1]! ||| 0x80)
  return p

def absorb (rate : Nat) (ds : UInt8) (m : Bytes) : Lanes := Id.run do
  let p := pad rate ds m
  let mut s : Lanes := Array.replicate 25 0
  for b in [0:p.size / rate] do
    s := keccakF (xorBlock s (p.extract (b * rate) (b * rate + rate)))
  return s

def squeeze (rate : Nat) (s : Lanes) (n : Nat) : Bytes := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut s := s
  while out.size < n do
    out := out ++ lanesToBytes s (min rate (n - out.size))
    if out.size < n then s := keccakF s
  return out

def sponge (rate : Nat) (ds : UInt8) (m : Bytes) (n : Nat) : Bytes := squeeze rate (absorb rate ds m) n

def sha3_256 (m : Bytes) : Bytes := sponge 136 0x06 m 32
def sha3_512 (m : Bytes) : Bytes := sponge 72 0x06 m 64
def shake128 (m : Bytes) (n : Nat) : Bytes := sponge 168 0x1F m n
def shake256 (m : Bytes) (n : Nat) : Bytes := sponge 136 0x1F m n

end KemSpec.Keccak
