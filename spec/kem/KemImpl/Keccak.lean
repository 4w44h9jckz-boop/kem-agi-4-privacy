import CT.Lib
import KemSpec.Keccak

/-!
# Keccak, SHA-3 and SHAKE in the constant-time language

Keccak-f[1600] works on 25 scalar variables; the rounds run in a loop over a table of round
constants. Byte strings live in arrays with one byte per cell. Lengths are fixed when the
program is built (Lean `Nat` parameters); offsets may be public expressions.

Every builder takes a prefix `pfx` for its temporaries, so two uses with different prefixes do
not share variables.
-/

namespace KemImpl.Keccak
open CT

def lane (pfx : String) (i : Nat) : Var := pfx ++ "a" ++ toString i

def rotlE (e : Exp) (n : Nat) : Exp :=
  if n % 64 = 0 then e else (e <<< .const (n % 64).toUInt64) ||| (e >>> .const (64 - n % 64).toUInt64)

/-- The round-constant table, as the spec computes it. -/
def rcTable : List UInt64 := (List.range 24).map KemSpec.Keccak.roundConstant

/-- One round on the 25 lane variables; `ir` is the variable holding the round number. -/
def round (pfx : String) (rc : Arr) (ir : Var) : Stmt :=
  let a := lane pfx
  let c := fun x => pfx ++ "c" ++ toString x
  let d := fun x => pfx ++ "d" ++ toString x
  let b := fun i => pfx ++ "b" ++ toString i
  let idx := KemSpec.Keccak.idx
  block <|
    -- θ
    (List.range 5).map (fun x => c x ::= v (a x) ^^^ v (a (x + 5)) ^^^ v (a (x + 10)) ^^^ v (a (x + 15)) ^^^ v (a (x + 20))) ++
    (List.range 5).map (fun x => d x ::= v (c ((x + 4) % 5)) ^^^ rotlE (v (c ((x + 1) % 5))) 1) ++
    (List.range 25).map (fun i => a i ::= v (a i) ^^^ v (d (i % 5))) ++
    -- ρ and π: B[y, 2x + 3y] = rot(A[x, y], r[x, y])
    (List.range 25).map (fun i =>
      let x := i % 5; let y := i / 5
      b (idx y (2 * x + 3 * y)) ::= rotlE (v (a i)) KemSpec.Keccak.rhoOffsets[i]!) ++
    -- χ
    (List.range 25).map (fun i =>
      let x := i % 5; let y := i / 5
      a i ::= v (b i) ^^^ ((~~~v (b (idx (x + 1) y))) &&& v (b (idx (x + 2) y)))) ++
    -- ι
    [ld (pfx ++ "rc") rc (v ir), a 0 ::= v (a 0) ^^^ v (pfx ++ "rc")]

/-- Keccak-f[1600] on array `S` (25 lanes). -/
def keccakF (pfx : String) (S : Arr) : Stmt :=
  let rc := pfx ++ "RC"
  block <|
    (rcTable.zipIdx.map fun (w, i) => st rc (.const i.toUInt64) (.const w)) ++
    (List.range 25).map (fun i => ld (lane pfx i) S (.const i.toUInt64)) ++
    [forR (pfx ++ "ir") 0 24 (round pfx rc (pfx ++ "ir"))] ++
    (List.range 25).map (fun i => st S (.const i.toUInt64) (v (lane pfx i)))

/-- `S[j/8] ^= byte << 8(j mod 8)` -/
def xorByte (pfx : String) (S : Arr) (j : Exp) (byte : Exp) : Stmt := block [
  ld (pfx ++ "l") S (j >>> 3),
  st S (j >>> 3) (v (pfx ++ "l") ^^^ (byte <<< ((j &&& 7) <<< 3)))]

/-- Zero `S`, absorb `inLen` bytes of `inA` from offset `inOff`, pad with domain bits `ds`.
The state is left ready for `squeezeBlock`. -/
def absorb (pfx : String) (S : Arr) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp)
    (inLen : Nat) : Stmt :=
  let full := inLen / rate
  let rest := inLen % rate
  block [
    forR (pfx ++ "z") 0 25 (st S (v (pfx ++ "z")) 0),
    forR (pfx ++ "blk") 0 (.const full.toUInt64) (block [
      forR (pfx ++ "j") 0 (.const rate.toUInt64) (block [
        ld (pfx ++ "x") inA (inOff + v (pfx ++ "blk") * .const rate.toUInt64 + v (pfx ++ "j")),
        xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]),
      keccakF (pfx ++ "f_") S]),
    forR (pfx ++ "j") 0 (.const rest.toUInt64) (block [
      ld (pfx ++ "x") inA (inOff + .const (full * rate).toUInt64 + v (pfx ++ "j")),
      xorByte pfx S (v (pfx ++ "j")) (v (pfx ++ "x"))]),
    xorByte pfx S (.const rest.toUInt64) (.const ds),
    xorByte pfx S (.const (rate - 1).toUInt64) 0x80]

/-- Permute, then write `n ≤ rate` bytes of the state to `outA` from offset `outOff`. -/
def squeezeBlock (pfx : String) (S : Arr) (n : Nat) (outA : Arr) (outOff : Exp) : Stmt := block [
  keccakF (pfx ++ "f_") S,
  forR (pfx ++ "j") 0 (.const n.toUInt64) (block [
    ld (pfx ++ "l") S (v (pfx ++ "j") >>> 3),
    st outA (outOff + v (pfx ++ "j")) ((v (pfx ++ "l") >>> ((v (pfx ++ "j") &&& 7) <<< 3)) &&& 0xFF)])]

/-- Write `n` bytes of output, permuting before each block. -/
def squeeze (pfx : String) (S : Arr) (rate : Nat) (outA : Arr) (outOff : Exp) (n : Nat) : Stmt :=
  let full := n / rate
  let rest := n % rate
  block [
    forR (pfx ++ "ob") 0 (.const full.toUInt64)
      (squeezeBlock pfx S rate outA (outOff + v (pfx ++ "ob") * .const rate.toUInt64)),
    if rest = 0 then .skip else squeezeBlock pfx S rest outA (outOff + .const (full * rate).toUInt64)]

def sponge (pfx : String) (rate : Nat) (ds : UInt64) (inA : Arr) (inOff : Exp) (inLen : Nat)
    (outA : Arr) (outOff : Exp) (outLen : Nat) : Stmt :=
  let S := pfx ++ "S"
  block [absorb pfx S rate ds inA inOff inLen, squeeze pfx S rate outA outOff outLen]

def sha3_256 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  sponge pfx 136 0x06 inA inOff inLen outA outOff 32
def sha3_512 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp) :=
  sponge pfx 72 0x06 inA inOff inLen outA outOff 64
def shake128 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) := sponge pfx 168 0x1F inA inOff inLen outA outOff outLen
def shake256 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat) := sponge pfx 136 0x1F inA inOff inLen outA outOff outLen

/-! ## Constant time

Everything is secret (the empty policy): the trace depends on nothing but the lengths, which
are part of the program. -/

def secretAll : Policy := ⟨[], []⟩

/-- Loop counters must be public; these are the ones the Keccak builders use. -/
def counters (pfx : String) : List Var :=
  [pfx ++ "z", pfx ++ "blk", pfx ++ "j", pfx ++ "ob", pfx ++ "f_ir"]

def policy (pfx : String) : Policy := ⟨counters pfx, []⟩

theorem keccakF_ct : ConstantTime .std ⟨["k_ir"], []⟩ (keccakF "k_" "S") :=
  .of_check (by decide +kernel) (by decide +kernel)

theorem shake256_ct :
    ConstantTime .std (policy "h_") (shake256 "h_" "in" 0 100 "out" 0 200) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.Keccak
