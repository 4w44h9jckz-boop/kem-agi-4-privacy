import KemImpl.X25519.Field
import KemSpec.X25519

/-!
# X25519 in the constant-time language (RFC 7748 section 5)

`x25519 pfx k u out` reads the 32-byte scalar from array `k` and the 32-byte u-coordinate from
array `u` (one byte per cell) and writes the 32-byte result to array `out`. All its variables
start with `pfx`, and it uses one more array, `pfx ++ "ks"`.

- The scalar is clamped into array `pfx ++ "ks"` (`decodeScalar25519`); the ladder reads bit
  `t` as `(ks[t >> 3] >> (t & 7)) & 1`, at an index that depends only on the loop counter.
- The u-coordinate is decoded into limbs with the top bit of byte 31 masked; non-canonical
  values need no special case, as every limb representation is taken modulo `p`.
- The ladder runs over all 255 bits, `t = 254` down to `0`, with the formulas of section 5
  and its masked `cswap`.
- `z_2^(p-2)` uses a fixed addition chain (254 squarings, 11 multiplications); its squaring
  runs are loops with constant bounds.
- The result is reduced to its canonical value without branches and written little-endian.

Element names: `xa` is `x_1`, `xb, zb` are `x_2, z_2`, `xc, zc` are `x_3, z_3`.
-/

namespace KemImpl.X25519
open CT

section
variable (pfx : String)

/-- Limb `i` of `dst` := `src[2i] | src[2i+1] << 8`, masking the top bit of byte 31. -/
def decodeU (dst : String) (src : Arr) : Stmt := block (limbs.flatMap fun i => [
  ld (V pfx "c") src (.const (2 * i).toUInt64),
  ld (V pfx "kb") src (.const (2 * i + 1).toUInt64),
  L pfx dst i ::= v (V pfx "c") |||
    ((if i = 15 then v (V pfx "kb") &&& 127 else v (V pfx "kb")) <<< 8)])

/-- `decodeScalar25519`: `ks := k` with byte 0 `&= 248`, byte 31 `&= 127` then `|= 64`. -/
def decodeScalar (k : Arr) : Stmt := block [
  copyArr (V pfx "s_") (V pfx "ks") k 32,
  ld (V pfx "c") k 0,
  st (V pfx "ks") 0 (v (V pfx "c") &&& 248),
  ld (V pfx "c") k 31,
  st (V pfx "ks") 31 ((v (V pfx "c") &&& 127) ||| 64)]

/-- One ladder step for bit `t = 254 - i` (section 5). -/
def ladderStep : Stmt := block [
  V pfx "bt" ::= (254 : Exp) - v (V pfx "i"),
  ld (V pfx "kb") (V pfx "ks") (v (V pfx "bt") >>> 3),
  V pfx "kt" ::= (v (V pfx "kb") >>> (v (V pfx "bt") &&& 7)) &&& 1,
  V pfx "sw" ::= v (V pfx "sw") ^^^ v (V pfx "kt"),
  V pfx "m" ::= (0 : Exp) - v (V pfx "sw"),
  cswap pfx "m" "xb" "xc",
  cswap pfx "m" "zb" "zc",
  V pfx "sw" ::= v (V pfx "kt"),
  fadd pfx "A" "xb" "zb",        -- A = x_2 + z_2
  fsq pfx "AA" "A",              -- AA = A^2
  fsub pfx "B" "xb" "zb",        -- B = x_2 - z_2
  fsq pfx "BB" "B",              -- BB = B^2
  fsub pfx "E" "AA" "BB",        -- E = AA - BB
  fadd pfx "C" "xc" "zc",        -- C = x_3 + z_3
  fsub pfx "D" "xc" "zc",        -- D = x_3 - z_3
  fmul pfx "DA" "D" "A",         -- DA = D * A
  fmul pfx "CB" "C" "B",         -- CB = C * B
  fadd pfx "S" "DA" "CB",
  fsq pfx "xc" "S",              -- x_3 = (DA + CB)^2
  fsub pfx "S" "DA" "CB",
  fsq pfx "S" "S",
  fmul pfx "zc" "xa" "S",        -- z_3 = x_1 * (DA - CB)^2
  fmul pfx "xb" "AA" "BB",       -- x_2 = AA * BB
  fmulSmall pfx "S" "E" (KemSpec.X25519.a24.toUInt64),
  fadd pfx "S" "AA" "S",
  fmul pfx "zb" "E" "S"]         -- z_2 = E * (AA + a24 * E)

/-- `n` squarings of `a` in place, as a loop. -/
def fsqN (a : String) (n : Nat) : Stmt := forR (V pfx "j") 0 (.const n.toUInt64) (fsq pfx a a)

/-- `dst := z^(p-2) = z^(2^255 - 21)` by the usual addition chain. -/
def finv (dst z : String) : Stmt := block [
  fsq pfx "ia" z,                         -- z^2
  fcopy pfx "ib" "ia", fsqN pfx "ib" 2,   -- z^8
  fmul pfx "ib" "ib" z,                   -- z^9
  fmul pfx "ia" "ia" "ib",                -- z^11
  fsq pfx "ic" "ia",                      -- z^22
  fmul pfx "ib" "ic" "ib",                -- z^(2^5 - 1)
  fcopy pfx "ic" "ib", fsqN pfx "ic" 5,
  fmul pfx "ib" "ic" "ib",                -- z^(2^10 - 1)
  fcopy pfx "ic" "ib", fsqN pfx "ic" 10,
  fmul pfx "ic" "ic" "ib",                -- z^(2^20 - 1)
  fcopy pfx "id" "ic", fsqN pfx "id" 20,
  fmul pfx "ic" "id" "ic",                -- z^(2^40 - 1)
  fsqN pfx "ic" 10,
  fmul pfx "ib" "ic" "ib",                -- z^(2^50 - 1)
  fcopy pfx "ic" "ib", fsqN pfx "ic" 50,
  fmul pfx "ic" "ic" "ib",                -- z^(2^100 - 1)
  fcopy pfx "id" "ic", fsqN pfx "id" 100,
  fmul pfx "ic" "id" "ic",                -- z^(2^200 - 1)
  fsqN pfx "ic" 50,
  fmul pfx "ib" "ic" "ib",                -- z^(2^250 - 1)
  fsqN pfx "ib" 5,                        -- z^(2^255 - 2^5)
  fmul pfx dst "ib" "ia"]                 -- z^(2^255 - 21)

/-- Write the canonical limbs of `r` to `out`, little-endian. -/
def encode (r : String) (out : Arr) : Stmt := block (limbs.flatMap fun i => [
  st out (.const (2 * i).toUInt64) (v (L pfx r i) &&& 0xff),
  st out (.const (2 * i + 1).toUInt64) (v (L pfx r i) >>> 8)])

/-- `out := X25519(k, u)` -/
def x25519 (k u out : Arr) : Stmt := block [
  decodeScalar pfx k,
  decodeU pfx "xa" u,
  fconst pfx "xb" 1, fconst pfx "zb" 0, fcopy pfx "xc" "xa", fconst pfx "zc" 1,
  V pfx "sw" ::= 0,
  forR (V pfx "i") 0 255 (ladderStep pfx),
  V pfx "m" ::= (0 : Exp) - v (V pfx "sw"),
  cswap pfx "m" "xb" "xc",
  cswap pfx "m" "zb" "zc",
  finv pfx "zi" "zb",
  fmul pfx "xb" "xb" "zi",
  canon pfx "xb",
  encode pfx "xb" out]

/-- The loop counters, the only public variables: `i` (ladder), `bt = 254 - i` (the bit
index, computed from `i` alone), `j` (squaring runs) and `s_i` (the scalar copy). -/
def counters : List Var := [V pfx "i", V pfx "bt", V pfx "j", V pfx "s_i"]

end

/-! ## Constant time

The scalar `k` and the u-coordinate `u` are both secret, as are the output and every
intermediate value: the policy makes only the loop counters public. -/

def policy : Policy := ⟨counters "x_", []⟩

/-- The program the theorems are about, with prefix `x_` and arrays `k`, `u`, `out`. -/
def x25519Prog : Stmt := x25519 "x_" "k" "u" "out"

theorem x25519_ct : ConstantTime .std policy x25519Prog :=
  .of_check (by decide +kernel) (by decide +kernel)

/-- With a variable-time multiplier the program is not constant time: every field
multiplication has secret operands. -/
theorem x25519_not_mulVar : check .mulVar policy x25519Prog = false := by decide +kernel

end KemImpl.X25519
