import CT.Lib
import KemSpec.SHA512

/-!
# SHA-512 in the constant-time language

Byte strings live in arrays with one byte per cell, as in `KemImpl.Keccak`. The input length
is fixed when the program is built (a Lean `Nat`), so the padding is laid out by constant
stores; offsets may be public expressions. Every builder takes a prefix `pfx` for its
temporaries.
-/

namespace KemImpl.SHA512
open CT

def rotrE (e : Exp) (n : Nat) : Exp :=
  (e >>> .const n.toUInt64) ||| (e <<< .const (64 - n).toUInt64)

def bigSigma0 (x : Exp) : Exp := rotrE x 28 ^^^ rotrE x 34 ^^^ rotrE x 39
def bigSigma1 (x : Exp) : Exp := rotrE x 14 ^^^ rotrE x 18 ^^^ rotrE x 41
def smallSigma0 (x : Exp) : Exp := rotrE x 1 ^^^ rotrE x 8 ^^^ (x >>> 7)
def smallSigma1 (x : Exp) : Exp := rotrE x 19 ^^^ rotrE x 61 ^^^ (x >>> 6)
def ch (x y z : Exp) : Exp := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : Exp) : Exp := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- Number of 128-byte blocks after padding a message of `n` bytes (FIPS 180-4 §5.1.2). -/
def blocks (n : Nat) : Nat := (n + 17 + 127) / 128

/-- `a[i] := ws[i]` for `i < n`. The spine is `List.range n`, so the kernel never evaluates the
constants when it runs `check`. -/
def table (a : Arr) (n : Nat) (ws : Array UInt64) : Stmt :=
  block ((List.range n).map fun i => st a (.const i.toUInt64) (.const ws[i]!))

/-- One block: the schedule (§6.4.2 step 1), 80 rounds (steps 2–3) and the update (step 4).
`B` holds the padded message, `blk` the block number, `H` the hash value, `K` the constants. -/
def compress (pfx : String) (B H K : Arr) (blk : Exp) : Stmt :=
  let W := pfx ++ "W"
  let t := pfx ++ "t"
  let s := fun (x : String) => pfx ++ x
  let names := ["a", "b", "c", "d", "e", "f", "g", "h"]
  block [
    forR t 0 16 (block <|
      [s "w" ::= 0] ++
      (List.range 8).map (fun i => block [
        ld (s "x") B ((blk <<< 7) + (v t <<< 3) + Exp.const i.toUInt64),
        s "w" ::= (v (s "w") <<< 8) ||| v (s "x")]) ++
      [st W (v t) (v (s "w"))]),
    forR t 16 80 (block [
      ld (s "w2") W (v t - 2), ld (s "w7") W (v t - 7),
      ld (s "w15") W (v t - 15), ld (s "w16") W (v t - 16),
      st W (v t) (smallSigma1 (v (s "w2")) + v (s "w7") + smallSigma0 (v (s "w15")) + v (s "w16"))]),
    block (names.zipIdx.map fun (x, i) => ld (s x) H (.const i.toUInt64)),
    forR t 0 80 (block [
      ld (s "k") K (v t), ld (s "wt") W (v t),
      s "t1" ::= v (s "h") + bigSigma1 (v (s "e")) + ch (v (s "e")) (v (s "f")) (v (s "g")) +
        v (s "k") + v (s "wt"),
      s "t2" ::= bigSigma0 (v (s "a")) + maj (v (s "a")) (v (s "b")) (v (s "c")),
      s "h" ::= v (s "g"), s "g" ::= v (s "f"), s "f" ::= v (s "e"),
      s "e" ::= v (s "d") + v (s "t1"),
      s "d" ::= v (s "c"), s "c" ::= v (s "b"), s "b" ::= v (s "a"),
      s "a" ::= v (s "t1") + v (s "t2")]),
    block (names.zipIdx.map fun (x, i) => block [
      ld (s "y") H (.const i.toUInt64),
      st H (.const i.toUInt64) (v (s "y") + v (s x))])]

/-- `outA[outOff .. outOff + outLen) := SHA-512(inA[inOff .. inOff + inLen))[0 .. outLen)`,
for `outLen ≤ 64`. -/
def sha512 (pfx : String) (inA : Arr) (inOff : Exp) (inLen : Nat) (outA : Arr) (outOff : Exp)
    (outLen : Nat := 64) : Stmt :=
  let B := pfx ++ "B"
  let H := pfx ++ "H"
  let K := pfx ++ "K"
  let j := pfx ++ "j"
  let nb := blocks inLen
  let bits := 8 * inLen
  block [
    -- §5.1.2: message, 0x80, zeros, 128-bit length
    forR j 0 (.const inLen.toUInt64) (block [
      ld (pfx ++ "x") inA (inOff + v j),
      st B (v j) (v (pfx ++ "x"))]),
    st B (.const inLen.toUInt64) 0x80,
    forR j (.const (inLen + 1).toUInt64) (.const (128 * nb - 16).toUInt64) (st B (v j) 0),
    block ((List.range 16).map fun i =>
      st B (.const (128 * nb - 16 + i).toUInt64) (.const ((bits >>> (8 * (15 - i))) % 256).toUInt64)),
    table H 8 KemSpec.SHA512.H0,
    table K 80 KemSpec.SHA512.K,
    forR (pfx ++ "blk") 0 (.const nb.toUInt64) (compress pfx B H K (v (pfx ++ "blk"))),
    forR j 0 (.const outLen.toUInt64) (block [
      ld (pfx ++ "y") H (v j >>> 3),
      st outA (outOff + v j) ((v (pfx ++ "y") >>> ((7 - (v j &&& 7)) <<< 3)) &&& 0xFF)])]

/-! ## Constant time

The loop counters are public; the message, the hash value and every temporary are secret. -/

def counters (pfx : String) : List Var := [pfx ++ "j", pfx ++ "t", pfx ++ "blk"]

def policy (pfx : String) : Policy := ⟨counters pfx, []⟩

theorem sha512_ct : ConstantTime .std (policy "s_") (sha512 "s_" "in" 0 200 "out" 0) :=
  .of_check (by decide +kernel) (by decide +kernel)

end KemImpl.SHA512
