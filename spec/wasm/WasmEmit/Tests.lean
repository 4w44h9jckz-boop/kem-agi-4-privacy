import WasmEmit.Harness

/-!
# Small programs that exercise every construct

The tests of `spec/a64/A64/Tests.lean` and `spec/x86/X64/Tests.lean`, moved to WebAssembly's
boundaries. `v8.py` runs each in V8 from `NAME.init.bin` and compares the block with
`NAME.expect.bin`, the interpreter's final state:

- `test_ops`: every operation, `mulhi` included, on edge-case operands (division and remainder
  by zero, shifts by 63, 64 and 65, the arithmetic shift of a negative word, the high half of a
  full product), from variables and from constants;
- `test_consts`: constants at the boundaries of signed LEB128's byte counts;
- `test_flow`: loops with no iterations, a body that writes the loop variable, bounds near
  `2^64`, nested loops, while loops that stop on their condition, on their fuel, and with no
  fuel, loads past an array's capacity (at `2^64 - 1` too), and divisions and remainders by
  divisors that are and are not zero;
- `test_far`: arrays at static offsets of one, two and three LEB128 bytes, a block of two
  pages, and loads at `cap`, at `2^32 + 1` (which must not wrap to index 1) and further;
- `test_zero`: no variables, so an array at offset 0;
- `test_deep`: an expression 200 deep on the operand stack.

Three more check failures: a store past an array's capacity (`test_trap`) must trap at
`unreachable` in V8, and a while loop with fuel `2^64` (`test_fuel64`) and a block of 4 GiB
(`test_huge`) must not compile.
-/

namespace WasmEmit.Tests

open CT WasmEmit

def pairs : List (Word × Word) :=
  [(0, 0), (1, 0), (7, 3), (0xffffffffffffffff, 0xffffffffffffffff), (0x8000000000000000, 1),
   (0x0123456789abcdef, 64), (0x8000000000000000, 65), (0xfedcba9876543210, 63),
   (0xfedcba9876543210, 0x0f0f0f0f0f0f0f0f), (123456789, 0), (0xffffffffffffffff, 2),
   (0xffffffff, 0xffffffff), (0x100000000, 0xffffffff00000001), (0xffffffffffffffff, 1)]

def binOps : List (String × BinOp) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("mulhi", .mulhi), ("and", .and), ("or", .or),
   ("xor", .xor), ("shl", .shl), ("shr", .shr), ("sar", .sar), ("div", .div), ("mod", .mod)]

def ops : Stmt := block <| (pairs.zip (List.range pairs.length)).flatMap fun ((a, b), k) =>
  [("a" ::= .const a), ("b" ::= .const b)] ++
  binOps.flatMap (fun (n, op) =>
    [(s!"v_{n}_{k}" ::= .bin op (v "a") (v "b")), (s!"c_{n}_{k}" ::= .bin op (.const a) (.const b))]) ++
  [(s!"not_{k}" ::= .un .not (v "a")), (s!"neg_{k}" ::= .un .neg (v "b"))]

/-- Constants at the boundaries of signed LEB128's 1, 2, 3, 5, 9 and 10 bytes. -/
def consts : List Word :=
  [0, 1, 63, 64, 0x7f, 0x80, 8191, 8192, 0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
   0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001, 0xffffffffffffffff,
   0xffffffffffffffc0, 0xffffffffffffffbf, 0xffffffffffffe000, 0xffffffffffffdfff,
   0xffffffff80000000, 0xffff0000ffff0000, 0x0123456789abcdef, 0x3fffffffffffffff,
   0x4000000000000000, 0xbfffffffffffffff, 0xc000000000000000]

def constProg : Stmt := block <| (consts.zip (List.range consts.length)).map fun (w, k) =>
  s!"k{k}" ::= .const w

def flow : Stmt := block [
  ld "n" "in" 0,
  "s" ::= 0,
  forR "i" 0 (v "n") (block ["s" ::= v "s" + v "i" * 3, "i" ::= 100]),
  forR "j" 7 3 ("s" ::= v "s" + 1000),
  forR "j" 3 3 ("s" ::= v "s" + 1000),
  forR "j" (.const 0xfffffffffffffffd) (.const 0xffffffffffffffff) ("s" ::= v "s" + v "j"),
  forR "j" (.const 0xffffffffffffffff) 0 ("s" ::= v "s" + 7),
  forR "p" 0 3 (forR "q" (v "p") 4 (st "out" (v "p" * 4 + v "q") (v "p" * 10 + v "q" + 1))),
  ifNZ (v "n" &&& 1) ("t" ::= 1) ("t" ::= 2),
  ifNZ (v "n" - 5) ("u" ::= 1) ("u" ::= 2),
  "w" ::= 10, .whl (v "w") 3 ("w" ::= v "w" - 1),
  "z" ::= 3, .whl (v "z") 100 ("z" ::= v "z" - 1),
  .whl 1 0 ("y" ::= 9),
  forR "r" 0 3 (block ["c" ::= v "r",
    .whl (v "c") 10 (block ["c" ::= v "c" - 1, "cnt" ::= v "cnt" + 1])]),
  ld "o1" "in" 1, ld "o2" "in" 1000, ld "o3" "out" 30, ld "o4" "out" 7,
  ld "o5" "in" (.const 0xffffffffffffffff),
  .declassify "d" (v "s" ^^^ v "cnt"),
  ifNZ (v "n" % 3) (ifNZ (v "o2") ("e" ::= 1) .skip) ("e" ::= v "n" / 2),
  "f" ::= v "s" / (v "n" - 4) + v "s" % (v "n" - 5) + v "s" / (v "n" - 5),
  "g" ::= mulhi (v "s" * v "s" * v "s") (v "d" - 1) / (v "n" % (v "n" - 5) + 1)]

/-- `near` at a one-byte offset, `big` (10,000 words, past the first page) at a two-byte offset,
`mid` past it at a three-byte offset. -/
def far : Stmt := block [
  st "big" 0 11, st "big" 127 22, st "big" 128 23, st "big" 9999 33, st "big" 1 44,
  ld "x" "big" 9999, ld "y" "big" 10000, ld "w" "big" 123456789, ld "z" "big" 4500,
  ld "w2" "big" (.const 0x100000001), ld "w3" "big" (.const 0x8000000000000001),
  ld "u" "big" 127, ld "u2" "big" 128, st "mid" 2 (v "x" + v "u" + v "u2"),
  ld "m" "mid" 2, ld "m2" "mid" 3, ld "m3" "near" 0, st "near" 1 (v "m3" + v "x"),
  ld "b1" "big" 1]

def farCaps : List (Arr × Nat) := [("near", 2), ("pad", 20), ("big", 10000), ("mid", 3)]

/-- No variables: the array starts at offset 0. -/
def zero : Stmt := block [st "a" 0 5, st "a" 2 (.const 0xffffffffffffffff), st "a" 1 7]

/-- `a + (a + (... + a))`, `n + 1` values deep on the operand stack. -/
def chain : Nat → Exp
  | 0 => v "a"
  | n + 1 => .bin .add (v "a") (chain n)

def deep (n : Nat) : Stmt := block ["a" ::= 3, "r" ::= chain n]

def trap : Stmt := block [st "a" 0 1, st "a" 1 2, st "a" 2 3]

def fuel64 : Stmt := .whl 1 (2 ^ 64) ("x" ::= 1)

def huge : Stmt := block [st "a" 0 1]

/-- A refused program's result: refused with a message that starts with `want`. -/
def refused (dir : System.FilePath) (name : String) (prog : Stmt) (L : Layout) (want : String)
    (comp : Layout → Stmt → M Wasm.Module := compile) : IO Result := do
  let (r, _) ← emitWith dir name prog L { name } comp
  let r := if r.error.startsWith want then
      { r with error := "", status := "refused, as it should be" }
    else { r with error := s!"compiled, or failed otherwise: {r.error}" }
  IO.println r.line
  return r

/-- Run the tests with `comp` (`compile` by default); returns their results. -/
def run (dir : System.FilePath) (comp : Layout → Stmt → M Wasm.Module := compile) :
    IO (List Result) := do
  let mut rs := []
  for (name, prog, ins, outs, caps) in [
      ("test_ops", ops, [], [], none),
      ("test_consts", constProg, [], [], none),
      ("test_flow", flow, [("in", #[5, 42])], [("out", 32)], none),
      ("test_far", far, [("near", #[9])], [], some farCaps),
      ("test_zero", zero, [], [("a", 3)], none),
      ("test_deep", deep 199, [], [], none)] do
    let (r, _) ← emitCase dir name prog ins outs caps comp
    rs := rs ++ [r]
  -- Must trap in V8: `v8.py` runs it from `test_trap.init.bin`; there is no expected block.
  let L := layout trap [("a", 2)]
  let (r, m) ← emitWith dir "test_trap" trap L { name := "test_trap" } comp
  if m.isSome then IO.FS.writeBinFile (dir / "test_trap.init.bin") (wordsBytes (startBlock L []))
  IO.println r.line
  rs := rs ++ [r]
  -- Must not compile.
  rs := rs ++ [← refused dir "test_fuel64" fuel64 (layout fuel64 []) "while fuel" comp]
  rs := rs ++ [← refused dir "test_huge" huge (layout huge [("a", 2 ^ 29)]) "a block of" comp]
  return rs

end WasmEmit.Tests
