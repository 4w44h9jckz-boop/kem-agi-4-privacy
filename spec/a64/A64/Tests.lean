import A64.Harness

/-!
# Small programs that exercise every construct

Each runs under the model and is compared with the interpreter: every operation on edge-case
operands (division and remainder by zero, shifts by 63, 64 and 65, the arithmetic shift of a
negative word, the high half of a full product), constants of every 16-bit pattern, loops with
no iterations, a body that writes the loop variable, bounds near `2^64`, nested loops, while
loops that stop on their condition, on their fuel, and with no fuel, loads past an array's
capacity, an array at a byte offset that is a multiple of 4,096 and one that is not, a capacity
past the 12-bit compare, and an expression that needs all 15 registers. Two more check
failures: an expression that needs 16 registers must not compile, and a store past an array's
capacity must stop the machine at `brk #1`.
-/

namespace A64.Tests

open CT

def pairs : List (Word × Word) :=
  [(0, 0), (1, 0), (7, 3), (0xffffffffffffffff, 0xffffffffffffffff), (0x8000000000000000, 1),
   (0x0123456789abcdef, 64), (0x8000000000000000, 65), (0xfedcba9876543210, 63),
   (0xfedcba9876543210, 0x0f0f0f0f0f0f0f0f), (123456789, 0), (0xffffffffffffffff, 2)]

def binOps : List (String × BinOp) :=
  [("add", .add), ("sub", .sub), ("mul", .mul), ("mulhi", .mulhi), ("and", .and), ("or", .or),
   ("xor", .xor), ("shl", .shl), ("shr", .shr), ("sar", .sar), ("div", .div), ("mod", .mod)]

def ops : Stmt := block <| (pairs.zip (List.range pairs.length)).flatMap fun ((a, b), k) =>
  [("a" ::= .const a), ("b" ::= .const b)] ++
  binOps.flatMap (fun (n, op) =>
    [(s!"v_{n}_{k}" ::= .bin op (v "a") (v "b")), (s!"c_{n}_{k}" ::= .bin op (.const a) (.const b))]) ++
  [(s!"not_{k}" ::= .un .not (v "a")), (s!"neg_{k}" ::= .un .neg (v "b"))]

def consts : List Word :=
  [0, 1, 0xffff, 0x10000, 0x100000000, 0xffff0000ffff0000, 0xffffffffffffffff, 0x0001000000000000,
   0x8000000000000001, 0x0000ffff00000000]

def constProg : Stmt := block <| (consts.zip (List.range consts.length)).map fun (w, k) =>
  s!"k{k}" ::= .const w

def flow : Stmt := block [
  ld "n" "in" 0,
  "s" ::= 0,
  forR "i" 0 (v "n") (block ["s" ::= v "s" + v "i" * 3, "i" ::= 100]),
  forR "j" 7 3 ("s" ::= v "s" + 1000),
  forR "j" 3 3 ("s" ::= v "s" + 1000),
  forR "j" (.const 0xfffffffffffffffd) (.const 0xffffffffffffffff) ("s" ::= v "s" + v "j"),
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
  ifNZ (v "o2") ("e" ::= 1) .skip]

def far : Stmt := block [
  st "big" 0 11, st "big" 4095 22, st "big" 4999 33,
  ld "x" "big" 4999, ld "y" "big" 5000, ld "w" "big" 123456789, ld "z" "big" 4500,
  ld "u" "big" 4095, st "mid" 2 (v "x" + v "u"),
  ld "m" "mid" 2, ld "m2" "mid" 3]

/-- Capacities that put `big` at a multiple of 4,096 bytes and `mid` past the 12-bit add. -/
def farCaps : List (Arr × Nat) :=
  let n := (layout far []).nslots
  let pad := match (512 - n % 512) % 512 with | 0 => 512 | p => p
  [("pad", pad), ("big", 5000), ("mid", 3)]

/-- `a + (a + (... + a))`, which needs `n + 1` registers. -/
def chain : Nat → Exp
  | 0 => v "a"
  | n + 1 => .bin .add (v "a") (chain n)

def deep (n : Nat) : Stmt := block ["a" ::= 3, "r" ::= chain n]

def trap : Stmt := block [st "a" 0 1, st "a" 1 2, st "a" 2 3]

def fuel : Nat := 200000

/-- Run the tests; returns their results. -/
def run (dir : System.FilePath) : IO (List Result) := do
  let mut rs := []
  for (name, prog, ins, outs, caps) in [
      ("test_ops", ops, [], [], none),
      ("test_consts", constProg, [], [], none),
      ("test_flow", flow, [("in", #[5, 42])], [("out", 32)], none),
      ("test_far", far, [], [], some farCaps),
      ("test_deep15", deep 14, [], [], none)] do
    let (r, _) ← emitCase dir name prog ins outs fuel caps
    rs := rs ++ [r]
  -- Must not compile.
  let (r, _) ← emitWith dir "test_deep16" (deep 15) (layout (deep 15) []) { name := "test_deep16" }
  let r := if r.error.startsWith "an expression needs more than 15 registers" then
      { r with error := "", decodeOk := true, model := "refused, as it should be" }
    else { r with error := s!"compiled, or failed otherwise: {r.error}" }
  IO.println r.line
  rs := rs ++ [r]
  -- Must stop at `brk #1`.
  let L := layout trap [("a", 2)]
  let (r, words) ← emitWith dir "test_trap" trap L { name := "test_trap" }
  let (s, n) := runSteps fuel (start words (startBlock L []))
  let r := if s.status == .Exited 101 then { r with model := "stopped at brk #1", steps := n }
    else { r with error := s!"status {reprStr s.status} after {n} steps" }
  IO.println r.line
  rs := rs ++ [r]
  return rs

end A64.Tests
