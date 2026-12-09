import CT.Lang

/-!
# Printing programs as C

`emitC` prints a program of the constant-time language as a C function, statement for
statement: words are `uint64_t`, operations wrap as Lean's `UInt64` does, shifts take their
amount mod 64, and each `for` evaluates its bounds once. The printer is not verified. The
emitted code is tested against the interpreter and checked at the binary level with valgrind
(`spec/kem/ctc/`); the Lean theorem covers the program, not the compiled C.

Array sizes come from the caller (in practice from a run of the interpreter: arrays grow to
their largest index, and for these programs the indices depend only on public lengths).
-/

namespace CT.EmitC

def hexDigits : Array Char := "0123456789abcdef".toList.toArray

/-- A C identifier for a name: letters and digits kept, anything else written as `_xHH`. -/
def ident (kind : String) (s : String) : String :=
  s.foldl (fun acc c =>
    if c.isAlphanum then acc.push c
    else
      let n := c.toNat % 256
      acc ++ "_x" ++ toString (hexDigits[n / 16]!) ++ toString (hexDigits[n % 16]!)) (kind ++ "_")

def cVar (x : Var) : String := ident "v" x
def cArr (a : Arr) : String := ident "a" a

/-- With `vb`, `s` is passed through the value barrier `ct_vb` (see `prelude`). -/
def barrier (vb : Bool) (s : String) : String := if vb then s!"ct_vb({s})" else s

/-- An expression. With `vb`, every variable read and the result of every operation go
through `ct_vb`, so the compiler cannot combine operations across them (without the barrier on
reads, gcc rewrites a loop counter `i` as `(i - s) + s` when the body computes `i - s`; the
addresses are unchanged, but memcheck then sees them computed from `s`). -/
def exp (vb : Bool) : Exp → String
  | .const w => s!"UINT64_C({w.toNat})"
  | .var x => barrier vb (cVar x)
  | .un .not a => barrier vb s!"(~{exp vb a})"
  | .un .neg a => barrier vb s!"(UINT64_C(0) - {exp vb a})"
  | .bin op a b =>
    let x := exp vb a; let y := exp vb b
    barrier vb <| match op with
    | .add => s!"({x} + {y})"
    | .sub => s!"({x} - {y})"
    | .mul => s!"({x} * {y})"
    | .mulhi => s!"((uint64_t)(((unsigned __int128){x} * (unsigned __int128){y}) >> 64))"
    | .and => s!"({x} & {y})"
    | .or => s!"({x} | {y})"
    | .xor => s!"({x} ^ {y})"
    | .shl => s!"({x} << ({y} & 63))"
    | .shr => s!"({x} >> ({y} & 63))"
    | .sar => s!"((uint64_t)((int64_t){x} >> ({y} & 63)))"
    | .div => s!"ct_div({x}, {y})"
    | .mod => s!"ct_mod({x}, {y})"

def pad (n : Nat) : String := "".pushn ' ' (2 * n)

def stmt (vb : Bool) (d : Nat) : Stmt → String
  | .skip => ""
  | .assign x e => s!"{pad d}{cVar x} = {exp vb e};\n"
  | .load x a i => s!"{pad d}{cVar x} = {barrier vb s!"{cArr a}[{exp vb i}]"};\n"
  | .store a i e => s!"{pad d}{cArr a}[{exp vb i}] = {exp vb e};\n"
  | .seq s t => stmt vb d s ++ stmt vb d t
  | .ite c s t =>
    s!"{pad d}if ({exp vb c} != 0) \{\n" ++ stmt vb (d + 1) s ++ s!"{pad d}} else \{\n" ++
      stmt vb (d + 1) t ++ s!"{pad d}}\n"
  | .loop i lo hi b =>
    s!"{pad d}\{ uint64_t lo_{d} = {exp vb lo}, hi_{d} = {exp vb hi};\n" ++
    s!"{pad d}  for (uint64_t k_{d} = 0; k_{d} < (hi_{d} > lo_{d} ? hi_{d} - lo_{d} : 0); k_{d}++) \{\n" ++
    s!"{pad (d + 2)}{cVar i} = lo_{d} + k_{d};\n" ++ stmt vb (d + 2) b ++ s!"{pad d}  }\n{pad d}}\n"
  | .whl c fuel b =>
    s!"{pad d}for (uint64_t f_{d} = 0; f_{d} < UINT64_C({fuel}); f_{d}++) \{\n" ++
    s!"{pad (d + 1)}if ({exp vb c} == 0) break;\n" ++ stmt vb (d + 1) b ++ s!"{pad d}}\n"
  | .declassify x e =>
    s!"{pad d}{cVar x} = {exp vb e};\n{pad d}VALGRIND_MAKE_MEM_DEFINED(&{cVar x}, sizeof {cVar x}); /* declassified */\n"

def varsE : Exp → List Var
  | .const _ => []
  | .var x => [x]
  | .bin _ a b => varsE a ++ varsE b
  | .un _ a => varsE a

def vars : Stmt → List Var
  | .skip => []
  | .assign x e => x :: varsE e
  | .load x _ i => x :: varsE i
  | .store _ i e => varsE i ++ varsE e
  | .seq s t => vars s ++ vars t
  | .ite c s t => varsE c ++ vars s ++ vars t
  | .loop i lo hi b => i :: varsE lo ++ varsE hi ++ vars b
  | .whl c _ b => varsE c ++ vars b
  | .declassify x e => x :: varsE e

def dedup (l : List String) : List String :=
  (l.foldl (fun (seen : Std.HashSet String × Array String) x =>
    if seen.1.contains x then seen else (seen.1.insert x, seen.2.push x)) ({}, #[])).2.toList

/-- Headers and helpers. A `declassify` is printed as the assignment followed by a memcheck
request that marks the variable defined: the program publishes that value on purpose, so
memcheck should not report later uses of it.

`ct_vb` is a value barrier: an empty assembly statement that the compiler must assume changes
its operand. Passing a value through it stops the compiler from using what it could otherwise
infer, for example that a mask is either 0 or all ones, which is what lets it turn
`x ^ (m & (y ^ x))` into a branch or a conditional move of a pointer, or vectorise a loop. -/
def prelude : String :=
  "#include <stdint.h>\n#include <string.h>\n#include <valgrind/memcheck.h>\n" ++
  "static inline uint64_t ct_vb(uint64_t x) { __asm__(\"\" : \"+r\"(x)); return x; }\n" ++
  "static inline uint64_t ct_div(uint64_t a, uint64_t b) { return b ? a / b : 0; }\n" ++
  "static inline uint64_t ct_mod(uint64_t a, uint64_t b) { return b ? a % b : a; }\n"

/-- A C function `void name(uint64_t *io₁, ...)`. `io` arrays are parameters; `tmp` arrays are
static, zeroed on entry (the interpreter starts from an empty state). With `vb`, every
computed value goes through the value barrier `ct_vb`. -/
def function (name : String) (s : Stmt) (io tmp : List (Arr × Nat)) (vb : Bool := false) : String :=
  let params := ", ".intercalate (io.map fun (a, _) => s!"uint64_t *{cArr a}")
  let decls := (dedup (vars s)).foldl (fun acc x => acc ++ s!"  uint64_t {cVar x} = 0;\n") ""
  let tmps := tmp.foldl (fun acc (a, n) =>
    acc ++ s!"  static uint64_t {cArr a}[{max n 1}];\n  memset({cArr a}, 0, sizeof {cArr a});\n") ""
  s!"void {name}({params}) \{\n" ++ decls ++ tmps ++ stmt vb 1 s ++ "}\n"

/-- A test driver. It reads each `io` array from stdin as a count followed by hex words, marks
the `secret` arrays as undefined for valgrind's memcheck, runs `name`, marks the `out` arrays
as defined and prints them. Under memcheck, any branch or memory index that depends on the
secret arrays is reported. -/
def driver (name : String) (io : List (Arr × Nat)) (secret out : List Arr) : String :=
  let decl := io.foldl (fun acc (a, n) => acc ++ s!"  static uint64_t {cArr a}[{max n 1}];\n") ""
  let rd := io.foldl (fun acc (a, n) =>
    acc ++ s!"  if (read_arr({cArr a}, {max n 1})) return 2;\n") ""
  let mark := secret.foldl (fun acc a =>
    acc ++ s!"  VALGRIND_MAKE_MEM_UNDEFINED({cArr a}, sizeof {cArr a});\n") ""
  let args := ", ".intercalate (io.map fun (a, _) => cArr a)
  let pr := out.foldl (fun acc a =>
    acc ++ s!"  VALGRIND_MAKE_MEM_DEFINED({cArr a}, sizeof {cArr a});\n" ++
      s!"  print_arr(\"{a}\", {cArr a}, sizeof {cArr a} / 8);\n") ""
  "#include <stdio.h>\n" ++
  "static int read_arr(uint64_t *a, size_t cap) {\n" ++
  "  size_t n; if (scanf(\"%zu\", &n) != 1 || n > cap) return 1;\n" ++
  "  for (size_t i = 0; i < n; i++) { unsigned long long w; if (scanf(\"%llx\", &w) != 1) return 1; a[i] = w; }\n" ++
  "  return 0;\n}\n" ++
  "static void print_arr(const char *s, const uint64_t *a, size_t n) {\n" ++
  "  printf(\"%s %zu\", s, n); for (size_t i = 0; i < n; i++) printf(\" %llx\", (unsigned long long)a[i]);\n" ++
  "  printf(\"\\n\");\n}\n" ++
  s!"int main(void) \{\n" ++ decl ++ rd ++ mark ++ s!"  {name}({args});\n" ++ pr ++ "  return 0;\n}\n"

/-- Input for the driver: each array as a count and hex words. -/
def driverInput (arrs : List (Array Word)) : String :=
  arrs.foldl (fun acc xs =>
    acc ++ toString xs.size ++ xs.foldl (fun s w => s ++ " " ++ String.ofList (Nat.toDigits 16 w.toNat)) "" ++ "\n") ""

/-- Sizes of the arrays a run touched, for `function`'s `tmp` list. -/
def sizesFromRun (σ : State) (skip : List Arr) : List (Arr × Nat) :=
  σ.mem.toList.filter (fun (a, _) => !skip.contains a) |>.map fun (a, xs) => (a, xs.size)

end CT.EmitC
