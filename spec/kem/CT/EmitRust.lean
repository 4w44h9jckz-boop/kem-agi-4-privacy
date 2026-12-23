import CT.EmitC
import CT.Infer
import CT.Logic

/-!
# Printing programs as Rust

`function` prints a program of the constant-time language as a Rust function, statement for
statement, as `CT.EmitC` does for C: words are `u64`, operations wrap as Lean's `UInt64` does,
shifts take their amount mod 64, division and remainder by zero give what Lean gives (`0` and
the dividend), each `for` evaluates its bounds once, and a `while` runs at most its fuel. The
printer is not verified. The emitted code is tested against the interpreter, against other
implementations and under valgrind (`spec/kem/rust/`); the Lean theorems cover the program, not
the compiled Rust.

Every load from a secret array and the result of every operation on a secret value pass
through the value barrier `vb` (see `prelude`), so the compiler cannot use what it could infer
about a secret value: for example that a mask is 0 or all ones, which would let it turn a
selection into a branch. A variable read has no barrier: what a variable holds came out of a
barrier, or is a constant or a public value, so its read tells the compiler nothing more. Which values are secret is given by a policy (`strict`): every value
the function computes from its parameters, so with the receiver's public key and the
ciphertext secret too. A value the policy makes public is the same for every input, such as a
loop counter, an index or a table of constants; it is printed without a barrier, so the compiler
can fold it into addresses and drop bounds checks. `KemCheck/EmitRust.lean` prints a function
this way only if `check` passes with that policy; otherwise nothing is printed. Values that a
`declassify` publishes stay public, as in `check`.

Parameter arrays are `[u64]` slices of a checked length, and temporary arrays are fixed-size
`[u64; n]` arrays on the stack, so their lengths are constants the compiler can compare an index
with. Both are indexed with Rust's bounds checks: an index outside an array stops the program
with a panic instead of reading or writing other memory. The checker has proved
every index public, so the check's branch depends only on public data. Indices are converted
with `ix`, which maps a value too large for `usize` to `usize::MAX`, so on 32-bit targets an
index cannot wrap into range.

A parameter array that no store of the function's body writes, that is one outside the body's
write set `Stmt.wa` (`CT/Logic.lean`), is a shared slice `&[u64]`; the others are `&mut [u64]`.
`run_arr_of_not_mem` and `exec_arr_of_not_mem` (`CT/Frame.lean`) prove that a run leaves an
array outside `Stmt.wa` as it was, and rustc rejects a printed function whose body writes a
shared slice, so the compiler checks the same property again on the printed code.

A `declassify` is the assignment followed by `declassified(&x)`, which tells valgrind's memcheck
that the value is published on purpose (feature `memcheck`) and does nothing otherwise.

A store of a select, `d[i] := b ^^^ (m &&& (a ^^^ b))` with `a` and `b` variables (`CT.select`,
as `CT.cmovArr` writes it), gets its two operands from loads printed with `vread`, a volatile
read: the compiler must read both cells, as the program does, whatever `m` is. In the build
without barriers (`kem_ct::plain`) rustc can tell that `m` is 0 or all ones, and from two plain
loads it made one load from the address of the cell that `m` picks (rustc 1.97 on x86-64). With
both reads kept, the select is on the two values. `vread` hides nothing about the value it reads,
so it is not a barrier, and the build without barriers has none.
-/

namespace CT.EmitRust

open CT.EmitC (ident vars dedup)

def rVar (x : Var) : String := ident "v" x
def rArr (a : Arr) : String := ident "a" a

def barrier (s : String) : String := s!"vb({s})"

/-- `s` through the barrier unless it is public. -/
def guard (pub : Bool) (s : String) : String := if pub then s else barrier s

/-- An operation: through the barrier unless it is public, and in parentheses if not, since
the barrier's call was what kept Rust's precedence from regrouping it. -/
def op (pub : Bool) (s : String) : String := if pub then s!"({s})" else barrier s

/-- The arrays a statement reads or writes. -/
def arrs : Stmt → List Arr
  | .load _ a _ => [a]
  | .store a _ _ => [a]
  | .seq s t => arrs s ++ arrs t
  | .ite _ s t => arrs s ++ arrs t
  | .loop _ _ _ b => arrs b
  | .whl _ _ b => arrs b
  | _ => []

/-- The variables `a` and `b` of a select `b ^^^ (m &&& (a ^^^ b))` (`CT.select`). -/
def selectOps : Exp → List Var
  | .bin .xor (.var b) (.bin .and _ (.bin .xor (.var a) (.var b'))) =>
    if b == b' then [a, b] else []
  | _ => []

/-- The variables a statement stores into an array through a select, as `CT.cmovArr` does. -/
def selected : Stmt → List Var
  | .store _ _ e => selectOps e
  | .seq s t => selected s ++ selected t
  | .ite _ s t => selected s ++ selected t
  | .loop _ _ _ b => selected b
  | .whl _ _ b => selected b
  | _ => []

/-- The policy for the barriers of a function with parameter arrays `params`: start with every
variable and every other array public, and let `CT.Infer.infer` drop whatever receives data from
a parameter, directly or not. The variables start at 0 and the other arrays empty in every run,
so if `check` passes with this policy (`ct_sound`), what stays public is the same for every
input, up to the values a `declassify` publishes. -/
def strict (s : Stmt) (params : List Arr) : Policy :=
  CT.Infer.infer ⟨dedup (vars s), (dedup (arrs s)).filter (!params.contains ·)⟩ s

/-- An expression. An operation is printed without a barrier if `p` makes all its operands
public; the other operations go through `vb`. Variable reads have none. -/
def exp (p : Policy) (e : Exp) : String :=
  match e with
  | .const w => s!"{w.toNat}u64"
  | .var x => rVar x
  | .un .not a => op (expPub p e) s!"!{exp p a}"
  | .un .neg a => op (expPub p e) s!"{exp p a}.wrapping_neg()"
  | .bin o a b =>
    let x := exp p a; let y := exp p b
    op (expPub p e) <| match o with
    | .add => s!"{x}.wrapping_add({y})"
    | .sub => s!"{x}.wrapping_sub({y})"
    | .mul => s!"{x}.wrapping_mul({y})"
    | .mulhi => s!"(({x} as u128 * {y} as u128) >> 64) as u64"
    | .and => s!"{x} & {y}"
    | .or => s!"{x} | {y}"
    | .xor => s!"{x} ^ {y}"
    | .shl => s!"{x} << ({y} & 63)"
    | .shr => s!"{x} >> ({y} & 63)"
    | .sar => s!"(({x} as i64) >> ({y} & 63)) as u64"
    | .div => s!"ct_div({x}, {y})"
    | .mod => s!"ct_mod({x}, {y})"

def pad (n : Nat) : String := "".pushn ' ' (2 * n)

section
-- `sel`: the variables of `selected`, whose loads are printed with `vread`
variable (sel : List Var)

def stmt (p : Policy) (d : Nat) : Stmt → String
  | .skip => ""
  | .assign x e => s!"{pad d}{rVar x} = {exp p e};\n"
  | .load x a i =>
    let r := s!"{rArr a}[ix({exp p i})]"
    s!"{pad d}{rVar x} = {guard (p.pa a) (if sel.contains x then s!"vread(&{r})" else r)};\n"
  | .store a i e => s!"{pad d}{rArr a}[ix({exp p i})] = {exp p e};\n"
  | .seq s t => stmt p d s ++ stmt p d t
  | .ite c s t =>
    s!"{pad d}if {exp p c} != 0 \{\n" ++ stmt p (d + 1) s ++ s!"{pad d}} else \{\n" ++
      stmt p (d + 1) t ++ s!"{pad d}}\n"
  | .loop i lo hi b =>
    s!"{pad d}\{\n" ++
    s!"{pad (d + 1)}let lo_{d}: u64 = {exp p lo};\n" ++
    s!"{pad (d + 1)}let hi_{d}: u64 = {exp p hi};\n" ++
    s!"{pad (d + 1)}let n_{d}: u64 = if hi_{d} > lo_{d} \{ hi_{d} - lo_{d} } else \{ 0 };\n" ++
    s!"{pad (d + 1)}for k_{d} in 0..n_{d} \{\n" ++
    s!"{pad (d + 2)}{rVar i} = lo_{d}.wrapping_add(k_{d});\n" ++ stmt p (d + 2) b ++
    s!"{pad (d + 1)}}\n{pad d}}\n"
  | .whl c fuel b =>
    s!"{pad d}for _ in 0..{fuel}u64 \{\n" ++
    s!"{pad (d + 1)}if {exp p c} == 0 \{\n{pad (d + 2)}break;\n{pad (d + 1)}}\n" ++
    stmt p (d + 1) b ++ s!"{pad d}}\n"
  | .declassify x e => s!"{pad d}{rVar x} = {exp p e};\n{pad d}declassified(&{rVar x});\n"

end

/-- Helpers the functions use, for the top of the generated file. -/
def prelude : String :=
  "// Generated by `lake exe emit-rust` from the programs in spec/kem. Do not edit.\n" ++
  "#![allow(unused_assignments, unused_variables, unused_mut, unused_parens, unused_imports)]\n" ++
  "#![allow(non_snake_case)]\n" ++
  "#![allow(clippy::all)]\n" ++
  "use crate::ct::{ct_div, ct_mod, declassified, ix, vb, vread, wipe};\n\n"

/-- The type of parameter array `a`: `&[u64]` if no store of `s` writes it (`a ∉ s.wa`, so
`run_arr_of_not_mem` applies), else `&mut [u64]`. -/
def paramType (s : Stmt) (a : Arr) : String :=
  if s.wa.contains a then "&mut [u64]" else "&[u64]"

/-- A Rust function `pub(crate) fn name(io₁: &[u64], io₂: &mut [u64], ...)`, returning the final
value of `ret` if given. `io` arrays are parameters and must have the sizes given (checked on
entry); each is `&[u64]` if the body never writes it and `&mut [u64]` otherwise (`paramType`);
`tmp` arrays are fixed-size arrays on the stack, zeroed on entry (the interpreter starts from an
empty state) and overwritten with zeros before return. Barriers go on what `p` leaves secret; the
default, no variable or array public, puts one on every variable read and every operation. -/
def function (name : String) (s : Stmt) (io tmp : List (Arr × Nat)) (ret : Option Var := none)
    (p : Policy := ⟨[], []⟩) : String :=
  let params := ", ".intercalate (io.map fun (a, _) => s!"{rArr a}: {paramType s a}")
  let checks := io.foldl (fun acc (a, n) =>
    acc ++ s!"  assert_eq!({rArr a}.len(), {max n 1});\n") ""
  let decls := (dedup (vars s)).foldl (fun acc x => acc ++ s!"  let mut {rVar x}: u64 = 0;\n") ""
  let tmps := tmp.foldl (fun acc (a, n) =>
    acc ++ s!"  let mut {rArr a}: [u64; {max n 1}] = [0u64; {max n 1}];\n") ""
  let wipes := tmp.foldl (fun acc (a, _) => acc ++ s!"  wipe(&mut {rArr a});\n") ""
  let (sig, tail) := match ret with
    | some x => (" -> u64", s!"  {rVar x}\n")
    | none => ("", "")
  s!"pub(crate) fn {name}({params}){sig} \{\n" ++ checks ++ decls ++ tmps ++
    stmt (selected s) p 1 s ++ wipes ++ tail ++ "}\n"

end CT.EmitRust
