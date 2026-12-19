import Wasm.Syntax

/-!
# Validation (Section 3)

A checker for the subset, returning `Except String Unit`; the error messages are those of the
specification's reference interpreter, which the test suite's `assert_invalid` commands name.

Instruction sequences are typed with the algorithm of the specification's appendix
("Validation Algorithm"), on the tree of instructions instead of a flat stream: each block body
is checked on an operand stack of its own (block types have no parameters in the subset), whose
entries are value types or `none`, the unknown type of the operands that unreachable code may
pop (stack polymorphism after `unreachable`, `br` and `return`). At the end of a block body the
stack must hold exactly the block's results.

Besides the operand types, the checker checks: local, function, type and label indices;
memory instructions only with a memory; alignments not above the natural alignment
(`2 ^ align ≤ width / 8`) and offsets below `2 ^ 32` (Section 3.3.7); `select` with a type only
with one type; at most one memory, with valid limits (at most `2 ^ 16` pages, minimum not above
maximum, Section 3.2.4); export names unique and export indices in range (Section 3.4.10).
-/

namespace Wasm

/-- What instructions are checked against (Section 3.1.1, "Contexts"): the module's function
types and memory, the function's locals and results, and the types of the labels around the
instruction, innermost first. -/
structure Ctx where
  funcs : Array FuncType
  hasMem : Bool
  locals : Array ValType
  labels : List (List ValType)
  ret : List ValType

namespace Valid

/-- The operand stack of the current block: the types, top first (`none` is unknown), and
whether the rest of the block is unreachable. -/
structure Frame where
  vals : List (Option ValType)
  unreachable : Bool

abbrev M := Except String

def pop (fr : Frame) : M (Option ValType × Frame) :=
  match fr.vals with
  | v :: vs => pure (v, { fr with vals := vs })
  | [] => if fr.unreachable then pure (none, fr) else throw "type mismatch"

def popExpect (fr : Frame) (t : ValType) : M Frame := do
  let (v, fr) ← pop fr
  match v with
  | none => pure fr
  | some t' => if t' = t then pure fr else throw "type mismatch"

/-- Pop the types `ts`, the last one first. -/
def popVals (fr : Frame) (ts : List ValType) : M Frame :=
  ts.foldr (fun t acc => do popExpect (← acc) t) (pure fr)

def push (fr : Frame) (t : ValType) : Frame := { fr with vals := some t :: fr.vals }

def pushVals (fr : Frame) (ts : List ValType) : Frame := ts.foldl push fr

def unreachable (_ : Frame) : Frame := ⟨[], true⟩

def BlockType.results : BlockType → List ValType
  | .none => []
  | .val t => [t]

/-- The end of a block: the stack must be exactly the results. -/
def checkEnd (fr : Frame) (results : List ValType) : M Unit := do
  let fr ← popVals fr results
  unless fr.vals.isEmpty do throw "type mismatch"

/-- A memory access of `w` bytes with alignment exponent `ma.align` and offset `ma.offset`. -/
def checkMem (C : Ctx) (ma : MemArg) (w : Nat) : M Unit := do
  unless C.hasMem do throw "unknown memory 0"
  unless 2 ^ ma.align ≤ w do throw "alignment must not be larger than natural"
  unless ma.offset < 2 ^ 32 do throw "offset out of range"

def load (C : Ctx) (fr : Frame) (ma : MemArg) (w : Nat) (t : ValType) : M Frame := do
  checkMem C ma w
  return push (← popExpect fr .i32) t

def store (C : Ctx) (fr : Frame) (ma : MemArg) (w : Nat) (t : ValType) : M Frame := do
  checkMem C ma w
  popExpect (← popExpect fr t) .i32

def unop (fr : Frame) (t r : ValType) : M Frame := return push (← popExpect fr t) r

def binop (fr : Frame) (t r : ValType) : M Frame := do
  return push (← popExpect (← popExpect fr t) t) r

def local? (C : Ctx) (i : Nat) : M ValType :=
  match C.locals[i]? with
  | some t => pure t
  | none => throw s!"unknown local {i}"

def label? (C : Ctx) (l : Nat) : M (List ValType) :=
  match C.labels[l]? with
  | some ts => pure ts
  | none => throw s!"unknown label {l}"

mutual

/-- The type of one instruction, on the stack of the current block (Section 3.3). -/
def checkInstr (C : Ctx) : Instr → Frame → M Frame
  | .unreachable, fr => pure (unreachable fr)
  | .nop, fr => pure fr
  | .drop, fr => do let (_, fr) ← pop fr; pure fr
  | .select, fr => do
    let fr ← popExpect fr .i32
    let (t₁, fr) ← pop fr
    let (t₂, fr) ← pop fr
    match t₁, t₂ with
    | some a, some b => if a = b then pure (push fr a) else throw "type mismatch"
    | some a, none => pure (push fr a)
    | none, some b => pure (push fr b)
    | none, none => pure { fr with vals := none :: fr.vals }
  | .select_t ts, fr => do
    match ts with
    | [t] => do
      let fr ← popExpect fr .i32
      let fr ← popExpect fr t
      let fr ← popExpect fr t
      pure (push fr t)
    | _ => throw "invalid result arity"
  | .block bt body, fr => do
    checkBody C (BlockType.results bt :: C.labels) body (BlockType.results bt)
    pure (pushVals fr (BlockType.results bt))
  | .loop bt body, fr => do
    checkBody C ([] :: C.labels) body (BlockType.results bt)
    pure (pushVals fr (BlockType.results bt))
  | .if_ bt thn els, fr => do
    let fr ← popExpect fr .i32
    checkBody C (BlockType.results bt :: C.labels) thn (BlockType.results bt)
    checkBody C (BlockType.results bt :: C.labels) els (BlockType.results bt)
    pure (pushVals fr (BlockType.results bt))
  | .br l, fr => do
    let ts ← label? C l
    let _ ← popVals fr ts
    pure (unreachable fr)
  | .br_if l, fr => do
    let ts ← label? C l
    let fr ← popExpect fr .i32
    let fr ← popVals fr ts
    pure (pushVals fr ts)
  | .br_table ls ln, fr => do
    let fr ← popExpect fr .i32
    let tn ← label? C ln
    for l in ls do
      let tl ← label? C l
      unless tl.length = tn.length do throw "type mismatch"
      let _ ← popVals fr tl
    let _ ← popVals fr tn
    pure (unreachable fr)
  | .return_, fr => do
    let _ ← popVals fr C.ret
    pure (unreachable fr)
  | .call f, fr => do
    match C.funcs[f]? with
    | some ft => pure (pushVals (← popVals fr ft.params) ft.results)
    | none => throw s!"unknown function {f}"
  | .local_get i, fr => do pure (push fr (← local? C i))
  | .local_set i, fr => do popExpect fr (← local? C i)
  | .local_tee i, fr => do
    let t ← local? C i
    pure (push (← popExpect fr t) t)
  | .i32_load ma, fr => load C fr ma 4 .i32
  | .i64_load ma, fr => load C fr ma 8 .i64
  | .i64_load8_u ma, fr => load C fr ma 1 .i64
  | .i64_load32_u ma, fr => load C fr ma 4 .i64
  | .i32_store ma, fr => store C fr ma 4 .i32
  | .i64_store ma, fr => store C fr ma 8 .i64
  | .i64_store8 ma, fr => store C fr ma 1 .i64
  | .i64_store32 ma, fr => store C fr ma 4 .i64
  | .memory_size, fr => do
    unless C.hasMem do throw "unknown memory 0"
    pure (push fr .i32)
  | .i32_load8_s ma, fr => load C fr ma 1 .i32
  | .i32_load8_u ma, fr => load C fr ma 1 .i32
  | .i32_load16_s ma, fr => load C fr ma 2 .i32
  | .i32_load16_u ma, fr => load C fr ma 2 .i32
  | .i64_load8_s ma, fr => load C fr ma 1 .i64
  | .i64_load16_s ma, fr => load C fr ma 2 .i64
  | .i64_load16_u ma, fr => load C fr ma 2 .i64
  | .i64_load32_s ma, fr => load C fr ma 4 .i64
  | .i32_store8 ma, fr => store C fr ma 1 .i32
  | .i32_store16 ma, fr => store C fr ma 2 .i32
  | .i64_store16 ma, fr => store C fr ma 2 .i64
  | .memory_grow, fr => do
    unless C.hasMem do throw "unknown memory 0"
    unop fr .i32 .i32
  | .i32_const _, fr => pure (push fr .i32)
  | .i64_const _, fr => pure (push fr .i64)
  | .iun t _, fr => unop fr t t
  | .ibin t _, fr => binop fr t t
  | .ieqz t, fr => unop fr t .i32
  | .irel t _, fr => binop fr t .i32
  | .i32_wrap_i64, fr => unop fr .i64 .i32
  | .i64_extend_i32_u, fr => unop fr .i32 .i64
  | .i64_extend_i32_s, fr => unop fr .i32 .i64
  | .i32_extend8_s, fr => unop fr .i32 .i32
  | .i32_extend16_s, fr => unop fr .i32 .i32
  | .i64_extend8_s, fr => unop fr .i64 .i64
  | .i64_extend16_s, fr => unop fr .i64 .i64
  | .i64_extend32_s, fr => unop fr .i64 .i64

/-- A sequence of instructions. -/
def checkSeq (C : Ctx) : List Instr → Frame → M Frame
  | [], fr => pure fr
  | i :: is, fr => do checkSeq C is (← checkInstr C i fr)

/-- A block body, with the labels `labels`, that must end with the types `results`. -/
def checkBody (C : Ctx) (labels : List (List ValType)) (body : List Instr)
    (results : List ValType) : M Unit := do
  let fr ← checkSeq { C with labels := labels } body ⟨[], false⟩
  checkEnd fr results

end

end Valid

open Valid in
/-- A function (Section 3.4.1): its type index, and its body against its type, with the
parameters and the declared locals as locals and the results as the label and the return type. -/
def checkFunc (types : List FuncType) (funcs : Array FuncType) (hasMem : Bool) (f : Func) :
    Except String Unit := do
  let some ft := types[f.type]? | throw s!"unknown type {f.type}"
  let C : Ctx := { funcs, hasMem, locals := (ft.params ++ f.locals).toArray, labels := [],
                   ret := ft.results }
  checkBody C [ft.results] f.body ft.results

/-- Limits of a memory type (Section 3.2.4): at most `2 ^ 16` pages, minimum not above maximum. -/
def checkLimits (lim : Limits) : Except String Unit := do
  unless lim.min ≤ 65536 do throw "memory size must be at most 65536 pages (4GiB)"
  match lim.max with
  | some mx =>
    unless mx ≤ 65536 do throw "memory size must be at most 65536 pages (4GiB)"
    unless lim.min ≤ mx do throw "size minimum must not be greater than maximum"
  | none => pure ()

/-- The names of a list are pairwise distinct. -/
def namesUnique : List String → Bool
  | [] => true
  | n :: ns => !ns.contains n && namesUnique ns

/-- A module (Section 3.4.10). -/
def checkModule (M : Module) : Except String Unit := do
  let funcTypes ← M.funcs.toArray.mapM fun f =>
    match M.types[f.type]? with
    | some ft => pure ft
    | none => throw s!"unknown type {f.type}"
  if M.mems.length > 1 then throw "multiple memories"
  for lim in M.mems do checkLimits lim
  for f in M.funcs do checkFunc M.types funcTypes (!M.mems.isEmpty) f
  for e in M.exports do
    match e.desc with
    | .func i => unless i < M.funcs.length do throw s!"unknown function {i}"
    | .mem i => unless i < M.mems.length do throw s!"unknown memory {i}"
  unless namesUnique (M.exports.map (·.name)) do throw "duplicate export name"

end Wasm
