import Std.Data.HashMap

/-!
# A small imperative language with leakage

Programs work on 64-bit words held in named scalar variables and named arrays. Running a
program with `exec` returns the final state and a *leakage trace*: what an attacker who sees
the control flow, the memory addresses touched and the operands of variable-time instructions
learns. This is the usual "constant-time" leakage model (branches, addresses, variable-time
operands); which operations count as variable-time is a parameter, `LeakModel`.

`run` is the same semantics without the trace, for running programs on test vectors;
`run_eq` proves the two agree on the final state.
-/

namespace CT

abbrev Word := UInt64
abbrev Var := String
abbrev Arr := String

inductive BinOp where
  | add | sub | mul | mulhi | and | or | xor | shl | shr | sar | div | mod
  deriving DecidableEq, Repr, Inhabited

inductive UnOp where
  | not | neg
  deriving DecidableEq, Repr, Inhabited

/-- Arithmetic shift right, by `b mod 64`. -/
def sarW (a b : Word) : Word := UInt64.ofBitVec (a.toBitVec.sshiftRight (b.toNat % 64))

/-- What each operation computes. Shifts take their amount mod 64, as `UInt64` does, and
division by zero gives zero, as in Lean. -/
def BinOp.apply : BinOp → Word → Word → Word
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .mulhi, a, b => ((a.toNat * b.toNat) / 2 ^ 64).toUInt64
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shl, a, b => a <<< b
  | .shr, a, b => a >>> b
  | .sar, a, b => sarW a b
  | .div, a, b => a / b
  | .mod, a, b => a % b

def UnOp.apply : UnOp → Word → Word
  | .not, a => ~~~a
  | .neg, a => 0 - a

/-- Which operations take time that depends on their operands. -/
structure LeakModel where
  leaks : BinOp → Bool

/-- The default: division and remainder are variable-time (as on most CPUs, the cause of
KyberSlash); multiplication and shifts are not. That is the usual assumption for current x86-64
and 64-bit Arm cores; it is an assumption about the target, not something checked here. -/
def LeakModel.std : LeakModel := ⟨fun | .div => true | .mod => true | _ => false⟩

/-- A stricter model for cores whose multiplier exits early (for example ARM Cortex-M3). -/
def LeakModel.mulVar : LeakModel :=
  ⟨fun | .div => true | .mod => true | .mul => true | .mulhi => true | _ => false⟩

inductive Exp where
  | const (w : Word)
  | var (x : Var)
  | bin (op : BinOp) (a b : Exp)
  | un (op : UnOp) (a : Exp)
  deriving Repr, Inhabited

inductive Stmt where
  | skip
  | assign (x : Var) (e : Exp)
  /-- `x := a[i]` -/
  | load (x : Var) (a : Arr) (i : Exp)
  /-- `a[i] := e` -/
  | store (a : Arr) (i : Exp) (e : Exp)
  | seq (s t : Stmt)
  /-- branch on `c ≠ 0` -/
  | ite (c : Exp) (s t : Stmt)
  /-- `for i in [lo, hi)`: bounds evaluated once; `i` is set to `lo + k` at the start of
  iteration `k`, whatever the body does to it. -/
  | loop (i : Var) (lo hi : Exp) (body : Stmt)
  /-- `while c ≠ 0`, at most `fuel` iterations. -/
  | whl (c : Exp) (fuel : Nat) (body : Stmt)
  /-- `x := e`, publishing the value of `e` on the trace. -/
  | declassify (x : Var) (e : Exp)
  deriving Repr, Inhabited

inductive Obs where
  | branch (b : Bool)
  | addr (a : Arr) (i : Word)
  | bounds (lo hi : Word)
  | op (o : BinOp) (x y : Word)
  | declass (v : Word)
  deriving DecidableEq, Repr

structure State where
  vars : Std.HashMap Var Word := {}
  mem : Std.HashMap Arr (Array Word) := {}

instance : Inhabited State := ⟨{}⟩

namespace State

def get (σ : State) (x : Var) : Word := σ.vars.getD x 0
def set (σ : State) (x : Var) (v : Word) : State := { σ with vars := σ.vars.insert x v }
def arr (σ : State) (a : Arr) : Array Word := σ.mem.getD a #[]
def load (σ : State) (a : Arr) (i : Word) : Word := (σ.arr a).getD i.toNat 0

/-- Write `v` at index `i`, padding with zeros if the array is shorter. -/
def setGrow (xs : Array Word) (i : Nat) (v : Word) : Array Word :=
  if h : i < xs.size then xs.set i v h else (xs ++ Array.replicate (i - xs.size) 0).push v

/-- The array is taken out of the map before it is written, so that the write happens in
place when nothing else holds it. -/
def store (σ : State) (a : Arr) (i : Word) (v : Word) : State :=
  let xs := σ.arr a
  { σ with mem := (σ.mem.erase a).insert a (setGrow xs i.toNat v) }

/-- Put an array in place (for inputs). -/
def setArr (σ : State) (a : Arr) (xs : Array Word) : State := { σ with mem := σ.mem.insert a xs }

theorem get_set (σ : State) (x y : Var) (v : Word) :
    (σ.set x v).get y = if x = y then v else σ.get y := by
  simp [get, set, Std.HashMap.getD_insert]

theorem arr_set (σ : State) (x : Var) (v : Word) (a : Arr) : (σ.set x v).arr a = σ.arr a := rfl

theorem get_store (σ : State) (a : Arr) (i v : Word) (y : Var) : (σ.store a i v).get y = σ.get y := rfl

theorem arr_store (σ : State) (a b : Arr) (i v : Word) :
    (σ.store a i v).arr b = if a = b then setGrow (σ.arr a) i.toNat v else σ.arr b := by
  simp only [arr, store, Std.HashMap.getD_insert, Std.HashMap.getD_erase, beq_iff_eq]
  split <;> simp_all

end State

/-! ## Semantics with leakage -/

def evalE (lk : LeakModel) (σ : State) : Exp → Word × List Obs
  | .const w => (w, [])
  | .var x => (σ.get x, [])
  | .bin op a b =>
    let ra := evalE lk σ a
    let rb := evalE lk σ b
    (op.apply ra.1 rb.1, ra.2 ++ rb.2 ++ (if lk.leaks op then [.op op ra.1 rb.1] else []))
  | .un op a =>
    let ra := evalE lk σ a
    (op.apply ra.1, ra.2)

/-- Number of iterations of `for i in [lo, hi)`. -/
def iters (lo hi : Word) : Nat := hi.toNat - lo.toNat

def execLoop (f : State → State × List Obs) (i : Var) (lo : Word) :
    Nat → Nat → State → State × List Obs
  | 0, _, σ => (σ, [])
  | n + 1, k, σ =>
    let r := f (σ.set i (lo + k.toUInt64))
    let r' := execLoop f i lo n (k + 1) r.1
    (r'.1, r.2 ++ r'.2)

def execWhile (lk : LeakModel) (c : Exp) (f : State → State × List Obs) :
    Nat → State → State × List Obs
  | 0, σ => (σ, [])
  | n + 1, σ =>
    let rc := evalE lk σ c
    if rc.1 ≠ 0 then
      let r := f σ
      let r' := execWhile lk c f n r.1
      (r'.1, rc.2 ++ .branch true :: (r.2 ++ r'.2))
    else (σ, rc.2 ++ [.branch false])

def exec (lk : LeakModel) : Stmt → State → State × List Obs
  | .skip, σ => (σ, [])
  | .assign x e, σ =>
    let r := evalE lk σ e
    (σ.set x r.1, r.2)
  | .load x a i, σ =>
    let r := evalE lk σ i
    (σ.set x (σ.load a r.1), r.2 ++ [.addr a r.1])
  | .store a i e, σ =>
    let ri := evalE lk σ i
    let re := evalE lk σ e
    (σ.store a ri.1 re.1, ri.2 ++ re.2 ++ [.addr a ri.1])
  | .seq s t, σ =>
    let r := exec lk s σ
    let r' := exec lk t r.1
    (r'.1, r.2 ++ r'.2)
  | .ite c s t, σ =>
    let rc := evalE lk σ c
    if rc.1 ≠ 0 then
      let r := exec lk s σ
      (r.1, rc.2 ++ .branch true :: r.2)
    else
      let r := exec lk t σ
      (r.1, rc.2 ++ .branch false :: r.2)
  | .loop i lo hi b, σ =>
    let rl := evalE lk σ lo
    let rh := evalE lk σ hi
    let r := execLoop (exec lk b) i rl.1 (iters rl.1 rh.1) 0 σ
    (r.1, rl.2 ++ rh.2 ++ .bounds rl.1 rh.1 :: r.2)
  | .whl c fuel b, σ => execWhile lk c (exec lk b) fuel σ
  | .declassify x e, σ =>
    let r := evalE lk σ e
    (σ.set x r.1, r.2 ++ [.declass r.1])

/-! ## The same semantics without the trace, for running programs -/

def eval (σ : State) : Exp → Word
  | .const w => w
  | .var x => σ.get x
  | .bin op a b => op.apply (eval σ a) (eval σ b)
  | .un op a => op.apply (eval σ a)

def runLoop (f : State → State) (i : Var) (lo : Word) : Nat → Nat → State → State
  | 0, _, σ => σ
  | n + 1, k, σ => runLoop f i lo n (k + 1) (f (σ.set i (lo + k.toUInt64)))

def runWhile (c : Exp) (f : State → State) : Nat → State → State
  | 0, σ => σ
  | n + 1, σ => if eval σ c ≠ 0 then runWhile c f n (f σ) else σ

def run : Stmt → State → State
  | .skip, σ => σ
  | .assign x e, σ => σ.set x (eval σ e)
  | .load x a i, σ => σ.set x (σ.load a (eval σ i))
  | .store a i e, σ => σ.store a (eval σ i) (eval σ e)
  | .seq s t, σ => run t (run s σ)
  | .ite c s t, σ => if eval σ c ≠ 0 then run s σ else run t σ
  | .loop i lo hi b, σ => runLoop (run b) i (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ
  | .whl c fuel b, σ => runWhile c (run b) fuel σ
  | .declassify x e, σ => σ.set x (eval σ e)

theorem evalE_fst (lk : LeakModel) (σ : State) (e : Exp) : (evalE lk σ e).1 = eval σ e := by
  induction e with
  | const => rfl
  | var => rfl
  | bin op a b iha ihb => simp [evalE, eval, iha, ihb]
  | un op a ih => simp [evalE, eval, ih]

theorem execLoop_fst (f : State → State × List Obs) (g : State → State)
    (hfg : ∀ σ, (f σ).1 = g σ) (i : Var) (lo : Word) :
    ∀ n k σ, (execLoop f i lo n k σ).1 = runLoop g i lo n k σ := by
  intro n
  induction n with
  | zero => intro k σ; rfl
  | succ n ih => intro k σ; simp [execLoop, runLoop, ih, hfg]

theorem execWhile_fst (lk : LeakModel) (c : Exp) (f : State → State × List Obs) (g : State → State)
    (hfg : ∀ σ, (f σ).1 = g σ) : ∀ n σ, (execWhile lk c f n σ).1 = runWhile c g n σ := by
  intro n
  induction n with
  | zero => intro σ; rfl
  | succ n ih =>
    intro σ
    simp only [execWhile, runWhile, evalE_fst]
    split <;> simp [ih, hfg]

/-- `run` computes the final state of `exec`. -/
theorem run_eq (lk : LeakModel) (s : Stmt) (σ : State) : (exec lk s σ).1 = run s σ := by
  induction s generalizing σ with
  | skip => rfl
  | assign x e => simp [exec, run, evalE_fst]
  | load x a i => simp [exec, run, evalE_fst]
  | store a i e => simp [exec, run, evalE_fst]
  | seq s t ihs iht => simp [exec, run, ihs, iht]
  | ite c s t ihs iht =>
    simp only [exec, run, evalE_fst]
    split <;> simp [ihs, iht]
  | loop i lo hi b ih =>
    simp only [exec, run, evalE_fst]
    exact execLoop_fst _ _ ih _ _ _ _ _
  | whl c fuel b ih =>
    simp only [exec, run]
    exact execWhile_fst _ _ _ _ ih _ _
  | declassify x e => simp [exec, run, evalE_fst]

/-! ## Writing programs -/

instance {n : Nat} : OfNat Exp n := ⟨.const (OfNat.ofNat n)⟩
instance : Coe Word Exp := ⟨.const⟩
/-- A variable. -/
def v (x : Var) : Exp := .var x
instance : Add Exp := ⟨.bin .add⟩
instance : Sub Exp := ⟨.bin .sub⟩
instance : Mul Exp := ⟨.bin .mul⟩
instance : Div Exp := ⟨.bin .div⟩
instance : Mod Exp := ⟨.bin .mod⟩
instance : AndOp Exp := ⟨.bin .and⟩
instance : OrOp Exp := ⟨.bin .or⟩
instance : XorOp Exp := ⟨.bin .xor⟩
instance : ShiftLeft Exp := ⟨.bin .shl⟩
instance : ShiftRight Exp := ⟨.bin .shr⟩
instance : Complement Exp := ⟨.un .not⟩
instance : Neg Exp := ⟨.un .neg⟩
def sar (a b : Exp) : Exp := .bin .sar a b
def mulhi (a b : Exp) : Exp := .bin .mulhi a b

namespace Exp
@[simp] theorem ofNat_def (n : Nat) : (OfNat.ofNat n : Exp) = .const (OfNat.ofNat n) := rfl
@[simp] theorem add_def (a b : Exp) : a + b = .bin .add a b := rfl
@[simp] theorem sub_def (a b : Exp) : a - b = .bin .sub a b := rfl
@[simp] theorem mul_def (a b : Exp) : a * b = .bin .mul a b := rfl
@[simp] theorem div_def (a b : Exp) : a / b = .bin .div a b := rfl
@[simp] theorem mod_def (a b : Exp) : a % b = .bin .mod a b := rfl
@[simp] theorem and_def (a b : Exp) : a &&& b = .bin .and a b := rfl
@[simp] theorem or_def (a b : Exp) : a ||| b = .bin .or a b := rfl
@[simp] theorem xor_def (a b : Exp) : a ^^^ b = .bin .xor a b := rfl
@[simp] theorem shl_def (a b : Exp) : a <<< b = .bin .shl a b := rfl
@[simp] theorem shr_def (a b : Exp) : a >>> b = .bin .shr a b := rfl
@[simp] theorem not_def (a : Exp) : ~~~a = .un .not a := rfl
@[simp] theorem neg_def (a : Exp) : -a = .un .neg a := rfl
end Exp
@[simp] theorem v_def (x : Var) : v x = .var x := rfl

/-- Run statements in order. -/
def block : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (block ss)

infix:40 " ::= " => Stmt.assign
/-- `x := a[i]` -/
def ld (x : Var) (a : Arr) (i : Exp) : Stmt := .load x a i
/-- `a[i] := e` -/
def st (a : Arr) (i : Exp) (e : Exp) : Stmt := .store a i e
/-- `for i in [lo, hi) do body` -/
def forR (i : Var) (lo hi : Exp) (body : Stmt) : Stmt := .loop i lo hi body
/-- Branch on a public condition. -/
def ifNZ (c : Exp) (s t : Stmt) : Stmt := .ite c s t

/-! ## Running on inputs -/

def State.ofInputs (vars : List (Var × Word)) (arrs : List (Arr × Array Word)) : State :=
  let σ := vars.foldl (fun σ (x, w) => σ.set x w) {}
  arrs.foldl (fun σ (a, xs) => σ.setArr a xs) σ

/-- The first `n` cells of array `a`, zero-padded. -/
def State.take (σ : State) (a : Arr) (n : Nat) : Array Word :=
  (Array.range n).map fun i => (σ.arr a).getD i 0

end CT
