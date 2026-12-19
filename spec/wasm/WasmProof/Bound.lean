import WasmProof.Defs
import WasmProof.Layout

/-!
# Every store within capacity, by an interval analysis

`fits L s σ` (`Defs.lean`) says that every store of the run of `s` from `σ` lands below its
array's capacity in the layout `L`, which is when the module `emit-wasm` builds returns
(`emit_correct`). `storesFit s caps` is a check that `decide +kernel` runs on one program, and
`fits_of_storesFit` says that when it passes, `fits (layout s caps) s σ` holds for every state
`σ`, so on every input.

The check is an interval analysis. It follows the variables whose values can reach a store
index, a loop bound or a condition (`relevant`) and keeps, for each, an interval that holds its
value (`Env`, a binary tree of intervals). Each store's index must have an interval below its
array's capacity. A condition narrows the intervals in the branch it guards when it has one of
the forms the CT library builds (`refine`): `ltBit (v x) K`, `a &&& b`, `1 - e` for a bit `e`,
or a variable. A branch that cannot be taken is skipped. Loops come in three kinds.

- A loop with constant bounds and at most 64 iterations, whose variable bounds an inner loop, is
  followed iteration by iteration (`unroll`).
- A loop whose body reads a followed variable before it writes it is followed by joining rounds
  until the intervals stop growing, or through all of its iterations when it has at most 64
  (`kleene`). A while loop is followed the same way.
- In any other loop, the variables the body writes may hold any word (`havoc`). This is sound
  because a run changes no other variable (`run_get`).

`Ctx.step_sound` relates the analysis to `CT.run`. When the analysis of `s` from `E` passes and
`σ` lies in `E` (`Ctx.Holds`), every store of the run of `s` from `σ` fits, and the final state
lies in the environment the analysis ends with.

Names are compared through `key`, a number for each name, since the kernel compares numbers much
faster than strings.
-/

namespace WasmProof.Bound

open CT WasmEmit

/-! ## Intervals of words -/

/-- `2 ^ 64`. -/
abbrev wordMod : Nat := 18446744073709551616

/-- The words `w` with `lo ≤ w.toNat ≤ hi`. -/
structure Itv where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Itv

/-- Every word. -/
def top : Itv := ⟨0, 18446744073709551615⟩

def Mem (I : Itv) (w : Word) : Prop := I.lo ≤ w.toNat ∧ w.toNat ≤ I.hi

def join (I J : Itv) : Itv := ⟨min I.lo J.lo, max I.hi J.hi⟩

/-- `I ⊆ J`. -/
def le (I J : Itv) : Bool := decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)

end Itv

/-- `2 ^ j - 1` for the least `j` (from `j`, at most `fuel` steps) with `h < 2 ^ j`, else
`2 ^ 64 - 1`. -/
def onesAbove (h : Nat) : Nat → Nat → Nat
  | _, 0 => 18446744073709551615
  | j, f + 1 => if h < 2 ^ j then 2 ^ j - 1 else onesAbove h (j + 1) f

/-- A bound on `op` applied to words in `a` and `b`. -/
def binI : BinOp → Itv → Itv → Itv
  | .add, a, b => if a.hi + b.hi < wordMod then ⟨a.lo + b.lo, a.hi + b.hi⟩ else .top
  | .sub, a, b => if b.hi ≤ a.lo then ⟨a.lo - b.hi, a.hi - b.lo⟩ else .top
  | .mul, a, b => if a.hi * b.hi < wordMod then ⟨a.lo * b.lo, a.hi * b.hi⟩ else .top
  | .mulhi, a, b => ⟨0, min (a.hi * b.hi / wordMod) 18446744073709551615⟩
  | .and, a, b => ⟨0, min a.hi b.hi⟩
  | .or, a, b => ⟨0, onesAbove (max a.hi b.hi) 0 64⟩
  | .xor, a, b => ⟨0, onesAbove (max a.hi b.hi) 0 64⟩
  | .shl, a, b =>
    if b.hi < 64 ∧ a.hi * 2 ^ b.hi < wordMod then ⟨a.lo * 2 ^ b.lo, a.hi * 2 ^ b.hi⟩ else .top
  | .shr, a, b => if b.hi < 64 then ⟨a.lo / 2 ^ b.hi, a.hi / 2 ^ b.lo⟩ else ⟨0, a.hi⟩
  | .sar, _, _ => .top
  | .div, a, _ => ⟨0, a.hi⟩
  | .mod, a, b => if 0 < b.lo then ⟨0, min a.hi (b.hi - 1)⟩ else ⟨0, a.hi⟩

def unI : UnOp → Itv → Itv
  | .not, a => if a.hi < wordMod then ⟨wordMod - 1 - a.hi, wordMod - 1 - a.lo⟩ else .top
  | .neg, a => if a.hi = 0 then ⟨0, 0⟩ else .top

/-! ## Environments

An environment maps slot `p < 2 ^ d` to an interval, as a binary tree that branches on the
bits of `p` from the lowest; a leaf above depth `d` stands for all the slots below it. -/

inductive Env where
  | leaf (I : Itv)
  | node (l r : Env)
  deriving DecidableEq, Repr, Inhabited

namespace Env

def get : Env → Nat → Itv
  | leaf I, _ => I
  | node l r, p => if p % 2 = 0 then get l (p / 2) else get r (p / 2)

/-- Set slot `p` (below `2 ^ d`) to `J`. -/
def set : Nat → Env → Nat → Itv → Env
  | 0, _, _, J => leaf J
  | d + 1, leaf I, p, J =>
    if p % 2 = 0 then node (set d (leaf I) (p / 2) J) (leaf I)
    else node (leaf I) (set d (leaf I) (p / 2) J)
  | d + 1, node l r, p, J =>
    if p % 2 = 0 then node (set d l (p / 2) J) r else node l (set d r (p / 2) J)

/-- The leaf `I` joined with each slot of `e`. -/
def joinLeaf (I : Itv) : Env → Env
  | leaf J => leaf (I.join J)
  | node l r => node (joinLeaf I l) (joinLeaf I r)

def join : Env → Env → Env
  | leaf I, f => joinLeaf I f
  | node l r, f =>
    match f with
    | leaf J => node (join l (leaf J)) (join r (leaf J))
    | node l' r' => node (join l l') (join r r')

/-- The leaf `I` within every slot of `f`. -/
def leLeaf (I : Itv) : Env → Bool
  | leaf J => I.le J
  | node l r => leLeaf I l && leLeaf I r

/-- Every slot of `e` within the same slot of `f`. -/
def le : Env → Env → Bool
  | leaf I, f => leLeaf I f
  | node l r, f =>
    match f with
    | leaf J => le l (leaf J) && le r (leaf J)
    | node l' r' => le l l' && le r r'

end Env

/-! ## Slots of variables -/

/-- Bytes as one number, in base 257 with digits 1 to 256, so that different byte strings give
different numbers. -/
def encB : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 1 + 257 * encB bs

/-- A variable's name as a number. The analysis compares names as numbers, which the kernel does
much faster than it compares strings. -/
def key (x : Var) : Nat := encB x.toByteArray.data.toList

/-- The index of `x` in `tv`, or `tv.length` if it is not there. -/
def posOf : List Nat → Nat → Nat
  | [], _ => 0
  | y :: ys, x => if y = x then 0 else posOf ys x + 1

/-- The least `d` with `n ≤ 2 ^ d` (`n ≤ 2 ^ 64`). -/
def depthFor (n : Nat) : Nat → Nat → Nat
  | d, 0 => d
  | d, f + 1 => if n ≤ 2 ^ d then d else depthFor n (d + 1) f

/-- What the analysis needs: the variables it follows (`tv`; the others it takes as any
word), the depth of the tree, and each array's capacity. -/
structure Ctx where
  tv : List Nat
  n : Nat
  d : Nat
  cap : Arr → Nat

def Ctx.mk' (tv : List Nat) (cap : Arr → Nat) : Ctx :=
  ⟨tv, tv.length, depthFor tv.length 0 64, cap⟩

namespace Ctx
variable (C : Ctx)

/-- The slot of `x`; it is followed when it is below `C.n`. -/
def pos (x : Var) : Nat := posOf C.tv (key x)

def look (E : Env) (x : Var) : Itv :=
  let p := C.pos x
  if p < C.n then E.get p else .top

def setV (E : Env) (x : Var) (I : Itv) : Env :=
  let p := C.pos x
  if p < C.n then E.set C.d p I else E

def aeval (E : Env) : Exp → Itv
  | .const w => ⟨w.toNat, w.toNat⟩
  | .var x => C.look E x
  | .bin op a b => binI op (aeval E a) (aeval E b)
  | .un op a => unI op (aeval E a)

/-- `x`'s interval set to `I`, or `none` if `I` is empty. -/
def narrow (E : Env) (x : Var) (I : Itv) : Option Env :=
  if I.hi < I.lo then none else some (C.setV E x I)

/-- `(v x - K) >>> 63`, the `ltBit (v x) K` of the CT library, as `some (x, K)`. -/
def ltPat : Exp → Exp → Option (Var × Word)
  | .bin .sub (.var x) (.const k), .const s => if s.toNat = 63 then some (x, k) else none
  | _, _ => none

def isOne : Exp → Bool
  | .const o => o.toNat == 1
  | _ => false

/-- `E` narrowed to the states where `c` is nonzero (`tt`) or zero (`!tt`), or `none` if there
are none. `a &&& b ≠ 0` gives `a ≠ 0` and `b ≠ 0`. `ltBit (v x) K = (x - K) >>> 63` is 1 when
`x < K` and 0 when `x ≥ K`, given what `E` knows of `x`. `1 - e` with `e ∈ {0, 1}` is the
negation of `e`. `v x` is nonzero or zero. -/
def refine (E : Env) : Exp → Bool → Option Env
  | .bin op a b, tt =>
    match op with
    | .and => if tt then (refine E a true).bind (fun E => refine E b true) else some E
    | .shr =>
      match ltPat a b with
      | some (x, k) =>
        let I := C.look E x
        if tt then
          if I.hi < k.toNat + 9223372036854775808 then
            if k.toNat = 0 then none else C.narrow E x ⟨I.lo, min I.hi (k.toNat - 1)⟩
          else some E
        else if k.toNat ≤ 9223372036854775808 then C.narrow E x ⟨max I.lo k.toNat, I.hi⟩
        else some E
      | none => some E
    | .sub => if isOne a && decide ((C.aeval E b).hi ≤ 1) then refine E b (!tt) else some E
    | _ => some E
  | .var x, tt =>
    let I := C.look E x
    if tt then C.narrow E x ⟨max I.lo 1, I.hi⟩ else C.narrow E x ⟨I.lo, 0⟩
  | _, _ => some E

end Ctx

/-! ## What a loop body writes and reads -/

/-- The variables `s` may write. -/
def assigned : Stmt → List Var
  | .assign x _ | .declassify x _ | .load x _ _ => [x]
  | .seq s t | .ite _ s t => assigned s ++ assigned t
  | .loop i _ _ b => i :: assigned b
  | .whl _ _ b => assigned b
  | _ => []

def expVars : Exp → List Var
  | .const _ => []
  | .var x => [x]
  | .bin _ a b => expVars a ++ expVars b
  | .un _ a => expVars a

namespace Ctx
variable (C : Ctx)

/-- The followed slots among `xs`. -/
def slots (xs : List Var) : List Nat := (xs.map C.pos).filter (· < C.n)

/-- The followed slots `s` reads before it surely writes them, and those it surely writes. -/
def exposed : Stmt → List Nat × List Nat
  | .assign x e | .declassify x e => (C.slots (expVars e), C.slots [x])
  | .load x _ i => (C.slots (expVars i), C.slots [x])
  | .store _ i e => (C.slots (expVars i ++ expVars e), [])
  | .seq s t =>
    let a := exposed s; let b := exposed t
    (a.1 ++ b.1.filter (fun p => !a.2.contains p), a.2 ++ b.2)
  | .ite c s t =>
    let a := exposed s; let b := exposed t
    (C.slots (expVars c) ++ a.1 ++ b.1, a.2.filter b.2.contains)
  | .loop i lo hi b =>
    let p := C.pos i
    (C.slots (expVars lo ++ expVars hi) ++ (exposed b).1.filter (· != p), [])
  | .whl c _ b => (C.slots (expVars c) ++ (exposed b).1, [])
  | .skip => ([], [])

/-- `b` carries a followed variable from one iteration to the next: it writes it, and may read
it before writing it. -/
def carried (b : Stmt) : Bool :=
  let ex := (C.exposed b).1
  (C.slots (assigned b)).any ex.contains

/-- The followed variables in the bounds of the loops in `s`. -/
def boundSlots : Stmt → List Nat
  | .seq s t | .ite _ s t => boundSlots s ++ boundSlots t
  | .loop _ lo hi b => C.slots (expVars lo ++ expVars hi) ++ boundSlots b
  | .whl _ _ b => boundSlots b
  | _ => []

/-- Slots of `xs` set to any word. -/
def havoc (E : Env) (xs : List Var) : Env := xs.foldl (fun E x => C.setV E x .top) E

end Ctx

/-! ## The analysis -/

/-- Rounds of a loop the analysis runs before it gives up on a fixed point. -/
def kcap : Nat := 64

/-- Runs `f` from `E` and joins its result in, until the result lies within the environment
(`stable`) or `fuel` rounds have run. Returns the environment, whether the stores of every round
fit, and `stable`. -/
def kleene (f : Env → Env × Bool) : Nat → Env → Env × Bool × Bool
  | 0, E => (E, true, false)
  | n + 1, E =>
    let r := f E
    if r.2 then
      if r.1.le E then (E, true, true) else kleene f n (E.join r.1)
    else (E, false, false)

/-- The iterations of a loop with constant bounds, one by one. -/
def unroll (f : Nat → Env → Env × Bool) (l : Nat) : Nat → Nat → Env → Env × Bool
  | 0, _, E => (E, true)
  | n + 1, k, E =>
    let r := f (l + k) E
    if r.2 then unroll f l n (k + 1) r.1 else (E, false)

namespace Ctx
variable (C : Ctx)

/-- A loop `for i in [lo, hi)` with body `b`, given the body's analysis `sb`. With constant
bounds, few iterations, and a loop variable that bounds an inner loop, it goes iteration by
iteration. When the body carries a followed variable, it joins rounds until the intervals stop
growing. Otherwise the variables the body writes may hold any word. -/
def loopStep (sb : Env → Env × Bool) (i : Var) (lo hi : Exp) (b : Stmt) (E : Env) : Env × Bool :=
  let L := C.aeval E lo
  let H := C.aeval E hi
  let R : Itv := ⟨L.lo, H.hi - 1⟩
  let N := H.hi - L.lo
  let Eh := C.havoc E (i :: assigned b)
  let hv := (Eh, (sb (C.setV Eh i R)).2)
  if N = 0 then (E, true)
  else if L.lo = L.hi ∧ H.lo = H.hi ∧ N ≤ 64 ∧ (C.boundSlots b).contains (C.pos i) then
    unroll (fun j E => sb (C.setV E i ⟨j, j⟩)) L.lo N 0 E
  else if C.carried b then
    if N ≤ kcap then
      let r := kleene (fun E => sb (C.setV E i R)) N E
      (r.1, r.2.1)
    else
      let r := kleene (fun E => sb (C.setV E i R)) kcap E
      if r.2.1 ∧ r.2.2 then (r.1, true) else hv
  else hv

/-- One round of a while loop with condition `c`, given the body's analysis `sb`. -/
def whlBody (sb : Env → Env × Bool) (c : Exp) (E : Env) : Env × Bool :=
  match C.refine E c true with
  | some E' => sb E'
  | none => (E, true)

/-- A while loop with condition `c` and body `b`, given the body's analysis `sb`. When the body
carries a followed variable, it joins rounds until the intervals stop growing, or for all
`fuel` rounds. Otherwise the variables the body writes may hold any word. -/
def whlStep (sb : Env → Env × Bool) (c : Exp) (fuel : Nat) (b : Stmt) (E : Env) : Env × Bool :=
  let Eh := C.havoc E (assigned b)
  let hv := (Eh, (C.whlBody sb c Eh).2)
  if C.carried b then
    let r := kleene (C.whlBody sb c) (min fuel kcap) E
    if r.2.1 ∧ (fuel ≤ kcap ∨ r.2.2) then (r.1, true) else hv
  else hv

/-- The environment after `s` from `E`, and whether every store of `s` lands below its array's
capacity. -/
def step : Stmt → Env → Env × Bool
  | .skip, E => (E, true)
  | .assign x e, E | .declassify x e, E => (C.setV E x (C.aeval E e), true)
  | .load x _ _, E => (C.setV E x .top, true)
  | .store a i _, E => (E, decide ((C.aeval E i).hi < C.cap a))
  | .seq s t, E =>
    let r := step s E
    let r' := step t r.1
    (r'.1, r.2 && r'.2)
  | .ite c s t, E =>
    match C.refine E c true, C.refine E c false with
    | some E₁, some E₂ =>
      let r := step s E₁
      let r' := step t E₂
      (r.1.join r'.1, r.2 && r'.2)
    | some E₁, none => step s E₁
    | none, some E₂ => step t E₂
    | none, none => (E, true)
  | .loop i lo hi b, E => C.loopStep (step b) i lo hi b E
  | .whl c fuel b, E => C.whlStep (step b) c fuel b E

end Ctx

/-! ## The variables to follow -/

/-- The variables in store indices, loop bounds and conditions. -/
def seeds : Stmt → List Var
  | .store _ i _ => expVars i
  | .seq s t => seeds s ++ seeds t
  | .ite c s t => expVars c ++ seeds s ++ seeds t
  | .loop _ lo hi b => expVars lo ++ expVars hi ++ seeds b
  | .whl c _ b => expVars c ++ seeds b
  | _ => []

/-- Each assignment, with the variables of its value. -/
def defs : Stmt → List (Var × List Var)
  | .assign x e | .declassify x e => [(x, expVars e)]
  | .seq s t | .ite _ s t => defs s ++ defs t
  | .loop _ _ _ b | .whl _ _ b => defs b
  | _ => []

def dedupN : List Nat → List Nat → List Nat
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupN xs acc else dedupN xs (x :: acc)

/-- Add the variables the definitions of `R`'s variables read, `fuel` times. -/
def closeV (ds : List (Nat × List Nat)) : Nat → List Nat → List Nat
  | 0, R => R
  | f + 1, R =>
    let R' := dedupN (R ++ (ds.filter (fun d => R.contains d.1)).flatMap (·.2)) []
    if R'.length = R.length then R else closeV ds f R'

/-- The variables (as `key`s) whose values can reach a store index, a loop bound or a
condition. -/
def relevant (s : Stmt) : List Nat :=
  closeV ((defs s).map fun d => (key d.1, d.2.map key)) 16 (dedupN ((seeds s).map key) [])

/-! ## The check -/

/-- An array's capacity in `layout s caps`. -/
def capOf (caps : List (Arr × Nat)) (a : Arr) : Nat :=
  max 1 (((caps.find? (·.1 == a)).map (·.2)).getD 1)

/-- Every store of `s` lands below its array's capacity in `layout s caps`, whatever the
state. -/
def storesFit (s : Stmt) (caps : List (Arr × Nat)) : Bool :=
  let C := Ctx.mk' (relevant s) (capOf caps)
  decide (C.n ≤ 2 ^ C.d) && (C.step s (.leaf .top)).2

/-! ## Soundness: intervals and environments -/

namespace Itv

theorem mem_top (w : Word) : top.Mem w := by
  have := UInt64.toNat_lt w
  exact ⟨Nat.zero_le _, by simp only [top]; omega⟩

theorem mem_join_left {I J : Itv} {w : Word} (h : I.Mem w) : (I.join J).Mem w := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp only [join]; omega, by simp only [join]; omega⟩

theorem mem_join_right {I J : Itv} {w : Word} (h : J.Mem w) : (I.join J).Mem w := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp only [join]; omega, by simp only [join]; omega⟩

theorem mem_of_le {I J : Itv} {w : Word} (hle : I.le J = true) (h : I.Mem w) : J.Mem w := by
  simp only [le, Bool.and_eq_true, decide_eq_true_eq] at hle
  obtain ⟨h1, h2⟩ := h
  exact ⟨by omega, by omega⟩

end Itv

namespace Env

theorem get_set : ∀ (d : Nat) (E : Env) (p q : Nat) (J : Itv), p < 2 ^ d → q < 2 ^ d →
    (E.set d p J).get q = if p = q then J else E.get q
  | 0, E, p, q, J, hp, hq => by
    simp only [Nat.pow_zero] at hp hq
    have : p = q := by omega
    simp [set, get, this]
  | d + 1, E, p, q, J, hp, hq => by
    have hp' : p / 2 < 2 ^ d := by rw [Nat.pow_succ] at hp; omega
    have hq' : q / 2 < 2 ^ d := by rw [Nat.pow_succ] at hq; omega
    have ih := get_set d
    cases E with
    | leaf I =>
      by_cases hp2 : p % 2 = 0 <;> by_cases hq2 : q % 2 = 0 <;>
        simp only [set, get, hp2, hq2, ite_true, ite_false, ih _ _ _ _ hp' hq'] <;>
        first
        | (by_cases hpq : p = q
           · subst hpq; simp
           · have : p / 2 ≠ q / 2 := by omega
             simp [hpq, this])
        | (have : p ≠ q := by omega
           simp [this])
    | node l r =>
      by_cases hp2 : p % 2 = 0 <;> by_cases hq2 : q % 2 = 0 <;>
        simp only [set, get, hp2, hq2, ite_true, ite_false, ih _ _ _ _ hp' hq'] <;>
        first
        | (by_cases hpq : p = q
           · subst hpq; simp
           · have : p / 2 ≠ q / 2 := by omega
             simp [hpq, this])
        | (have : p ≠ q := by omega
           simp [this])

theorem get_joinLeaf (I : Itv) : ∀ (F : Env) (p : Nat), (joinLeaf I F).get p = I.join (F.get p)
  | leaf J, p => rfl
  | node l r, p => by
    simp only [joinLeaf, get]
    split <;> exact get_joinLeaf I _ _

theorem get_join : ∀ (E F : Env) (p : Nat), (E.join F).get p = (E.get p).join (F.get p)
  | leaf I, F, p => get_joinLeaf I F p
  | node l r, leaf J, p => by
    simp only [join, get]
    split <;> exact get_join _ _ _
  | node l r, node l' r', p => by
    simp only [join, get]
    split <;> exact get_join _ _ _

theorem leLeaf_get (I : Itv) : ∀ (F : Env) (p : Nat), leLeaf I F = true → I.le (F.get p) = true
  | leaf J, p, h => h
  | node l r, p, h => by
    simp only [leLeaf, Bool.and_eq_true] at h
    simp only [get]
    split
    · exact leLeaf_get I l _ h.1
    · exact leLeaf_get I r _ h.2

theorem le_get : ∀ (E F : Env) (p : Nat), E.le F = true → (E.get p).le (F.get p) = true
  | leaf I, F, p, h => leLeaf_get I F p h
  | node l r, leaf J, p, h => by
    simp only [le, Bool.and_eq_true] at h
    simp only [get]
    split
    · exact le_get l (leaf J) _ h.1
    · exact le_get r (leaf J) _ h.2
  | node l r, node l' r', p, h => by
    simp only [le, Bool.and_eq_true] at h
    simp only [get]
    split
    · exact le_get l l' _ h.1
    · exact le_get r r' _ h.2

end Env

theorem posOf_inj : ∀ (tv : List Nat) (x y : Nat), posOf tv x = posOf tv y →
    posOf tv x < tv.length → x = y
  | [], _, _, _, h => by simp at h
  | z :: zs, x, y, he, hl => by
    simp only [posOf] at he hl
    by_cases hx : z = x
    · by_cases hy : z = y
      · exact hx.symm.trans hy
      · subst hx
        simp [hy] at he
    · by_cases hy : z = y
      · subst hy
        simp [hx] at he
      · simp only [hx, hy, ite_false, List.length_cons] at he hl
        exact posOf_inj zs x y (by omega) (by omega)

theorem encB_inj : ∀ (l m : List UInt8), encB l = encB m → l = m
  | [], [], _ => rfl
  | [], b :: bs, h => by simp only [encB] at h; omega
  | b :: bs, [], h => by simp only [encB] at h; omega
  | b :: bs, c :: cs, h => by
    simp only [encB] at h
    have h1 : b.toNat < 256 := UInt8.toNat_lt b
    have h2 : c.toNat < 256 := UInt8.toNat_lt c
    have hbc : b.toNat = c.toNat := by omega
    have hrest : encB bs = encB cs := by omega
    rw [UInt8.toNat_inj.1 hbc, encB_inj bs cs hrest]

theorem key_inj {x y : Var} (h : key x = key y) : x = y := by
  have h' := encB_inj _ _ h
  obtain ⟨⟨⟨l⟩⟩, hl⟩ := x
  obtain ⟨⟨⟨m⟩⟩, hm⟩ := y
  simp only at h'
  subst h'
  rfl

namespace Ctx
variable (C : Ctx)

/-- The analysis's assumptions on `C`: every slot it follows is a distinct variable of `tv`, and
the tree is deep enough. -/
def Valid : Prop := C.n ≤ C.tv.length ∧ C.n ≤ 2 ^ C.d

/-- `σ` lies in `E`: each followed variable's value lies in its slot's interval. -/
def Holds (E : Env) (σ : State) : Prop :=
  ∀ x, C.pos x < C.n → (E.get (C.pos x)).Mem (σ.get x)

variable {C}

theorem holds_top (σ : State) : C.Holds (.leaf .top) σ := fun _ _ => Itv.mem_top _

theorem holds_join_left {E F : Env} {σ : State} (h : C.Holds E σ) : C.Holds (E.join F) σ :=
  fun x hx => by rw [Env.get_join]; exact Itv.mem_join_left (h x hx)

theorem holds_join_right {E F : Env} {σ : State} (h : C.Holds F σ) : C.Holds (E.join F) σ :=
  fun x hx => by rw [Env.get_join]; exact Itv.mem_join_right (h x hx)

theorem holds_of_le {E F : Env} {σ : State} (hle : E.le F = true) (h : C.Holds E σ) :
    C.Holds F σ :=
  fun x hx => Itv.mem_of_le (Env.le_get E F _ hle) (h x hx)

theorem holds_congr {E : Env} {σ σ' : State} (he : ∀ y, σ'.get y = σ.get y) (h : C.Holds E σ) :
    C.Holds E σ' :=
  fun x hx => by rw [he]; exact h x hx

theorem look_mem {E : Env} {σ : State} (h : C.Holds E σ) (x : Var) :
    (C.look E x).Mem (σ.get x) := by
  simp only [look]
  split
  · exact h x ‹_›
  · exact Itv.mem_top _

theorem holds_setV (hv : C.Valid) {E : Env} {σ σ' : State} {x : Var} {I : Itv}
    (h : C.Holds E σ) (hx : I.Mem (σ'.get x)) (he : ∀ y, y ≠ x → σ'.get y = σ.get y) :
    C.Holds (C.setV E x I) σ' := by
  intro y hy
  simp only [setV]
  split
  · rename_i hpx
    rw [Env.get_set _ _ _ _ _ (Nat.lt_of_lt_of_le hpx hv.2) (Nat.lt_of_lt_of_le hy hv.2)]
    split
    · rename_i hxy
      have := key_inj (posOf_inj C.tv _ _ hxy (Nat.lt_of_lt_of_le hpx hv.1))
      subst this
      exact hx
    · rename_i hxy
      have : y ≠ x := fun h => hxy (h ▸ rfl)
      rw [he y this]
      exact h y hy
  · rename_i hpx
    have : y ≠ x := fun h => hpx (h ▸ hy)
    rw [he y this]
    exact h y hy

theorem holds_havoc (hv : C.Valid) : ∀ (xs : List Var) {E : Env} {σ σ' : State},
    C.Holds E σ → (∀ y, y ∉ xs → σ'.get y = σ.get y) → C.Holds (C.havoc E xs) σ'
  | [], E, σ, σ', h, he => holds_congr (fun y => he y (List.not_mem_nil)) h
  | x :: xs, E, σ, σ', h, he => by
    show C.Holds (C.havoc (C.setV E x .top) xs) σ'
    refine holds_havoc hv xs (σ := σ.set x (σ'.get x)) ?_ ?_
    · refine holds_setV hv h (Itv.mem_top _) ?_
      intro y hy
      simp [State.get_set, Ne.symm hy]
    · intro y hy
      rw [State.get_set]
      split
      · rename_i h; rw [h]
      · rename_i hxy
        exact he y (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hxy, hy⟩)

end Ctx

/-! ## Soundness: arithmetic and conditions -/

theorem le_onesAbove (h z : Nat) (hz : z < 2 ^ 64) (hp : ∀ j, h < 2 ^ j → z < 2 ^ j) :
    ∀ f j, z ≤ onesAbove h j f
  | 0, j => by simp only [onesAbove]; omega
  | f + 1, j => by
    simp only [onesAbove]
    split
    · have := hp j ‹_›
      omega
    · exact le_onesAbove h z hz hp f (j + 1)

theorem binI_mem (op : BinOp) {a b : Itv} {x y : Word} (ha : a.Mem x) (hb : b.Mem y) :
    (binI op a b).Mem (op.apply x y) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have hx := UInt64.toNat_lt x
  have hy := UInt64.toNat_lt y
  cases op with
  | add =>
    simp only [binI]
    split
    · simp only [wordMod] at *
      simp only [BinOp.apply, Itv.Mem, UInt64.toNat_add]
      omega
    · exact Itv.mem_top _
  | sub =>
    simp only [binI]
    split
    · simp only [BinOp.apply, Itv.Mem, UInt64.toNat_sub]
      omega
    · exact Itv.mem_top _
  | mul =>
    simp only [binI]
    split
    · rename_i h
      simp only [wordMod] at h
      have h1 : x.toNat * y.toNat ≤ a.hi * b.hi := Nat.mul_le_mul ha2 hb2
      have h2 : a.lo * b.lo ≤ x.toNat * y.toNat := Nat.mul_le_mul ha1 hb1
      simp only [BinOp.apply, Itv.Mem, UInt64.toNat_mul]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨h2, h1⟩
    · exact Itv.mem_top _
  | mulhi =>
    simp only [binI, BinOp.apply, Itv.Mem, Nat.toUInt64_eq, UInt64.toNat_ofNat', wordMod]
    have h1 : x.toNat * y.toNat ≤ a.hi * b.hi := Nat.mul_le_mul ha2 hb2
    have h2 := Nat.div_le_div_right (c := 2 ^ 64) h1
    generalize x.toNat * y.toNat = P at *
    generalize a.hi * b.hi = Q at *
    have h3 := Nat.mod_le (P / 2 ^ 64) (2 ^ 64)
    have h4 := Nat.mod_lt (P / 2 ^ 64) (Nat.two_pow_pos 64)
    omega
  | and =>
    simp only [binI, BinOp.apply, Itv.Mem, UInt64.toNat_and]
    have := Nat.and_le_left (n := x.toNat) (m := y.toNat)
    have := Nat.and_le_right (n := x.toNat) (m := y.toNat)
    omega
  | or =>
    simp only [binI, BinOp.apply, Itv.Mem, UInt64.toNat_or]
    exact ⟨Nat.zero_le _, le_onesAbove _ _ (Nat.or_lt_two_pow hx hy)
      (fun j hj => Nat.or_lt_two_pow (by omega) (by omega)) _ _⟩
  | xor =>
    simp only [binI, BinOp.apply, Itv.Mem, UInt64.toNat_xor]
    exact ⟨Nat.zero_le _, le_onesAbove _ _ (Nat.xor_lt_two_pow hx hy)
      (fun j hj => Nat.xor_lt_two_pow (by omega) (by omega)) _ _⟩
  | shl =>
    simp only [binI]
    split
    · rename_i h
      simp only [wordMod] at h
      simp only [BinOp.apply, Itv.Mem, UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (show y.toNat < 64 by omega)]
      have p1 : 2 ^ y.toNat ≤ 2 ^ b.hi := Nat.pow_le_pow_right (by decide) hb2
      have p2 : 2 ^ b.lo ≤ 2 ^ y.toNat := Nat.pow_le_pow_right (by decide) hb1
      have m1 : x.toNat * 2 ^ y.toNat ≤ a.hi * 2 ^ b.hi := Nat.mul_le_mul ha2 p1
      have m2 : a.lo * 2 ^ b.lo ≤ x.toNat * 2 ^ y.toNat := Nat.mul_le_mul ha1 p2
      rw [Nat.mod_eq_of_lt (by omega)]
      exact ⟨m2, m1⟩
    · exact Itv.mem_top _
  | shr =>
    simp only [binI]
    split
    · simp only [BinOp.apply, Itv.Mem, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (show y.toNat < 64 by omega)]
      have p1 : 2 ^ y.toNat ≤ 2 ^ b.hi := Nat.pow_le_pow_right (by decide) hb2
      have p2 : 2 ^ b.lo ≤ 2 ^ y.toNat := Nat.pow_le_pow_right (by decide) hb1
      exact ⟨Nat.div_le_div ha1 p1 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)),
        Nat.div_le_div ha2 p2 (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _))⟩
    · simp only [BinOp.apply, Itv.Mem, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) ha2⟩
  | sar => exact Itv.mem_top _
  | div =>
    simp only [binI, BinOp.apply, Itv.Mem, UInt64.toNat_div]
    exact ⟨Nat.zero_le _, Nat.le_trans (Nat.div_le_self _ _) ha2⟩
  | mod =>
    simp only [binI]
    split
    · have := Nat.mod_lt x.toNat (show 0 < y.toNat by omega)
      have := Nat.mod_le x.toNat y.toNat
      simp only [BinOp.apply, Itv.Mem, UInt64.toNat_mod]
      omega
    · simp only [BinOp.apply, Itv.Mem, UInt64.toNat_mod]
      exact ⟨Nat.zero_le _, Nat.le_trans (Nat.mod_le _ _) ha2⟩

theorem unI_mem (op : UnOp) {a : Itv} {x : Word} (ha : a.Mem x) : (unI op a).Mem (op.apply x) := by
  obtain ⟨ha1, ha2⟩ := ha
  have hx := UInt64.toNat_lt x
  cases op with
  | not =>
    simp only [unI]
    split
    · simp only [wordMod] at *
      have hs : UInt64.size = 18446744073709551616 := rfl
      simp only [UnOp.apply, Itv.Mem]
      rw [UInt64.toNat_not, hs]
      omega
    · exact Itv.mem_top _
  | neg =>
    simp only [unI]
    split
    · simp only [UnOp.apply, Itv.Mem, UInt64.toNat_sub]
      have : (0 : Word).toNat = 0 := rfl
      omega
    · exact Itv.mem_top _

namespace Ctx
variable {C : Ctx}

theorem aeval_mem {E : Env} {σ : State} (h : C.Holds E σ) :
    ∀ e : Exp, (C.aeval E e).Mem (eval σ e)
  | .const _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | .var x => look_mem h x
  | .bin op a b => binI_mem op (aeval_mem h a) (aeval_mem h b)
  | .un op a => unI_mem op (aeval_mem h a)

theorem narrow_sound (hv : C.Valid) {E : Env} {σ : State} {x : Var} {I : Itv}
    (h : C.Holds E σ) (hx : I.Mem (σ.get x)) :
    ∃ E', C.narrow E x I = some E' ∧ C.Holds E' σ := by
  refine ⟨C.setV E x I, ?_, holds_setV hv h hx (fun _ _ => rfl)⟩
  have : ¬ I.hi < I.lo := by obtain ⟨h1, h2⟩ := hx; omega
  simp only [narrow, this, ite_false]

end Ctx

theorem word_ne_zero {w : Word} : w ≠ 0 ↔ w.toNat ≠ 0 := by
  constructor
  · intro h h'
    exact h (UInt64.toNat_inj.1 (by rw [h']; rfl))
  · intro h h'
    exact h (by rw [h']; rfl)

theorem ltPat_spec {a b : Exp} {x : Var} {k : Word} (h : Ctx.ltPat a b = some (x, k)) :
    a = .bin .sub (.var x) (.const k) ∧ ∃ s : Word, b = .const s ∧ s.toNat = 63 := by
  unfold Ctx.ltPat at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, _, rfl, ‹_›⟩
    · simp at h
  · simp at h

theorem isOne_spec {a : Exp} (h : Ctx.isOne a = true) (σ : State) : eval σ a = 1 := by
  cases a with
  | const o =>
    simp only [Ctx.isOne, beq_iff_eq] at h
    exact UInt64.toNat_inj.1 (by show o.toNat = (1 : Word).toNat; rw [h]; rfl)
  | _ => simp [Ctx.isOne] at h

namespace Ctx
variable {C : Ctx}

theorem refine_sound (hv : C.Valid) : ∀ (c : Exp) (tt : Bool) {E : Env} {σ : State},
    C.Holds E σ → (eval σ c ≠ 0 ↔ tt = true) →
    ∃ E', C.refine E c tt = some E' ∧ C.Holds E' σ
  | .const _, _, E, _, h, _ => ⟨E, rfl, h⟩
  | .un _ _, _, E, _, h, _ => ⟨E, rfl, h⟩
  | .var x, tt, E, σ, h, hc => by
    have hm := look_mem h x
    obtain ⟨h1, h2⟩ := hm
    cases tt with
    | true =>
      have : (σ.get x).toNat ≠ 0 := word_ne_zero.1 (hc.2 rfl)
      exact narrow_sound hv h ⟨by dsimp only; omega, h2⟩
    | false =>
      have : σ.get x = 0 := Classical.byContradiction fun h' => by simpa using hc.1 h'
      have h0 : (σ.get x).toNat = 0 := by rw [this]; rfl
      exact narrow_sound hv h ⟨h1, by dsimp only; omega⟩
  | .bin op a b, tt, E, σ, h, hc => by
    cases op with
    | and =>
      cases tt with
      | false => exact ⟨E, rfl, h⟩
      | true =>
        have hne : eval σ a &&& eval σ b ≠ 0 := hc.2 rfl
        have ha : eval σ a ≠ 0 := fun h0 => hne (by rw [h0]; exact UInt64.zero_and)
        have hb : eval σ b ≠ 0 := fun h0 => hne (by rw [h0]; exact UInt64.and_zero)
        obtain ⟨E1, r1, h1⟩ := refine_sound hv a true h (by simp [ha])
        obtain ⟨E2, r2, h2⟩ := refine_sound hv b true h1 (by simp [hb])
        refine ⟨E2, ?_, h2⟩
        simp only [refine, ite_true, r1, Option.bind_some, r2]
    | shr =>
      cases hl : ltPat a b with
      | none => exact ⟨E, by simp only [refine, hl], h⟩
      | some xk =>
        obtain ⟨x, k⟩ := xk
        simp only [refine, hl]
        obtain ⟨rfl, s, rfl, hs⟩ := ltPat_spec hl
        have hv' : (eval σ (.bin .shr (.bin .sub (.var x) (.const k)) (.const s))).toNat =
            ((2 ^ 64 - k.toNat + (σ.get x).toNat) % 2 ^ 64) / 2 ^ 63 := by
          show ((σ.get x - k) >>> s).toNat = _
          rw [UInt64.toNat_shiftRight, UInt64.toNat_sub, hs, Nat.shiftRight_eq_div_pow]
        have hm := look_mem h x
        obtain ⟨m1, m2⟩ := hm
        have hX := UInt64.toNat_lt (σ.get x)
        have hK := UInt64.toNat_lt k
        cases tt with
        | true =>
          have hne := word_ne_zero.1 (hc.2 rfl)
          rw [hv'] at hne
          simp only [ite_true]
          split
          · have hlt : (σ.get x).toNat < k.toNat := by omega
            split
            · omega
            · exact narrow_sound hv h ⟨m1, by dsimp only; omega⟩
          · exact ⟨E, rfl, h⟩
        | false =>
          have h0 : eval σ (.bin .shr (.bin .sub (.var x) (.const k)) (.const s)) = 0 :=
            Classical.byContradiction fun h' => by simpa using hc.1 h'
          have h0' : (eval σ (.bin .shr (.bin .sub (.var x) (.const k)) (.const s))).toNat = 0 := by
            rw [h0]; rfl
          rw [hv'] at h0'
          simp only [Bool.false_eq_true, ite_false]
          split
          · exact narrow_sound hv h ⟨by dsimp only; omega, m2⟩
          · exact ⟨E, rfl, h⟩
    | sub =>
      simp only [refine]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨h1, h2⟩ := hcond
        have hb := (aeval_mem h b).2
        have hval : eval σ (.bin .sub a b) = 1 - eval σ b := by
          show eval σ a - eval σ b = _
          rw [isOne_spec h1]
        have hB := UInt64.toNat_lt (eval σ b)
        have h1t : (1 : Word).toNat = 1 := rfl
        have hsub : (1 - eval σ b).toNat = (2 ^ 64 - (eval σ b).toNat + 1) % 2 ^ 64 := by
          rw [UInt64.toNat_sub, h1t]
        refine refine_sound hv b (!tt) h ?_
        rw [hval, word_ne_zero, hsub] at hc
        have hB1 : (eval σ b).toNat ≤ 1 := Nat.le_trans hb h2
        have key : (eval σ b).toNat ≠ 0 ↔
            ¬ ((2 ^ 64 - (eval σ b).toNat + 1) % 2 ^ 64 ≠ 0) := by
          constructor <;> intro <;> omega
        rw [word_ne_zero, key, hc]
        cases tt <;> simp
      · exact ⟨E, rfl, h⟩
    | _ => exact ⟨E, rfl, h⟩

end Ctx

/-! ## Soundness: what a run leaves alone -/

theorem runLoop_get (f : State → State) (i : Var) (lo : Word) (y : Var) (hy : y ≠ i)
    (hf : ∀ σ, (f σ).get y = σ.get y) :
    ∀ n k σ, (runLoop f i lo n k σ).get y = σ.get y
  | 0, _, _ => rfl
  | n + 1, k, σ => by
    simp only [runLoop]
    rw [runLoop_get f i lo y hy hf n, hf, State.get_set]
    simp [Ne.symm hy]

theorem runWhile_get (c : Exp) (f : State → State) (y : Var) (hf : ∀ σ, (f σ).get y = σ.get y) :
    ∀ n σ, (runWhile c f n σ).get y = σ.get y
  | 0, _ => rfl
  | n + 1, σ => by
    simp only [runWhile]
    split
    · rw [runWhile_get c f y hf n, hf]
    · rfl

theorem run_get : ∀ (s : Stmt) (σ : State) (y : Var), y ∉ assigned s → (run s σ).get y = σ.get y
  | .skip, _, _, _ => rfl
  | .assign x e, σ, y, hy | .declassify x e, σ, y, hy => by
    simp only [assigned, List.mem_singleton] at hy
    simp only [run]
    rw [State.get_set]
    simp [Ne.symm hy]
  | .load x a i, σ, y, hy => by
    simp only [assigned, List.mem_singleton] at hy
    simp only [run]
    rw [State.get_set]
    simp [Ne.symm hy]
  | .store _ _ _, _, _, _ => rfl
  | .seq s t, σ, y, hy => by
    simp only [assigned, List.mem_append, not_or] at hy
    simp only [run]
    rw [run_get t _ y hy.2, run_get s _ y hy.1]
  | .ite c s t, σ, y, hy => by
    simp only [assigned, List.mem_append, not_or] at hy
    simp only [run]
    split
    · exact run_get s _ y hy.1
    · exact run_get t _ y hy.2
  | .loop i lo hi b, σ, y, hy => by
    simp only [assigned, List.mem_cons, not_or] at hy
    exact runLoop_get _ _ _ y hy.1 (fun σ => run_get b σ y hy.2) _ _ _
  | .whl c fuel b, σ, y, hy => by
    simp only [assigned] at hy
    exact runWhile_get _ _ y (fun σ => run_get b σ y hy) _ _

/-! ## Soundness: loops -/

theorem loop_inv (fb : State → Bool) (g : State → State) (i : Var) (lo : Word) (K : Nat)
    (Q : Nat → State → Prop)
    (h : ∀ k σ, k < K → Q k σ → fb (σ.set i (lo + k.toUInt64)) = true ∧
      Q (k + 1) (g (σ.set i (lo + k.toUInt64)))) :
    ∀ n k σ, k + n ≤ K → Q k σ →
      loopFits fb g i lo n k σ = true ∧ Q (k + n) (runLoop g i lo n k σ)
  | 0, _, _, _, hq => ⟨rfl, hq⟩
  | n + 1, k, σ, hk, hq => by
    obtain ⟨h1, h2⟩ := h k σ (by omega) hq
    obtain ⟨h3, h4⟩ := loop_inv fb g i lo K Q h n (k + 1) _ (by omega) h2
    refine ⟨?_, ?_⟩
    · simp only [loopFits, h1, h3, Bool.and_self]
    · simp only [runLoop]
      rw [show k + (n + 1) = k + 1 + n by omega]
      exact h4

theorem while_inv (c : Exp) (fb : State → Bool) (g : State → State) (Q : State → Prop)
    (h : ∀ σ, Q σ → eval σ c ≠ 0 → fb σ = true ∧ Q (g σ)) :
    ∀ n σ, Q σ → whileFits c fb g n σ = true ∧ Q (runWhile c g n σ)
  | 0, _, hq => ⟨rfl, hq⟩
  | n + 1, σ, hq => by
    by_cases hc : eval σ c ≠ 0
    · obtain ⟨h1, h2⟩ := h σ hq hc
      obtain ⟨h3, h4⟩ := while_inv c fb g Q h n _ h2
      simp only [whileFits, runWhile, hc, ne_eq, not_false_eq_true, ite_true, h1, h3,
        Bool.and_self]
      exact ⟨trivial, h4⟩
    · simp only [ne_eq, Decidable.not_not] at hc
      simp only [whileFits, runWhile, hc, ne_eq, not_true_eq_false, ite_false]
      exact ⟨trivial, hq⟩

namespace Ctx
variable {C : Ctx}

theorem unroll_sound (f : Nat → Env → Env × Bool) (l : Nat) (fb : State → Bool)
    (g : State → State) (i : Var) (lo : Word) (K : Nat)
    (h : ∀ k E σ, k < K → C.Holds E σ → (f (l + k) E).2 = true →
      fb (σ.set i (lo + k.toUInt64)) = true ∧
        C.Holds (f (l + k) E).1 (g (σ.set i (lo + k.toUInt64)))) :
    ∀ n k E σ, k + n ≤ K → C.Holds E σ → (unroll f l n k E).2 = true →
      loopFits fb g i lo n k σ = true ∧ C.Holds (unroll f l n k E).1 (runLoop g i lo n k σ)
  | 0, _, _, _, _, hE, _ => ⟨rfl, hE⟩
  | n + 1, k, E, σ, hk, hE, hu => by
    by_cases hf : (f (l + k) E).2 = true
    · simp only [unroll, hf, ite_true] at hu ⊢
      obtain ⟨h1, h2⟩ := h k E σ (by omega) hE hf
      obtain ⟨h3, h4⟩ := unroll_sound f l fb g i lo K h n (k + 1) _ _ (by omega) h2 hu
      exact ⟨by simp only [loopFits, h1, h3, Bool.and_self], h4⟩
    · simp only [unroll, hf] at hu
      simp at hu

theorem kleene_mono (f : Env → Env × Bool) :
    ∀ m E σ, C.Holds E σ → C.Holds (kleene f m E).1 σ
  | 0, _, _, h => h
  | m + 1, E, σ, h => by
    simp only [kleene]
    split
    · split
      · exact h
      · exact kleene_mono f m _ σ (holds_join_left h)
    · exact h

theorem kleene_loop (f : Env → Env × Bool) (fb : State → Bool) (g : State → State) (i : Var)
    (lo : Word) (K : Nat)
    (hf : ∀ E k σ, k < K → C.Holds E σ → (f E).2 = true →
      fb (σ.set i (lo + k.toUInt64)) = true ∧
        C.Holds (f E).1 (g (σ.set i (lo + k.toUInt64)))) :
    ∀ m E n k σ, C.Holds E σ → (kleene f m E).2.1 = true →
      (n ≤ m ∨ (kleene f m E).2.2 = true) → k + n ≤ K →
      loopFits fb g i lo n k σ = true ∧ C.Holds (kleene f m E).1 (runLoop g i lo n k σ)
  | 0, E, n, k, σ, hE, _, hn, _ => by
    simp only [kleene, Bool.false_eq_true, or_false] at hn ⊢
    have : n = 0 := by omega
    subst this
    exact ⟨rfl, hE⟩
  | m + 1, E, n, k, σ, hE, hk1, hn, hK => by
    by_cases h2 : (f E).2 = true
    · by_cases hle : (f E).1.le E = true
      · have hres : kleene f (m + 1) E = (E, true, true) := by simp [kleene, h2, hle]
        rw [hres]
        exact loop_inv fb g i lo K (fun _ σ => C.Holds E σ) (fun k σ hk hσ => by
          obtain ⟨a, b⟩ := hf E k σ hk hσ h2
          exact ⟨a, holds_of_le hle b⟩) n k σ hK hE
      · have hres : kleene f (m + 1) E = kleene f m (E.join (f E).1) := by
          simp [kleene, h2, hle]
        rw [hres] at hk1 hn ⊢
        cases n with
        | zero => exact ⟨rfl, kleene_mono f m _ σ (holds_join_left hE)⟩
        | succ n =>
          obtain ⟨h1, h3⟩ := hf E k σ (by omega) hE h2
          obtain ⟨h4, h5⟩ := kleene_loop f fb g i lo K hf m _ n (k + 1) _
            (holds_join_right h3) hk1 (hn.imp (fun h => by omega) id) (by omega)
          exact ⟨by simp only [loopFits, h1, h4, Bool.and_self], h5⟩
    · have : kleene f (m + 1) E = (E, false, false) := by simp [kleene, h2]
      rw [this] at hk1
      simp at hk1

theorem kleene_while (f : Env → Env × Bool) (c : Exp) (fb : State → Bool) (g : State → State)
    (hf : ∀ E σ, C.Holds E σ → (f E).2 = true → eval σ c ≠ 0 →
      fb σ = true ∧ C.Holds (f E).1 (g σ)) :
    ∀ m E n σ, C.Holds E σ → (kleene f m E).2.1 = true →
      (n ≤ m ∨ (kleene f m E).2.2 = true) →
      whileFits c fb g n σ = true ∧ C.Holds (kleene f m E).1 (runWhile c g n σ)
  | 0, E, n, σ, hE, _, hn => by
    simp only [kleene, Bool.false_eq_true, or_false] at hn ⊢
    have : n = 0 := by omega
    subst this
    exact ⟨rfl, hE⟩
  | m + 1, E, n, σ, hE, hk1, hn => by
    by_cases h2 : (f E).2 = true
    · by_cases hle : (f E).1.le E = true
      · have hres : kleene f (m + 1) E = (E, true, true) := by simp [kleene, h2, hle]
        rw [hres]
        exact while_inv c fb g (fun σ => C.Holds E σ) (fun σ hσ hc => by
          obtain ⟨a, b⟩ := hf E σ hσ h2 hc
          exact ⟨a, holds_of_le hle b⟩) n σ hE
      · have hres : kleene f (m + 1) E = kleene f m (E.join (f E).1) := by
          simp [kleene, h2, hle]
        rw [hres] at hk1 hn ⊢
        cases n with
        | zero => exact ⟨rfl, kleene_mono f m _ σ (holds_join_left hE)⟩
        | succ n =>
          by_cases hc : eval σ c ≠ 0
          · obtain ⟨h1, h3⟩ := hf E σ hE h2 hc
            obtain ⟨h4, h5⟩ := kleene_while f c fb g hf m _ n _
              (holds_join_right h3) hk1 (hn.imp (fun h => by omega) id)
            simp only [whileFits, runWhile, hc, ne_eq, not_false_eq_true, ite_true, h1, h4,
              Bool.and_self]
            exact ⟨trivial, h5⟩
          · simp only [ne_eq, Decidable.not_not] at hc
            simp only [whileFits, runWhile, hc, ne_eq, not_true_eq_false, ite_false]
            exact ⟨trivial, kleene_mono f m _ σ (holds_join_left hE)⟩
    · have : kleene f (m + 1) E = (E, false, false) := by simp [kleene, h2]
      rw [this] at hk1
      simp at hk1

end Ctx

/-! ## Soundness: the analysis -/

theorem toNat_add_idx (lo : Word) (k : Nat) (h : lo.toNat + k < 2 ^ 64) :
    (lo + k.toUInt64).toNat = lo.toNat + k := by
  rw [UInt64.toNat_add, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

namespace Ctx
variable {C : Ctx}

theorem loopStep_sound (hv : C.Valid) (L : Layout) (sb : Env → Env × Bool) (i : Var)
    (lo hi : Exp) (b : Stmt)
    (hsb : ∀ E σ, C.Holds E σ → (sb E).2 = true →
      fits L b σ = true ∧ C.Holds (sb E).1 (run b σ))
    (E : Env) (σ : State) (hE : C.Holds E σ) (hfl : (C.loopStep sb i lo hi b E).2 = true) :
    fits L (.loop i lo hi b) σ = true ∧
      C.Holds (C.loopStep sb i lo hi b E).1 (run (.loop i lo hi b) σ) := by
  simp only [fits, run]
  have hL := aeval_mem hE lo
  have hH := aeval_mem hE hi
  generalize hr : C.loopStep sb i lo hi b E = r at hfl ⊢
  dsimp only [loopStep] at hr
  generalize eval σ lo = lo' at hL ⊢
  generalize eval σ hi = hi' at hH ⊢
  generalize C.aeval E lo = LI at hL hr
  generalize C.aeval E hi = HI at hH hr
  obtain ⟨hL1, hL2⟩ := hL
  obtain ⟨hH1, hH2⟩ := hH
  have hhi := UInt64.toNat_lt hi'
  have hn : iters lo' hi' = hi'.toNat - lo'.toNat := rfl
  -- the loop variable in iteration `k`
  have hidx : ∀ k (σ' : State), k < iters lo' hi' →
      ((σ'.set i (lo' + k.toUInt64)).get i).toNat = lo'.toNat + k := by
    intro k σ' hk
    rw [State.get_set]
    simp only [ite_true]
    exact toNat_add_idx lo' k (by omega)
  have hset : ∀ (E' : Env) (σ' : State) (I : Itv) k, k < iters lo' hi' → C.Holds E' σ' →
      I.Mem ((σ'.set i (lo' + k.toUInt64)).get i) →
      C.Holds (C.setV E' i I) (σ'.set i (lo' + k.toUInt64)) := by
    intro E' σ' I k _ hE' hm
    refine holds_setV hv hE' hm (fun y hy => ?_)
    rw [State.get_set]
    simp [Ne.symm hy]
  have hR : ∀ k (σ' : State), k < iters lo' hi' →
      (⟨LI.lo, HI.hi - 1⟩ : Itv).Mem ((σ'.set i (lo' + k.toUInt64)).get i) := by
    intro k σ' hk
    have := hidx k σ' hk
    constructor <;> dsimp only <;> omega
  have hstep : ∀ E' k (σ' : State), k < iters lo' hi' → C.Holds E' σ' →
      (sb (C.setV E' i ⟨LI.lo, HI.hi - 1⟩)).2 = true →
      fits L b (σ'.set i (lo' + k.toUInt64)) = true ∧
        C.Holds (sb (C.setV E' i ⟨LI.lo, HI.hi - 1⟩)).1 (run b (σ'.set i (lo' + k.toUInt64))) :=
    fun E' k σ' hk hE' hf => hsb _ _ (hset E' σ' _ k hk hE' (hR k σ' hk)) hf
  have hvcase : (sb (C.setV (C.havoc E (i :: assigned b)) i ⟨LI.lo, HI.hi - 1⟩)).2 = true →
      loopFits (fits L b) (run b) i lo' (iters lo' hi') 0 σ = true ∧
        C.Holds (C.havoc E (i :: assigned b)) (runLoop (run b) i lo' (iters lo' hi') 0 σ) := by
    intro hf
    have := loop_inv (fits L b) (run b) i lo' (iters lo' hi')
      (fun _ σ' => ∀ y, y ∉ i :: assigned b → σ'.get y = σ.get y)
      (fun k σ' hk hq => by
        have hEh := holds_havoc hv (i :: assigned b) hE hq
        refine ⟨(hstep _ k σ' hk hEh hf).1, fun y hy => ?_⟩
        have hy' : y ∉ assigned b := fun h => hy (List.mem_cons_of_mem _ h)
        have hyi : i ≠ y := fun h => hy (h ▸ List.mem_cons_self)
        rw [run_get b _ y hy', State.get_set]
        simp only [hyi, ite_false]
        exact hq y hy)
      (iters lo' hi') 0 σ (by omega) (fun _ _ => rfl)
    exact ⟨this.1, holds_havoc hv _ hE this.2⟩
  split at hr
  · -- no iteration
    subst hr
    have h0 : iters lo' hi' = 0 := by omega
    rw [h0]
    exact ⟨rfl, hE⟩
  split at hr
  · -- iteration by iteration
    rename_i hcond
    obtain ⟨he1, he2, -, -⟩ := hcond
    subst hr
    have hN : iters lo' hi' = HI.hi - LI.lo := by omega
    have := unroll_sound (fun j E => sb (C.setV E i ⟨j, j⟩)) LI.lo (fits L b) (run b) i lo'
      (iters lo' hi')
      (fun k E' σ' hk hE' hf => hsb _ _ (hset E' σ' _ k hk hE' (by
        have := hidx k σ' hk
        constructor <;> dsimp only <;> omega)) hf)
      (HI.hi - LI.lo) 0 E σ (by omega) hE hfl
    rw [hN]
    exact this
  split at hr
  · split at hr
    · subst hr
      exact kleene_loop _ (fits L b) (run b) i lo' (iters lo' hi') hstep _ E _ 0 σ hE hfl
        (Or.inl (by omega)) (by omega)
    · split at hr
      · rename_i hcond
        subst hr
        exact kleene_loop _ (fits L b) (run b) i lo' (iters lo' hi') hstep _ E _ 0 σ hE hcond.1
          (Or.inr hcond.2) (by omega)
      · subst hr
        exact hvcase hfl
  · subst hr
    exact hvcase hfl

theorem whlStep_sound (hv : C.Valid) (L : Layout) (sb : Env → Env × Bool) (c : Exp)
    (fuel : Nat) (b : Stmt)
    (hsb : ∀ E σ, C.Holds E σ → (sb E).2 = true →
      fits L b σ = true ∧ C.Holds (sb E).1 (run b σ))
    (E : Env) (σ : State) (hE : C.Holds E σ) (hfl : (C.whlStep sb c fuel b E).2 = true) :
    fits L (.whl c fuel b) σ = true ∧
      C.Holds (C.whlStep sb c fuel b E).1 (run (.whl c fuel b) σ) := by
  simp only [fits, run]
  have hbody : ∀ E σ, C.Holds E σ → (C.whlBody sb c E).2 = true → eval σ c ≠ 0 →
      fits L b σ = true ∧ C.Holds (C.whlBody sb c E).1 (run b σ) := by
    intro E σ hE hf hc
    obtain ⟨E', h1, h2⟩ := refine_sound hv c true hE (by simp [hc])
    simp only [whlBody, h1] at hf ⊢
    exact hsb E' σ h2 hf
  have hvcase : (C.whlBody sb c (C.havoc E (assigned b))).2 = true →
      whileFits c (fits L b) (run b) fuel σ = true ∧
        C.Holds (C.havoc E (assigned b)) (runWhile c (run b) fuel σ) := by
    intro hf
    have := while_inv c (fits L b) (run b)
      (fun σ' => ∀ y, y ∉ assigned b → σ'.get y = σ.get y)
      (fun σ' hq hc => by
        have hEh := holds_havoc hv (assigned b) hE hq
        obtain ⟨E', h1, h2⟩ := refine_sound hv c true hEh (by simp [hc])
        simp only [whlBody, h1] at hf
        refine ⟨(hsb E' σ' h2 hf).1, fun y hy => ?_⟩
        rw [run_get b σ' y hy]
        exact hq y hy)
      fuel σ (fun _ _ => rfl)
    exact ⟨this.1, holds_havoc hv _ hE this.2⟩
  generalize hr : C.whlStep sb c fuel b E = r at hfl ⊢
  dsimp only [whlStep] at hr
  split at hr
  · split at hr
    · rename_i hcond
      subst hr
      exact kleene_while (C.whlBody sb c) c (fits L b) (run b) hbody (min fuel kcap) E fuel σ hE
        hcond.1 (hcond.2.imp (fun h => by omega) id)
    · subst hr
      exact hvcase hfl
  · subst hr
    exact hvcase hfl

theorem step_sound (hv : C.Valid) (L : Layout)
    (hcap : ∀ a o c, L.arrs[a]? = some (o, c) → C.cap a ≤ c) :
    ∀ (s : Stmt) (E : Env) (σ : State), C.Holds E σ → (C.step s E).2 = true →
      fits L s σ = true ∧ C.Holds (C.step s E).1 (run s σ)
  | .skip, _, _, h, _ => ⟨rfl, h⟩
  | .assign x e, E, σ, h, _ | .declassify x e, E, σ, h, _ =>
    ⟨rfl, holds_setV hv h
      (by simp only [run]; rw [State.get_set]; simp only [ite_true]; exact aeval_mem h e)
      (fun y hy => by simp only [run]; rw [State.get_set]; simp [Ne.symm hy])⟩
  | .load x a i, E, σ, h, _ =>
    ⟨rfl, holds_setV hv h (Itv.mem_top _)
      (fun y hy => by simp only [run]; rw [State.get_set]; simp [Ne.symm hy])⟩
  | .store a i e, E, σ, h, hf => by
    refine ⟨?_, holds_congr (fun _ => rfl) h⟩
    simp only [step, decide_eq_true_eq] at hf
    simp only [fits]
    split
    · rename_i o c hc
      have h1 := hcap a o c hc
      have h2 := (aeval_mem h i).2
      simp only [decide_eq_true_eq]
      omega
    · rfl
  | .seq s t, E, σ, h, hf => by
    simp only [step, Bool.and_eq_true] at hf ⊢
    obtain ⟨h1, h2⟩ := step_sound hv L hcap s E σ h hf.1
    obtain ⟨h3, h4⟩ := step_sound hv L hcap t _ _ h2 hf.2
    refine ⟨?_, h4⟩
    simp only [fits, h1, h3, Bool.and_self]
  | .ite c s t, E, σ, h, hf => by
    by_cases hc : eval σ c ≠ 0
    · obtain ⟨E1, r1, hE1⟩ := refine_sound hv c true h (by simp [hc])
      have hfit : fits L (.ite c s t) σ = fits L s σ := by simp [fits, hc]
      have hrun : run (.ite c s t) σ = run s σ := by simp [run, hc]
      rw [hfit, hrun]
      simp only [step, r1] at hf ⊢
      cases r2 : C.refine E c false with
      | none =>
        simp only [r2] at hf ⊢
        exact step_sound hv L hcap s E1 σ hE1 hf
      | some E2 =>
        simp only [r2, Bool.and_eq_true] at hf ⊢
        obtain ⟨a, b⟩ := step_sound hv L hcap s E1 σ hE1 hf.1
        exact ⟨a, holds_join_left b⟩
    · simp only [ne_eq, Decidable.not_not] at hc
      obtain ⟨E2, r2, hE2⟩ := refine_sound hv c false h (by simp [hc])
      have hfit : fits L (.ite c s t) σ = fits L t σ := by simp [fits, hc]
      have hrun : run (.ite c s t) σ = run t σ := by simp [run, hc]
      rw [hfit, hrun]
      simp only [step, r2] at hf ⊢
      cases r1 : C.refine E c true with
      | none =>
        simp only [r1] at hf ⊢
        exact step_sound hv L hcap t E2 σ hE2 hf
      | some E1 =>
        simp only [r1, Bool.and_eq_true] at hf ⊢
        obtain ⟨a, b⟩ := step_sound hv L hcap t E2 σ hE2 hf.2
        exact ⟨a, holds_join_right b⟩
  | .loop i lo hi b, E, σ, h, hf =>
    loopStep_sound hv L (C.step b) i lo hi b (step_sound hv L hcap b) E σ h hf
  | .whl c fuel b, E, σ, h, hf =>
    whlStep_sound hv L (C.step b) c fuel b (step_sound hv L hcap b) E σ h hf

end Ctx

/-! ## The check is sound -/

theorem capInv (cap : Arr → Nat) : ∀ (ns : List Arr) (acc : List (Arr × Nat × Nat) × Nat),
    (∀ x ∈ acc.1, x.2.2 = cap x.1) →
    ∀ x ∈ (ns.foldl (fun (acc : List (Arr × Nat × Nat) × Nat) a =>
        (acc.1 ++ [(a, acc.2, cap a)], acc.2 + 8 * cap a)) acc).1, x.2.2 = cap x.1
  | [], _, h => h
  | a :: ns, acc, h => capInv cap ns _ (by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h x hx
      · rfl)

/-- Each array's capacity in `layout s caps` is `capOf caps`. -/
theorem layout_cap (s : Stmt) (caps : List (Arr × Nat)) (a : Arr) (o c : Nat)
    (h : (layout s caps).arrs[a]? = some (o, c)) : capOf caps a = c := by
  unfold layout at h
  simp only at h
  rcases foldl_insert_getElem? _ (fun _ _ => rfl) _ _ _ _ h with h | h
  · exact (capInv (capOf caps) _ ([], _) (by simp) _ h).symm
  · simp at h

/-- If the check passes, every store of every run of `s` lands below its array's capacity in
`layout s caps`. -/
theorem fits_of_storesFit {s : Stmt} {caps : List (Arr × Nat)} (h : storesFit s caps = true)
    (σ : State) : fits (layout s caps) s σ = true := by
  simp only [storesFit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv : (Ctx.mk' (relevant s) (capOf caps)).Valid := ⟨Nat.le_refl _, h.1⟩
  exact (Ctx.step_sound hv (layout s caps)
    (fun a o c hc => Nat.le_of_eq (layout_cap s caps a o c hc)) s _ σ (Ctx.holds_top σ) h.2).1

end WasmProof.Bound
