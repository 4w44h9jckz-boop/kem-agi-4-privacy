import WasmProof.Run
import WasmEmit.Emit

/-!
# What the proof that the Wasm emitter is correct talks about (PLAN 14.3)

The module `compile L s` returns has one function, `run(base)`, whose body is `compileS L 0 s`.
Its context block sits in linear memory at `base`. These definitions say what the block holds
and what the run leaves on the trace.

- `LayoutWF`: what the layout must satisfy (the same conditions as `spec/a64`'s proof):
  variable slots are distinct and below the hidden slots, and each array sits after the slots,
  8-aligned, inside the block, apart from the others. `layout` satisfies it
  (`WasmProof.layout_wf`).
- `Enc L base σ m`: the block at `base` in `m` holds the IR state `σ`: each variable in its
  slot, and each array at its offset, no longer than its capacity, with zeros up to the
  capacity.
- `LocOK base l`: the function's five locals, `base` in local 0 and `i64` scratch values in
  the other four.
- `Keep L base depth m m'`: `m'` has the size of `m`, the same bytes outside the block, and the
  same hidden slots of the loop nesting depths below `depth`.
- `fits L s σ`: every store of the run of `s` from `σ` lands below its array's capacity. When
  it does not, the emitted code ends at `unreachable`; the interpreter grows the array instead.
- `ET` and `ST`: the events the code of an expression and of a statement adds to the trace,
  written from the IR state. `ST` follows the code instruction by instruction; `simS` proves
  that the code adds these events, and `Trace.lean` that equal IR traces give equal events.
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- What the layout must satisfy. `layout` satisfies it (`layout_wf`). -/
structure LayoutWF (L : Layout) : Prop where
  slot_lt : ∀ (v : Var) (k : Nat), L.slots[v]? = some k → k < L.hidden
  slot_inj : ∀ (v w : Var) (k : Nat), L.slots[v]? = some k → L.slots[w]? = some k → v = w
  hidden_le : L.hidden ≤ L.nslots
  size_ge : 8 * L.nslots ≤ L.size
  arr_in : ∀ (a : Arr) (o c : Nat), L.arrs[a]? = some (o, c) →
    8 * L.nslots ≤ o ∧ o % 8 = 0 ∧ 1 ≤ c ∧ o + 8 * c ≤ L.size
  arr_disj : ∀ (a b : Arr) (oa ca ob cb : Nat), L.arrs[a]? = some (oa, ca) →
    L.arrs[b]? = some (ob, cb) →
    a ≠ b → oa + 8 * ca ≤ ob ∨ ob + 8 * cb ≤ oa

/-- The block at `base` holds the IR state `σ`. -/
def Enc (L : Layout) (base : UInt32) (σ : CT.State) (m : Mem) : Prop :=
  (∀ (v : Var) (k : Nat), L.slots[v]? = some k → m.read (base.toNat + 8 * k) 8 = σ.get v) ∧
  (∀ (a : Arr) (o c : Nat), L.arrs[a]? = some (o, c) →
    (σ.arr a).size ≤ c ∧ ∀ j, j < c → m.read (base.toNat + o + 8 * j) 8 = (σ.arr a).getD j 0)

/-- The locals of `run`: `base` in local 0, and an `i64` in each of the four scratch locals. -/
def LocOK (base : UInt32) (l : Array Val) : Prop :=
  l.size = 5 ∧ l[0]? = some (.i32 base) ∧ ∀ k, 1 ≤ k → k < 5 → ∃ w, l[k]? = some (.i64 w)

/-- `j` is not a byte of the block. -/
def Outside (L : Layout) (base : UInt32) (j : Nat) : Prop :=
  j < base.toNat ∨ base.toNat + L.size ≤ j

/-- What a statement's code keeps: the memory's size, its bytes outside the block, and the
hidden slots of the nesting depths below `depth`. -/
def Keep (L : Layout) (base : UInt32) (depth : Nat) (m m' : Mem) : Prop :=
  m'.size = m.size ∧ (∀ j, Outside L base j → m'.byte j = m.byte j) ∧
  ∀ k, L.hidden ≤ k → k < L.hidden + 3 * depth →
    m'.read (base.toNat + 8 * k) 8 = m.read (base.toNat + 8 * k) 8

/-! ## Stores within capacity -/

def loopFits (f : CT.State → Bool) (g : CT.State → CT.State) (i : Var) (lo : Word) :
    Nat → Nat → CT.State → Bool
  | 0, _, _ => true
  | n + 1, k, σ =>
    f (σ.set i (lo + k.toUInt64)) &&
      loopFits f g i lo n (k + 1) (g (σ.set i (lo + k.toUInt64)))

def whileFits (c : Exp) (f : CT.State → Bool) (g : CT.State → CT.State) :
    Nat → CT.State → Bool
  | 0, _ => true
  | n + 1, σ => if eval σ c ≠ 0 then f σ && whileFits c f g n (g σ) else true

/-- Every store of the run of `s` from `σ` lands below its array's capacity. -/
def fits (L : Layout) : Stmt → CT.State → Bool
  | .store a i _, σ =>
    match L.arrs[a]? with
    | some (_, c) => decide ((eval σ i).toNat < c)
    | none => true
  | .seq s t, σ => fits L s σ && fits L t (run s σ)
  | .ite c s t, σ => if eval σ c ≠ 0 then fits L s σ else fits L t σ
  | .loop i lo hi b, σ =>
    loopFits (fits L b) (run b) i (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ
  | .whl c fuel b, σ => whileFits c (fits L b) (run b) fuel σ
  | _, _ => true

/-! ## The trace of the emitted code -/

/-- The event of an 8-byte access at byte offset `off` of the block. -/
def slotE (base : UInt32) (off : Nat) : Event := .mem (base.toNat + off) 8

/-- The byte offset of `x`'s slot (0 if it has none, which `compile` refuses). -/
def varOffD (L : Layout) (x : Var) : Nat := 8 * (L.slots[x]?.getD 0)

/-- An array's byte offset and capacity (`(0, 0)` if it has none, which `compile` refuses). -/
def arrD (L : Layout) (a : Arr) : Nat × Nat := L.arrs[a]?.getD (0, 0)

/-- The events of `/` or `%` (`op`) on `a` and `b`: the branch on `b = 0`, then the division
when `b ≠ 0`. -/
def divE (op : IBinOp) (a b : Word) : List Event :=
  .branch (decide (b = 0)) :: (if b = 0 then [] else [.divrem op (.i64 a) (.i64 b)])

def opE : BinOp → Word → Word → List Event
  | .div, a, b => divE .div_u a b
  | .mod, a, b => divE .rem_u a b
  | _, _, _ => []

/-- The events of the code of `e`. -/
def ET (L : Layout) (base : UInt32) (σ : CT.State) : Exp → List Event
  | .const _ => []
  | .var x => [slotE base (varOffD L x)]
  | .bin op a b => ET L base σ a ++ ET L base σ b ++ opE op (eval σ a) (eval σ b)
  | .un _ a => ET L base σ a

/-- The events of the iterations of a `for` loop from iteration `k`, `n` of them left: each
reads `k` and the count, branches, sets the loop variable, runs the body (`f`) and adds 1 to
`k`; the last reads `k` and the count and leaves. -/
def loopTr (base : UInt32) (aLo aN aK offI : Nat) (f : CT.State → List Event)
    (fit : CT.State → Bool) (g : CT.State → CT.State) (i : Var) (lo : Word) :
    Nat → Nat → CT.State → List Event
  | 0, _, _ => [slotE base aK, slotE base aN, .branch true]
  | n + 1, k, σ =>
    [slotE base aK, slotE base aN, .branch false, slotE base aLo, slotE base aK, slotE base offI] ++
      f (σ.set i (lo + k.toUInt64)) ++
      (if fit (σ.set i (lo + k.toUInt64)) then
        [slotE base aK, slotE base aK] ++
          loopTr base aLo aN aK offI f fit g i lo n (k + 1) (g (σ.set i (lo + k.toUInt64)))
      else [])

/-- The events of the rounds of a `while` loop with `n` rounds of fuel left. -/
def whileTr (L : Layout) (base : UInt32) (aF : Nat) (c : Exp) (f : CT.State → List Event)
    (fit : CT.State → Bool) (g : CT.State → CT.State) : Nat → CT.State → List Event
  | 0, _ => [slotE base aF, .branch true]
  | n + 1, σ =>
    [slotE base aF, .branch false, slotE base aF, slotE base aF] ++ ET L base σ c ++
      [.branch (decide (eval σ c = 0))] ++
      (if eval σ c ≠ 0 then
        f σ ++ (if fit σ then whileTr L base aF c f fit g n (g σ) else [])
      else [])

/-- The events of the code of `s` at loop nesting depth `depth`, up to its end or up to the
`unreachable` of a store past its capacity. -/
def ST (L : Layout) (base : UInt32) : Nat → Stmt → CT.State → List Event
  | _, .skip, _ => []
  | _, .assign x e, σ => ET L base σ e ++ [slotE base (varOffD L x)]
  | _, .declassify x e, σ => ET L base σ e ++ [slotE base (varOffD L x)]
  | _, .load x a i, σ =>
    let iv := (eval σ i).toNat
    ET L base σ i ++
      [slotE base ((arrD L a).1 + 8 * (if iv < (arrD L a).2 then iv else 0)),
       slotE base (varOffD L x)]
  | _, .store a i e, σ =>
    let iv := (eval σ i).toNat
    ET L base σ i ++ ET L base σ e ++ [.branch (decide ((arrD L a).2 ≤ iv))] ++
      (if iv < (arrD L a).2 then [slotE base ((arrD L a).1 + 8 * iv)] else [])
  | depth, .seq s t, σ =>
    ST L base depth s σ ++ (if fits L s σ then ST L base depth t (run s σ) else [])
  | depth, .ite c s t, σ =>
    ET L base σ c ++ [.branch (decide (eval σ c ≠ 0))] ++
      (if eval σ c ≠ 0 then ST L base depth s σ else ST L base depth t σ)
  | depth, .loop i lo hi b, σ =>
    let aLo := hiddenOff L depth 0
    let aN := hiddenOff L depth 1
    let aK := hiddenOff L depth 2
    ET L base σ lo ++ [slotE base aLo] ++ ET L base σ hi ++
      [slotE base aN, slotE base aN, slotE base aLo, slotE base aN, slotE base aLo,
       slotE base aN, slotE base aK] ++
      loopTr base aLo aN aK (varOffD L i) (ST L base (depth + 1) b) (fits L b) (run b) i
        (eval σ lo) (iters (eval σ lo) (eval σ hi)) 0 σ
  | depth, .whl c fuel b, σ =>
    slotE base (hiddenOff L depth 0) ::
      whileTr L base (hiddenOff L depth 0) c (ST L base (depth + 1) b) (fits L b) (run b) fuel σ

end WasmProof
