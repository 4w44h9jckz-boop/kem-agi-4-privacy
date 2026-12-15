import CT.Logic
import KemSpec.MLKEM
import KemImpl.MLKEM.Poly

/-!
# Reading specification values out of a program state

The correctness theorems of `KemImpl.Correct` say that running a program turns the values its
inputs stand for into the values the specification computes. These are the readings:

- `bytesOf σ A o n`: cells `[o, o + n)` of array `A` as a byte string, one byte per cell (the
  layout of every program's inputs and outputs, `KemSpec.Bytes.toWords`);
- `polyOf σ A o`: cells `[o, o + 256)` as the coefficients of an ML-KEM polynomial;
- `IsBytes σ A o n` and `IsCoeffs σ A o`: those cells hold bytes, or coefficients below `q`.

`Loc.base σ l` is the index a `Loc`'s offset evaluates to, and `eval_addOff` reads the indices
the builders compute.

The spec functions are `Id.run do` programs with `for` loops over ranges; `idRun_forIn_range`
turns such a loop into a `List.foldl`.
-/

namespace KemImpl.Correct
open CT KemSpec

/-- Cells `[o, o + n)` of `A` as bytes (the low 8 bits of each cell). -/
def bytesOf (σ : State) (A : Arr) (o n : Nat) : Bytes :=
  ⟨Array.ofFn (n := n) fun i => (σ.cell A (o + i.val)).toUInt8⟩

/-- Cells `[o, o + 256)` of `A` as polynomial coefficients. -/
def polyOf (σ : State) (A : Arr) (o : Nat) : MLKEM.Poly :=
  Array.ofFn (n := 256) fun i => (σ.cell A (o + i.val)).toNat

/-- Every cell of `[o, o + n)` holds a byte. -/
def IsBytes (σ : State) (A : Arr) (o n : Nat) : Prop := ∀ i < n, (σ.cell A (o + i)).toNat < 256

/-- Every cell of `[o, o + 256)` holds a coefficient below `q`. -/
def IsCoeffs (σ : State) (A : Arr) (o : Nat) : Prop :=
  ∀ i < 256, (σ.cell A (o + i)).toNat < MLKEM.q

theorem size_bytesOf (σ : State) (A : Arr) (o n : Nat) : (bytesOf σ A o n).size = n := by
  simp [bytesOf, ByteArray.size]

theorem size_polyOf (σ : State) (A : Arr) (o : Nat) : (polyOf σ A o).size = 256 := by
  simp [polyOf]

theorem bytesOf_get (σ : State) (A : Arr) (o n i : Nat) (hi : i < n) :
    (bytesOf σ A o n)[i]! = (σ.cell A (o + i)).toUInt8 := by
  unfold bytesOf
  rw [getElem!_pos _ _ (by simp [ByteArray.size]; exact hi)]
  simp [ByteArray.getElem_eq_getElem_data]

theorem polyOf_get (σ : State) (A : Arr) (o i : Nat) (hi : i < 256) :
    (polyOf σ A o)[i]! = (σ.cell A (o + i)).toNat := by
  simp [polyOf, hi]

/-- Two readings are equal when the cells are. -/
theorem bytesOf_congr (σ τ : State) (A B : Arr) (o p n : Nat)
    (h : ∀ i < n, τ.cell B (p + i) = σ.cell A (o + i)) : bytesOf τ B p n = bytesOf σ A o n := by
  unfold bytesOf
  congr 1
  exact Array.ext (by simp) (fun i h1 _ => by simp at h1; simp [h i h1])

theorem polyOf_congr (σ τ : State) (A B : Arr) (o p : Nat)
    (h : ∀ i < 256, τ.cell B (p + i) = σ.cell A (o + i)) : polyOf τ B p = polyOf σ A o := by
  unfold polyOf
  exact Array.ext (by simp) (fun i h1 _ => by simp at h1; simp [h i h1])

/-! ## Places -/

open KemImpl.MLKEM (Loc addOff)

/-- The index a place's offset evaluates to. -/
def Loc.base (σ : State) (l : Loc) : Nat := (eval σ l.off).toNat

theorem eval_addOff (σ : State) (o i : Exp) : eval σ (addOff o i) = eval σ o + eval σ i := by
  unfold addOff
  split
  · show eval σ i = (0 : Word) + eval σ i
    simp
  · rfl

/-- The index `o + i` of a place, when it does not wrap around. -/
theorem toNat_eval_addOff (σ : State) (o i : Exp) (h : (eval σ o).toNat + (eval σ i).toNat < 2 ^ 64) :
    (eval σ (addOff o i)).toNat = (eval σ o).toNat + (eval σ i).toNat := by
  rw [eval_addOff, UInt64.toNat_add]
  exact Nat.mod_eq_of_lt h

/-! ## `for` loops of the specification -/

theorem idRun_forIn_range {β : Type} (n : Nat) (init : β) (f : Nat → β → β) :
    (Id.run do
      let mut s := init
      for i in [0:n] do
        s := f i s
      return s) = (List.range n).foldl (fun s i => f i s) init := by
  simp [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']

end KemImpl.Correct
