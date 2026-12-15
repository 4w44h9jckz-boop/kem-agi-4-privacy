import KemSpec.Refine
import KemImpl.MLKEM
import KemImpl.XWing
import KemImpl.Correct.Views

/-!
# The programs as `DetKEM`s

A program of the constant-time language reads its inputs from arrays, one byte per cell, and
leaves its outputs in arrays. `progMLKEM p` and `progXWing` run the key generation,
encapsulation and decapsulation programs that way, with the array names `KemCheck` uses for the
test vectors, so that `KemSpec.RefinesOn` can compare them with `KemSpec.MLKEM.det p` and
`KemSpec.XWing.det`. An optimized program is read the same way: it is correct when its
`DetKEM` refines the specification, or refines one of these (`KemSpec.RefinesOn.trans`).

`GenMatrixOK` states what `genMatrixS` computes; the K-PKE proofs take it as a hypothesis, and
`KemImpl.Correct.GenMatrix` proves it.
-/

namespace KemImpl.Correct
open CT KemSpec

/-- The state a program starts from: each byte string in its array, one byte per cell, and
every variable 0. -/
def progInputs (ins : List (Arr × Bytes)) : State :=
  State.ofInputs [] (ins.map fun p => (p.1, p.2.toWords))

/-- The first `n` cells of array `a`, as bytes. -/
def progOutput (σ : State) (a : Arr) (n : Nat) : Bytes := Bytes.ofWords (σ.take a n)

/-- ML-KEM's key generation, encapsulation and decapsulation programs for parameter set `p`.
Decapsulation gets the copy of `ek` inside `dk` as its own array (`decapsProg`). -/
def progMLKEM (p : MLKEM.Params) : DetKEM where
  keyGen c :=
    let σ := run (MLKEM.keyGenProg p) (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])
    (progOutput σ "ek" p.ekLen, progOutput σ "dk" p.dkLen)
  encaps ek m :=
    let σ := run (MLKEM.encapsProg p) (progInputs [("ek", ek), ("m", m)])
    (progOutput σ "ss" 32, progOutput σ "ct" p.ctLen)
  decaps dk c :=
    let σ := run (MLKEM.decapsProg p)
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)])
    progOutput σ "ss" 32

/-- X-Wing's programs. The decapsulation key is the seed, so key generation returns it as it
is. -/
def progXWing : DetKEM where
  keyGen sk := (progOutput (run XWing.keyGenProg (progInputs [("sk", sk)])) "pk" 1216, sk)
  encaps pk e :=
    let σ := run XWing.encapsProg (progInputs [("pk", pk), ("eseed", e)])
    (progOutput σ "ss" 32, progOutput σ "ct" 1120)
  decaps sk ct := progOutput (run XWing.decapsProg (progInputs [("sk", sk), ("ct", ct)])) "ss" 32

/-! ## Reading inputs and outputs -/

theorem arr_setArr (σ : State) (a b : Arr) (xs : Array Word) :
    (σ.setArr b xs).arr a = if b = a then xs else σ.arr a := by
  simp [State.arr, State.setArr, Std.HashMap.getD_insert]

theorem get_setArr (σ : State) (a : Arr) (xs : Array Word) (x : Var) :
    (σ.setArr a xs).get x = σ.get x := rfl

private theorem fold_arr_not_mem (l : List (Arr × Array Word)) (a : Arr)
    (h : a ∉ l.map Prod.fst) (σ : State) :
    (l.foldl (fun σ p => σ.setArr p.1 p.2) σ).arr a = σ.arr a := by
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih h.2, arr_setArr, ite_eq_right (Ne.symm h.1)]

private theorem fold_arr_mem (l : List (Arr × Array Word)) (a : Arr) (xs : Array Word)
    (hnd : (l.map Prod.fst).Nodup) (h : (a, xs) ∈ l) (σ : State) :
    (l.foldl (fun σ p => σ.setArr p.1 p.2) σ).arr a = xs := by
  induction l generalizing σ with
  | nil => cases h
  | cons p l ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with h | h
    · subst h
      rw [fold_arr_not_mem l a hnd.1, arr_setArr, ite_eq_left rfl]
    · exact ih hnd.2 h _

private theorem fold_get (l : List (Arr × Array Word)) (σ : State) (x : Var) :
    (l.foldl (fun σ p => σ.setArr p.1 p.2) σ).get x = σ.get x := by
  induction l generalizing σ with
  | nil => rfl
  | cons p l ih => rw [List.foldl_cons, ih]; rfl

theorem get_progInputs (ins : List (Arr × Bytes)) (x : Var) : (progInputs ins).get x = 0 := by
  unfold progInputs State.ofInputs
  rw [List.foldl_nil, fold_get]; simp [State.get]

theorem arr_progInputs (ins : List (Arr × Bytes)) (a : Arr) (b : Bytes)
    (hnd : (ins.map Prod.fst).Nodup) (h : (a, b) ∈ ins) : (progInputs ins).arr a = b.toWords := by
  unfold progInputs State.ofInputs
  rw [List.foldl_nil]
  refine fold_arr_mem _ a _ ?_ (List.mem_map.mpr ⟨(a, b), h, rfl⟩) _
  rw [List.map_map]; exact hnd

theorem toUInt8_toUInt64' (x : UInt8) : x.toUInt64.toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt x)

theorem cell_progInputs (ins : List (Arr × Bytes)) (a : Arr) (b : Bytes)
    (hnd : (ins.map Prod.fst).Nodup) (h : (a, b) ∈ ins) (j : Nat) (hj : j < b.size) :
    (progInputs ins).cell a j = b[j].toUInt64 := by
  unfold State.cell
  rw [arr_progInputs ins a b hnd h]
  unfold Bytes.toWords
  have hj' : j < (b.data.map (·.toUInt64)).size := by
    rw [Array.size_map]; exact hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj', Option.getD_some,
    Array.getElem_map]
  rfl

theorem bytesOf_progInputs (ins : List (Arr × Bytes)) (a : Arr) (b : Bytes)
    (hnd : (ins.map Prod.fst).Nodup) (h : (a, b) ∈ ins) :
    bytesOf (progInputs ins) a 0 b.size = b := by
  unfold bytesOf
  cases b with
  | mk d =>
    congr 1
    apply Array.ext
    · simp [ByteArray.size]
    · intro i h1 h2
      simp only [Array.getElem_ofFn, Nat.zero_add]
      rw [cell_progInputs ins a ⟨d⟩ hnd h i (by simpa using h1), toUInt8_toUInt64']
      rfl

theorem isBytes_progInputs (ins : List (Arr × Bytes)) (a : Arr) (b : Bytes)
    (hnd : (ins.map Prod.fst).Nodup) (h : (a, b) ∈ ins) : IsBytes (progInputs ins) a 0 b.size := by
  intro i hi
  rw [Nat.zero_add, cell_progInputs ins a b hnd h i hi, UInt8.toNat_toUInt64]
  exact UInt8.toNat_lt _

theorem progOutput_eq (σ : State) (a : Arr) (n : Nat) : progOutput σ a n = bytesOf σ a 0 n := by
  unfold progOutput Bytes.ofWords bytesOf State.take
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp [State.cell]

/-! ## The contract of `genMatrixS` -/

open KemImpl.MLKEM in
/-- `genMatrixS pfx k rho A` (for this `A`) writes `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` at `A[256 (k i + j) ..]`, with
coefficients below `q`, for every `ρ` whose matrix SampleNTT expands within the blocks the
program squeezes. Its other effects are those of any statement: it changes only the variables
and arrays it writes (`CT.run_get_of_not_mem`, `CT.run_arr_of_not_mem`). -/
def GenMatrixOK (pfx : String) (k : Nat) (A : Arr) : Prop :=
  ∀ (rho : Loc) (σ : State),
    rho.arr ∉ (genMatrixS pfx k rho A).wa →
    (∀ x ∈ rho.off.vars, x ∉ (genMatrixS pfx k rho A).wv) →
    Loc.base σ rho + 32 < 2 ^ 64 →
    IsBytes σ rho.arr (Loc.base σ rho) 32 →
    KemSpec.MLKEM.MatrixWithin (sampleBlocks + sampleFuel) k (bytesOf σ rho.arr (Loc.base σ rho) 32) →
    ∀ i < k, ∀ j < k,
      polyOf (run (genMatrixS pfx k rho A) σ) A (256 * (k * i + j)) =
        KemSpec.MLKEM.sampleNTT
          (((bytesOf σ rho.arr (Loc.base σ rho) 32).push j.toUInt8).push i.toUInt8) ∧
      IsCoeffs (run (genMatrixS pfx k rho A) σ) A (256 * (k * i + j))

end KemImpl.Correct
