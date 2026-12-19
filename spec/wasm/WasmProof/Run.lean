import Wasm.Exec

/-!
# Runs of instruction sequences that end

`Runs I d code st st' o` says that `code` from `st` ends in `st'` with outcome `o`, given enough
fuel, and that `o` is not `exhausted`. By `exec_fuel_mono` the same holds for every larger fuel,
so runs compose (`Runs.append`) without fuel arithmetic in the proofs that use them. The trace
is kept as a list (`Trace.snoc`).

Then one lemma per instruction form the emitter uses: what one step of it does to the state.
-/

namespace WasmProof

open Wasm

abbrev WState := Wasm.State (List Event)

/-- `code` runs from `st` to `st'` and ends with `o`, which is not `exhausted`. -/
def Runs (I : Inst) (d : Nat) (code : List Instr) (st st' : WState) (o : Outcome) : Prop :=
  o ≠ .exhausted ∧ ∃ F, exec I Trace.snoc F d code st = (st', o)

section
variable {I : Inst} {d : Nat}

theorem Runs.fuel {code : List Instr} {st st' : WState} {o : Outcome}
    (h : Runs I d code st st' o) : ∃ F, ∀ G, F ≤ G → exec I Trace.snoc G d code st = (st', o) := by
  obtain ⟨ho, F, hF⟩ := h
  refine ⟨F, fun G hG => ?_⟩
  rw [exec_fuel_mono I Trace.snoc F G d code st hG (by rw [hF]; exact ho), hF]

theorem Runs.nil (st : WState) : Runs I d [] st st .normal :=
  ⟨nofun, 0, exec_nil I Trace.snoc 0 d st⟩

theorem Runs.append {c₁ c₂ : List Instr} {st st₁ st₂ : WState} {o : Outcome}
    (h₁ : Runs I d c₁ st st₁ .normal) (h₂ : Runs I d c₂ st₁ st₂ o) :
    Runs I d (c₁ ++ c₂) st st₂ o := by
  obtain ⟨-, F, hF⟩ := h₁
  obtain ⟨ho, G, hG⟩ := h₂
  exact ⟨ho, F + G, by rw [exec_append_normal I Trace.snoc F G d c₁ c₂ st st₁ hF
    (by rw [hG]; exact ho), hG]⟩

theorem Runs.append_abrupt {c₁ : List Instr} (c₂ : List Instr) {st st₁ : WState} {o : Outcome}
    (h₁ : Runs I d c₁ st st₁ o) (hn : o ≠ .normal) : Runs I d (c₁ ++ c₂) st st₁ o := by
  obtain ⟨ho, F, hF⟩ := h₁
  exact ⟨ho, F + 0, exec_append_abrupt I Trace.snoc F 0 d c₁ c₂ st st₁ o hF hn ho⟩

/-- A step of a data instruction that goes on. -/
theorem Runs.step {i : Instr} {is : List Instr} {st st' st'' : WState} {o : Outcome}
    (hs : ∀ F, exec I Trace.snoc (F + 1) d (i :: is) st = exec I Trace.snoc F d is st')
    (h : Runs I d is st' st'' o) : Runs I d (i :: is) st st'' o := by
  obtain ⟨ho, F, hF⟩ := h
  exact ⟨ho, F + 1, by rw [hs, hF]⟩

end

end WasmProof
