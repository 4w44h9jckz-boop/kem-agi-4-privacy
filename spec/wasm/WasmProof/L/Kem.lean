import WasmProof.Kem
import WasmProof.L.Main
import WasmProof.L.Roundtrip

/-!
# The second emitter's theorems in the form the KEM files use

`L/MLKEM.lean`, `L/XWing.lean` and `L/Frodo.lean` join the theorems of the second emitter
(`compileL`) with `spec/kem`'s, for the layout `emit-wasm --locals` uses (`layout s caps`). The
pieces they share are those of `Kem.lean` for `compileL`, with `STL` in place of `ST`:

- `wasmL_run`: what `run(base)` does: the result, the memory and the trace of `emitL_correct`;
  when the stores fit, the block holds `run s σ`; and the stores fit when the IR's run stays
  within the capacities (`Within`).
- `wasmL_run_total`: the same when every store of every run fits (`fits` for every state):
  `run(base)` returns (`runResult true`) and the block holds `run s σ`.
- `wasmL_ct_related`: the constant-time conclusion for a program whose IR theorem is
  `ct_sound`'s (`Related`): two runs on blocks whose states agree on the public part give the
  same result and trace, unless the IR's traces differ at a `declassify` (`Diverge`).
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- What `run(base)` of the second emitter's module does, for the layout `layout s caps`: the
result, the memory and the trace are those of `emitL_correct`; when the stores fit (the run
returns), the block holds `run s σ`; and the stores fit when the IR's run stays within the
capacities. -/
theorem wasmL_run {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout s caps) s σ), mem', t ++ STL (layout s caps) base s σ)) ∧
      (fits (layout s caps) s σ = true → Enc (layout s caps) base (run s σ) mem') ∧
      (Within (layout s caps) (run s σ) → fits (layout s caps) s σ = true) := by
  obtain ⟨F, mem', -, ho, he, hr⟩ := emitL_correct_layout hc hE hm h32 t depth
  exact ⟨F, mem', ho, hr, he, fun hw => fits_of_within s σ hw⟩

/-- `wasmL_run` when every store of every run fits: `run(base)` returns with no values, leaves
the memory outside the block as it was, and the block holds `run s σ`. -/
theorem wasmL_run_total {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M) (hfit : ∀ σ, fits (layout s caps) s σ = true)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem', t ++ STL (layout s caps) base s σ)) ∧
      Enc (layout s caps) base (run s σ) mem' := by
  obtain ⟨F, mem', ho, hr, he, -⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨F, mem', ho, fun fuel hF => by rw [hr fuel hF, hfit σ], he (hfit σ)⟩

/-- For a program whose IR theorem is `ct_sound`'s: two runs of the second emitter's module on
blocks whose states agree on the public part give the same result and the same trace, unless
the IR's traces differ at a `declassify` (`Diverge`). -/
theorem wasmL_ct_related {s : Stmt} {caps : List (Arr × Nat)} {M : Module} {P : Policy}
    (hct : ∀ σ₁ σ₂, LowEq P σ₁ σ₂ → Related P (CT.exec .std s σ₁) (CT.exec .std s σ₂))
    (hc : compileL (layout s caps) s = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq P σ₁ σ₂) {base : UInt32} {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout s caps) base σ₁ mem₁) (hm₁ : base.toNat + (layout s caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout s caps) base σ₂ mem₂) (hm₂ : base.toNat + (layout s caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std s σ₁).2 (CT.exec .std s σ₂).2 := by
  rcases hct σ₁ σ₂ hlow with ⟨heq, -⟩ | hdv
  · exact Or.inl (emitL_trace_layout hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ heq t depth)
  · exact Or.inr hdv

end WasmProof
