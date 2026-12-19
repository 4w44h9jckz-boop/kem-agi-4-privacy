import WasmProof.Main
import WasmProof.Roundtrip

/-!
# The emitter's theorems in the form the KEM files use

`MLKEM.lean`, `XWing.lean`, `Frodo.lean` and the files of the other families join the emitter's
theorems with `spec/kem`'s, for the layout `emit-wasm` uses (`layout s caps`). The pieces they
share:

- `wasm_run`: what `run(base)` does: the result, the memory and the trace of `emit_correct`;
  when the stores fit, the block holds `run s σ`; and the stores fit when the IR's run stays
  within the capacities (`Within`).
- `wasm_run_total`: the same when every store of every run fits (`fits` for every state, as
  `Bound.fits_of_storesFit` gives): `run(base)` returns (`runResult true`) and the block holds
  `run s σ`.
- `wasm_ct_related`: the constant-time conclusion for a program whose IR theorem is `ct_sound`'s
  (`Related`): two runs on blocks whose states agree on the public part give the same result and
  trace, unless the IR's traces differ at a `declassify` (`Diverge`).
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- What `run(base)` does, for the layout `layout s caps`: the result, the memory and the trace
are those of `emit_correct`; when the stores fit (the run returns), the block holds `run s σ`;
and the stores fit when the IR's run stays within the capacities. -/
theorem wasm_run {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout s caps) s σ), mem', t ++ ST (layout s caps) base 0 s σ)) ∧
      (fits (layout s caps) s σ = true → Enc (layout s caps) base (run s σ) mem') ∧
      (Within (layout s caps) (run s σ) → fits (layout s caps) s σ = true) := by
  obtain ⟨F, mem', -, ho, he, hr⟩ := emit_correct_layout hc hE hm h32 t depth
  exact ⟨F, mem', ho, hr, he, fun hw => fits_of_within s σ hw⟩

/-- `wasm_run` when every store of every run fits: `run(base)` returns with no values, leaves
the memory outside the block as it was, and the block holds `run s σ`. -/
theorem wasm_run_total {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M) (hfit : ∀ σ, fits (layout s caps) s σ = true)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem', t ++ ST (layout s caps) base 0 s σ)) ∧
      Enc (layout s caps) base (run s σ) mem' := by
  obtain ⟨F, mem', ho, hr, he, -⟩ := wasm_run hc hE hm h32 t depth
  exact ⟨F, mem', ho, fun fuel hF => by rw [hr fuel hF, hfit σ], he (hfit σ)⟩

/-- For a program whose IR theorem is `ct_sound`'s: two runs on blocks whose states agree on the
public part give the same result and the same trace, unless the IR's traces differ at a
`declassify` (`Diverge`). -/
theorem wasm_ct_related {s : Stmt} {caps : List (Arr × Nat)} {M : Module} {P : Policy}
    (hct : ∀ σ₁ σ₂, LowEq P σ₁ σ₂ → Related P (CT.exec .std s σ₁) (CT.exec .std s σ₂))
    (hc : compile (layout s caps) s = .ok M)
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
  · exact Or.inl (emit_trace_layout hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ heq t depth)
  · exact Or.inr hdv

end WasmProof
