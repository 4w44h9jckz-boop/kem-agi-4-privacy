import WasmProof.Kem
import KemImpl.Kopis

/-!
# Kopis-768 in Wasm: constant time

Kopis-768's key generation, encapsulation and decapsulation modules.

`kopis768_keygen_wasm_ct`, `kopis768_encaps_wasm_ct`, `kopis768_decaps_wasm_ct`: two runs on blocks
whose states agree on the public part (the policies of `KemImpl.Kopis`) give the same result and the
same trace (`kopis768_*_ct`).

The interval analysis does not pass on any of the three. TurboSHAKE's squeeze stores byte
`to * 136 + tj` of each block under the condition `ltBit (to * 136 + tj) outLen`, and the analysis
narrows a condition `ltBit e K` only when `e` is a variable, so it bounds the index by the end of
the block, past the output's capacity.

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.Kopis

open Wasm WasmEmit CT
open KemImpl.Kopis (keygen encaps decaps keygenPolicy encapsPolicy decapsPolicy kopis768_keygen_ct
  kopis768_encaps_ct kopis768_decaps_ct)
open KemSpec.Kopis (kopis768)

/-! ## Constant time -/

/-- Kopis-768's key generation module: two runs on blocks whose states agree on the public part
(`keygenPolicy`) give the same result and the same trace (`kopis768_keygen_ct`). -/
theorem kopis768_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen kopis768) caps) (keygen kopis768) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq keygenPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen kopis768) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen kopis768) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen kopis768) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen kopis768) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout kopis768_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Kopis-768's encapsulation module: two runs on blocks whose states agree on the public part
(`encapsPolicy`) give the same result and the same trace (`kopis768_encaps_ct`). -/
theorem kopis768_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encaps kopis768) caps) (encaps kopis768) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq encapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps kopis768) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps kopis768) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps kopis768) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps kopis768) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout kopis768_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Kopis-768's decapsulation module: two runs on blocks whose states agree on the public part
(`decapsPolicy`) give the same result and the same trace (`kopis768_decaps_ct`). -/
theorem kopis768_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decaps kopis768) caps) (decaps kopis768) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq decapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps kopis768) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps kopis768) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps kopis768) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps kopis768) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout kopis768_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.Kopis
