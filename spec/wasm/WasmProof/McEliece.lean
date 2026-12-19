import WasmProof.Kem
import KemImpl.McEliece
import WasmProof.Fits.McEliece348864Encaps

/-!
# Classic-McEliece-348864 in Wasm: constant time

Classic-McEliece-348864's key generation, encapsulation and decapsulation modules.

- `mceliece348864_decaps_wasm_ct`: two runs on blocks whose states agree on the public part
  (`KemImpl.McEliece.decapPolicy`) give the same result and the same trace
  (`mceliece348864_decaps_ct`).
- `mceliece348864_keygen_wasm_ct`, `mceliece348864_encaps_wasm_ct`: the same, unless the IR's traces
  differ at a `declassify` (`Diverge`): both publish the success bit of each attempt
  (`mceliece348864_keygen_ct`, `mceliece348864_encaps_ct`).
- `mceliece348864_encaps_fits`: with the capacities `emit-wasm` gives the arrays of encapsulation,
  every store of every run lands below its array's capacity, so the module returns on every input
  (`wasm_run_total`).

The interval analysis does not pass on key generation and decapsulation. Both sort or permute with
networks whose indices (`o` and `o + jg` in key generation, `pos` and `pos + gap` in decapsulation)
are computed across loop iterations in ways the intervals do not bound below the array's capacity.

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.McEliece

open Wasm WasmEmit CT
open KemImpl.McEliece (keyGen encap decap keyGenPolicy encapPolicy decapPolicy
  mceliece348864_keygen_ct mceliece348864_encaps_ct mceliece348864_decaps_ct)
open KemSpec.McEliece (mceliece348864)

/-! ## Constant time -/

/-- Classic-McEliece-348864's key generation module: two runs on blocks whose states agree on the
public part (`keyGenPolicy`) give the same result and the same trace, unless the IR's traces differ
at a `declassify` (`mceliece348864_keygen_ct`, `Diverge`). -/
theorem mceliece348864_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keyGen mceliece348864) caps) (keyGen mceliece348864) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq keyGenPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keyGen mceliece348864) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keyGen mceliece348864) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keyGen mceliece348864) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keyGen mceliece348864) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keyGen mceliece348864) σ₁).2
      (CT.exec .std (keyGen mceliece348864) σ₂).2 :=
  wasm_ct_related mceliece348864_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Classic-McEliece-348864's encapsulation module: two runs on blocks whose states agree on the
public part (`encapPolicy`) give the same result and the same trace, unless the IR's traces differ
at a `declassify` (`mceliece348864_encaps_ct`, `Diverge`). -/
theorem mceliece348864_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encap mceliece348864) caps) (encap mceliece348864) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq encapPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encap mceliece348864) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encap mceliece348864) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encap mceliece348864) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encap mceliece348864) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (encap mceliece348864) σ₁).2
      (CT.exec .std (encap mceliece348864) σ₂).2 :=
  wasm_ct_related mceliece348864_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Classic-McEliece-348864's decapsulation module: two runs on blocks whose states agree on the
public part (`decapPolicy`) give the same result and the same trace (`mceliece348864_decaps_ct`). -/
theorem mceliece348864_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decap mceliece348864) caps) (decap mceliece348864) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq decapPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decap mceliece348864) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decap mceliece348864) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decap mceliece348864) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decap mceliece348864) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout mceliece348864_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps_mceliece348864_encaps` (in `WasmProof/Fits/McEliece348864Encaps.lean`) is the list `emit-wasm`
writes to the layout, and `mceliece348864_encaps_storesFit` there is the analysis passing on the
program.
-/

/-- Every store of Classic-McEliece-348864's encapsulation lands below its array's capacity in the
layout of `caps_mceliece348864_encaps`, from every state. -/
theorem mceliece348864_encaps_fits (σ : CT.State) :
    fits (layout (encap mceliece348864) caps_mceliece348864_encaps) (encap mceliece348864) σ = true
      :=
  Bound.fits_of_storesFit mceliece348864_encaps_storesFit σ

end WasmProof.McEliece
