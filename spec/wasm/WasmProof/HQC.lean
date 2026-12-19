import WasmProof.Kem
import KemImpl.HQC.Theorems
import WasmProof.Fits.HQC1KeyGen
import WasmProof.Fits.HQC1Encaps
import WasmProof.Fits.HQC1Decaps

/-!
# HQC-1 in Wasm: constant time

HQC-1's key generation, encapsulation and decapsulation modules.

- `hqc1_encaps_wasm_ct`: two runs on blocks whose states agree on the public part
  (`KemImpl.HQC.policy`) give the same result and the same trace (`hqc1_encaps_ct`).
- `hqc1_keygen_wasm_ct`, `hqc1_decaps_wasm_ct`: the same, unless the IR's traces differ at a
  `declassify` (`Diverge`): both publish the batch flag of fixed-weight sampling (`hqc1_keygen_ct`,
  `hqc1_decaps_ct`).
- `hqc1_keygen_fits`, `hqc1_encaps_fits`, `hqc1_decaps_fits`: with the capacities `emit-wasm` gives
  the arrays, every store of every run lands below its array's capacity, so the modules return on
  every input (`wasm_run_total`).

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.HQC

open Wasm WasmEmit CT
open KemImpl.HQC (keygen encaps decaps policy policyRej hqc1_keygen_ct hqc1_encaps_ct
  hqc1_decaps_ct)
open KemSpec.HQC (hqc1)

/-! ## Constant time -/

/-- HQC-1's key generation module: two runs on blocks whose states agree on the public part
(`policyRej`) give the same result and the same trace, unless the IR's traces differ at a
`declassify` (`hqc1_keygen_ct`, `Diverge`). -/
theorem hqc1_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen hqc1) caps) (keygen hqc1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq policyRej σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen hqc1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen hqc1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen hqc1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen hqc1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keygen hqc1) σ₁).2
      (CT.exec .std (keygen hqc1) σ₂).2 :=
  wasm_ct_related hqc1_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- HQC-1's encapsulation module: two runs on blocks whose states agree on the public part
(`policy`) give the same result and the same trace (`hqc1_encaps_ct`). -/
theorem hqc1_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encaps hqc1) caps) (encaps hqc1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq policy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps hqc1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps hqc1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps hqc1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps hqc1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout hqc1_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- HQC-1's decapsulation module: two runs on blocks whose states agree on the public part
(`policyRej`) give the same result and the same trace, unless the IR's traces differ at a
`declassify` (`hqc1_decaps_ct`, `Diverge`). -/
theorem hqc1_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decaps hqc1) caps) (decaps hqc1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq policyRej σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps hqc1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps hqc1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps hqc1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps hqc1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (decaps hqc1) σ₁).2
      (CT.exec .std (decaps hqc1) σ₂).2 :=
  wasm_ct_related hqc1_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps_hqc1_keygen`, `caps_hqc1_encaps` and `caps_hqc1_decaps` (in `WasmProof/Fits/HQC1*.lean`) are
the lists `emit-wasm` writes to the layouts, and the `*_storesFit` theorems there are the analysis
passing on each program.
-/

/-- Every store of HQC-1's key generation lands below its array's capacity in the layout of
`caps_hqc1_keygen`, from every state. -/
theorem hqc1_keygen_fits (σ : CT.State) :
    fits (layout (keygen hqc1) caps_hqc1_keygen) (keygen hqc1) σ = true :=
  Bound.fits_of_storesFit hqc1_keygen_storesFit σ

/-- Every store of HQC-1's encapsulation lands below its array's capacity in the layout of
`caps_hqc1_encaps`, from every state. -/
theorem hqc1_encaps_fits (σ : CT.State) :
    fits (layout (encaps hqc1) caps_hqc1_encaps) (encaps hqc1) σ = true :=
  Bound.fits_of_storesFit hqc1_encaps_storesFit σ

/-- Every store of HQC-1's decapsulation lands below its array's capacity in the layout of
`caps_hqc1_decaps`, from every state. -/
theorem hqc1_decaps_fits (σ : CT.State) :
    fits (layout (decaps hqc1) caps_hqc1_decaps) (decaps hqc1) σ = true :=
  Bound.fits_of_storesFit hqc1_decaps_storesFit σ

end WasmProof.HQC
