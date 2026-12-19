import WasmProof.Kem
import KemImpl.BIKE
import WasmProof.Fits.BIKEL1KeyGen
import WasmProof.Fits.BIKEL1Encaps
import WasmProof.Fits.BIKEL1Decaps

/-!
# BIKE-L1 in Wasm: constant time

BIKE-L1's key generation, encapsulation and decapsulation modules.

- `bike_l1_keygen_wasm_ct`, `bike_l1_encaps_wasm_ct`, `bike_l1_decaps_wasm_ct`: two runs on blocks
  whose states agree on the public part (the policies of `KemImpl.BIKE`) give the same result and
  the same trace (`bike_l1_*_ct`).
- `bike_l1_keygen_fits`, `bike_l1_encaps_fits`, `bike_l1_decaps_fits`: with the capacities
  `emit-wasm` gives the arrays, every store of every run lands below its array's capacity, so the
  modules return on every input (`wasm_run_total`).

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.BIKE

open Wasm WasmEmit CT
open KemImpl.BIKE (keygen encaps decaps keygenPolicy encapsPolicy decapsPolicy bike_l1_keygen_ct
  bike_l1_encaps_ct bike_l1_decaps_ct)
open KemSpec.BIKE (L1)

/-! ## Constant time -/

/-- BIKE-L1's key generation module: two runs on blocks whose states agree on the public part
(`keygenPolicy L1`) give the same result and the same trace (`bike_l1_keygen_ct`). -/
theorem bike_l1_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen L1) caps) (keygen L1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (keygenPolicy L1) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen L1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen L1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen L1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen L1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout bike_l1_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- BIKE-L1's encapsulation module: two runs on blocks whose states agree on the public part
(`encapsPolicy L1`) give the same result and the same trace (`bike_l1_encaps_ct`). -/
theorem bike_l1_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encaps L1) caps) (encaps L1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (encapsPolicy L1) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps L1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps L1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps L1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps L1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout bike_l1_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- BIKE-L1's decapsulation module: two runs on blocks whose states agree on the public part
(`decapsPolicy L1`) give the same result and the same trace (`bike_l1_decaps_ct`). -/
theorem bike_l1_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decaps L1) caps) (decaps L1) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPolicy L1) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps L1) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps L1) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps L1) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps L1) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout bike_l1_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps_bike_l1_keygen`, `caps_bike_l1_encaps` and `caps_bike_l1_decaps` (in
`WasmProof/Fits/BIKEL1*.lean`) are the lists `emit-wasm` writes to the layouts, and the
`*_storesFit` theorems there are the analysis passing on each program.
-/

/-- Every store of BIKE-L1's key generation lands below its array's capacity in the layout of
`caps_bike_l1_keygen`, from every state. -/
theorem bike_l1_keygen_fits (σ : CT.State) :
    fits (layout (keygen L1) caps_bike_l1_keygen) (keygen L1) σ = true :=
  Bound.fits_of_storesFit bike_l1_keygen_storesFit σ

/-- Every store of BIKE-L1's encapsulation lands below its array's capacity in the layout of
`caps_bike_l1_encaps`, from every state. -/
theorem bike_l1_encaps_fits (σ : CT.State) :
    fits (layout (encaps L1) caps_bike_l1_encaps) (encaps L1) σ = true :=
  Bound.fits_of_storesFit bike_l1_encaps_storesFit σ

/-- Every store of BIKE-L1's decapsulation lands below its array's capacity in the layout of
`caps_bike_l1_decaps`, from every state. -/
theorem bike_l1_decaps_fits (σ : CT.State) :
    fits (layout (decaps L1) caps_bike_l1_decaps) (decaps L1) σ = true :=
  Bound.fits_of_storesFit bike_l1_decaps_storesFit σ

end WasmProof.BIKE
