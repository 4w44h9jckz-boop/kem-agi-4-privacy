import WasmProof.Kem
import KemImpl.NTRUPrime
import WasmProof.Fits.Sntrup761Decaps

/-!
# sntrup761 in Wasm: constant time

sntrup761's key generation, encapsulation and decapsulation modules.

- `sntrup761_encaps_wasm_ct`, `sntrup761_decaps_wasm_ct`: two runs on blocks whose states agree on
  the public part (the policies of `KemImpl.NTRUPrime`) give the same result and the same trace
  (`sntrup761_encaps_ct`, `sntrup761_decaps_ct`).
- `sntrup761_keygen_wasm_ct`: the same, unless the IR's traces differ at a `declassify` (`Diverge`):
  key generation publishes whether each candidate was invertible (`sntrup761_keygen_ct`).
- `sntrup761_decaps_fits`: with the capacities `emit-wasm` gives the arrays of decapsulation, every
  store of every run lands below its array's capacity, so the module returns on every input
  (`wasm_run_total`).

The interval analysis does not pass on key generation and encapsulation, which sort with the same
bitonic network as NTRU's (see `WasmProof/NTRU.lean`).

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.NTRUPrime

open Wasm WasmEmit CT
open KemImpl.NTRUPrime (keygen encaps decaps keygenPolicy encapsPolicy decapsPolicy
  sntrup761_keygen_ct sntrup761_encaps_ct sntrup761_decaps_ct)
open KemSpec.NTRUPrime (sntrup761)

/-! ## Constant time -/

/-- sntrup761's key generation module: two runs on blocks whose states agree on the public part
(`keygenPolicy`) give the same result and the same trace, unless the IR's traces differ at a
`declassify` (`sntrup761_keygen_ct`, `Diverge`). -/
theorem sntrup761_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen sntrup761) caps) (keygen sntrup761) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq keygenPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen sntrup761) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen sntrup761) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen sntrup761) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen sntrup761) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keygen sntrup761) σ₁).2
      (CT.exec .std (keygen sntrup761) σ₂).2 :=
  wasm_ct_related sntrup761_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- sntrup761's encapsulation module: two runs on blocks whose states agree on the public part
(`encapsPolicy`) give the same result and the same trace (`sntrup761_encaps_ct`). -/
theorem sntrup761_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encaps sntrup761) caps) (encaps sntrup761) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq encapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps sntrup761) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps sntrup761) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps sntrup761) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps sntrup761) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout sntrup761_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- sntrup761's decapsulation module: two runs on blocks whose states agree on the public part
(`decapsPolicy`) give the same result and the same trace (`sntrup761_decaps_ct`). -/
theorem sntrup761_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decaps sntrup761) caps) (decaps sntrup761) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq decapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps sntrup761) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps sntrup761) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps sntrup761) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps sntrup761) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout sntrup761_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps_sntrup761_decaps` (in `WasmProof/Fits/Sntrup761Decaps.lean`) is the list `emit-wasm` writes to
the layout, and `sntrup761_decaps_storesFit` there is the analysis passing on the program.
-/

/-- Every store of sntrup761's decapsulation lands below its array's capacity in the layout of
`caps_sntrup761_decaps`, from every state. -/
theorem sntrup761_decaps_fits (σ : CT.State) :
    fits (layout (decaps sntrup761) caps_sntrup761_decaps) (decaps sntrup761) σ = true :=
  Bound.fits_of_storesFit sntrup761_decaps_storesFit σ

end WasmProof.NTRUPrime
