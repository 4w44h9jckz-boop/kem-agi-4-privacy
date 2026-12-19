import WasmProof.Kem
import KemImpl.NTRU
import WasmProof.Fits.NTRUHps2048509Decaps

/-!
# NTRU-HPS-2048-509 in Wasm: constant time

NTRU-HPS-2048-509's key generation, encapsulation and decapsulation modules.

- `ntru_hps2048509_keygen_wasm_ct`, `ntru_hps2048509_encaps_wasm_ct`,
  `ntru_hps2048509_decaps_wasm_ct`: two runs on blocks whose states agree on the public part (the
  policies of `KemImpl.NTRU`) give the same result and the same trace (`ntruhps2048509_*_ct`).
- `ntru_hps2048509_decaps_fits`: with the capacities `emit-wasm` gives the arrays of decapsulation,
  every store of every run lands below its array's capacity, so the module returns on every input
  (`wasm_run_total`).

The interval analysis does not pass on key generation and encapsulation. Both sort with a bitonic
network that stores at `lo = ((i >>> s) <<< (s + 1)) ||| (i &&& (2 ^ s - 1))` and at `lo + 2 ^ s`.
Intervals bound `lo` by the next power of two less one, so even when `s = 0` is known they bound
`lo + 1` by the array's length, one past its last index. Bounding it needs the bits of `lo`, or the
loop over `i` followed iteration by iteration.

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.NTRU

open Wasm WasmEmit CT
open KemImpl.NTRU (keygen encaps decaps keygenPolicy encapsPolicy decapsPolicy
  ntruhps2048509_keygen_ct ntruhps2048509_encaps_ct ntruhps2048509_decaps_ct)
open KemSpec.NTRU (hps2048509)

/-! ## Constant time -/

/-- NTRU-HPS-2048-509's key generation module: two runs on blocks whose states agree on the public
part (`keygenPolicy hps2048509`) give the same result and the same trace
(`ntruhps2048509_keygen_ct`). -/
theorem ntru_hps2048509_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen hps2048509) caps) (keygen hps2048509) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (keygenPolicy hps2048509) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen hps2048509) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen hps2048509) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen hps2048509) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen hps2048509) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout ntruhps2048509_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- NTRU-HPS-2048-509's encapsulation module: two runs on blocks whose states agree on the public
part (`encapsPolicy hps2048509`) give the same result and the same trace
(`ntruhps2048509_encaps_ct`). -/
theorem ntru_hps2048509_encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encaps hps2048509) caps) (encaps hps2048509) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (encapsPolicy hps2048509) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps hps2048509) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps hps2048509) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps hps2048509) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps hps2048509) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout ntruhps2048509_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- NTRU-HPS-2048-509's decapsulation module: two runs on blocks whose states agree on the public
part (`decapsPolicy hps2048509`) give the same result and the same trace
(`ntruhps2048509_decaps_ct`). -/
theorem ntru_hps2048509_decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decaps hps2048509) caps) (decaps hps2048509) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPolicy hps2048509) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps hps2048509) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps hps2048509) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps hps2048509) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps hps2048509) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout ntruhps2048509_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps_hps2048509_decaps` (in `WasmProof/Fits/NTRUHps2048509Decaps.lean`) is the list `emit-wasm`
writes to the layout, and `ntru_hps2048509_decaps_storesFit` there is the analysis passing on the
program.
-/

/-- Every store of NTRU-HPS-2048-509's decapsulation lands below its array's capacity in the layout
of `caps_hps2048509_decaps`, from every state. -/
theorem ntru_hps2048509_decaps_fits (σ : CT.State) :
    fits (layout (decaps hps2048509) caps_hps2048509_decaps) (decaps hps2048509) σ = true :=
  Bound.fits_of_storesFit ntru_hps2048509_decaps_storesFit σ

end WasmProof.NTRU
