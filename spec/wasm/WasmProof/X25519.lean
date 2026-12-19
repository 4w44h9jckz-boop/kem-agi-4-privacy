import WasmProof.Kem
import KemImpl.X25519
import WasmProof.Fits.X25519

/-!
# X25519 in Wasm: constant time

`x25519_wasm_ct`: two runs of the X25519 module on blocks whose states agree on the public part
(`KemImpl.X25519.policy`, the loop counters) give the same result and the same trace, from
`KemImpl.X25519.x25519_ct`.

`x25519_fits`: with the capacities `emit-wasm` gives the arrays (`caps` in
`WasmProof/Fits/X25519.lean`), every store of every run lands below its array's capacity, so the
module returns on every input (`wasm_run_total`).

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.X25519

open Wasm WasmEmit CT
open KemImpl.X25519 (x25519Prog policy x25519_ct)

/-! ## Constant time -/

/-- X25519's scalar multiplication module: two runs on blocks whose states agree on the public part
(`policy`) give the same result and the same trace (`x25519_ct`). -/
theorem x25519_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout x25519Prog caps) x25519Prog = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq policy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout x25519Prog caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout x25519Prog caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout x25519Prog caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout x25519Prog caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emit_ct_layout x25519_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-! ## No trap on any input

`caps` (in `WasmProof/Fits/X25519.lean`) is the list `emit-wasm` writes to the layout, and
`x25519_storesFit` there is the analysis passing on the program.
-/

/-- Every store of X25519's scalar multiplication lands below its array's capacity in the layout of
`caps`, from every state. -/
theorem x25519_fits (σ : CT.State) :
    fits (layout x25519Prog caps) x25519Prog σ = true :=
  Bound.fits_of_storesFit x25519_storesFit σ

end WasmProof.X25519
