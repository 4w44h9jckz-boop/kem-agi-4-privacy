import WasmProof.Kem
import KemImpl.Isogeny

/-!
# CSIDH-512 in Wasm: constant time

`csidh512_keygen_wasm_ct`: two runs of CSIDH-512's key generation module on blocks whose states
agree on the public part (`KemImpl.CSIDH.keygenPolicy`) give the same result and the same trace,
unless the IR's traces differ at a `declassify` (`Diverge`), from `csidh512_keygen_ct`.

The interval analysis passes on key generation when Lean's interpreter runs it (in about 35
seconds), but the kernel's check does not fit in memory: it went past 11 GB within about 70 seconds.
Almost all of the work (32 of the 35 seconds) is in the first round of one while loop of the
program, in the loop over the 74 primes inside it. The pieces of `WasmProof/BoundSplit.lean` cut
between statements of the program and cannot cut inside that loop, so this file proves no `fits`
theorem.

The constant-time theorems join the emitter's `emit_ct` (`emit_ct_layout`) or `emit_trace`
(`wasm_ct_related`) with `spec/kem`'s theorems for the same programs, for any capacities. Their
hypotheses are those of the emitter's theorems: the module is the one `compile` builds, and each
memory holds a state at `base` (`Enc`) with room for the block.
-/

namespace WasmProof.CSIDH

open Wasm WasmEmit CT
open KemImpl.CSIDH (keygen keygenPolicy csidh512Cfg csidh512_keygen_ct)

/-! ## Constant time -/

/-- CSIDH-512's key generation module: two runs on blocks whose states agree on the public part
(`keygenPolicy`) give the same result and the same trace, unless the IR's traces differ at a
`declassify` (`csidh512_keygen_ct`, `Diverge`). -/
theorem csidh512_keygen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keygen csidh512Cfg) caps) (keygen csidh512Cfg) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq keygenPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keygen csidh512Cfg) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keygen csidh512Cfg) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keygen csidh512Cfg) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keygen csidh512Cfg) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
       (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
         (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keygen csidh512Cfg) σ₁).2
      (CT.exec .std (keygen csidh512Cfg) σ₂).2 :=
  wasm_ct_related csidh512_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.CSIDH
