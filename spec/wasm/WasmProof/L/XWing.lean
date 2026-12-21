import WasmProof.XWing
import WasmProof.L.Kem

/-!
# X-Wing in Wasm, through the second emitter

The theorems of `XWing.lean` for the modules of the second emitter (`compileL`, which
`emit-wasm --locals` runs), with the same layout (`layout prog caps`), the same capacities and
the same hypotheses; the trace is `STL` in place of `ST`. For a memory whose block at `base`
holds the inputs, as `progXWing` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total`: with the capacities
  `emit-wasm` gives the arrays (`capsK`, `capsE`, `capsD`), for every input of the right sizes,
  the module's bytes `encode M` decode to `M`, and with enough fuel `run(base)` returns with no
  values (`runResult true`) and leaves the memory outside the block as it was. When each entry
  of the ML-KEM-768 matrix inside is sampled within the programs' bound on SHAKE128 blocks
  (`MatrixWithin`), the block then holds a state whose outputs are draft-06's
  (`KemSpec.XWing.det`).
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the same for any capacities `caps`, where
  `run(base)` returns with no values or traps at `unreachable`, and returns when the IR's run
  leaves each array within its capacity (`Within`).
- `encaps_wasm_ct`: two runs on blocks whose states agree on the public part give the same
  result and the same trace. `keyGen_wasm_ct`, `decaps_wasm_ct`: the same, unless the IR traces
  differ at a `declassify` (`Diverge`).

The proofs are those of `XWing.lean` with the second emitter's theorems in place of the first's
(`L/Kem.lean`, `L/Main.lean`, `L/Roundtrip.lean`). The programs' sizes and the theorems that
every store fits come from `XWing.lean`.
-/

namespace WasmProof.L.XWing

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.XWing (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  xwing_encaps_ct xwing_keygen_ct xwing_decaps_ct)
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput progXWing)
open KemImpl.Correct.XWingProof (xwing_keyGen xwing_encaps xwing_decaps)
open WasmProof.XWing (keyGen_size encaps_size decaps_size capsK capsE capsD keyGen_fits
  encaps_fits decaps_fits)

/-! ## Any capacities -/

/-- **X-Wing key generation in Wasm.** -/
theorem keyGen_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout keyGenProg caps) keyGenProg = .ok M)
    (sk : Bytes) (hs : sk.size = 32)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) 3
      (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout keyGenProg caps) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout keyGenProg caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout keyGenProg caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout keyGenProg caps) keyGenProg (progInputs [("sk", sk)])), mem',
           t ++ STL (layout keyGenProg caps) base keyGenProg (progInputs [("sk", sk)]))) ∧
      (fits (layout keyGenProg caps) keyGenProg (progInputs [("sk", sk)]) = true →
        ∃ σ', Enc (layout keyGenProg caps) base σ' mem' ∧
          (progOutput σ' "pk" 1216, sk) = KemSpec.XWing.det.keyGen sk) ∧
      (Within (layout keyGenProg caps) (run keyGenProg (progInputs [("sk", sk)])) →
        fits (layout keyGenProg caps) keyGenProg (progInputs [("sk", sk)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc keyGen_size, F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact xwing_keyGen KemImpl.Correct.KPKE.keyGenC sk hs hd

/-- **X-Wing encapsulation in Wasm.** -/
theorem encaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout encapsProg caps) encapsProg = .ok M)
    (pk e : Bytes) (hpk : pk.size = 1216) (he : e.size = 64)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) 3 (pk.extract 1152 1184))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout encapsProg caps) base (progInputs [("pk", pk), ("eseed", e)]) mem)
    (hm : base.toNat + (layout encapsProg caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout encapsProg caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout encapsProg caps) encapsProg
            (progInputs [("pk", pk), ("eseed", e)])), mem',
           t ++ STL (layout encapsProg caps) base encapsProg
            (progInputs [("pk", pk), ("eseed", e)]))) ∧
      (fits (layout encapsProg caps) encapsProg (progInputs [("pk", pk), ("eseed", e)]) = true →
        ∃ σ', Enc (layout encapsProg caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" 1120) = KemSpec.XWing.det.encaps pk e) ∧
      (Within (layout encapsProg caps) (run encapsProg (progInputs [("pk", pk), ("eseed", e)])) →
        fits (layout encapsProg caps) encapsProg
          (progInputs [("pk", pk), ("eseed", e)]) = true) := by
  obtain ⟨F, mem', ho, hr, he', hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc encaps_size, F, mem', ho, hr,
    fun h => ⟨_, he' h, ?_⟩, hw⟩
  exact xwing_encaps KemImpl.Correct.KPKE.encapsC pk e hpk he hd

/-- **X-Wing decapsulation in Wasm.** -/
theorem decaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout decapsProg caps) decapsProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) 3
      (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsProg caps) base (progInputs [("sk", sk), ("ct", ct)]) mem)
    (hm : base.toNat + (layout decapsProg caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsProg caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout decapsProg caps) decapsProg
            (progInputs [("sk", sk), ("ct", ct)])), mem',
           t ++ STL (layout decapsProg caps) base decapsProg
            (progInputs [("sk", sk), ("ct", ct)]))) ∧
      (fits (layout decapsProg caps) decapsProg (progInputs [("sk", sk), ("ct", ct)]) = true →
        ∃ σ', Enc (layout decapsProg caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) ∧
      (Within (layout decapsProg caps) (run decapsProg (progInputs [("sk", sk), ("ct", ct)])) →
        fits (layout decapsProg caps) decapsProg
          (progInputs [("sk", sk), ("ct", ct)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc decaps_size, F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact xwing_decaps KemImpl.Correct.KPKE.keyGenC KemImpl.Correct.KPKE.decapsC sk ct hs hct hd

/-! ## No trap on any input

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`xwing_*.layout.json`, with or without `--locals`. The theorems that every store
fits under them (`keyGen_fits`, `encaps_fits`, `decaps_fits`) come from `XWing.lean`. -/

/-- **X-Wing key generation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every 32-byte seed `sk`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the
ML-KEM-768 matrix is sampled within the programs' bound (`MatrixWithin`), the block then holds
draft-06's public key. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compileL (layout keyGenProg capsK) keyGenProg = .ok M)
    (sk : Bytes) (hs : sk.size = 32) {base : UInt32} {mem : Mem}
    (hE : Enc (layout keyGenProg capsK) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout keyGenProg capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout keyGenProg capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout keyGenProg capsK) base keyGenProg (progInputs [("sk", sk)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
          (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout keyGenProg capsK) base σ' mem' ∧
          (progOutput σ' "pk" 1216, sk) = KemSpec.XWing.det.keyGen sk) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc keyGen_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc keyGen_size, F, mem', ho, hr,
    fun hd => ⟨_, he, xwing_keyGen KemImpl.Correct.KPKE.keyGenC sk hs hd⟩⟩

/-- **X-Wing encapsulation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every public key `pk` and seed `e` of the right sizes, the bytes decode to the module, and with
enough fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the
block as it was. When the ML-KEM-768 matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds draft-06's shared secret and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compileL (layout encapsProg capsE) encapsProg = .ok M)
    (pk e : Bytes) (hpk : pk.size = 1216) (he : e.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout encapsProg capsE) base (progInputs [("pk", pk), ("eseed", e)]) mem)
    (hm : base.toNat + (layout encapsProg capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout encapsProg capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout encapsProg capsE) base encapsProg
            (progInputs [("pk", pk), ("eseed", e)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3 (pk.extract 1152 1184) →
        ∃ σ', Enc (layout encapsProg capsE) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" 1120) = KemSpec.XWing.det.encaps pk e) := by
  obtain ⟨F, mem', ho, hr, he'⟩ := wasmL_run_total hc encaps_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc encaps_size, F, mem', ho, hr,
    fun hd => ⟨_, he', xwing_encaps KemImpl.Correct.KPKE.encapsC pk e hpk he hd⟩⟩

/-- **X-Wing decapsulation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every 32-byte seed `sk` and 1120-byte ciphertext `ct`, the bytes decode to the module, and with
enough fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the
block as it was. When the ML-KEM-768 matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds draft-06's shared secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compileL (layout decapsProg capsD) decapsProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120) {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsProg capsD) base (progInputs [("sk", sk), ("ct", ct)]) mem)
    (hm : base.toNat + (layout decapsProg capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsProg capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout decapsProg capsD) base decapsProg
            (progInputs [("sk", sk), ("ct", ct)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
          (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout decapsProg capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc decaps_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc decaps_size, F, mem', ho, hr,
    fun hd => ⟨_, he, xwing_decaps KemImpl.Correct.KPKE.keyGenC KemImpl.Correct.KPKE.decapsC
      sk ct hs hct hd⟩⟩

/-! ## Constant time -/

/-- Two runs of the encapsulation module on blocks whose states agree on the public part
(`pk` and the public variables) give the same result and the same trace. -/
theorem encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout encapsProg caps) encapsProg = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq encapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout encapsProg caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout encapsProg caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout encapsProg caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout encapsProg caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout xwing_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the key generation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which `xwing_keygen_ct` allows. -/
theorem keyGen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout keyGenProg caps) keyGenProg = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq keyGenPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout keyGenProg caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout keyGenProg caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout keyGenProg caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout keyGenProg caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std keyGenProg σ₁).2 (CT.exec .std keyGenProg σ₂).2 :=
  wasmL_ct_related xwing_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part (`ct`
and the public variables) give the same result and the same trace, unless the IR's traces
differ at a `declassify` (`Diverge`), which `xwing_decaps_ct` allows. -/
theorem decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout decapsProg caps) decapsProg = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq decapsPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout decapsProg caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout decapsProg caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout decapsProg caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout decapsProg caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std decapsProg σ₁).2 (CT.exec .std decapsProg σ₂).2 :=
  wasmL_ct_related xwing_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.L.XWing
