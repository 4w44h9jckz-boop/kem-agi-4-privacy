import WasmProof.Kem
import WasmProof.BoundSplit
import WasmProof.Fits.XWingKeyGen
import WasmProof.Fits.XWingEncaps
import WasmProof.Fits.XWingDecaps
import KemImpl.Correct.Main

/-!
# X-Wing in Wasm

X-Wing's (draft-06) key generation, encapsulation and decapsulation programs
(`KemImpl.XWing`), compiled with the layout `emit-wasm` uses (`layout prog caps`). For a memory
whose block at `base` holds the inputs, as `progXWing` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total`: with the capacities
  `emit-wasm` gives the arrays (`capsK`, `capsE`, `capsD`), for every input of the right sizes,
  the module's bytes `encode M` decode to `M`, and with enough fuel `run(base)` returns with no
  values (`runResult true`) and leaves the memory outside the block as it was. When each entry
  of the ML-KEM-768 matrix inside is sampled within the programs' bound on SHAKE128 blocks
  (`MatrixWithin`, as `KemSpec.XWing.domain` puts it), the block then holds a state whose outputs
  are draft-06's (`KemSpec.XWing.det`).
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the same for any capacities `caps`, where
  `run(base)` returns with no values or traps at `unreachable`, and returns when the IR's run
  leaves each array within its capacity (`Within`).
- `encaps_wasm_ct`: two runs on blocks whose states agree on the public part give the same
  result and the same trace. `keyGen_wasm_ct`, `decaps_wasm_ct`: the same, unless the IR traces
  differ at a `declassify` (`Diverge`), as `xwing_keygen_ct` and `xwing_decaps_ct` allow.

The outputs come from joining `emit_correct` with `xwing_keyGen`, `xwing_encaps` and
`xwing_decaps` (`KemImpl/Correct/XWingRun.lean`), whose contracts on the ML-KEM-768 runs inside
are discharged by `KPKE.keyGenC`, `KPKE.encapsC` and `KPKE.decapsC` (`KemImpl/Correct/Main.lean`).
What remains is the input sizes and `MatrixWithin`, which fails with probability about
`2 ^ -261` per matrix entry (see `WasmProof/MLKEM.lean`); the modules return either way.

The modules return on every input because every store of every run lands below its array's
capacity (`keyGen_fits`, `encaps_fits`, `decaps_fits`). The interval analysis shows this in
pieces (`WasmProof/BoundSplit.lean`, `WasmProof/Fits/XWing*.lean`): checked in one piece, X-Wing's
decapsulation took more memory than the machine has, most of it to compute the variables the
analysis follows (`relevant`), which the pieces take as a literal list instead.

The bytes decode to the module because each program has fewer than 200000 nodes (`sizeS`,
checked by `decide +kernel`).
-/

namespace WasmProof.XWing

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.XWing (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  xwing_encaps_ct xwing_keygen_ct xwing_decaps_ct)
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput progXWing)
open KemImpl.Correct.XWingProof (xwing_keyGen xwing_encaps xwing_decaps)

theorem keyGen_size : sizeS keyGenProg < 200000 := by decide +kernel

theorem encaps_size : sizeS encapsProg < 200000 := by decide +kernel

theorem decaps_size : sizeS decapsProg < 200000 := by decide +kernel

/-! ## Any capacities -/

/-- **X-Wing key generation in Wasm.** -/
theorem keyGen_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout keyGenProg caps) keyGenProg = .ok M)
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
           t ++ ST (layout keyGenProg caps) base 0 keyGenProg (progInputs [("sk", sk)]))) ∧
      (fits (layout keyGenProg caps) keyGenProg (progInputs [("sk", sk)]) = true →
        ∃ σ', Enc (layout keyGenProg caps) base σ' mem' ∧
          (progOutput σ' "pk" 1216, sk) = KemSpec.XWing.det.keyGen sk) ∧
      (Within (layout keyGenProg caps) (run keyGenProg (progInputs [("sk", sk)])) →
        fits (layout keyGenProg caps) keyGenProg (progInputs [("sk", sk)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc keyGen_size, F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact xwing_keyGen KemImpl.Correct.KPKE.keyGenC sk hs hd

/-- **X-Wing encapsulation in Wasm.** -/
theorem encaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout encapsProg caps) encapsProg = .ok M)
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
           t ++ ST (layout encapsProg caps) base 0 encapsProg
            (progInputs [("pk", pk), ("eseed", e)]))) ∧
      (fits (layout encapsProg caps) encapsProg (progInputs [("pk", pk), ("eseed", e)]) = true →
        ∃ σ', Enc (layout encapsProg caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" 1120) = KemSpec.XWing.det.encaps pk e) ∧
      (Within (layout encapsProg caps) (run encapsProg (progInputs [("pk", pk), ("eseed", e)])) →
        fits (layout encapsProg caps) encapsProg
          (progInputs [("pk", pk), ("eseed", e)]) = true) := by
  obtain ⟨F, mem', ho, hr, he', hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc encaps_size, F, mem', ho, hr,
    fun h => ⟨_, he' h, ?_⟩, hw⟩
  exact xwing_encaps KemImpl.Correct.KPKE.encapsC pk e hpk he hd

/-- **X-Wing decapsulation in Wasm.** -/
theorem decaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout decapsProg caps) decapsProg = .ok M)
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
           t ++ ST (layout decapsProg caps) base 0 decapsProg
            (progInputs [("sk", sk), ("ct", ct)]))) ∧
      (fits (layout decapsProg caps) decapsProg (progInputs [("sk", sk), ("ct", ct)]) = true →
        ∃ σ', Enc (layout decapsProg caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) ∧
      (Within (layout decapsProg caps) (run decapsProg (progInputs [("sk", sk), ("ct", ct)])) →
        fits (layout decapsProg caps) decapsProg
          (progInputs [("sk", sk), ("ct", ct)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc decaps_size, F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact xwing_decaps KemImpl.Correct.KPKE.keyGenC KemImpl.Correct.KPKE.decapsC sk ct hs hct hd

/-! ## No trap on any input

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`xwing_*.layout.json`, and `keyGen_chain`, `encaps_chain` and `decaps_chain` there are the
analysis passing on each program, in pieces. -/

/-- Every store of key generation lands below its array's capacity in `layout _ capsK`, from
every state. -/
theorem keyGen_fits (σ : CT.State) : fits (layout keyGenProg capsK) keyGenProg σ = true :=
  Bound.fits_of_chain tvK_depth keyGen_chain σ

/-- Every store of encapsulation lands below its array's capacity in `layout _ capsE`, from
every state. -/
theorem encaps_fits (σ : CT.State) : fits (layout encapsProg capsE) encapsProg σ = true :=
  Bound.fits_of_chain tvE_depth encaps_chain σ

/-- Every store of decapsulation lands below its array's capacity in `layout _ capsD`, from
every state. -/
theorem decaps_fits (σ : CT.State) : fits (layout decapsProg capsD) decapsProg σ = true :=
  Bound.fits_of_chain tvD_depth decaps_chain σ

/-- **X-Wing key generation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every 32-byte seed `sk`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the
ML-KEM-768 matrix is sampled within the programs' bound (`MatrixWithin`), the block then holds
draft-06's public key. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compile (layout keyGenProg capsK) keyGenProg = .ok M)
    (sk : Bytes) (hs : sk.size = 32) {base : UInt32} {mem : Mem}
    (hE : Enc (layout keyGenProg capsK) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout keyGenProg capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout keyGenProg capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout keyGenProg capsK) base 0 keyGenProg (progInputs [("sk", sk)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
          (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout keyGenProg capsK) base σ' mem' ∧
          (progOutput σ' "pk" 1216, sk) = KemSpec.XWing.det.keyGen sk) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc keyGen_fits hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc keyGen_size, F, mem', ho, hr,
    fun hd => ⟨_, he, xwing_keyGen KemImpl.Correct.KPKE.keyGenC sk hs hd⟩⟩

/-- **X-Wing encapsulation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every public key `pk` and seed `e` of the right sizes, the bytes decode to the module, and with
enough fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the
block as it was. When the ML-KEM-768 matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds draft-06's shared secret and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compile (layout encapsProg capsE) encapsProg = .ok M)
    (pk e : Bytes) (hpk : pk.size = 1216) (he : e.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout encapsProg capsE) base (progInputs [("pk", pk), ("eseed", e)]) mem)
    (hm : base.toNat + (layout encapsProg capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout encapsProg capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout encapsProg capsE) base 0 encapsProg
            (progInputs [("pk", pk), ("eseed", e)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3 (pk.extract 1152 1184) →
        ∃ σ', Enc (layout encapsProg capsE) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" 1120) = KemSpec.XWing.det.encaps pk e) := by
  obtain ⟨F, mem', ho, hr, he'⟩ := wasm_run_total hc encaps_fits hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc encaps_size, F, mem', ho, hr,
    fun hd => ⟨_, he', xwing_encaps KemImpl.Correct.KPKE.encapsC pk e hpk he hd⟩⟩

/-- **X-Wing decapsulation in Wasm, on every input.** With the capacities of `emit-wasm`, for
every 32-byte seed `sk` and 1120-byte ciphertext `ct`, the bytes decode to the module, and with
enough fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the
block as it was. When the ML-KEM-768 matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds draft-06's shared secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compile (layout decapsProg capsD) decapsProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120) {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsProg capsD) base (progInputs [("sk", sk), ("ct", ct)]) mem)
    (hm : base.toNat + (layout decapsProg capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsProg capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout decapsProg capsD) base 0 decapsProg
            (progInputs [("sk", sk), ("ct", ct)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
          (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout decapsProg capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc decaps_fits hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc decaps_size, F, mem', ho, hr,
    fun hd => ⟨_, he, xwing_decaps KemImpl.Correct.KPKE.keyGenC KemImpl.Correct.KPKE.decapsC
      sk ct hs hct hd⟩⟩

/-! ## Constant time -/

/-- Two runs of the encapsulation module on blocks whose states agree on the public part
(`pk` and the public variables) give the same result and the same trace. -/
theorem encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout encapsProg caps) encapsProg = .ok M)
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
  emit_ct_layout xwing_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the key generation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which `xwing_keygen_ct` allows. -/
theorem keyGen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout keyGenProg caps) keyGenProg = .ok M)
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
  wasm_ct_related xwing_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part (`ct`
and the public variables) give the same result and the same trace, unless the IR's traces
differ at a `declassify` (`Diverge`), which `xwing_decaps_ct` allows. -/
theorem decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout decapsProg caps) decapsProg = .ok M)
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
  wasm_ct_related xwing_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.XWing
