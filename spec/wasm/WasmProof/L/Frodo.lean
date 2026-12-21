import WasmProof.Frodo
import WasmProof.L.Kem

/-!
# FrodoKEM-640-SHAKE in Wasm, through the second emitter

The theorems of `Frodo.lean` for the modules of the second emitter (`compileL`, which
`emit-wasm --locals` runs), with the same layout (`layout prog caps`), the same capacities and
the same hypotheses; the trace is `STL` in place of `ST`. For a memory whose block at `base`
holds the inputs, as `progFrodo` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total`: with the capacities
  `emit-wasm` gives the arrays (`capsK`, `capsE`, `capsD`), for every input of the right sizes,
  the module's bytes `encode M` decode to `M`, and with enough fuel `run(base)` returns with no
  values (`runResult true`), leaves the memory outside the block as it was, and the block holds
  a state whose outputs are the specification's (`KemSpec.Frodo.det`).
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the same for any capacities `caps`, where
  `run(base)` returns with no values or traps at `unreachable`, and returns when the IR's run
  leaves each array within its capacity (`Within`).
- `keyGen_wasm_ct`, `encaps_wasm_ct`, `decaps_wasm_ct`: two runs on blocks whose states agree on
  the public part give the same result and the same trace.

The proofs are those of `Frodo.lean` with the second emitter's theorems in place of the first's
(`L/Kem.lean`, `L/Main.lean`, `L/Roundtrip.lean`). The programs' sizes, `refines` and the
theorems that every store fits come from `Frodo.lean`.
-/

namespace WasmProof.L.Frodo

open Wasm WasmEmit CT KemSpec
open Wasm.Binary (decode)
open KemImpl.Frodo (keyGen encaps decaps keyGenPolicy encapsPolicy decapsPolicy frodo640shake
  frodo640shake_keygen_ct frodo640shake_encaps_ct frodo640shake_decaps_ct)
open KemImpl.Correct (progInputs progOutput progFrodo)
open WasmProof.Frodo (keyGen_size encaps_size decaps_size refines capsK capsE capsD
  keyGen_fits encaps_fits decaps_fits)

/-! ## Any capacities -/

/-- **FrodoKEM-640-SHAKE key generation in Wasm.** -/
theorem keyGen_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGen frodo640shake) caps) (keyGen frodo640shake) = .ok M)
    (rand : Bytes)
    (hr : rand.size = frodo640shake.lenSec + frodo640shake.lenSE + frodo640shake.lenA)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGen frodo640shake) caps) base (progInputs [("rand", rand)]) mem)
    (hm : base.toNat + (layout (keyGen frodo640shake) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGen frodo640shake) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (keyGen frodo640shake) caps) (keyGen frodo640shake)
            (progInputs [("rand", rand)])), mem',
           t ++ STL (layout (keyGen frodo640shake) caps) base (keyGen frodo640shake)
            (progInputs [("rand", rand)]))) ∧
      (fits (layout (keyGen frodo640shake) caps) (keyGen frodo640shake)
          (progInputs [("rand", rand)]) = true →
        ∃ σ', Enc (layout (keyGen frodo640shake) caps) base σ' mem' ∧
          (progOutput σ' "pk" frodo640shake.pkBytes, progOutput σ' "sk" frodo640shake.skBytes) =
            (KemSpec.Frodo.det frodo640shake).keyGen rand) ∧
      (Within (layout (keyGen frodo640shake) caps)
          (run (keyGen frodo640shake) (progInputs [("rand", rand)])) →
        fits (layout (keyGen frodo640shake) caps) (keyGen frodo640shake)
          (progInputs [("rand", rand)]) = true) := by
  obtain ⟨F, mem', ho, hr', he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc keyGen_size, F, mem', ho, hr',
    fun h => ⟨_, he h, refines.keyGen rand hr trivial⟩, hw⟩

/-- **FrodoKEM-640-SHAKE encapsulation in Wasm.** -/
theorem encaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encaps frodo640shake) caps) (encaps frodo640shake) = .ok M)
    (pk c : Bytes) (hpk : pk.size = frodo640shake.pkBytes)
    (hcs : c.size = frodo640shake.lenSec + frodo640shake.lenSalt)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encaps frodo640shake) caps) base (progInputs [("pk", pk), ("rand", c)]) mem)
    (hm : base.toNat + (layout (encaps frodo640shake) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encaps frodo640shake) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (encaps frodo640shake) caps) (encaps frodo640shake)
            (progInputs [("pk", pk), ("rand", c)])), mem',
           t ++ STL (layout (encaps frodo640shake) caps) base (encaps frodo640shake)
            (progInputs [("pk", pk), ("rand", c)]))) ∧
      (fits (layout (encaps frodo640shake) caps) (encaps frodo640shake)
          (progInputs [("pk", pk), ("rand", c)]) = true →
        ∃ σ', Enc (layout (encaps frodo640shake) caps) base σ' mem' ∧
          (progOutput σ' "ss" frodo640shake.lenSec, progOutput σ' "ct" frodo640shake.ctBytes) =
            (KemSpec.Frodo.det frodo640shake).encaps pk c) ∧
      (Within (layout (encaps frodo640shake) caps)
          (run (encaps frodo640shake) (progInputs [("pk", pk), ("rand", c)])) →
        fits (layout (encaps frodo640shake) caps) (encaps frodo640shake)
          (progInputs [("pk", pk), ("rand", c)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc encaps_size, F, mem', ho, hr,
    fun h => ⟨_, he h, refines.encaps pk c hpk hcs trivial⟩, hw⟩

/-- **FrodoKEM-640-SHAKE decapsulation in Wasm.** The block holds the ciphertext and the four
fields of `sk` as separate arrays. -/
theorem decaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decaps frodo640shake) caps) (decaps frodo640shake) = .ok M)
    (sk ct : Bytes) (hsk : sk.size = frodo640shake.skBytes)
    (hct : ct.size = frodo640shake.ctBytes)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decaps frodo640shake) caps) base
      (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
        ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
        ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
          (2 * frodo640shake.n * frodo640shake.nbar)),
        ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
          2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]) mem)
    (hm : base.toNat + (layout (decaps frodo640shake) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decaps frodo640shake) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (decaps frodo640shake) caps) (decaps frodo640shake)
            (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
              ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
              ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
                (2 * frodo640shake.n * frodo640shake.nbar)),
              ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
                2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)])), mem',
           t ++ STL (layout (decaps frodo640shake) caps) base (decaps frodo640shake)
            (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
              ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
              ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
                (2 * frodo640shake.n * frodo640shake.nbar)),
              ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
                2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]))) ∧
      (fits (layout (decaps frodo640shake) caps) (decaps frodo640shake)
          (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
            ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
            ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
              (2 * frodo640shake.n * frodo640shake.nbar)),
            ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
              2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]) = true →
        ∃ σ', Enc (layout (decaps frodo640shake) caps) base σ' mem' ∧
          progOutput σ' "ss" frodo640shake.lenSec =
            (KemSpec.Frodo.det frodo640shake).decaps sk ct) ∧
      (Within (layout (decaps frodo640shake) caps)
          (run (decaps frodo640shake)
            (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
              ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
              ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
                (2 * frodo640shake.n * frodo640shake.nbar)),
              ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
                2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)])) →
        fits (layout (decaps frodo640shake) caps) (decaps frodo640shake)
          (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
            ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
            ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
              (2 * frodo640shake.n * frodo640shake.nbar)),
            ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
              2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc decaps_size, F, mem', ho, hr,
    fun h => ⟨_, he h, refines.decaps sk ct hsk hct trivial⟩, hw⟩

/-! ## No trap on any input

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`frodo640shake_*.layout.json`, with or without `--locals`. The theorems that every store
fits under them (`keyGen_fits`, `encaps_fits`, `decaps_fits`) come from `Frodo.lean`. -/

/-- **FrodoKEM-640-SHAKE key generation in Wasm, on every input.** With the capacities of
`emit-wasm`, for every `rand = s ‖ seedSE ‖ z` of the right size, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the
memory outside the block as it was, and the block holds the specification's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compileL (layout (keyGen frodo640shake) capsK) (keyGen frodo640shake) = .ok M)
    (rand : Bytes)
    (hr : rand.size = frodo640shake.lenSec + frodo640shake.lenSE + frodo640shake.lenA)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGen frodo640shake) capsK) base (progInputs [("rand", rand)]) mem)
    (hm : base.toNat + (layout (keyGen frodo640shake) capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGen frodo640shake) capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (keyGen frodo640shake) capsK) base (keyGen frodo640shake)
            (progInputs [("rand", rand)]))) ∧
      ∃ σ', Enc (layout (keyGen frodo640shake) capsK) base σ' mem' ∧
        (progOutput σ' "pk" frodo640shake.pkBytes, progOutput σ' "sk" frodo640shake.skBytes) =
          (KemSpec.Frodo.det frodo640shake).keyGen rand := by
  obtain ⟨F, mem', ho, hr', he⟩ := wasmL_run_total hc keyGen_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc keyGen_size, F, mem', ho, hr',
    _, he, refines.keyGen rand hr trivial⟩

/-- **FrodoKEM-640-SHAKE encapsulation in Wasm, on every input.** With the capacities of
`emit-wasm`, for every public key `pk` and `c = u ‖ salt` of the right sizes, the bytes decode
to the module, and with enough fuel `run(base)` returns (`runResult true`, no values), leaves
the memory outside the block as it was, and the block holds the specification's shared secret
and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compileL (layout (encaps frodo640shake) capsE) (encaps frodo640shake) = .ok M)
    (pk c : Bytes) (hpk : pk.size = frodo640shake.pkBytes)
    (hcs : c.size = frodo640shake.lenSec + frodo640shake.lenSalt)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encaps frodo640shake) capsE) base (progInputs [("pk", pk), ("rand", c)]) mem)
    (hm : base.toNat + (layout (encaps frodo640shake) capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encaps frodo640shake) capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (encaps frodo640shake) capsE) base (encaps frodo640shake)
            (progInputs [("pk", pk), ("rand", c)]))) ∧
      ∃ σ', Enc (layout (encaps frodo640shake) capsE) base σ' mem' ∧
        (progOutput σ' "ss" frodo640shake.lenSec, progOutput σ' "ct" frodo640shake.ctBytes) =
          (KemSpec.Frodo.det frodo640shake).encaps pk c := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc encaps_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc encaps_size, F, mem', ho, hr,
    _, he, refines.encaps pk c hpk hcs trivial⟩

/-- **FrodoKEM-640-SHAKE decapsulation in Wasm, on every input.** With the capacities of
`emit-wasm`, for every secret key `sk` and ciphertext `ct` of the right sizes, the bytes decode
to the module, and with enough fuel `run(base)` returns (`runResult true`, no values), leaves
the memory outside the block as it was, and the block holds the specification's shared
secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compileL (layout (decaps frodo640shake) capsD) (decaps frodo640shake) = .ok M)
    (sk ct : Bytes) (hsk : sk.size = frodo640shake.skBytes)
    (hct : ct.size = frodo640shake.ctBytes)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decaps frodo640shake) capsD) base
      (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
        ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
        ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
          (2 * frodo640shake.n * frodo640shake.nbar)),
        ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
          2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]) mem)
    (hm : base.toNat + (layout (decaps frodo640shake) capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decaps frodo640shake) capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decaps frodo640shake) capsD) base (decaps frodo640shake)
            (progInputs [("ct", ct), ("sk_s", sk.slice 0 frodo640shake.lenSec),
              ("pk", sk.slice frodo640shake.lenSec frodo640shake.pkBytes),
              ("sk_ST", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes)
                (2 * frodo640shake.n * frodo640shake.nbar)),
              ("pkh", sk.slice (frodo640shake.lenSec + frodo640shake.pkBytes +
                2 * frodo640shake.n * frodo640shake.nbar) frodo640shake.lenSec)]))) ∧
      ∃ σ', Enc (layout (decaps frodo640shake) capsD) base σ' mem' ∧
        progOutput σ' "ss" frodo640shake.lenSec =
          (KemSpec.Frodo.det frodo640shake).decaps sk ct := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc decaps_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc decaps_size, F, mem', ho, hr,
    _, he, refines.decaps sk ct hsk hct trivial⟩

/-! ## Constant time -/

/-- Two runs of the key generation module on blocks whose states agree on the public part (the
loop counters) give the same result and the same trace. -/
theorem keyGen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGen frodo640shake) caps) (keyGen frodo640shake) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (keyGenPolicy frodo640shake) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keyGen frodo640shake) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keyGen frodo640shake) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keyGen frodo640shake) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keyGen frodo640shake) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout frodo640shake_keygen_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the encapsulation module on blocks whose states agree on the public part (`pk`
and what is computed from it alone) give the same result and the same trace. -/
theorem encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encaps frodo640shake) caps) (encaps frodo640shake) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (encapsPolicy frodo640shake) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encaps frodo640shake) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encaps frodo640shake) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encaps frodo640shake) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encaps frodo640shake) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout frodo640shake_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part (`ct`,
the public-key fields of `sk` and what is computed from them alone) give the same result and the
same trace. -/
theorem decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decaps frodo640shake) caps) (decaps frodo640shake) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPolicy frodo640shake) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decaps frodo640shake) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decaps frodo640shake) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decaps frodo640shake) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decaps frodo640shake) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout frodo640shake_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.L.Frodo
