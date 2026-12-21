import WasmProof.MLKEM
import WasmProof.L.Kem

/-!
# ML-KEM in Wasm, through the second emitter

The theorems of `MLKEM.lean` for the modules of the second emitter (`compileL`, which
`emit-wasm --locals` runs), with the same layout (`layout prog caps`), the same capacities and
the same hypotheses; the trace is `STL` in place of `ST`. For a memory whose block at `base`
holds the inputs, as `progMLKEM` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total` (in the namespaces
  `WasmProof.L.MLKEM512`, `WasmProof.L.MLKEM768` and `WasmProof.L.MLKEM1024`): with the
  capacities `emit-wasm` gives the arrays (`capsK`, `capsE`, `capsD`), for every input of the
  right sizes, the module's bytes `encode M` decode to `M`, and with enough fuel `run(base)`
  returns with no values (`runResult true`) and leaves the memory outside the block as it was.
  When each entry of the matrix is sampled within the programs' bound on SHAKE128 blocks
  (`MatrixWithin`), the block then holds a state whose outputs are FIPS 203's
  (`KemSpec.MLKEM.det`). `L.MLKEM.keyGen_wasm_of_fits` and the others are the same for any
  capacities under which every store fits.
- `L.MLKEM.keyGen_wasm`, `L.MLKEM.encaps_wasm`, `L.MLKEM.decaps_wasm`: the same for any
  capacities `caps`, where `run(base)` returns with no values or traps at `unreachable`, and
  returns when the IR's run leaves each array within its capacity (`Within`).
- `L.MLKEM.encaps_wasm_ct`, `L.MLKEM.decaps_wasm_ct`: two runs on blocks whose states agree on
  the public part give the same result and the same trace. `L.MLKEM.keyGen_wasm_ct`: the same,
  unless the IR traces differ at a `declassify` (`Diverge`).

`WasmProof.L.MLKEM1024` also has the ML-KEM-1024 pilot's statements (`keyGen_wasm`,
`keyGen_wasm_ct` and the others), as instances of the general ones.

The proofs are those of `MLKEM.lean` with the second emitter's theorems in place of the first's
(`wasmL_run`, `wasmL_run_total`, `wasmL_ct_related` in `L/Kem.lean`, `emitL_ct_layout` in
`L/Main.lean`, `decode_encodeL_size_layout` in `L/Roundtrip.lean`). What depends on the program
and the layout only comes from `MLKEM.lean` and `Fits/`: the contracts of the matrix generation
(`MLKEM.genOK_K`, `MLKEM.genOK_E`), the programs' sizes, the IR constant-time theorems, and the
theorems that every store fits (`keyGen_fits`, `encaps_fits`, `decaps_fits` of each parameter
set).
-/

namespace WasmProof.L.MLKEM

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open KemImpl.Correct.KPKE (mlkem_keyGen mlkem_encaps mlkem_decaps)
open WasmProof.MLKEM (genOK_K genOK_E keyGen_size encaps_size decaps_size keyGen_ir_ct
  encaps_ir_ct decaps_ir_ct)

/-! ## Any capacities -/

/-- **ML-KEM key generation in Wasm.** For `p` one of the three parameter sets. -/
theorem keyGen_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
    (c : Bytes) (hc64 : c.size = 64)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k (keyGenRho p c))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg p) caps) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (keyGenProg p) caps) (keyGenProg p)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])), mem',
           t ++ STL (layout (keyGenProg p) caps) base (keyGenProg p)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (fits (layout (keyGenProg p) caps) (keyGenProg p)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) = true →
        ∃ σ', Enc (layout (keyGenProg p) caps) base σ' mem' ∧
          (progOutput σ' "ek" p.ekLen, progOutput σ' "dk" p.dkLen) =
            (MLKEM.det p).keyGen c) ∧
      (Within (layout (keyGenProg p) caps) (run (keyGenProg p)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])) →
        fits (layout (keyGenProg p) caps) (keyGenProg p)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc (keyGen_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_keyGen p hp (genOK_K p hp) c hc64 hd

/-- **ML-KEM encapsulation in Wasm.** For `p` one of the three parameter sets. -/
theorem encaps_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encapsProg p) caps) (encapsProg p) = .ok M)
    (ek m : Bytes)
    (hek : ek.size = p.ekLen) (hm32 : m.size = 32)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (ek.extract (384 * p.k) (384 * p.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg p) caps) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (encapsProg p) caps) (encapsProg p)
            (progInputs [("ek", ek), ("m", m)])), mem',
           t ++ STL (layout (encapsProg p) caps) base (encapsProg p)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (fits (layout (encapsProg p) caps) (encapsProg p)
          (progInputs [("ek", ek), ("m", m)]) = true →
        ∃ σ', Enc (layout (encapsProg p) caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" p.ctLen) =
            (MLKEM.det p).encaps ek m) ∧
      (Within (layout (encapsProg p) caps) (run (encapsProg p)
          (progInputs [("ek", ek), ("m", m)])) →
        fits (layout (encapsProg p) caps) (encapsProg p)
          (progInputs [("ek", ek), ("m", m)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc (encaps_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_encaps p hp (genOK_E p hp) ek m hek hm32 hd

/-- **ML-KEM decapsulation in Wasm.** For `p` one of the three parameter sets. -/
theorem decaps_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsProg p) caps) (decapsProg p) = .ok M)
    (dk c : Bytes)
    (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (dk.extract (768 * p.k) (768 * p.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg p) caps) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (decapsProg p) caps) (decapsProg p)
            (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
              ("ct", c)])), mem',
           t ++ STL (layout (decapsProg p) caps) base (decapsProg p)
            (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
              ("ct", c)]))) ∧
      (fits (layout (decapsProg p) caps) (decapsProg p)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
            ("ct", c)]) = true →
        ∃ σ', Enc (layout (decapsProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) ∧
      (Within (layout (decapsProg p) caps) (run (decapsProg p)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
            ("ct", c)])) →
        fits (layout (decapsProg p) caps) (decapsProg p)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
            ("ct", c)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  refine ⟨decode_encodeL_size_layout hc (decaps_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_decaps p hp (genOK_E p hp) dk c hdk hct hd

/-! ## Capacities under which every store fits -/

/-- `keyGen_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem keyGen_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
    (hfit : ∀ σ, fits (layout (keyGenProg p) caps) (keyGenProg p) σ = true)
    (c : Bytes) (hc64 : c.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg p) caps) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (keyGenProg p) caps) base (keyGenProg p)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k (keyGenRho p c) →
        ∃ σ', Enc (layout (keyGenProg p) caps) base σ' mem' ∧
          (progOutput σ' "ek" p.ekLen, progOutput σ' "dk" p.dkLen) =
            (MLKEM.det p).keyGen c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (keyGen_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_keyGen p hp (genOK_K p hp) c hc64 hd⟩⟩

/-- `encaps_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem encaps_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encapsProg p) caps) (encapsProg p) = .ok M)
    (hfit : ∀ σ, fits (layout (encapsProg p) caps) (encapsProg p) σ = true)
    (ek m : Bytes) (hek : ek.size = p.ekLen) (hm32 : m.size = 32)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg p) caps) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (encapsProg p) caps) base (encapsProg p)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (ek.extract (384 * p.k) (384 * p.k + 32)) →
        ∃ σ', Enc (layout (encapsProg p) caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" p.ctLen) =
            (MLKEM.det p).encaps ek m) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (encaps_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_encaps p hp (genOK_E p hp) ek m hek hm32 hd⟩⟩

/-- `decaps_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem decaps_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsProg p) caps) (decapsProg p) = .ok M)
    (hfit : ∀ σ, fits (layout (decapsProg p) caps) (decapsProg p) σ = true)
    (dk c : Bytes) (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg p) caps) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsProg p) caps) base (decapsProg p)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (dk.extract (768 * p.k) (768 * p.k + 32)) →
        ∃ σ', Enc (layout (decapsProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (decaps_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_decaps p hp (genOK_E p hp) dk c hdk hct hd⟩⟩

/-! ## Constant time -/

/-- Two runs of the encapsulation module on blocks whose states agree on the public part
(`ek` and the public variables) give the same result and the same trace. -/
theorem encaps_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encapsProg p) caps) (encapsProg p) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (encapsPolicy p) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encapsProg p) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encapsProg p) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encapsProg p) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encapsProg p) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout (encaps_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part
(`ek`, `ct` and the public variables) give the same result and the same trace. -/
theorem decaps_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsProg p) caps) (decapsProg p) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPolicy p) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decapsProg p) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decapsProg p) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decapsProg p) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decapsProg p) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout (decaps_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the key generation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which the parameter set's `keygen_ct` allows. -/
theorem keyGen_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (keyGenPolicy p) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keyGenProg p) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keyGenProg p) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keyGenProg p) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keyGenProg p) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keyGenProg p) σ₁).2 (CT.exec .std (keyGenProg p) σ₂).2 :=
  wasmL_ct_related (keyGen_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.L.MLKEM

/-! ## ML-KEM-512 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem512_*.layout.json`, with or without `--locals`. The theorems that every store
fits under them (`keyGen_fits`, `encaps_fits`, `decaps_fits`) come from `MLKEM.lean`. -/

namespace WasmProof.L.MLKEM512

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM512 (capsK capsE capsD keyGen_fits encaps_fits decaps_fits)

/-- **ML-KEM-512 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compileL (layout (keyGenProg mlkem512) capsK) (keyGenProg mlkem512) = .ok M)
    (c : Bytes) (hc64 : c.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg mlkem512) capsK) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg mlkem512) capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg mlkem512) capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (keyGenProg mlkem512) capsK) base (keyGenProg mlkem512)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k (keyGenRho mlkem512 c) →
        ∃ σ', Enc (layout (keyGenProg mlkem512) capsK) base σ' mem' ∧
          (progOutput σ' "ek" mlkem512.ekLen, progOutput σ' "dk" mlkem512.dkLen) =
            (MLKEM.det mlkem512).keyGen c) :=
  MLKEM.keyGen_wasm_of_fits mlkem512 (Or.inl rfl) hc keyGen_fits c hc64
    hE hm h32 t depth

/-- **ML-KEM-512 encapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every encapsulation key `ek` and message `m` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compileL (layout (encapsProg mlkem512) capsE) (encapsProg mlkem512) = .ok M)
    (ek m : Bytes) (hek : ek.size = mlkem512.ekLen) (hm32 : m.size = 32)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg mlkem512) capsE) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg mlkem512) capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg mlkem512) capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (encapsProg mlkem512) capsE) base (encapsProg mlkem512)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k
          (ek.extract (384 * mlkem512.k) (384 * mlkem512.k + 32)) →
        ∃ σ', Enc (layout (encapsProg mlkem512) capsE) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" mlkem512.ctLen) =
            (MLKEM.det mlkem512).encaps ek m) :=
  MLKEM.encaps_wasm_of_fits mlkem512 (Or.inl rfl) hc encaps_fits ek m hek hm32
    hE hm h32 t depth

/-- **ML-KEM-512 decapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every decapsulation key `dk` and ciphertext `c` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compileL (layout (decapsProg mlkem512) capsD) (decapsProg mlkem512) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem512.dkLen) (hct : c.size = mlkem512.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg mlkem512) capsD) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem512.k) (768 * mlkem512.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg mlkem512) capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg mlkem512) capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsProg mlkem512) capsD) base (decapsProg mlkem512)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem512.k) (768 * mlkem512.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k
          (dk.extract (768 * mlkem512.k) (768 * mlkem512.k + 32)) →
        ∃ σ', Enc (layout (decapsProg mlkem512) capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem512).decaps dk c) :=
  MLKEM.decaps_wasm_of_fits mlkem512 (Or.inl rfl) hc decaps_fits dk c hdk hct
    hE hm h32 t depth

end WasmProof.L.MLKEM512

/-! ## ML-KEM-768 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem768_*.layout.json`, with or without `--locals`. The theorems that every store
fits under them (`keyGen_fits`, `encaps_fits`, `decaps_fits`) come from `MLKEM.lean`. -/

namespace WasmProof.L.MLKEM768

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM768 (capsK capsE capsD keyGen_fits encaps_fits decaps_fits)

/-- **ML-KEM-768 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compileL (layout (keyGenProg mlkem768) capsK) (keyGenProg mlkem768) = .ok M)
    (c : Bytes) (hc64 : c.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg mlkem768) capsK) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg mlkem768) capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg mlkem768) capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (keyGenProg mlkem768) capsK) base (keyGenProg mlkem768)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k (keyGenRho mlkem768 c) →
        ∃ σ', Enc (layout (keyGenProg mlkem768) capsK) base σ' mem' ∧
          (progOutput σ' "ek" mlkem768.ekLen, progOutput σ' "dk" mlkem768.dkLen) =
            (MLKEM.det mlkem768).keyGen c) :=
  MLKEM.keyGen_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc keyGen_fits c hc64
    hE hm h32 t depth

/-- **ML-KEM-768 encapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every encapsulation key `ek` and message `m` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compileL (layout (encapsProg mlkem768) capsE) (encapsProg mlkem768) = .ok M)
    (ek m : Bytes) (hek : ek.size = mlkem768.ekLen) (hm32 : m.size = 32)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg mlkem768) capsE) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg mlkem768) capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg mlkem768) capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (encapsProg mlkem768) capsE) base (encapsProg mlkem768)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k
          (ek.extract (384 * mlkem768.k) (384 * mlkem768.k + 32)) →
        ∃ σ', Enc (layout (encapsProg mlkem768) capsE) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" mlkem768.ctLen) =
            (MLKEM.det mlkem768).encaps ek m) :=
  MLKEM.encaps_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc encaps_fits ek m hek hm32
    hE hm h32 t depth

/-- **ML-KEM-768 decapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every decapsulation key `dk` and ciphertext `c` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compileL (layout (decapsProg mlkem768) capsD) (decapsProg mlkem768) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem768.dkLen) (hct : c.size = mlkem768.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg mlkem768) capsD) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem768.k) (768 * mlkem768.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg mlkem768) capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg mlkem768) capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsProg mlkem768) capsD) base (decapsProg mlkem768)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem768.k) (768 * mlkem768.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k
          (dk.extract (768 * mlkem768.k) (768 * mlkem768.k + 32)) →
        ∃ σ', Enc (layout (decapsProg mlkem768) capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem768).decaps dk c) :=
  MLKEM.decaps_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc decaps_fits dk c hdk hct
    hE hm h32 t depth

end WasmProof.L.MLKEM768

/-! ## ML-KEM-1024 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem1024_*.layout.json`, with or without `--locals`. The theorems that every store
fits under them (`keyGen_fits`, `encaps_fits`, `decaps_fits`) come from `MLKEM.lean`. -/

namespace WasmProof.L.MLKEM1024

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM1024 (capsK capsE capsD keyGen_fits encaps_fits decaps_fits)

/-- **ML-KEM-1024 key generation in Wasm.** -/
theorem keyGen_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024) = .ok M)
    (c : Bytes) (hc64 : c.size = 64)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k (keyGenRho mlkem1024 c))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg mlkem1024) caps) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg mlkem1024) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])), mem',
           t ++ STL (layout (keyGenProg mlkem1024) caps) base (keyGenProg mlkem1024)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (fits (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) = true →
        ∃ σ', Enc (layout (keyGenProg mlkem1024) caps) base σ' mem' ∧
          (progOutput σ' "ek" mlkem1024.ekLen, progOutput σ' "dk" mlkem1024.dkLen) =
            (MLKEM.det mlkem1024).keyGen c) ∧
      (Within (layout (keyGenProg mlkem1024) caps) (run (keyGenProg mlkem1024)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])) →
        fits (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024)
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) = true) :=
  MLKEM.keyGen_wasm mlkem1024 (Or.inr (Or.inr rfl)) hc c hc64 hd
    hE hm h32 t depth

/-- **ML-KEM-1024 encapsulation in Wasm.** -/
theorem encaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024) = .ok M)
    (ek m : Bytes)
    (hek : ek.size = mlkem1024.ekLen) (hm32 : m.size = 32)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
      (ek.extract (384 * mlkem1024.k) (384 * mlkem1024.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg mlkem1024) caps) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg mlkem1024) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024)
            (progInputs [("ek", ek), ("m", m)])), mem',
           t ++ STL (layout (encapsProg mlkem1024) caps) base (encapsProg mlkem1024)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (fits (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024)
          (progInputs [("ek", ek), ("m", m)]) = true →
        ∃ σ', Enc (layout (encapsProg mlkem1024) caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" mlkem1024.ctLen) =
            (MLKEM.det mlkem1024).encaps ek m) ∧
      (Within (layout (encapsProg mlkem1024) caps) (run (encapsProg mlkem1024)
          (progInputs [("ek", ek), ("m", m)])) →
        fits (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024)
          (progInputs [("ek", ek), ("m", m)]) = true) :=
  MLKEM.encaps_wasm mlkem1024 (Or.inr (Or.inr rfl)) hc ek m hek hm32 hd
    hE hm h32 t depth

/-- **ML-KEM-1024 decapsulation in Wasm.** -/
theorem decaps_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024) = .ok M)
    (dk c : Bytes)
    (hdk : dk.size = mlkem1024.dkLen) (hct : c.size = mlkem1024.ctLen)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
      (dk.extract (768 * mlkem1024.k) (768 * mlkem1024.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg mlkem1024) caps) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg mlkem1024) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)), ("ct", c)])), mem',
           t ++ STL (layout (decapsProg mlkem1024) caps) base (decapsProg mlkem1024)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)), ("ct", c)]))) ∧
      (fits (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
            ("ct", c)]) = true →
        ∃ σ', Enc (layout (decapsProg mlkem1024) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem1024).decaps dk c) ∧
      (Within (layout (decapsProg mlkem1024) caps) (run (decapsProg mlkem1024)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
            ("ct", c)])) →
        fits (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024)
          (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
            ("ct", c)]) = true) :=
  MLKEM.decaps_wasm mlkem1024 (Or.inr (Or.inr rfl)) hc dk c hdk hct hd
    hE hm h32 t depth

/-- **ML-KEM-1024 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compileL (layout (keyGenProg mlkem1024) capsK) (keyGenProg mlkem1024) = .ok M)
    (c : Bytes) (hc64 : c.size = 64) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg mlkem1024) capsK) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg mlkem1024) capsK).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (keyGenProg mlkem1024) capsK) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (keyGenProg mlkem1024) capsK) base (keyGenProg mlkem1024)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k (keyGenRho mlkem1024 c) →
        ∃ σ', Enc (layout (keyGenProg mlkem1024) capsK) base σ' mem' ∧
          (progOutput σ' "ek" mlkem1024.ekLen, progOutput σ' "dk" mlkem1024.dkLen) =
            (MLKEM.det mlkem1024).keyGen c) :=
  MLKEM.keyGen_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hc keyGen_fits c hc64
    hE hm h32 t depth

/-- **ML-KEM-1024 encapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every encapsulation key `ek` and message `m` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret and ciphertext. -/
theorem encaps_wasm_total {M : Module}
    (hc : compileL (layout (encapsProg mlkem1024) capsE) (encapsProg mlkem1024) = .ok M)
    (ek m : Bytes) (hek : ek.size = mlkem1024.ekLen) (hm32 : m.size = 32)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg mlkem1024) capsE) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg mlkem1024) capsE).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (encapsProg mlkem1024) capsE) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (encapsProg mlkem1024) capsE) base (encapsProg mlkem1024)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
          (ek.extract (384 * mlkem1024.k) (384 * mlkem1024.k + 32)) →
        ∃ σ', Enc (layout (encapsProg mlkem1024) capsE) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" mlkem1024.ctLen) =
            (MLKEM.det mlkem1024).encaps ek m) :=
  MLKEM.encaps_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hc encaps_fits ek m hek hm32
    hE hm h32 t depth

/-- **ML-KEM-1024 decapsulation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every decapsulation key `dk` and ciphertext `c` of the right sizes, the bytes decode to the
module, and with enough fuel `run(base)` returns (`runResult true`, no values) and leaves the
memory outside the block as it was. When the matrix is sampled within the programs' bound
(`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decaps_wasm_total {M : Module}
    (hc : compileL (layout (decapsProg mlkem1024) capsD) (decapsProg mlkem1024) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem1024.dkLen) (hct : c.size = mlkem1024.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsProg mlkem1024) capsD) base
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
        ("ct", c)]) mem)
    (hm : base.toNat + (layout (decapsProg mlkem1024) capsD).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsProg mlkem1024) capsD) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsProg mlkem1024) capsD) base (decapsProg mlkem1024)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
          (dk.extract (768 * mlkem1024.k) (768 * mlkem1024.k + 32)) →
        ∃ σ', Enc (layout (decapsProg mlkem1024) capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem1024).decaps dk c) :=
  MLKEM.decaps_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hc decaps_fits dk c hdk hct
    hE hm h32 t depth

/-- Two runs of the encapsulation module on blocks whose states agree on the public part
(`ek` and the public variables) give the same result and the same trace. -/
theorem encaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (encapsPolicy mlkem1024) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (encapsProg mlkem1024) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (encapsProg mlkem1024) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (encapsProg mlkem1024) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (encapsProg mlkem1024) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  MLKEM.encaps_wasm_ct mlkem1024 (Or.inr (Or.inr rfl)) hc hlow
    hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part
(`ek`, `ct` and the public variables) give the same result and the same trace. -/
theorem decaps_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPolicy mlkem1024) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decapsProg mlkem1024) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decapsProg mlkem1024) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decapsProg mlkem1024) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decapsProg mlkem1024) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  MLKEM.decaps_wasm_ct mlkem1024 (Or.inr (Or.inr rfl)) hc hlow
    hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the key generation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which `mlkem1024_keygen_ct` allows. -/
theorem keyGen_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (keyGenPolicy mlkem1024) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (keyGenProg mlkem1024) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (keyGenProg mlkem1024) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (keyGenProg mlkem1024) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (keyGenProg mlkem1024) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std (keyGenProg mlkem1024) σ₁).2
      (CT.exec .std (keyGenProg mlkem1024) σ₂).2 :=
  MLKEM.keyGen_wasm_ct mlkem1024 (Or.inr (Or.inr rfl)) hc hlow
    hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.L.MLKEM1024
