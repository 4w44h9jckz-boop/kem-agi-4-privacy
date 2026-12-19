import WasmProof.Kem
import WasmProof.Fits.MLKEM512KeyGen
import WasmProof.Fits.MLKEM512Encaps
import WasmProof.Fits.MLKEM512Decaps
import WasmProof.Fits.MLKEM768KeyGen
import WasmProof.Fits.MLKEM768Encaps
import WasmProof.Fits.MLKEM768Decaps
import WasmProof.Fits.MLKEM1024KeyGen
import WasmProof.Fits.MLKEM1024Encaps
import WasmProof.Fits.MLKEM1024Decaps
import KemImpl.Correct.MLKEMRefine
import KemImpl.Correct.GenMatrix

/-!
# ML-KEM in Wasm

ML-KEM-512's, ML-KEM-768's and ML-KEM-1024's key generation, encapsulation and decapsulation
programs, compiled with the layout `emit-wasm` uses (`layout prog caps`). ML-KEM-1024 was the
pilot of PLAN 14.3; PLAN 14.5 states the same theorems for every parameter set `p` with
`p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024` (namespace `WasmProof.MLKEM`), and for each
parameter set the forms with `emit-wasm`'s capacities (namespaces `WasmProof.MLKEM512`,
`WasmProof.MLKEM768`, `WasmProof.MLKEM1024`). For a memory whose block at `base` holds the
inputs, as `progMLKEM` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total` (PLAN 14.7, in the namespace of
  each parameter set): with the capacities `emit-wasm` gives the arrays (`capsK`, `capsE`,
  `capsD`), for every input of the right sizes, the module's bytes `encode M` decode to `M`, and
  with enough fuel `run(base)` returns with no values (`runResult true`) and leaves the memory
  outside the block as it was. When each entry of the matrix is sampled within the programs'
  bound on SHAKE128 blocks (`MatrixWithin`), the block then holds a state whose outputs are
  FIPS 203's (`KemSpec.MLKEM.det`). `MLKEM.keyGen_wasm_of_fits` and the others are the same for
  any capacities under which every store fits.
- `MLKEM.keyGen_wasm`, `MLKEM.encaps_wasm`, `MLKEM.decaps_wasm`: the same for any capacities
  `caps`, where `run(base)` returns with no values or traps at `unreachable`, and returns when
  the IR's run leaves each array within its capacity (`Within`).
- `MLKEM.encaps_wasm_ct`, `MLKEM.decaps_wasm_ct`: two runs on blocks whose states agree on the
  public part give the same result and the same trace. `MLKEM.keyGen_wasm_ct`: the same, unless
  the IR traces differ at a `declassify` (`Diverge`), as `mlkem512_keygen_ct`,
  `mlkem768_keygen_ct` and `mlkem1024_keygen_ct` allow.

`WasmProof.MLKEM1024` keeps the pilot's statements (`keyGen_wasm`, `keyGen_wasm_ct` and the
others for ML-KEM-1024), now instances of the general ones.

The outputs come from joining `emit_correct` with `mlkem_keyGen`, `mlkem_encaps` and
`mlkem_decaps`. Their contract on the matrix generation is discharged here (`MLKEM.genOK_K`,
`MLKEM.genOK_E`, from `genMatrixOK`); what remains is the input sizes and `MatrixWithin`.

The modules return on every input because every store of every run lands below its array's
capacity (`keyGen_fits`, `encaps_fits`, `decaps_fits` in each parameter set's namespace). The
interval analysis of `WasmProof/Bound.lean` shows this for `capsK`, `capsE` and `capsD`
(`WasmProof/Fits/`), whatever the state. That includes the rare branch of the matrix sampling,
which squeezes up to `sampleFuel` more SHAKE128 blocks, and the inputs for which `MatrixWithin`
fails. On those inputs the programs stop sampling some entry after `sampleBlocks + sampleFuel`
blocks, so their outputs need not be FIPS 203's, and the modules still return. `MatrixWithin`
can fail only for a matrix with an entry that takes the rare branch, which happens with
probability about `2 ^ -261` per entry (`KemImpl/MLKEM/Sample.lean`).

The bytes decode to the module because each program has fewer than 200000 nodes (`sizeS`,
checked by `decide +kernel` for each parameter set), so the module has fewer than `2 ^ 32`
bytes.
-/

namespace WasmProof.MLKEM

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel mlkem512_encaps_ct mlkem512_decaps_ct mlkem512_keygen_ct
  mlkem768_encaps_ct mlkem768_decaps_ct mlkem768_keygen_ct
  mlkem1024_encaps_ct mlkem1024_decaps_ct mlkem1024_keygen_ct)
open KemImpl.Correct (GenMatrixOK genMatrixOK progInputs progOutput progMLKEM)
open KemImpl.Correct.KPKE (mlkem_keyGen mlkem_encaps mlkem_decaps paramsOK_of)

/-- The matrix generation of key generation meets its contract (`genMatrixOK`). -/
theorem genOK_K (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    GenMatrixOK ("MK" ++ "a") p.k ("MK" ++ "A") :=
  genMatrixOK _ _ _ ⟨(paramsOK_of p hp).k1, (paramsOK_of p hp).k4⟩
    (by (repeat' constructor) <;> decide +kernel)

/-- The matrix generation of encapsulation and decapsulation meets its contract. -/
theorem genOK_E (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    GenMatrixOK ("ME" ++ "a") p.k ("ME" ++ "A") :=
  genMatrixOK _ _ _ ⟨(paramsOK_of p hp).k1, (paramsOK_of p hp).k4⟩
    (by (repeat' constructor) <;> decide +kernel)

/-! ## The programs' sizes and constant-time theorems, for each parameter set -/

theorem keyGen_size (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    sizeS (keyGenProg p) < 200000 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem encaps_size (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    sizeS (encapsProg p) < 200000 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem decaps_size (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    sizeS (decapsProg p) < 200000 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem keyGen_ir_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ∀ σ₁ σ₂, LowEq (keyGenPolicy p) σ₁ σ₂ →
      Related (keyGenPolicy p) (CT.exec .std (keyGenProg p) σ₁)
        (CT.exec .std (keyGenProg p) σ₂) := by
  rcases hp with rfl | rfl | rfl
  · exact mlkem512_keygen_ct
  · exact mlkem768_keygen_ct
  · exact mlkem1024_keygen_ct

theorem encaps_ir_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ConstantTime .std (encapsPolicy p) (encapsProg p) := by
  rcases hp with rfl | rfl | rfl
  · exact mlkem512_encaps_ct
  · exact mlkem768_encaps_ct
  · exact mlkem1024_encaps_ct

theorem decaps_ir_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ConstantTime .std (decapsPolicy p) (decapsProg p) := by
  rcases hp with rfl | rfl | rfl
  · exact mlkem512_decaps_ct
  · exact mlkem768_decaps_ct
  · exact mlkem1024_decaps_ct

/-! ## Any capacities -/

/-- **ML-KEM key generation in Wasm.** For `p` one of the three parameter sets. -/
theorem keyGen_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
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
           t ++ ST (layout (keyGenProg p) caps) base 0 (keyGenProg p)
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
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (keyGen_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_keyGen p hp (genOK_K p hp) c hc64 hd

/-- **ML-KEM encapsulation in Wasm.** For `p` one of the three parameter sets. -/
theorem encaps_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encapsProg p) caps) (encapsProg p) = .ok M)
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
           t ++ ST (layout (encapsProg p) caps) base 0 (encapsProg p)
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
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (encaps_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_encaps p hp (genOK_E p hp) ek m hek hm32 hd

/-- **ML-KEM decapsulation in Wasm.** For `p` one of the three parameter sets. -/
theorem decaps_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsProg p) caps) (decapsProg p) = .ok M)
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
           t ++ ST (layout (decapsProg p) caps) base 0 (decapsProg p)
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
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (decaps_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_decaps p hp (genOK_E p hp) dk c hdk hct hd

/-! ## Capacities under which every store fits -/

/-- `keyGen_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem keyGen_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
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
           t ++ ST (layout (keyGenProg p) caps) base 0 (keyGenProg p)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k (keyGenRho p c) →
        ∃ σ', Enc (layout (keyGenProg p) caps) base σ' mem' ∧
          (progOutput σ' "ek" p.ekLen, progOutput σ' "dk" p.dkLen) =
            (MLKEM.det p).keyGen c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (keyGen_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_keyGen p hp (genOK_K p hp) c hc64 hd⟩⟩

/-- `encaps_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem encaps_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encapsProg p) caps) (encapsProg p) = .ok M)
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
           t ++ ST (layout (encapsProg p) caps) base 0 (encapsProg p)
            (progInputs [("ek", ek), ("m", m)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (ek.extract (384 * p.k) (384 * p.k + 32)) →
        ∃ σ', Enc (layout (encapsProg p) caps) base σ' mem' ∧
          (progOutput σ' "ss" 32, progOutput σ' "ct" p.ctLen) =
            (MLKEM.det p).encaps ek m) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (encaps_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_encaps p hp (genOK_E p hp) ek m hek hm32 hd⟩⟩

/-- `decaps_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem decaps_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsProg p) caps) (decapsProg p) = .ok M)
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
           t ++ ST (layout (decapsProg p) caps) base 0 (decapsProg p)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (dk.extract (768 * p.k) (768 * p.k + 32)) →
        ∃ σ', Enc (layout (decapsProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (decaps_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, mlkem_decaps p hp (genOK_E p hp) dk c hdk hct hd⟩⟩

/-! ## Constant time -/

/-- Two runs of the encapsulation module on blocks whose states agree on the public part
(`ek` and the public variables) give the same result and the same trace. -/
theorem encaps_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (encapsProg p) caps) (encapsProg p) = .ok M)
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
  emit_ct_layout (encaps_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the decapsulation module on blocks whose states agree on the public part
(`ek`, `ct` and the public variables) give the same result and the same trace. -/
theorem decaps_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsProg p) caps) (decapsProg p) = .ok M)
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
  emit_ct_layout (decaps_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the key generation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which the parameter set's `keygen_ct` allows. -/
theorem keyGen_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keyGenProg p) caps) (keyGenProg p) = .ok M)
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
  wasm_ct_related (keyGen_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.MLKEM

/-! ## ML-KEM-512 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem512_*.layout.json`, and `keyGen_storesFit`, `encaps_storesFit` and
`decaps_storesFit` there are the analysis passing on each program. -/

namespace WasmProof.MLKEM512

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (GenMatrixOK progInputs progOutput)

/-- Every store of key generation lands below its array's capacity in `layout _ capsK`, from
every state. -/
theorem keyGen_fits (σ : CT.State) :
    fits (layout (keyGenProg mlkem512) capsK) (keyGenProg mlkem512) σ = true :=
  Bound.fits_of_storesFit keyGen_storesFit σ

/-- Every store of encapsulation lands below its array's capacity in `layout _ capsE`, from
every state. -/
theorem encaps_fits (σ : CT.State) :
    fits (layout (encapsProg mlkem512) capsE) (encapsProg mlkem512) σ = true :=
  Bound.fits_of_storesFit encaps_storesFit σ

/-- Every store of decapsulation lands below its array's capacity in `layout _ capsD`, from
every state. -/
theorem decaps_fits (σ : CT.State) :
    fits (layout (decapsProg mlkem512) capsD) (decapsProg mlkem512) σ = true :=
  Bound.fits_of_storesFit decaps_storesFit σ

/-- **ML-KEM-512 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compile (layout (keyGenProg mlkem512) capsK) (keyGenProg mlkem512) = .ok M)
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
           t ++ ST (layout (keyGenProg mlkem512) capsK) base 0 (keyGenProg mlkem512)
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
    (hc : compile (layout (encapsProg mlkem512) capsE) (encapsProg mlkem512) = .ok M)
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
           t ++ ST (layout (encapsProg mlkem512) capsE) base 0 (encapsProg mlkem512)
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
    (hc : compile (layout (decapsProg mlkem512) capsD) (decapsProg mlkem512) = .ok M)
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
           t ++ ST (layout (decapsProg mlkem512) capsD) base 0 (decapsProg mlkem512)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem512.k) (768 * mlkem512.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k
          (dk.extract (768 * mlkem512.k) (768 * mlkem512.k + 32)) →
        ∃ σ', Enc (layout (decapsProg mlkem512) capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem512).decaps dk c) :=
  MLKEM.decaps_wasm_of_fits mlkem512 (Or.inl rfl) hc decaps_fits dk c hdk hct
    hE hm h32 t depth

end WasmProof.MLKEM512

/-! ## ML-KEM-768 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem768_*.layout.json`, and `keyGen_storesFit`, `encaps_storesFit` and
`decaps_storesFit` there are the analysis passing on each program. -/

namespace WasmProof.MLKEM768

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (GenMatrixOK progInputs progOutput)

/-- Every store of key generation lands below its array's capacity in `layout _ capsK`, from
every state. -/
theorem keyGen_fits (σ : CT.State) :
    fits (layout (keyGenProg mlkem768) capsK) (keyGenProg mlkem768) σ = true :=
  Bound.fits_of_storesFit keyGen_storesFit σ

/-- Every store of encapsulation lands below its array's capacity in `layout _ capsE`, from
every state. -/
theorem encaps_fits (σ : CT.State) :
    fits (layout (encapsProg mlkem768) capsE) (encapsProg mlkem768) σ = true :=
  Bound.fits_of_storesFit encaps_storesFit σ

/-- Every store of decapsulation lands below its array's capacity in `layout _ capsD`, from
every state. -/
theorem decaps_fits (σ : CT.State) :
    fits (layout (decapsProg mlkem768) capsD) (decapsProg mlkem768) σ = true :=
  Bound.fits_of_storesFit decaps_storesFit σ

/-- **ML-KEM-768 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compile (layout (keyGenProg mlkem768) capsK) (keyGenProg mlkem768) = .ok M)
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
           t ++ ST (layout (keyGenProg mlkem768) capsK) base 0 (keyGenProg mlkem768)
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
    (hc : compile (layout (encapsProg mlkem768) capsE) (encapsProg mlkem768) = .ok M)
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
           t ++ ST (layout (encapsProg mlkem768) capsE) base 0 (encapsProg mlkem768)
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
    (hc : compile (layout (decapsProg mlkem768) capsD) (decapsProg mlkem768) = .ok M)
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
           t ++ ST (layout (decapsProg mlkem768) capsD) base 0 (decapsProg mlkem768)
            (progInputs [("dk", dk),
              ("ek", dk.extract (384 * mlkem768.k) (768 * mlkem768.k + 32)), ("ct", c)]))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k
          (dk.extract (768 * mlkem768.k) (768 * mlkem768.k + 32)) →
        ∃ σ', Enc (layout (decapsProg mlkem768) capsD) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem768).decaps dk c) :=
  MLKEM.decaps_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc decaps_fits dk c hdk hct
    hE hm h32 t depth

end WasmProof.MLKEM768

/-! ## ML-KEM-1024 with the capacities of `emit-wasm`

`capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem1024_*.layout.json`, and `keyGen_storesFit`, `encaps_storesFit` and
`decaps_storesFit` there are the analysis passing on each program. -/

namespace WasmProof.MLKEM1024

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel)
open KemImpl.Correct (GenMatrixOK progInputs progOutput)

/-- The matrix generation of key generation meets its contract (`genMatrixOK`). -/
theorem genOK_K : GenMatrixOK ("MK" ++ "a") mlkem1024.k ("MK" ++ "A") :=
  MLKEM.genOK_K mlkem1024 (Or.inr (Or.inr rfl))

/-- The matrix generation of encapsulation and decapsulation meets its contract. -/
theorem genOK_E : GenMatrixOK ("ME" ++ "a") mlkem1024.k ("ME" ++ "A") :=
  MLKEM.genOK_E mlkem1024 (Or.inr (Or.inr rfl))

/-- What `run(base)` does, for the layout `layout s caps`: the result, the memory and the trace
are those of `emit_correct`; when the stores fit (the run returns), the block holds `run s σ`;
and the stores fit when the IR's run stays within the capacities. -/
theorem wasm_run {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M)
    {σ : CT.State} {base : UInt32} {mem : Mem} (hE : Enc (layout s caps) base σ mem)
    (hm : base.toNat + (layout s caps).size ≤ mem.size) (h32 : mem.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F mem', (∀ j, Outside (layout s caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout s caps) s σ), mem', t ++ ST (layout s caps) base 0 s σ)) ∧
      (fits (layout s caps) s σ = true → Enc (layout s caps) base (run s σ) mem') ∧
      (Within (layout s caps) (run s σ) → fits (layout s caps) s σ = true) :=
  WasmProof.wasm_run hc hE hm h32 t depth

/-- **ML-KEM-1024 key generation in Wasm.** -/
theorem keyGen_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024) = .ok M)
    (c : Bytes) (hc64 : c.size = 64)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k (keyGenRho mlkem1024 c))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (keyGenProg mlkem1024) caps) base
      (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) mem)
    (hm : base.toNat + (layout (keyGenProg mlkem1024) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem', (∀ j, Outside (layout (keyGenProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024)
            (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])), mem',
           t ++ ST (layout (keyGenProg mlkem1024) caps) base 0 (keyGenProg mlkem1024)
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
    (hc : compile (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024) = .ok M)
    (ek m : Bytes)
    (hek : ek.size = mlkem1024.ekLen) (hm32 : m.size = 32)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
      (ek.extract (384 * mlkem1024.k) (384 * mlkem1024.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (encapsProg mlkem1024) caps) base (progInputs [("ek", ek), ("m", m)]) mem)
    (hm : base.toNat + (layout (encapsProg mlkem1024) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem', (∀ j, Outside (layout (encapsProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024)
            (progInputs [("ek", ek), ("m", m)])), mem',
           t ++ ST (layout (encapsProg mlkem1024) caps) base 0 (encapsProg mlkem1024)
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
    (hc : compile (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024) = .ok M)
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
    decode (encode M) = .ok M ∧ ∃ F mem', (∀ j, Outside (layout (decapsProg mlkem1024) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024)
            (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
              ("ct", c)])), mem',
           t ++ ST (layout (decapsProg mlkem1024) caps) base 0 (decapsProg mlkem1024)
            (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
              ("ct", c)]))) ∧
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

/-- Every store of key generation lands below its array's capacity in `layout _ capsK`, from
every state. -/
theorem keyGen_fits (σ : CT.State) :
    fits (layout (keyGenProg mlkem1024) capsK) (keyGenProg mlkem1024) σ = true :=
  Bound.fits_of_storesFit keyGen_storesFit σ

/-- Every store of encapsulation lands below its array's capacity in `layout _ capsE`, from
every state. -/
theorem encaps_fits (σ : CT.State) :
    fits (layout (encapsProg mlkem1024) capsE) (encapsProg mlkem1024) σ = true :=
  Bound.fits_of_storesFit encaps_storesFit σ

/-- Every store of decapsulation lands below its array's capacity in `layout _ capsD`, from
every state. -/
theorem decaps_fits (σ : CT.State) :
    fits (layout (decapsProg mlkem1024) capsD) (decapsProg mlkem1024) σ = true :=
  Bound.fits_of_storesFit decaps_storesFit σ

/-- **ML-KEM-1024 key generation in Wasm, on every input.** With the capacities of `emit-wasm`,
for every 64-byte `c`, the bytes decode to the module, and with enough fuel `run(base)` returns
(`runResult true`, no values) and leaves the memory outside the block as it was. When the matrix
is sampled within the programs' bound (`MatrixWithin`), the block then holds FIPS 203's keys. -/
theorem keyGen_wasm_total {M : Module}
    (hc : compile (layout (keyGenProg mlkem1024) capsK) (keyGenProg mlkem1024) = .ok M)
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
           t ++ ST (layout (keyGenProg mlkem1024) capsK) base 0 (keyGenProg mlkem1024)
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
    (hc : compile (layout (encapsProg mlkem1024) capsE) (encapsProg mlkem1024) = .ok M)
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
           t ++ ST (layout (encapsProg mlkem1024) capsE) base 0 (encapsProg mlkem1024)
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
    (hc : compile (layout (decapsProg mlkem1024) capsD) (decapsProg mlkem1024) = .ok M)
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
           t ++ ST (layout (decapsProg mlkem1024) capsD) base 0 (decapsProg mlkem1024)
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
    (hc : compile (layout (encapsProg mlkem1024) caps) (encapsProg mlkem1024) = .ok M)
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
    (hc : compile (layout (decapsProg mlkem1024) caps) (decapsProg mlkem1024) = .ok M)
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
    (hc : compile (layout (keyGenProg mlkem1024) caps) (keyGenProg mlkem1024) = .ok M)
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
    Diverge (CT.exec .std (keyGenProg mlkem1024) σ₁).2 (CT.exec .std (keyGenProg mlkem1024) σ₂).2 :=
  MLKEM.keyGen_wasm_ct mlkem1024 (Or.inr (Or.inr rfl)) hc hlow
    hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

end WasmProof.MLKEM1024
