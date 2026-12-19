import WasmProof.Roundtrip
import WasmProof.Fits.MLKEM1024KeyGen
import WasmProof.Fits.MLKEM1024Encaps
import WasmProof.Fits.MLKEM1024Decaps
import KemImpl.Correct.MLKEMRefine
import KemImpl.Correct.GenMatrix

/-!
# ML-KEM-1024 in Wasm

The pilot of PLAN 14.3: ML-KEM-1024's key generation, encapsulation and decapsulation programs,
compiled with the layout `emit-wasm` uses (`layout prog caps`). For a memory whose block at
`base` holds the inputs, as `progMLKEM` puts them in the IR state:

- `keyGen_wasm_total`, `encaps_wasm_total`, `decaps_wasm_total` (PLAN 14.7): with the
  capacities `emit-wasm` gives the arrays (`capsK`, `capsE`, `capsD`), for every input of the
  right sizes, the module's bytes `encode M` decode to `M`, and with enough fuel `run(base)`
  returns with no values (`runResult true`) and leaves the memory outside the block as it was.
  When each entry of the matrix is sampled within the programs' bound on SHAKE128 blocks
  (`MatrixWithin`), the block then holds a state whose outputs are FIPS 203's
  (`KemSpec.MLKEM.det`).
- `keyGen_wasm`, `encaps_wasm`, `decaps_wasm`: the same for any capacities `caps`, where
  `run(base)` returns with no values or traps at `unreachable`, and returns when the IR's run
  leaves each array within its capacity (`Within`).
- `encaps_wasm_ct`, `decaps_wasm_ct`: two runs on blocks whose states agree on the public part
  give the same result and the same trace. `keyGen_wasm_ct`: the same, unless the IR traces
  differ at a `declassify` (`Diverge`), as `mlkem1024_keygen_ct` allows.

The outputs come from joining `emit_correct` with `mlkem_keyGen`, `mlkem_encaps` and
`mlkem_decaps`. Their contract on the matrix generation is discharged here (`genOK_K`,
`genOK_E`, from `genMatrixOK`); what remains is the input sizes and `MatrixWithin`.

The modules return on every input because every store of every run lands below its array's
capacity (`keyGen_fits`, `encaps_fits`, `decaps_fits`). The interval analysis of
`WasmProof/Bound.lean` shows this for `capsK`, `capsE` and `capsD` (`WasmProof/Fits/`), whatever
the state. That includes the rare branch of the matrix sampling, which squeezes up to
`sampleFuel` more SHAKE128 blocks, and the inputs for which `MatrixWithin` fails. On those
inputs the programs stop sampling some entry after `sampleBlocks + sampleFuel` blocks, so their
outputs need not be FIPS 203's, and the modules still return. `MatrixWithin` can fail only for a
matrix with an entry that takes the rare branch, which happens with probability about
`2 ^ -261` per entry (`KemImpl/MLKEM/Sample.lean`).

The bytes decode to the module because each program has fewer than 200000 nodes (`sizeS`,
checked by `decide +kernel`), so the module has fewer than `2 ^ 32` bytes.
-/

namespace WasmProof.MLKEM1024

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (keyGenProg encapsProg decapsProg keyGenPolicy encapsPolicy decapsPolicy
  sampleBlocks sampleFuel mlkem1024_encaps_ct mlkem1024_decaps_ct mlkem1024_keygen_ct)
open KemImpl.Correct (GenMatrixOK genMatrixOK progInputs progOutput progMLKEM)
open KemImpl.Correct.KPKE (mlkem_keyGen mlkem_encaps mlkem_decaps)

/-- The matrix generation of key generation meets its contract (`genMatrixOK`). -/
theorem genOK_K : GenMatrixOK ("MK" ++ "a") mlkem1024.k ("MK" ++ "A") :=
  genMatrixOK _ _ _ ⟨by decide +kernel, by decide +kernel⟩ (by (repeat' constructor) <;> decide +kernel)

/-- The matrix generation of encapsulation and decapsulation meets its contract. -/
theorem genOK_E : GenMatrixOK ("ME" ++ "a") mlkem1024.k ("ME" ++ "A") :=
  genMatrixOK _ _ _ ⟨by decide +kernel, by decide +kernel⟩ (by (repeat' constructor) <;> decide +kernel)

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
      (Within (layout s caps) (run s σ) → fits (layout s caps) s σ = true) := by
  obtain ⟨F, mem', -, ho, he, hr⟩ := emit_correct_layout hc hE hm h32 t depth
  exact ⟨F, mem', ho, hr, he, fun hw => fits_of_within s σ hw⟩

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
          (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho, hr, fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_keyGen mlkem1024 (Or.inr (Or.inr rfl)) genOK_K c hc64 hd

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
          (progInputs [("ek", ek), ("m", m)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho, hr, fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_encaps mlkem1024 (Or.inr (Or.inr rfl)) genOK_E ek m hek hm32 hd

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
            ("ct", c)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho, hr, fun h => ⟨_, he h, ?_⟩, hw⟩
  exact mlkem_decaps mlkem1024 (Or.inr (Or.inr rfl)) genOK_E dk c hdk hct hd

/-! ## No trap on any input

`emit-wasm` gives each array the capacity its run of the IR reaches on a test input (`capacities`
in `WasmEmit/Harness.lean`, on the inputs of `WasmEmit/Entries.lean`) and writes the list to
`layout.json`. `capsK`, `capsE` and `capsD` (in `WasmProof/Fits/`) are those lists, and
`keyGen_storesFit`, `encaps_storesFit` and `decaps_storesFit` there are the analysis passing on
each program. -/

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
            (MLKEM.det mlkem1024).keyGen c) := by
  obtain ⟨F, mem', ho, hr, he, -⟩ := wasm_run hc hE hm h32 t depth
  have hf := keyGen_fits (progInputs [("d", c.extract 0 32), ("z", c.extract 32 64)])
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho,
    fun fuel hF => by rw [hr fuel hF, hf], fun hd => ⟨_, he hf, ?_⟩⟩
  exact mlkem_keyGen mlkem1024 (Or.inr (Or.inr rfl)) genOK_K c hc64 hd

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
            (MLKEM.det mlkem1024).encaps ek m) := by
  obtain ⟨F, mem', ho, hr, he, -⟩ := wasm_run hc hE hm h32 t depth
  have hf := encaps_fits (progInputs [("ek", ek), ("m", m)])
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho,
    fun fuel hF => by rw [hr fuel hF, hf], fun hd => ⟨_, he hf, ?_⟩⟩
  exact mlkem_encaps mlkem1024 (Or.inr (Or.inr rfl)) genOK_E ek m hek hm32 hd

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
          progOutput σ' "ss" 32 = (MLKEM.det mlkem1024).decaps dk c) := by
  obtain ⟨F, mem', ho, hr, he, -⟩ := wasm_run hc hE hm h32 t depth
  have hf := decaps_fits (progInputs [("dk", dk),
    ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)), ("ct", c)])
  refine ⟨decode_encode_size_layout hc (by decide +kernel), F, mem', ho,
    fun fuel hF => by rw [hr fuel hF, hf], fun hd => ⟨_, he hf, ?_⟩⟩
  exact mlkem_decaps mlkem1024 (Or.inr (Or.inr rfl)) genOK_E dk c hdk hct hd

/-! ## Constant time -/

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
  emit_ct_layout mlkem1024_encaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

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
  emit_ct_layout mlkem1024_decaps_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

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
    Diverge (CT.exec .std (keyGenProg mlkem1024) σ₁).2 (CT.exec .std (keyGenProg mlkem1024) σ₂).2 := by
  rcases mlkem1024_keygen_ct σ₁ σ₂ hlow with ⟨heq, -⟩ | hdv
  · exact Or.inl (emit_trace_layout hc hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ heq t depth)
  · exact Or.inr hdv

end WasmProof.MLKEM1024
