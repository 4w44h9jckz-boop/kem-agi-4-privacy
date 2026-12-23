import WasmProof.Prepared
import WasmProof.L.Kem

/-!
# Decapsulation with a prepared key in Wasm, through the second emitter (PLAN 16.5)

The theorems of `Prepared.lean` for the modules of the second emitter (`compileL`, which
`emit-wasm --locals` runs), with the same layout (`layout prog caps`), the same capacities and the
same hypotheses; the trace is `STL` in place of `ST`. In the namespaces `WasmProof.L.MLKEM`,
`WasmProof.L.MLKEM512`, `WasmProof.L.MLKEM768`, `WasmProof.L.MLKEM1024` and `WasmProof.L.XWing`:
`prepare_wasm_total` and `decapsPrepared_wasm_total` with the capacities of `emit-wasm`,
`prepare_wasm` and `decapsPrepared_wasm` for any capacities, `prepare_wasm_of_fits` and
`decapsPrepared_wasm_of_fits`, and `prepare_wasm_ct` and `decapsPrepared_wasm_ct`.

The proofs are those of `Prepared.lean` with the second emitter's theorems in place of the
first's (`wasmL_run`, `wasmL_run_total`, `wasmL_ct_related` in `L/Kem.lean`, `emitL_ct_layout` in
`L/Main.lean`, `decode_encodeL_size_layout` in `L/Roundtrip.lean`). What depends on the program and
the layout only comes from `Prepared.lean` and `Fits/`: the programs' sizes, the IR constant-time
theorems, the state the second program starts from (`decapsPreparedInputs`) and its output
(`decapsPrepared_output`), and the theorems that every store fits (`prepare_fits`,
`decapsPrepared_fits`). `enc_carryArrs` composes the two calls in memory here too, since the
second emitter's modules read and leave the block as the first's do.
-/

namespace WasmProof.L.MLKEM

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg preparePolicy decapsPreparedPolicy preparedArrs
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput carryArrs)
open WasmProof.MLKEM (decapsPreparedInputs prepare_size decapsPrepared_size prepare_ir_ct
  decapsPrepared_ir_ct decapsPrepared_output)

/-! ## Any capacities -/

/-- **ML-KEM preparation of a key in Wasm.** For `p` one of the three parameter sets and any
encapsulation key `ek`: `run(base)` returns with no values or traps at `unreachable`, returns when
the IR's run leaves each array within its capacity, and on return the block holds the IR's final
state, whose `MEA` is the matrix `Â` that decapsulation with the prepared key reads. -/
theorem prepare_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (prepareProg p) caps) (prepareProg p) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg p) caps) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (prepareProg p) caps) (prepareProg p)
            (progInputs [("ek", ek)])), mem',
           t ++ STL (layout (prepareProg p) caps) base (prepareProg p)
            (progInputs [("ek", ek)]))) ∧
      (fits (layout (prepareProg p) caps) (prepareProg p)
          (progInputs [("ek", ek)]) = true →
        Enc (layout (prepareProg p) caps) base
          (run (prepareProg p) (progInputs [("ek", ek)])) mem') ∧
      (Within (layout (prepareProg p) caps)
          (run (prepareProg p) (progInputs [("ek", ek)])) →
        fits (layout (prepareProg p) caps) (prepareProg p)
          (progInputs [("ek", ek)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (prepare_size p hp), F, mem', ho, hr, he, hw⟩

/-- **ML-KEM decapsulation with a prepared key in Wasm.** For `p` one of the three parameter sets,
on a block that holds `dk`, the encapsulation key inside it, the ciphertext `c` and the matrix
`prepareProg p` computed from that key (`decapsPreparedInputs`): `run(base)` returns with no values
or traps at `unreachable`, returns when the IR's run leaves each array within its capacity, and on
return the block holds FIPS 203's shared secret. -/
theorem decapsPrepared_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
    (dk c : Bytes) (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k
      (dk.extract (768 * p.k) (768 * p.k + 32)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsPreparedProg p) caps) base (decapsPreparedInputs p dk c) mem)
    (hm : base.toNat + (layout (decapsPreparedProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsPreparedProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p)
            (decapsPreparedInputs p dk c)), mem',
           t ++ STL (layout (decapsPreparedProg p) caps) base (decapsPreparedProg p)
            (decapsPreparedInputs p dk c))) ∧
      (fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p)
          (decapsPreparedInputs p dk c) = true →
        ∃ σ', Enc (layout (decapsPreparedProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) ∧
      (Within (layout (decapsPreparedProg p) caps)
          (run (decapsPreparedProg p) (decapsPreparedInputs p dk c)) →
        fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p)
          (decapsPreparedInputs p dk c) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (decapsPrepared_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, decapsPrepared_output p hp dk c hdk hct hd⟩, hw⟩

/-! ## Capacities under which every store fits -/

/-- `prepare_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem prepare_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (prepareProg p) caps) (prepareProg p) = .ok M)
    (hfit : ∀ σ, fits (layout (prepareProg p) caps) (prepareProg p) σ = true)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg p) caps) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (prepareProg p) caps) base (prepareProg p)
            (progInputs [("ek", ek)]))) ∧
      Enc (layout (prepareProg p) caps) base
        (run (prepareProg p) (progInputs [("ek", ek)])) mem' := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (prepare_size p hp), F, mem', ho, hr, he⟩

/-- `decapsPrepared_wasm_total` for any parameter set and any capacities `caps` under which every
store of every run fits (`hfit`). -/
theorem decapsPrepared_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
    (hfit : ∀ σ, fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) σ = true)
    (dk c : Bytes) (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsPreparedProg p) caps) base (decapsPreparedInputs p dk c) mem)
    (hm : base.toNat + (layout (decapsPreparedProg p) caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsPreparedProg p) caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsPreparedProg p) caps) base (decapsPreparedProg p)
            (decapsPreparedInputs p dk c))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (dk.extract (768 * p.k) (768 * p.k + 32)) →
        ∃ σ', Enc (layout (decapsPreparedProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc (decapsPrepared_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, decapsPrepared_output p hp dk c hdk hct hd⟩⟩


/-- **The two calls, one after the other.** For `p` one of the three parameter sets and any
capacities under which every store of every run fits: the preparation module, run on a block
that holds the encapsulation key inside `dk`, returns with memory `m₁'`; and the module of
decapsulation with a prepared key, run on a block that holds `dk`, that key and `c` with zeros
elsewhere, and in `MEA` the words `MEA` holds in `m₁'` (at the same capacity), returns, and when
the matrix is sampled within the programs' bound its block holds FIPS 203's shared secret. -/
theorem decapsPair_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {capsP capsD : List (Arr × Nat)} {MP MD : Module}
    (hcP : compileL (layout (prepareProg p) capsP) (prepareProg p) = .ok MP)
    (hcD : compileL (layout (decapsPreparedProg p) capsD) (decapsPreparedProg p) = .ok MD)
    (hfitP : ∀ σ, fits (layout (prepareProg p) capsP) (prepareProg p) σ = true)
    (hfitD : ∀ σ, fits (layout (decapsPreparedProg p) capsD) (decapsPreparedProg p) σ = true)
    (dk c : Bytes) (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    {τ : CT.State} (hτ : τ =
      (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)]))
    {b₁ b₂ : UInt32} {m₁ : Mem}
    (hE₁ : Enc (layout (prepareProg p) capsP) b₁
      (progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))]) m₁)
    (hm₁ : b₁.toNat + (layout (prepareProg p) capsP).size ≤ m₁.size) (h32₁ : m₁.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F₁ m₁', (∀ fuel, F₁ ≤ fuel →
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).1 = runResult true ∧
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).2.1 = m₁') ∧
      ∀ m₂ : Mem,
        (∀ (v : Var) (k : Nat), (layout (decapsPreparedProg p) capsD).slots[v]? = some k →
          m₂.read (b₂.toNat + 8 * k) 8 = τ.get v) →
        (∀ (a : Arr) (o c' : Nat), a ∉ preparedArrs →
          (layout (decapsPreparedProg p) capsD).arrs[a]? = some (o, c') →
          (τ.arr a).size ≤ c' ∧
            ∀ j, j < c' → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0) →
        (∀ (a : Arr) (o c' : Nat), a ∈ preparedArrs →
          (layout (decapsPreparedProg p) capsD).arrs[a]? = some (o, c') →
          ∃ o₁, (layout (prepareProg p) capsP).arrs[a]? = some (o₁, c') ∧
            ∀ j, j < c' →
              m₂.read (b₂.toNat + o + 8 * j) 8 = m₁'.read (b₁.toNat + o₁ + 8 * j) 8) →
        b₂.toNat + (layout (decapsPreparedProg p) capsD).size ≤ m₂.size →
        m₂.size ≤ 2 ^ 32 →
        ∃ F₂ m₂', (∀ fuel, F₂ ≤ fuel →
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).1 = runResult true ∧
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).2.1 = m₂') ∧
          (MatrixWithin (sampleBlocks + sampleFuel) p.k (dk.extract (768 * p.k) (768 * p.k + 32)) →
            ∃ σ', Enc (layout (decapsPreparedProg p) capsD) b₂ σ' m₂' ∧
              progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) := by
  subst hτ
  obtain ⟨-, F₁, m₁', -, hr₁, he₁⟩ := prepare_wasm_of_fits p hp hcP hfitP _ hE₁ hm₁ h32₁ t depth
  refine ⟨F₁, m₁', fun fuel hF => by rw [hr₁ fuel hF]; exact ⟨rfl, rfl⟩,
    fun m₂ hv ha hk hm₂ h32₂ => ?_⟩
  obtain ⟨-, F₂, m₂', -, hr₂, ho₂⟩ := decapsPrepared_wasm_of_fits p hp hcD hfitD dk c hdk hct
    (enc_carryArrs preparedArrs he₁ hv ha hk) hm₂ h32₂ t depth
  exact ⟨F₂, m₂', fun fuel hF => by rw [hr₂ fuel hF]; exact ⟨rfl, rfl⟩, ho₂⟩

/-! ## Constant time -/

/-- Two runs of the preparation module on blocks whose states agree on the public part
(`ek` and the public variables) give the same result and the same trace. -/
theorem prepare_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (prepareProg p) caps) (prepareProg p) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (preparePolicy p) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (prepareProg p) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (prepareProg p) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (prepareProg p) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (prepareProg p) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout (prepare_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the module of decapsulation with a prepared key on blocks whose states
agree on the public part (`ek`, `ct`, `MEA` and the public variables) give the same result and the
same trace. -/
theorem decapsPrepared_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq (decapsPreparedPolicy p) σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout (decapsPreparedProg p) caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout (decapsPreparedProg p) caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout (decapsPreparedProg p) caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout (decapsPreparedProg p) caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout (decapsPrepared_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t
    depth

end WasmProof.L.MLKEM

/-! ## ML-KEM-512 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem512_prepare.layout.json` and `mlkem512_decaps_prepared.layout.json`. -/

namespace WasmProof.L.MLKEM512

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM512 (capsP capsDP prepare_fits decapsPrepared_fits)

/-- **ML-KEM-512 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compileL (layout (prepareProg mlkem512) capsP) (prepareProg mlkem512) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem512) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem512) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem512) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (prepareProg mlkem512) capsP) base (prepareProg mlkem512)
            (progInputs [("ek", ek)]))) ∧
      Enc (layout (prepareProg mlkem512) capsP) base
        (run (prepareProg mlkem512) (progInputs [("ek", ek)])) mem' :=
  MLKEM.prepare_wasm_of_fits mlkem512 (Or.inl rfl) hc prepare_fits ek hE hm h32 t depth

/-- **ML-KEM-512 decapsulation with a prepared key in Wasm, on every input.** With the capacities
of `emit-wasm`, for every decapsulation key `dk` and ciphertext `c` of the right sizes, on a block
that holds them, the encapsulation key inside `dk`, and the matrix the preparation computed from
it, the bytes decode to the module, and with enough fuel `run(base)` returns (`runResult true`, no
values) and leaves the memory outside the block as it was. When the matrix is sampled within the
programs' bound (`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decapsPrepared_wasm_total {M : Module}
    (hc : compileL (layout (decapsPreparedProg mlkem512) capsDP)
      (decapsPreparedProg mlkem512) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem512.dkLen) (hct : c.size = mlkem512.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsPreparedProg mlkem512) capsDP) base
      (MLKEM.decapsPreparedInputs mlkem512 dk c) mem)
    (hm : base.toNat + (layout (decapsPreparedProg mlkem512) capsDP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsPreparedProg mlkem512) capsDP) base j →
        mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsPreparedProg mlkem512) capsDP) base (decapsPreparedProg mlkem512)
            (MLKEM.decapsPreparedInputs mlkem512 dk c))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k
          (dk.extract (768 * mlkem512.k) (768 * mlkem512.k + 32)) →
        ∃ σ', Enc (layout (decapsPreparedProg mlkem512) capsDP) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem512).decaps dk c) :=
  MLKEM.decapsPrepared_wasm_of_fits mlkem512 (Or.inl rfl) hc decapsPrepared_fits dk c hdk hct
    hE hm h32 t depth

/-- **ML-KEM-512's two calls, one after the other, on every input.** The theorem
`MLKEM.decapsPair_wasm_of_fits` with the capacities of `emit-wasm`. -/
theorem decapsPair_wasm_total {MP MD : Module}
    (hcP : compileL (layout (prepareProg mlkem512) capsP) (prepareProg mlkem512) = .ok MP)
    (hcD : compileL (layout (decapsPreparedProg mlkem512) capsDP)
      (decapsPreparedProg mlkem512) = .ok MD)
    (dk c : Bytes) (hdk : dk.size = mlkem512.dkLen) (hct : c.size = mlkem512.ctLen)
    {τ : CT.State} (hτ : τ =
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem512.k) (768 * mlkem512.k + 32)),
        ("ct", c)]))
    {b₁ b₂ : UInt32} {m₁ : Mem}
    (hE₁ : Enc (layout (prepareProg mlkem512) capsP) b₁
      (progInputs [("ek", dk.extract (384 * mlkem512.k) (768 * mlkem512.k + 32))]) m₁)
    (hm₁ : b₁.toNat + (layout (prepareProg mlkem512) capsP).size ≤ m₁.size)
    (h32₁ : m₁.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F₁ m₁', (∀ fuel, F₁ ≤ fuel →
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).1 = runResult true ∧
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).2.1 = m₁') ∧
      ∀ m₂ : Mem,
        (∀ (v : Var) (k : Nat), (layout (decapsPreparedProg mlkem512) capsDP).slots[v]? = some k →
          m₂.read (b₂.toNat + 8 * k) 8 = τ.get v) →
        (∀ (a : Arr) (o c' : Nat), a ∉ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem512) capsDP).arrs[a]? = some (o, c') →
          (τ.arr a).size ≤ c' ∧
            ∀ j, j < c' → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0) →
        (∀ (a : Arr) (o c' : Nat), a ∈ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem512) capsDP).arrs[a]? = some (o, c') →
          ∃ o₁, (layout (prepareProg mlkem512) capsP).arrs[a]? = some (o₁, c') ∧
            ∀ j, j < c' →
              m₂.read (b₂.toNat + o + 8 * j) 8 = m₁'.read (b₁.toNat + o₁ + 8 * j) 8) →
        b₂.toNat + (layout (decapsPreparedProg mlkem512) capsDP).size ≤ m₂.size →
        m₂.size ≤ 2 ^ 32 →
        ∃ F₂ m₂', (∀ fuel, F₂ ≤ fuel →
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).1 = runResult true ∧
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).2.1 = m₂') ∧
          (MatrixWithin (sampleBlocks + sampleFuel) mlkem512.k
              (dk.extract (768 * mlkem512.k) (768 * mlkem512.k + 32)) →
            ∃ σ', Enc (layout (decapsPreparedProg mlkem512) capsDP) b₂ σ' m₂' ∧
              progOutput σ' "ss" 32 = (MLKEM.det mlkem512).decaps dk c) :=
  MLKEM.decapsPair_wasm_of_fits mlkem512 (Or.inl rfl) hcP hcD prepare_fits decapsPrepared_fits
    dk c hdk hct
    hτ hE₁ hm₁ h32₁ t depth

end WasmProof.L.MLKEM512

/-! ## ML-KEM-768 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem768_prepare.layout.json` and `mlkem768_decaps_prepared.layout.json`. -/

namespace WasmProof.L.MLKEM768

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM768 (capsP capsDP prepare_fits decapsPrepared_fits)

/-- **ML-KEM-768 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compileL (layout (prepareProg mlkem768) capsP) (prepareProg mlkem768) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem768) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem768) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem768) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (prepareProg mlkem768) capsP) base (prepareProg mlkem768)
            (progInputs [("ek", ek)]))) ∧
      Enc (layout (prepareProg mlkem768) capsP) base
        (run (prepareProg mlkem768) (progInputs [("ek", ek)])) mem' :=
  MLKEM.prepare_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc prepare_fits ek hE hm h32 t depth

/-- **ML-KEM-768 decapsulation with a prepared key in Wasm, on every input.** With the capacities
of `emit-wasm`, for every decapsulation key `dk` and ciphertext `c` of the right sizes, on a block
that holds them, the encapsulation key inside `dk`, and the matrix the preparation computed from
it, the bytes decode to the module, and with enough fuel `run(base)` returns (`runResult true`, no
values) and leaves the memory outside the block as it was. When the matrix is sampled within the
programs' bound (`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decapsPrepared_wasm_total {M : Module}
    (hc : compileL (layout (decapsPreparedProg mlkem768) capsDP)
      (decapsPreparedProg mlkem768) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem768.dkLen) (hct : c.size = mlkem768.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsPreparedProg mlkem768) capsDP) base
      (MLKEM.decapsPreparedInputs mlkem768 dk c) mem)
    (hm : base.toNat + (layout (decapsPreparedProg mlkem768) capsDP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsPreparedProg mlkem768) capsDP) base j →
        mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsPreparedProg mlkem768) capsDP) base (decapsPreparedProg mlkem768)
            (MLKEM.decapsPreparedInputs mlkem768 dk c))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k
          (dk.extract (768 * mlkem768.k) (768 * mlkem768.k + 32)) →
        ∃ σ', Enc (layout (decapsPreparedProg mlkem768) capsDP) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem768).decaps dk c) :=
  MLKEM.decapsPrepared_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hc decapsPrepared_fits
    dk c hdk hct
    hE hm h32 t depth

/-- **ML-KEM-768's two calls, one after the other, on every input.** The theorem
`MLKEM.decapsPair_wasm_of_fits` with the capacities of `emit-wasm`. -/
theorem decapsPair_wasm_total {MP MD : Module}
    (hcP : compileL (layout (prepareProg mlkem768) capsP) (prepareProg mlkem768) = .ok MP)
    (hcD : compileL (layout (decapsPreparedProg mlkem768) capsDP)
      (decapsPreparedProg mlkem768) = .ok MD)
    (dk c : Bytes) (hdk : dk.size = mlkem768.dkLen) (hct : c.size = mlkem768.ctLen)
    {τ : CT.State} (hτ : τ =
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem768.k) (768 * mlkem768.k + 32)),
        ("ct", c)]))
    {b₁ b₂ : UInt32} {m₁ : Mem}
    (hE₁ : Enc (layout (prepareProg mlkem768) capsP) b₁
      (progInputs [("ek", dk.extract (384 * mlkem768.k) (768 * mlkem768.k + 32))]) m₁)
    (hm₁ : b₁.toNat + (layout (prepareProg mlkem768) capsP).size ≤ m₁.size)
    (h32₁ : m₁.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F₁ m₁', (∀ fuel, F₁ ≤ fuel →
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).1 = runResult true ∧
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).2.1 = m₁') ∧
      ∀ m₂ : Mem,
        (∀ (v : Var) (k : Nat), (layout (decapsPreparedProg mlkem768) capsDP).slots[v]? = some k →
          m₂.read (b₂.toNat + 8 * k) 8 = τ.get v) →
        (∀ (a : Arr) (o c' : Nat), a ∉ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem768) capsDP).arrs[a]? = some (o, c') →
          (τ.arr a).size ≤ c' ∧
            ∀ j, j < c' → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0) →
        (∀ (a : Arr) (o c' : Nat), a ∈ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem768) capsDP).arrs[a]? = some (o, c') →
          ∃ o₁, (layout (prepareProg mlkem768) capsP).arrs[a]? = some (o₁, c') ∧
            ∀ j, j < c' →
              m₂.read (b₂.toNat + o + 8 * j) 8 = m₁'.read (b₁.toNat + o₁ + 8 * j) 8) →
        b₂.toNat + (layout (decapsPreparedProg mlkem768) capsDP).size ≤ m₂.size →
        m₂.size ≤ 2 ^ 32 →
        ∃ F₂ m₂', (∀ fuel, F₂ ≤ fuel →
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).1 = runResult true ∧
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).2.1 = m₂') ∧
          (MatrixWithin (sampleBlocks + sampleFuel) mlkem768.k
              (dk.extract (768 * mlkem768.k) (768 * mlkem768.k + 32)) →
            ∃ σ', Enc (layout (decapsPreparedProg mlkem768) capsDP) b₂ σ' m₂' ∧
              progOutput σ' "ss" 32 = (MLKEM.det mlkem768).decaps dk c) :=
  MLKEM.decapsPair_wasm_of_fits mlkem768 (Or.inr (Or.inl rfl)) hcP hcD prepare_fits
    decapsPrepared_fits dk c hdk hct
    hτ hE₁ hm₁ h32₁ t depth

end WasmProof.L.MLKEM768

/-! ## ML-KEM-1024 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem1024_prepare.layout.json` and `mlkem1024_decaps_prepared.layout.json`. -/

namespace WasmProof.L.MLKEM1024

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)
open WasmProof.MLKEM1024 (capsP capsDP prepare_fits decapsPrepared_fits)

/-- **ML-KEM-1024 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compileL (layout (prepareProg mlkem1024) capsP) (prepareProg mlkem1024) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem1024) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem1024) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem1024) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (prepareProg mlkem1024) capsP) base (prepareProg mlkem1024)
            (progInputs [("ek", ek)]))) ∧
      Enc (layout (prepareProg mlkem1024) capsP) base
        (run (prepareProg mlkem1024) (progInputs [("ek", ek)])) mem' :=
  MLKEM.prepare_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hc prepare_fits ek hE hm h32 t depth

/-- **ML-KEM-1024 decapsulation with a prepared key in Wasm, on every input.** With the capacities
of `emit-wasm`, for every decapsulation key `dk` and ciphertext `c` of the right sizes, on a block
that holds them, the encapsulation key inside `dk`, and the matrix the preparation computed from
it, the bytes decode to the module, and with enough fuel `run(base)` returns (`runResult true`, no
values) and leaves the memory outside the block as it was. When the matrix is sampled within the
programs' bound (`MatrixWithin`), the block then holds FIPS 203's shared secret. -/
theorem decapsPrepared_wasm_total {M : Module}
    (hc : compileL (layout (decapsPreparedProg mlkem1024) capsDP)
      (decapsPreparedProg mlkem1024) = .ok M)
    (dk c : Bytes) (hdk : dk.size = mlkem1024.dkLen) (hct : c.size = mlkem1024.ctLen)
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout (decapsPreparedProg mlkem1024) capsDP) base
      (MLKEM.decapsPreparedInputs mlkem1024 dk c) mem)
    (hm : base.toNat + (layout (decapsPreparedProg mlkem1024) capsDP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (decapsPreparedProg mlkem1024) capsDP) base j →
        mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout (decapsPreparedProg mlkem1024) capsDP) base
            (decapsPreparedProg mlkem1024)
            (MLKEM.decapsPreparedInputs mlkem1024 dk c))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
          (dk.extract (768 * mlkem1024.k) (768 * mlkem1024.k + 32)) →
        ∃ σ', Enc (layout (decapsPreparedProg mlkem1024) capsDP) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det mlkem1024).decaps dk c) :=
  MLKEM.decapsPrepared_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hc decapsPrepared_fits
    dk c hdk hct
    hE hm h32 t depth

/-- **ML-KEM-1024's two calls, one after the other, on every input.** The theorem
`MLKEM.decapsPair_wasm_of_fits` with the capacities of `emit-wasm`. -/
theorem decapsPair_wasm_total {MP MD : Module}
    (hcP : compileL (layout (prepareProg mlkem1024) capsP) (prepareProg mlkem1024) = .ok MP)
    (hcD : compileL (layout (decapsPreparedProg mlkem1024) capsDP)
      (decapsPreparedProg mlkem1024) = .ok MD)
    (dk c : Bytes) (hdk : dk.size = mlkem1024.dkLen) (hct : c.size = mlkem1024.ctLen)
    {τ : CT.State} (hτ : τ =
      (progInputs [("dk", dk), ("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32)),
        ("ct", c)]))
    {b₁ b₂ : UInt32} {m₁ : Mem}
    (hE₁ : Enc (layout (prepareProg mlkem1024) capsP) b₁
      (progInputs [("ek", dk.extract (384 * mlkem1024.k) (768 * mlkem1024.k + 32))]) m₁)
    (hm₁ : b₁.toNat + (layout (prepareProg mlkem1024) capsP).size ≤ m₁.size)
    (h32₁ : m₁.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F₁ m₁', (∀ fuel, F₁ ≤ fuel →
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).1 = runResult true ∧
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).2.1 = m₁') ∧
      ∀ m₂ : Mem,
        (∀ (v : Var) (k : Nat), (layout (decapsPreparedProg mlkem1024) capsDP).slots[v]? = some k →
          m₂.read (b₂.toNat + 8 * k) 8 = τ.get v) →
        (∀ (a : Arr) (o c' : Nat), a ∉ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem1024) capsDP).arrs[a]? = some (o, c') →
          (τ.arr a).size ≤ c' ∧
            ∀ j, j < c' → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0) →
        (∀ (a : Arr) (o c' : Nat), a ∈ KemImpl.MLKEM.preparedArrs →
          (layout (decapsPreparedProg mlkem1024) capsDP).arrs[a]? = some (o, c') →
          ∃ o₁, (layout (prepareProg mlkem1024) capsP).arrs[a]? = some (o₁, c') ∧
            ∀ j, j < c' →
              m₂.read (b₂.toNat + o + 8 * j) 8 = m₁'.read (b₁.toNat + o₁ + 8 * j) 8) →
        b₂.toNat + (layout (decapsPreparedProg mlkem1024) capsDP).size ≤ m₂.size →
        m₂.size ≤ 2 ^ 32 →
        ∃ F₂ m₂', (∀ fuel, F₂ ≤ fuel →
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).1 = runResult true ∧
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).2.1 = m₂') ∧
          (MatrixWithin (sampleBlocks + sampleFuel) mlkem1024.k
              (dk.extract (768 * mlkem1024.k) (768 * mlkem1024.k + 32)) →
            ∃ σ', Enc (layout (decapsPreparedProg mlkem1024) capsDP) b₂ σ' m₂' ∧
              progOutput σ' "ss" 32 = (MLKEM.det mlkem1024).decaps dk c) :=
  MLKEM.decapsPair_wasm_of_fits mlkem1024 (Or.inr (Or.inr rfl)) hcP hcD prepare_fits
    decapsPrepared_fits dk c hdk hct
    hτ hE₁ hm₁ h32₁ t depth

end WasmProof.L.MLKEM1024

/-! ## X-Wing -/

namespace WasmProof.L.XWing

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.XWing (prepareProg decapsPreparedProg preparePolicy decapsPreparedPolicy preparedArrs)
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput carryArrs)
open WasmProof.XWing (capsP capsDP prepare_fits decapsPrepared_fits decapsPreparedInputs
  prepare_size decapsPrepared_size decapsPrepared_output)

/-! ### Any capacities -/

/-- **X-Wing preparation of a key in Wasm.** For any seed `sk`: `run(base)` returns with no values
or traps at `unreachable`, returns when the IR's run leaves each array within its capacity, and on
return the block holds the IR's final state, whose arrays of `preparedArrs` are the prepared key. -/
theorem prepare_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout prepareProg caps) prepareProg = .ok M)
    (sk : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout prepareProg caps) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout prepareProg caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout prepareProg caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout prepareProg caps) prepareProg
            (progInputs [("sk", sk)])), mem',
           t ++ STL (layout prepareProg caps) base prepareProg
            (progInputs [("sk", sk)]))) ∧
      (fits (layout prepareProg caps) prepareProg
          (progInputs [("sk", sk)]) = true →
        Enc (layout prepareProg caps) base
          (run prepareProg (progInputs [("sk", sk)])) mem') ∧
      (Within (layout prepareProg caps)
          (run prepareProg (progInputs [("sk", sk)])) →
        fits (layout prepareProg caps) prepareProg
          (progInputs [("sk", sk)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc prepare_size, F, mem', ho, hr, he, hw⟩

/-- **X-Wing decapsulation with a prepared key in Wasm.** On a block that holds the ciphertext
`ct` and the key `prepareProg` computed from the seed `sk` (`decapsPreparedInputs`): `run(base)`
returns with no values or traps at `unreachable`, returns when the IR's run leaves each array
within its capacity, and on return the block holds draft-06's shared secret. -/
theorem decapsPrepared_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout decapsPreparedProg caps) decapsPreparedProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) 3
      (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)))
    {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsPreparedProg caps) base (decapsPreparedInputs sk ct) mem)
    (hm : base.toNat + (layout decapsPreparedProg caps).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsPreparedProg caps) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult (fits (layout decapsPreparedProg caps) decapsPreparedProg
            (decapsPreparedInputs sk ct)), mem',
           t ++ STL (layout decapsPreparedProg caps) base decapsPreparedProg
            (decapsPreparedInputs sk ct))) ∧
      (fits (layout decapsPreparedProg caps) decapsPreparedProg
          (decapsPreparedInputs sk ct) = true →
        ∃ σ', Enc (layout decapsPreparedProg caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) ∧
      (Within (layout decapsPreparedProg caps)
          (run decapsPreparedProg (decapsPreparedInputs sk ct)) →
        fits (layout decapsPreparedProg caps) decapsPreparedProg
          (decapsPreparedInputs sk ct) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasmL_run hc hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc decapsPrepared_size, F, mem', ho, hr,
    fun h => ⟨_, he h, decapsPrepared_output sk ct hs hct hd⟩, hw⟩

/-! ### The capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`xwing_prepare.layout.json` and `xwing_decaps_prepared.layout.json`, and `prepare_chain` and
`decapsPrepared_chain` there are the analysis passing on each program, in pieces. -/

/-- **X-Wing preparation of a key in Wasm, on every input.** With the capacities of `emit-wasm`,
for every seed `sk` that fits its array, the bytes decode to the module, and with enough fuel
`run(base)` returns (`runResult true`, no values), leaves the memory outside the block as it was,
and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compileL (layout prepareProg capsP) prepareProg = .ok M)
    (sk : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout prepareProg capsP) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout prepareProg capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout prepareProg capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout prepareProg capsP) base prepareProg
            (progInputs [("sk", sk)]))) ∧
      Enc (layout prepareProg capsP) base
        (run prepareProg (progInputs [("sk", sk)])) mem' := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc prepare_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc prepare_size, F, mem', ho, hr, he⟩

/-- **X-Wing decapsulation with a prepared key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every 32-byte seed `sk` and 1120-byte ciphertext `ct`, on a block that holds `ct`
and the key the preparation computed from `sk`, the bytes decode to the module, and with enough
fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the block as
it was. When the ML-KEM-768 matrix is sampled within the programs' bound (`MatrixWithin`), the
block then holds draft-06's shared secret. -/
theorem decapsPrepared_wasm_total {M : Module}
    (hc : compileL (layout decapsPreparedProg capsDP) decapsPreparedProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120) {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsPreparedProg capsDP) base (decapsPreparedInputs sk ct) mem)
    (hm : base.toNat + (layout decapsPreparedProg capsDP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsPreparedProg capsDP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ STL (layout decapsPreparedProg capsDP) base decapsPreparedProg
            (decapsPreparedInputs sk ct))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
        (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout decapsPreparedProg capsDP) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasmL_run_total hc decapsPrepared_fits hE hm h32 t depth
  exact ⟨decode_encodeL_size_layout hc decapsPrepared_size, F, mem', ho, hr,
    fun hd => ⟨_, he, decapsPrepared_output sk ct hs hct hd⟩⟩

/-- **X-Wing's two calls, one after the other, on every input.** With the capacities of
`emit-wasm`: the preparation module, run on a block that holds the seed `sk`, returns with
memory `m₁'`; and the module of decapsulation with a prepared key, run on a block that holds
`ct` with zeros elsewhere, and in each array of `preparedArrs` the words that array holds in
`m₁'` (at the same capacity), returns, and when the ML-KEM-768 matrix is sampled within the
programs' bound its block holds draft-06's shared secret. -/
theorem decapsPair_wasm_total {MP MD : Module}
    (hcP : compileL (layout prepareProg capsP) prepareProg = .ok MP)
    (hcD : compileL (layout decapsPreparedProg capsDP) decapsPreparedProg = .ok MD)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120)
    {τ : CT.State} (hτ : τ = (progInputs [("ct", ct)]))
    {b₁ b₂ : UInt32} {m₁ : Mem}
    (hE₁ : Enc (layout prepareProg capsP) b₁ (progInputs [("sk", sk)]) m₁)
    (hm₁ : b₁.toNat + (layout prepareProg capsP).size ≤ m₁.size) (h32₁ : m₁.size ≤ 2 ^ 32)
    (t : List Event) (depth : Nat) :
    ∃ F₁ m₁', (∀ fuel, F₁ ≤ fuel →
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).1 = runResult true ∧
        (invoke MP.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₁] m₁ t).2.1 = m₁') ∧
      ∀ m₂ : Mem,
        (∀ (v : Var) (k : Nat), (layout decapsPreparedProg capsDP).slots[v]? = some k →
          m₂.read (b₂.toNat + 8 * k) 8 = τ.get v) →
        (∀ (a : Arr) (o c' : Nat), a ∉ preparedArrs →
          (layout decapsPreparedProg capsDP).arrs[a]? = some (o, c') →
          (τ.arr a).size ≤ c' ∧
            ∀ j, j < c' → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0) →
        (∀ (a : Arr) (o c' : Nat), a ∈ preparedArrs →
          (layout decapsPreparedProg capsDP).arrs[a]? = some (o, c') →
          ∃ o₁, (layout prepareProg capsP).arrs[a]? = some (o₁, c') ∧
            ∀ j, j < c' →
              m₂.read (b₂.toNat + o + 8 * j) 8 = m₁'.read (b₁.toNat + o₁ + 8 * j) 8) →
        b₂.toNat + (layout decapsPreparedProg capsDP).size ≤ m₂.size →
        m₂.size ≤ 2 ^ 32 →
        ∃ F₂ m₂', (∀ fuel, F₂ ≤ fuel →
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).1 = runResult true ∧
            (invoke MD.inst Trace.snoc fuel (depth + 1) 0 [.i32 b₂] m₂ t).2.1 = m₂') ∧
          (MatrixWithin (sampleBlocks + sampleFuel) 3
            (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
            ∃ σ', Enc (layout decapsPreparedProg capsDP) b₂ σ' m₂' ∧
              progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) := by
  subst hτ
  obtain ⟨-, F₁, m₁', -, hr₁, he₁⟩ := prepare_wasm_total hcP sk hE₁ hm₁ h32₁ t depth
  refine ⟨F₁, m₁', fun fuel hF => by rw [hr₁ fuel hF]; exact ⟨rfl, rfl⟩,
    fun m₂ hv ha hk hm₂ h32₂ => ?_⟩
  obtain ⟨-, F₂, m₂', -, hr₂, ho₂⟩ := decapsPrepared_wasm_total hcD sk ct hs hct
    (enc_carryArrs preparedArrs he₁ hv ha hk) hm₂ h32₂ t depth
  exact ⟨F₂, m₂', fun fuel hF => by rw [hr₂ fuel hF]; exact ⟨rfl, rfl⟩, ho₂⟩

/-! ### Constant time -/

/-- Two runs of the preparation module on blocks whose states agree on the public part give
the same result and the same trace, unless the IR's traces differ at a `declassify`
(`Diverge`), which `xwing_prepare_ct` allows. -/
theorem prepare_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout prepareProg caps) prepareProg = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq preparePolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout prepareProg caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout prepareProg caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout prepareProg caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout prepareProg caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    (∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2) ∨
    Diverge (CT.exec .std prepareProg σ₁).2 (CT.exec .std prepareProg σ₂).2 :=
  wasmL_ct_related KemImpl.XWing.xwing_prepare_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the module of decapsulation with a prepared key on blocks whose states
agree on the public part (`ct`, its copies and the public variables) give the same result and the
same trace. -/
theorem decapsPrepared_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout decapsPreparedProg caps) decapsPreparedProg = .ok M)
    {σ₁ σ₂ : CT.State} (hlow : LowEq decapsPreparedPolicy σ₁ σ₂) {base : UInt32}
    {mem₁ mem₂ : Mem}
    (hE₁ : Enc (layout decapsPreparedProg caps) base σ₁ mem₁)
    (hm₁ : base.toNat + (layout decapsPreparedProg caps).size ≤ mem₁.size)
    (h32₁ : mem₁.size ≤ 2 ^ 32)
    (hE₂ : Enc (layout decapsPreparedProg caps) base σ₂ mem₂)
    (hm₂ : base.toNat + (layout decapsPreparedProg caps).size ≤ mem₂.size)
    (h32₂ : mem₂.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    ∃ F, ∀ fuel, F ≤ fuel →
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).1 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).1 ∧
      (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₁ t).2.2 =
        (invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem₂ t).2.2 :=
  emitL_ct_layout KemImpl.XWing.xwing_decaps_prepared_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t
    depth

end WasmProof.L.XWing
