import WasmProof.Kem
import WasmProof.Fits.MLKEM512Prepare
import WasmProof.Fits.MLKEM512DecapsPrepared
import WasmProof.Fits.MLKEM768Prepare
import WasmProof.Fits.MLKEM768DecapsPrepared
import WasmProof.Fits.MLKEM1024Prepare
import WasmProof.Fits.MLKEM1024DecapsPrepared
import WasmProof.Fits.XWingPrepare
import WasmProof.Fits.XWingDecapsPrepared
import KemImpl.Correct.Prepared

/-!
# Decapsulation with a prepared key in Wasm (PLAN 16.5)

PLAN 16.1 splits the receiver's work in two programs for ML-KEM-512, -768 and -1024 and for
X-Wing (`KemImpl/MLKEMPrepared.lean`, `KemImpl/XWingPrepared.lean`): `prepareProg` runs once per
key (for ML-KEM it samples the matrix `Â` from the encapsulation key into `MEA`; for X-Wing it also
expands the seed into the ML-KEM-768 and X25519 key pairs), and `decapsPreparedProg` decapsulates
from what the preparation left. `progMLKEMPrepared` and `progXWingPrepared`
(`KemImpl/Correct/Prepared.lean`) run the two one after the other, carrying the arrays of
`preparedArrs` from the first run's final state into the second's initial state (`carryArrs`),
and `mlkem_prepared_refines` and `xwing_prepared_refines` say that this composition refines
FIPS 203's and draft-06's decapsulation.

This file joins those theorems with the emitter's, for the layout `emit-wasm` uses
(`layout prog caps`), as `MLKEM.lean` and `XWing.lean` do for the other programs. In the
namespaces `WasmProof.MLKEM` (for every parameter set `p`), `WasmProof.MLKEM512`,
`WasmProof.MLKEM768`, `WasmProof.MLKEM1024` and `WasmProof.XWing`:

- `prepare_wasm_total`: with the capacities `emit-wasm` gives the arrays (`capsP`), the module's
  bytes decode to it, and with enough fuel `run(base)` returns with no values, leaves the memory
  outside the block as it was, and leaves in the block the IR's final state from the input key.
- `decapsPrepared_wasm_total`: with the capacities `emit-wasm` gives the arrays (`capsDP`), on a
  block that holds the state `progMLKEMPrepared` or `progXWingPrepared` starts the second program
  from (`decapsPreparedInputs`: the inputs, and the arrays of `preparedArrs` as the preparation
  left them), the bytes decode to the module and `run(base)` returns; when each entry of the
  matrix is sampled within the programs' bound (`MatrixWithin`), the block then holds a state
  whose shared secret is FIPS 203's or draft-06's (`decapsPrepared_output`, from
  `mlkem_prepared_refines` and `xwing_prepared_refines`).
- `prepare_wasm`, `decapsPrepared_wasm`: the same for any capacities, where `run(base)` returns or
  traps at `unreachable`, and returns when the IR's run leaves each array within its capacity
  (`Within`); `prepare_wasm_of_fits` and `decapsPrepared_wasm_of_fits` for any capacities under
  which every store fits.
- `prepare_wasm_ct`, `decapsPrepared_wasm_ct`: two runs on blocks whose states agree on the public
  part of the prepared policies (`preparePolicy`, `decapsPreparedPolicy`) give the same result and
  the same trace; for X-Wing's preparation, unless the IR traces differ at a `declassify`
  (`Diverge`), as `xwing_prepare_ct` allows.

The two calls compose in memory through `enc_carryArrs`: a block that holds the second program's
inputs, zeros in its other arrays, and in each array of `preparedArrs` the words the first
module's block holds after its run, at the same capacity, holds `decapsPreparedInputs`.
`decapsPair_wasm_total` states the two calls together: the first module returns, and the second,
on a block filled that way, returns with the shared secret. Each array of `preparedArrs` has the
same capacity in the two layouts `emit-wasm` writes (`prepared_caps`), so such a block exists.

The modules return on every input because every store of every run lands below its array's
capacity (`prepare_fits`, `decapsPrepared_fits`, from `WasmProof/Fits/`). For decapsulation with
a prepared key this holds from every state, so the module returns whatever the prepared arrays
hold; its outputs are proved for the arrays the preparation computes. X-Wing's programs are
checked in pieces (`WasmProof/BoundSplit.lean`), as its other programs are. The bytes decode to
the modules because each program has fewer than 200000 nodes (`prepare_size`,
`decapsPrepared_size`).
-/

namespace WasmProof

open Wasm WasmEmit CT

/-- `carryArrs` changes no variable. -/
theorem get_carryArrs (keep : List Arr) (σ : CT.State) (x : Var) :
    ∀ τ, (KemImpl.Correct.carryArrs keep σ τ).get x = τ.get x := by
  induction keep with
  | nil => intro τ; rfl
  | cons a l ih => intro τ; exact ih (τ.setArr a (σ.arr a))

/-- Carrying arrays from one block to another. If the block at `b₁` in `m₁` holds `σ` (layout
`L₁`), and the block at `b₂` in `m₂` (layout `L₂`) holds `τ`'s variables, `τ`'s arrays other than
those of `keep`, and for each array of `keep` the words of the same array in the first block, at
the same capacity, then the second block holds `carryArrs keep σ τ`. -/
theorem enc_carryArrs {L₁ L₂ : Layout} {b₁ b₂ : UInt32} {σ τ : CT.State} {m₁ m₂ : Mem}
    (keep : List Arr) (h₁ : Enc L₁ b₁ σ m₁)
    (hv : ∀ (v : Var) (k : Nat), L₂.slots[v]? = some k → m₂.read (b₂.toNat + 8 * k) 8 = τ.get v)
    (ha : ∀ (a : Arr) (o c : Nat), a ∉ keep → L₂.arrs[a]? = some (o, c) →
      (τ.arr a).size ≤ c ∧ ∀ j, j < c → m₂.read (b₂.toNat + o + 8 * j) 8 = (τ.arr a).getD j 0)
    (hk : ∀ (a : Arr) (o c : Nat), a ∈ keep → L₂.arrs[a]? = some (o, c) →
      ∃ o₁, L₁.arrs[a]? = some (o₁, c) ∧
        ∀ j, j < c → m₂.read (b₂.toNat + o + 8 * j) 8 = m₁.read (b₁.toNat + o₁ + 8 * j) 8) :
    Enc L₂ b₂ (KemImpl.Correct.carryArrs keep σ τ) m₂ := by
  refine ⟨fun v k hs => by rw [get_carryArrs]; exact hv v k hs, fun a o c hac => ?_⟩
  rw [KemImpl.Correct.arr_carryArrs]
  by_cases h : a ∈ keep
  · rw [ite_eq_left h]
    obtain ⟨o₁, h1, hj⟩ := hk a o c h hac
    obtain ⟨hs, hw⟩ := h₁.2 a o₁ c h1
    exact ⟨hs, fun j hj' => (hj j hj').trans (hw j hj')⟩
  · rw [ite_eq_right h]
    exact ha a o c h hac

/-- The fold of `EmitC.dedup` keeps every name it is given, and every name it has already kept,
as long as each name of its set is in its array. -/
theorem mem_dedup_foldl (l : List String) : ∀ (acc : Std.HashSet String × Array String),
    (∀ y, y ∈ acc.1 → y ∈ acc.2) → ∀ x, x ∈ l ∨ x ∈ acc.2 →
      x ∈ (l.foldl (fun (seen : Std.HashSet String × Array String) x =>
        if seen.1.contains x then seen else (seen.1.insert x, seen.2.push x)) acc).2 := by
  induction l with
  | nil => intro acc _ x hx; simpa using hx
  | cons a l ih =>
    intro acc hinv x hx
    simp only [List.foldl_cons]
    by_cases hc : acc.1.contains a = true
    · simp only [hc, ↓reduceIte]
      refine ih acc hinv x ?_
      rcases hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (hinv _ (Std.HashSet.mem_iff_contains.mpr hc))
        · exact Or.inl h
      · exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ih _ (fun y hy => ?_) x ?_
      · rcases Std.HashSet.mem_insert.mp hy with h | h
        · simp only [beq_iff_eq] at h; subst h; exact Array.mem_push_self
        · exact Array.mem_push_of_mem _ (hinv y h)
      · rcases hx with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr Array.mem_push_self
          · exact Or.inl h
        · exact Or.inr (Array.mem_push_of_mem _ h)

/-- `EmitC.dedup` keeps every name. -/
theorem mem_dedup {l : List String} {x : String} (h : x ∈ l) : x ∈ EmitC.dedup l := by
  unfold EmitC.dedup
  rw [Array.mem_toList_iff]
  exact mem_dedup_foldl l ({}, #[]) (fun y hy => by simp at hy) x (Or.inl h)

/-- A key of `l` is in the map built by inserting the pairs of `l`. -/
theorem foldl_insert_isSome {K V : Type} [BEq K] [Hashable K] [LawfulBEq K]
    [LawfulHashable K] (f : Std.HashMap K V → K × V → Std.HashMap K V)
    (hf : ∀ m x, f m x = m.insert x.1 x.2) (k : K) :
    ∀ (l : List (K × V)) (m0 : Std.HashMap K V),
      (∃ v, (k, v) ∈ l) ∨ m0[k]?.isSome → (l.foldl f m0)[k]?.isSome
  | [], _, h => by simpa using h
  | x :: l, m0, h => by
    apply foldl_insert_isSome f hf k l
    rcases h with ⟨v, hv⟩ | h
    · rcases List.mem_cons.mp hv with rfl | hv
      · right; rw [hf, Std.HashMap.getElem?_insert_self]; rfl
      · exact Or.inl ⟨v, hv⟩
    · right
      rw [hf, Std.HashMap.getElem?_insert]
      split
      · rfl
      · exact h

/-- Every name passed to the fold that builds a layout's list of arrays is in that list. -/
theorem names_foldl (cap : Arr → Nat) : ∀ (ns : List Arr) (acc : List (Arr × Nat × Nat) × Nat)
    (a : Arr), a ∈ ns ∨ (∃ v, (a, v) ∈ acc.1) →
    ∃ v, (a, v) ∈ (ns.foldl (fun (acc : List (Arr × Nat × Nat) × Nat) a =>
        (acc.1 ++ [(a, acc.2, cap a)], acc.2 + 8 * cap a)) acc).1
  | [], _, _, h => by simpa using h
  | b :: ns, acc, a, h => by
    apply names_foldl cap ns
    rcases h with h | ⟨v, hv⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _)⟩
      · exact Or.inl h
    · exact Or.inr ⟨v, List.mem_append_left _ hv⟩

/-- An array named in `caps` has a place in `layout s caps`, at capacity `capOf caps`. -/
theorem layout_arr_of_caps (s : Stmt) (caps : List (Arr × Nat)) (a : Arr)
    (h : a ∈ caps.map (·.1)) : ∃ o, (layout s caps).arrs[a]? = some (o, Bound.capOf caps a) := by
  have hs : ((layout s caps).arrs[a]?).isSome := by
    unfold layout
    simp only
    apply foldl_insert_isSome _ (fun _ _ => rfl)
    left
    obtain ⟨v, hv⟩ := names_foldl (Bound.capOf caps) _ ([], _) a
      (Or.inl (mem_dedup (List.mem_append_left _ h)))
    exact ⟨v, hv⟩
  obtain ⟨⟨o, c⟩, hoc⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨o, by rw [hoc, Bound.layout_cap s caps a o c hoc]⟩

end WasmProof

/-! ## ML-KEM, any parameter set -/

namespace WasmProof.MLKEM

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg preparePolicy decapsPreparedPolicy preparedArrs
  sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput carryArrs)

/-! ## The programs' sizes, constant-time theorems and outputs, for each parameter set -/

theorem prepare_size (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    sizeS (prepareProg p) < 200000 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem decapsPrepared_size (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    sizeS (decapsPreparedProg p) < 200000 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem prepare_ir_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ConstantTime .std (preparePolicy p) (prepareProg p) := by
  rcases hp with rfl | rfl | rfl
  · exact KemImpl.MLKEM.mlkem512_prepare_ct
  · exact KemImpl.MLKEM.mlkem768_prepare_ct
  · exact KemImpl.MLKEM.mlkem1024_prepare_ct

theorem decapsPrepared_ir_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) :
    ConstantTime .std (decapsPreparedPolicy p) (decapsPreparedProg p) := by
  rcases hp with rfl | rfl | rfl
  · exact KemImpl.MLKEM.mlkem512_decaps_prepared_ct
  · exact KemImpl.MLKEM.mlkem768_decaps_prepared_ct
  · exact KemImpl.MLKEM.mlkem1024_decaps_prepared_ct

/-- The state decapsulation with a prepared key starts from, as `progMLKEMPrepared p` runs it:
`dk`, the encapsulation key inside it and the ciphertext `c` as `progInputs` puts them, and the
array of `preparedArrs` (`MEA`, the matrix `Â`) as `prepareProg p` leaves it when it runs on that
encapsulation key. -/
def decapsPreparedInputs (p : Params) (dk c : Bytes) : CT.State :=
  carryArrs preparedArrs
    (run (prepareProg p) (progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))]))
    (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)])

/-- The two programs run one after the other give FIPS 203's shared secret: the decapsulation
case of `mlkem_prepared_refines`. -/
theorem decapsPrepared_output (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (dk c : Bytes) (hdk : dk.size = p.dkLen) (hct : c.size = p.ctLen)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) p.k (dk.extract (768 * p.k) (768 * p.k + 32))) :
    progOutput (run (decapsPreparedProg p) (decapsPreparedInputs p dk c)) "ss" 32 =
      (MLKEM.det p).decaps dk c :=
  (KemImpl.Correct.mlkem_prepared_refines p hp).decaps dk c hdk hct hd

/-! ## Any capacities -/

/-- **ML-KEM preparation of a key in Wasm.** For `p` one of the three parameter sets and any
encapsulation key `ek`: `run(base)` returns with no values or traps at `unreachable`, returns when
the IR's run leaves each array within its capacity, and on return the block holds the IR's final
state, whose `MEA` is the matrix `Â` that decapsulation with the prepared key reads. -/
theorem prepare_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (prepareProg p) caps) (prepareProg p) = .ok M)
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
           t ++ ST (layout (prepareProg p) caps) base 0 (prepareProg p)
            (progInputs [("ek", ek)]))) ∧
      (fits (layout (prepareProg p) caps) (prepareProg p)
          (progInputs [("ek", ek)]) = true →
        Enc (layout (prepareProg p) caps) base
          (run (prepareProg p) (progInputs [("ek", ek)])) mem') ∧
      (Within (layout (prepareProg p) caps)
          (run (prepareProg p) (progInputs [("ek", ek)])) →
        fits (layout (prepareProg p) caps) (prepareProg p)
          (progInputs [("ek", ek)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (prepare_size p hp), F, mem', ho, hr, he, hw⟩

/-- **ML-KEM decapsulation with a prepared key in Wasm.** For `p` one of the three parameter sets,
on a block that holds `dk`, the encapsulation key inside it, the ciphertext `c` and the matrix
`prepareProg p` computed from that key (`decapsPreparedInputs`): `run(base)` returns with no values
or traps at `unreachable`, returns when the IR's run leaves each array within its capacity, and on
return the block holds FIPS 203's shared secret. -/
theorem decapsPrepared_wasm (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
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
           t ++ ST (layout (decapsPreparedProg p) caps) base 0 (decapsPreparedProg p)
            (decapsPreparedInputs p dk c))) ∧
      (fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p)
          (decapsPreparedInputs p dk c) = true →
        ∃ σ', Enc (layout (decapsPreparedProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) ∧
      (Within (layout (decapsPreparedProg p) caps)
          (run (decapsPreparedProg p) (decapsPreparedInputs p dk c)) →
        fits (layout (decapsPreparedProg p) caps) (decapsPreparedProg p)
          (decapsPreparedInputs p dk c) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (decapsPrepared_size p hp), F, mem', ho, hr,
    fun h => ⟨_, he h, decapsPrepared_output p hp dk c hdk hct hd⟩, hw⟩

/-! ## Capacities under which every store fits -/

/-- `prepare_wasm_total` for any parameter set and any capacities `caps` under which every store
of every run fits (`hfit`). -/
theorem prepare_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (prepareProg p) caps) (prepareProg p) = .ok M)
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
           t ++ ST (layout (prepareProg p) caps) base 0 (prepareProg p)
            (progInputs [("ek", ek)]))) ∧
      Enc (layout (prepareProg p) caps) base
        (run (prepareProg p) (progInputs [("ek", ek)])) mem' := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (prepare_size p hp), F, mem', ho, hr, he⟩

/-- `decapsPrepared_wasm_total` for any parameter set and any capacities `caps` under which every
store of every run fits (`hfit`). -/
theorem decapsPrepared_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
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
           t ++ ST (layout (decapsPreparedProg p) caps) base 0 (decapsPreparedProg p)
            (decapsPreparedInputs p dk c))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) p.k
          (dk.extract (768 * p.k) (768 * p.k + 32)) →
        ∃ σ', Enc (layout (decapsPreparedProg p) caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = (MLKEM.det p).decaps dk c) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc hfit hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc (decapsPrepared_size p hp), F, mem', ho, hr,
    fun hd => ⟨_, he, decapsPrepared_output p hp dk c hdk hct hd⟩⟩


/-- **The two calls, one after the other.** For `p` one of the three parameter sets and any
capacities under which every store of every run fits: the preparation module, run on a block
that holds the encapsulation key inside `dk`, returns with memory `m₁'`; and the module of
decapsulation with a prepared key, run on a block that holds `dk`, that key and `c` with zeros
elsewhere, and in `MEA` the words `MEA` holds in `m₁'` (at the same capacity), returns, and when
the matrix is sampled within the programs' bound its block holds FIPS 203's shared secret. -/
theorem decapsPair_wasm_of_fits (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {capsP capsD : List (Arr × Nat)} {MP MD : Module}
    (hcP : compile (layout (prepareProg p) capsP) (prepareProg p) = .ok MP)
    (hcD : compile (layout (decapsPreparedProg p) capsD) (decapsPreparedProg p) = .ok MD)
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
    (hc : compile (layout (prepareProg p) caps) (prepareProg p) = .ok M)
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
  emit_ct_layout (prepare_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the module of decapsulation with a prepared key on blocks whose states
agree on the public part (`ek`, `ct`, `MEA` and the public variables) give the same result and the
same trace. -/
theorem decapsPrepared_wasm_ct (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout (decapsPreparedProg p) caps) (decapsPreparedProg p) = .ok M)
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
  emit_ct_layout (decapsPrepared_ir_ct p hp) hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t
    depth

end WasmProof.MLKEM

/-! ## ML-KEM-512 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem512_prepare.layout.json` and `mlkem512_decaps_prepared.layout.json`. -/

namespace WasmProof.MLKEM512

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)

/-- Every store of the preparation lands below its array's capacity in `layout _ capsP`, from
every state. -/
theorem prepare_fits (σ : CT.State) : fits (layout (prepareProg mlkem512) capsP)
    (prepareProg mlkem512) σ = true :=
  Bound.fits_of_storesFit prepare_storesFit σ

/-- Every store of decapsulation with a prepared key lands below its array's capacity in
`layout _ capsDP`, from every state, whatever `MEA` holds. -/
theorem decapsPrepared_fits (σ : CT.State) : fits (layout (decapsPreparedProg mlkem512) capsDP)
    (decapsPreparedProg mlkem512) σ = true :=
  Bound.fits_of_storesFit decapsPrepared_storesFit σ

/-- Each array the preparation leaves for decapsulation has a place in the preparation module's
block at the capacity it has in the decapsulation module's block, so the condition of
`decapsPair_wasm_total` on those arrays is met by copying their words from one block to the
other. -/
theorem prepared_caps (a : Arr) (ha : a ∈ KemImpl.MLKEM.preparedArrs) (o c : Nat)
    (h : (layout (decapsPreparedProg mlkem512) capsDP).arrs[a]? = some (o, c)) :
    ∃ o₁, (layout (prepareProg mlkem512) capsP).arrs[a]? = some (o₁, c) := by
  have hcap : ∀ a ∈ KemImpl.MLKEM.preparedArrs,
      a ∈ capsP.map (·.1) ∧ Bound.capOf capsP a = Bound.capOf capsDP a := by
    decide +kernel
  obtain ⟨o₁, h₁⟩ := layout_arr_of_caps (prepareProg mlkem512) capsP a (hcap a ha).1
  exact ⟨o₁, by rw [h₁, (hcap a ha).2, Bound.layout_cap _ _ a o c h]⟩

/-- **ML-KEM-512 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compile (layout (prepareProg mlkem512) capsP) (prepareProg mlkem512) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem512) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem512) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem512) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout (prepareProg mlkem512) capsP) base 0 (prepareProg mlkem512)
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
    (hc : compile (layout (decapsPreparedProg mlkem512) capsDP)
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
           t ++ ST (layout (decapsPreparedProg mlkem512) capsDP) base 0
            (decapsPreparedProg mlkem512)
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
    (hcP : compile (layout (prepareProg mlkem512) capsP) (prepareProg mlkem512) = .ok MP)
    (hcD : compile (layout (decapsPreparedProg mlkem512) capsDP)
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

end WasmProof.MLKEM512

/-! ## ML-KEM-768 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem768_prepare.layout.json` and `mlkem768_decaps_prepared.layout.json`. -/

namespace WasmProof.MLKEM768

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)

/-- Every store of the preparation lands below its array's capacity in `layout _ capsP`, from
every state. -/
theorem prepare_fits (σ : CT.State) : fits (layout (prepareProg mlkem768) capsP)
    (prepareProg mlkem768) σ = true :=
  Bound.fits_of_storesFit prepare_storesFit σ

/-- Every store of decapsulation with a prepared key lands below its array's capacity in
`layout _ capsDP`, from every state, whatever `MEA` holds. -/
theorem decapsPrepared_fits (σ : CT.State) : fits (layout (decapsPreparedProg mlkem768) capsDP)
    (decapsPreparedProg mlkem768) σ = true :=
  Bound.fits_of_storesFit decapsPrepared_storesFit σ

/-- Each array the preparation leaves for decapsulation has a place in the preparation module's
block at the capacity it has in the decapsulation module's block, so the condition of
`decapsPair_wasm_total` on those arrays is met by copying their words from one block to the
other. -/
theorem prepared_caps (a : Arr) (ha : a ∈ KemImpl.MLKEM.preparedArrs) (o c : Nat)
    (h : (layout (decapsPreparedProg mlkem768) capsDP).arrs[a]? = some (o, c)) :
    ∃ o₁, (layout (prepareProg mlkem768) capsP).arrs[a]? = some (o₁, c) := by
  have hcap : ∀ a ∈ KemImpl.MLKEM.preparedArrs,
      a ∈ capsP.map (·.1) ∧ Bound.capOf capsP a = Bound.capOf capsDP a := by
    decide +kernel
  obtain ⟨o₁, h₁⟩ := layout_arr_of_caps (prepareProg mlkem768) capsP a (hcap a ha).1
  exact ⟨o₁, by rw [h₁, (hcap a ha).2, Bound.layout_cap _ _ a o c h]⟩

/-- **ML-KEM-768 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compile (layout (prepareProg mlkem768) capsP) (prepareProg mlkem768) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem768) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem768) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem768) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout (prepareProg mlkem768) capsP) base 0 (prepareProg mlkem768)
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
    (hc : compile (layout (decapsPreparedProg mlkem768) capsDP)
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
           t ++ ST (layout (decapsPreparedProg mlkem768) capsDP) base 0
            (decapsPreparedProg mlkem768)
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
    (hcP : compile (layout (prepareProg mlkem768) capsP) (prepareProg mlkem768) = .ok MP)
    (hcD : compile (layout (decapsPreparedProg mlkem768) capsDP)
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

end WasmProof.MLKEM768

/-! ## ML-KEM-1024 with the capacities of `emit-wasm`

`capsP` and `capsDP` (in `WasmProof/Fits/`) are the lists `emit-wasm` writes to
`mlkem1024_prepare.layout.json` and `mlkem1024_decaps_prepared.layout.json`. -/

namespace WasmProof.MLKEM1024

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.MLKEM (prepareProg decapsPreparedProg sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput)

/-- Every store of the preparation lands below its array's capacity in `layout _ capsP`, from
every state. -/
theorem prepare_fits (σ : CT.State) : fits (layout (prepareProg mlkem1024) capsP)
    (prepareProg mlkem1024) σ = true :=
  Bound.fits_of_storesFit prepare_storesFit σ

/-- Every store of decapsulation with a prepared key lands below its array's capacity in
`layout _ capsDP`, from every state, whatever `MEA` holds. -/
theorem decapsPrepared_fits (σ : CT.State) : fits (layout (decapsPreparedProg mlkem1024) capsDP)
    (decapsPreparedProg mlkem1024) σ = true :=
  Bound.fits_of_storesFit decapsPrepared_storesFit σ

/-- Each array the preparation leaves for decapsulation has a place in the preparation module's
block at the capacity it has in the decapsulation module's block, so the condition of
`decapsPair_wasm_total` on those arrays is met by copying their words from one block to the
other. -/
theorem prepared_caps (a : Arr) (ha : a ∈ KemImpl.MLKEM.preparedArrs) (o c : Nat)
    (h : (layout (decapsPreparedProg mlkem1024) capsDP).arrs[a]? = some (o, c)) :
    ∃ o₁, (layout (prepareProg mlkem1024) capsP).arrs[a]? = some (o₁, c) := by
  have hcap : ∀ a ∈ KemImpl.MLKEM.preparedArrs,
      a ∈ capsP.map (·.1) ∧ Bound.capOf capsP a = Bound.capOf capsDP a := by
    decide +kernel
  obtain ⟨o₁, h₁⟩ := layout_arr_of_caps (prepareProg mlkem1024) capsP a (hcap a ha).1
  exact ⟨o₁, by rw [h₁, (hcap a ha).2, Bound.layout_cap _ _ a o c h]⟩

/-- **ML-KEM-1024 preparation of a key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every encapsulation key `ek` that fits its array, the bytes decode to the module,
and with enough fuel `run(base)` returns (`runResult true`, no values), leaves the memory outside
the block as it was, and leaves the IR's final state in the block. -/
theorem prepare_wasm_total {M : Module}
    (hc : compile (layout (prepareProg mlkem1024) capsP) (prepareProg mlkem1024) = .ok M)
    (ek : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout (prepareProg mlkem1024) capsP) base (progInputs [("ek", ek)]) mem)
    (hm : base.toNat + (layout (prepareProg mlkem1024) capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout (prepareProg mlkem1024) capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout (prepareProg mlkem1024) capsP) base 0 (prepareProg mlkem1024)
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
    (hc : compile (layout (decapsPreparedProg mlkem1024) capsDP)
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
           t ++ ST (layout (decapsPreparedProg mlkem1024) capsDP) base 0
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
    (hcP : compile (layout (prepareProg mlkem1024) capsP) (prepareProg mlkem1024) = .ok MP)
    (hcD : compile (layout (decapsPreparedProg mlkem1024) capsDP)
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

end WasmProof.MLKEM1024

/-! ## X-Wing -/

namespace WasmProof.XWing

open Wasm WasmEmit CT KemSpec KemSpec.MLKEM
open Wasm.Binary (decode)
open KemImpl.XWing (prepareProg decapsPreparedProg preparePolicy decapsPreparedPolicy preparedArrs)
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemImpl.Correct (progInputs progOutput carryArrs)

theorem prepare_size : sizeS prepareProg < 200000 := by decide +kernel

theorem decapsPrepared_size : sizeS decapsPreparedProg < 200000 := by decide +kernel

/-- The state decapsulation with a prepared key starts from, as `progXWingPrepared` runs it: the
ciphertext `ct` as `progInputs` puts it, and the arrays of `preparedArrs` (the expanded key pair
and the matrix `Â`) as `prepareProg` leaves them when it runs on the seed `sk`. -/
def decapsPreparedInputs (sk ct : Bytes) : CT.State :=
  carryArrs preparedArrs (run prepareProg (progInputs [("sk", sk)])) (progInputs [("ct", ct)])

/-- The two programs run one after the other give draft-06's shared secret: the decapsulation
case of `xwing_prepared_refines`. -/
theorem decapsPrepared_output (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120)
    (hd : MatrixWithin (sampleBlocks + sampleFuel) 3
      (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk))) :
    progOutput (run decapsPreparedProg (decapsPreparedInputs sk ct)) "ss" 32 =
      KemSpec.XWing.det.decaps sk ct :=
  KemImpl.Correct.xwing_prepared_refines.decaps sk ct hs hct hd

/-- Every store of the preparation lands below its array's capacity in `layout _ capsP`, from
every state. -/
theorem prepare_fits (σ : CT.State) : fits (layout prepareProg capsP) prepareProg σ = true :=
  Bound.fits_of_chain tvP_depth prepare_chain σ

/-- Every store of decapsulation with a prepared key lands below its array's capacity in
`layout _ capsDP`, from every state, whatever the arrays of the prepared key hold. -/
theorem decapsPrepared_fits (σ : CT.State) : fits (layout decapsPreparedProg capsDP)
    decapsPreparedProg σ = true :=
  Bound.fits_of_chain tvDP_depth decapsPrepared_chain σ

/-- Each array the preparation leaves for decapsulation has a place in the preparation module's
block at the capacity it has in the decapsulation module's block, so the condition of
`decapsPair_wasm_total` on those arrays is met by copying their words from one block to the
other. -/
theorem prepared_caps (a : Arr) (ha : a ∈ preparedArrs) (o c : Nat)
    (h : (layout decapsPreparedProg capsDP).arrs[a]? = some (o, c)) :
    ∃ o₁, (layout prepareProg capsP).arrs[a]? = some (o₁, c) := by
  have hcap : ∀ a ∈ preparedArrs,
      a ∈ capsP.map (·.1) ∧ Bound.capOf capsP a = Bound.capOf capsDP a := by
    decide +kernel
  obtain ⟨o₁, h₁⟩ := layout_arr_of_caps prepareProg capsP a (hcap a ha).1
  exact ⟨o₁, by rw [h₁, (hcap a ha).2, Bound.layout_cap _ _ a o c h]⟩

/-! ### Any capacities -/

/-- **X-Wing preparation of a key in Wasm.** For any seed `sk`: `run(base)` returns with no values
or traps at `unreachable`, returns when the IR's run leaves each array within its capacity, and on
return the block holds the IR's final state, whose arrays of `preparedArrs` are the prepared key. -/
theorem prepare_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout prepareProg caps) prepareProg = .ok M)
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
           t ++ ST (layout prepareProg caps) base 0 prepareProg
            (progInputs [("sk", sk)]))) ∧
      (fits (layout prepareProg caps) prepareProg
          (progInputs [("sk", sk)]) = true →
        Enc (layout prepareProg caps) base
          (run prepareProg (progInputs [("sk", sk)])) mem') ∧
      (Within (layout prepareProg caps)
          (run prepareProg (progInputs [("sk", sk)])) →
        fits (layout prepareProg caps) prepareProg
          (progInputs [("sk", sk)]) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc prepare_size, F, mem', ho, hr, he, hw⟩

/-- **X-Wing decapsulation with a prepared key in Wasm.** On a block that holds the ciphertext
`ct` and the key `prepareProg` computed from the seed `sk` (`decapsPreparedInputs`): `run(base)`
returns with no values or traps at `unreachable`, returns when the IR's run leaves each array
within its capacity, and on return the block holds draft-06's shared secret. -/
theorem decapsPrepared_wasm {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout decapsPreparedProg caps) decapsPreparedProg = .ok M)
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
           t ++ ST (layout decapsPreparedProg caps) base 0 decapsPreparedProg
            (decapsPreparedInputs sk ct))) ∧
      (fits (layout decapsPreparedProg caps) decapsPreparedProg
          (decapsPreparedInputs sk ct) = true →
        ∃ σ', Enc (layout decapsPreparedProg caps) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) ∧
      (Within (layout decapsPreparedProg caps)
          (run decapsPreparedProg (decapsPreparedInputs sk ct)) →
        fits (layout decapsPreparedProg caps) decapsPreparedProg
          (decapsPreparedInputs sk ct) = true) := by
  obtain ⟨F, mem', ho, hr, he, hw⟩ := wasm_run hc hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc decapsPrepared_size, F, mem', ho, hr,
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
    (hc : compile (layout prepareProg capsP) prepareProg = .ok M)
    (sk : Bytes) {base : UInt32} {mem : Mem}
    (hE : Enc (layout prepareProg capsP) base (progInputs [("sk", sk)]) mem)
    (hm : base.toNat + (layout prepareProg capsP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout prepareProg capsP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout prepareProg capsP) base 0 prepareProg
            (progInputs [("sk", sk)]))) ∧
      Enc (layout prepareProg capsP) base
        (run prepareProg (progInputs [("sk", sk)])) mem' := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc prepare_fits hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc prepare_size, F, mem', ho, hr, he⟩

/-- **X-Wing decapsulation with a prepared key in Wasm, on every input.** With the capacities of
`emit-wasm`, for every 32-byte seed `sk` and 1120-byte ciphertext `ct`, on a block that holds `ct`
and the key the preparation computed from `sk`, the bytes decode to the module, and with enough
fuel `run(base)` returns (`runResult true`, no values) and leaves the memory outside the block as
it was. When the ML-KEM-768 matrix is sampled within the programs' bound (`MatrixWithin`), the
block then holds draft-06's shared secret. -/
theorem decapsPrepared_wasm_total {M : Module}
    (hc : compile (layout decapsPreparedProg capsDP) decapsPreparedProg = .ok M)
    (sk ct : Bytes) (hs : sk.size = 32) (hct : ct.size = 1120) {base : UInt32} {mem : Mem}
    (hE : Enc (layout decapsPreparedProg capsDP) base (decapsPreparedInputs sk ct) mem)
    (hm : base.toNat + (layout decapsPreparedProg capsDP).size ≤ mem.size)
    (h32 : mem.size ≤ 2 ^ 32) (t : List Event) (depth : Nat) :
    decode (encode M) = .ok M ∧ ∃ F mem',
      (∀ j, Outside (layout decapsPreparedProg capsDP) base j → mem'.byte j = mem.byte j) ∧
      (∀ fuel, F ≤ fuel →
        invoke M.inst Trace.snoc fuel (depth + 1) 0 [.i32 base] mem t =
          (runResult true, mem',
           t ++ ST (layout decapsPreparedProg capsDP) base 0 decapsPreparedProg
            (decapsPreparedInputs sk ct))) ∧
      (MatrixWithin (sampleBlocks + sampleFuel) 3
        (keyGenRho mlkem768 (KemSpec.XWing.mlkemCoins sk)) →
        ∃ σ', Enc (layout decapsPreparedProg capsDP) base σ' mem' ∧
          progOutput σ' "ss" 32 = KemSpec.XWing.det.decaps sk ct) := by
  obtain ⟨F, mem', ho, hr, he⟩ := wasm_run_total hc decapsPrepared_fits hE hm h32 t depth
  exact ⟨decode_encode_size_layout hc decapsPrepared_size, F, mem', ho, hr,
    fun hd => ⟨_, he, decapsPrepared_output sk ct hs hct hd⟩⟩

/-- **X-Wing's two calls, one after the other, on every input.** With the capacities of
`emit-wasm`: the preparation module, run on a block that holds the seed `sk`, returns with
memory `m₁'`; and the module of decapsulation with a prepared key, run on a block that holds
`ct` with zeros elsewhere, and in each array of `preparedArrs` the words that array holds in
`m₁'` (at the same capacity), returns, and when the ML-KEM-768 matrix is sampled within the
programs' bound its block holds draft-06's shared secret. -/
theorem decapsPair_wasm_total {MP MD : Module}
    (hcP : compile (layout prepareProg capsP) prepareProg = .ok MP)
    (hcD : compile (layout decapsPreparedProg capsDP) decapsPreparedProg = .ok MD)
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
    (hc : compile (layout prepareProg caps) prepareProg = .ok M)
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
  wasm_ct_related KemImpl.XWing.xwing_prepare_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t depth

/-- Two runs of the module of decapsulation with a prepared key on blocks whose states
agree on the public part (`ct`, its copies and the public variables) give the same result and the
same trace. -/
theorem decapsPrepared_wasm_ct {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout decapsPreparedProg caps) decapsPreparedProg = .ok M)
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
  emit_ct_layout KemImpl.XWing.xwing_decaps_prepared_ct hc hlow hE₁ hm₁ h32₁ hE₂ hm₂ h32₂ t
    depth

end WasmProof.XWing
