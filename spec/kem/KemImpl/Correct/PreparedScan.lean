import CT.Frame
import KemImpl.Correct.Prepared

/-!
# One prepared key for many ciphertexts

`mlkem_prepared_refines` and `xwing_prepared_refines` (`KemImpl/Correct/Prepared.lean`) are
about one call: prepare the key, then decapsulate one ciphertext. A receiver scanning for its
payments prepares once and decapsulates many ciphertexts with the same prepared arrays, as the
crate's `decaps_prepared` does. This module proves that each call returns what a call on a
freshly prepared key returns, and so what the specification returns.

- No store of the prepared decapsulation writes an array of the prepared key: `dk`, the `ek` it
  holds and `Â` for ML-KEM (`MLKEM.keyArrs`), and the five arrays of `XWing.preparedArrs` for
  X-Wing. `mlkem512_decaps_prepared_keeps`, `mlkem768_decaps_prepared_keeps`,
  `mlkem1024_decaps_prepared_keeps` and `xwing_decaps_prepared_keeps` evaluate the write set
  `Stmt.wa` in the kernel. With `run_arr_of_not_mem` and `exec_arr_of_not_mem`, a run of the
  prepared decapsulation leaves those arrays as they were (`MLKEM.run_decapsPrepared_keyArrs`,
  `XWing.run_decapsPrepared_preparedArrs` and their `exec` forms).
- `scanPrepared prog keep σ cs` decapsulates the ciphertexts `cs` in turn. Each run starts from
  the arrays `keep` as the run before left them (the first run, as `σ` holds them), the
  ciphertext, every other array empty and every variable 0. The other arrays and the variables
  are reset between calls, as the crate's printed functions start each call with fresh
  temporaries and variables at 0; the theorems below do not cover a run that keeps them.
- `scanPrepared_eq`: if `prog` writes none of `keep`, each run returns what one run from `σ`
  returns. `mlkem_scan_prepared` and `xwing_scan_prepared` apply it to the prepared key that
  `prepareProg` leaves (`mlkemPrepare`, `xwingPrepare`): decapsulating each ciphertext in turn
  returns, for each, what `progMLKEMPrepared p` or `progXWingPrepared` returns, on every input.
  `mlkem_scan_prepared_refines_prog` and `xwing_scan_prepared_refines_prog` give what the current
  decapsulation returns, and `mlkem_scan_prepared_refines` and `xwing_scan_prepared_refines`
  what the specification returns, on the current domain.
-/

/-! ## The prepared decapsulation writes no array of the prepared key -/

namespace KemImpl.MLKEM
open CT KemSpec.MLKEM

/-- The arrays of a prepared ML-KEM key, as the crate's `PreparedKey` holds them: `dk`, the
encapsulation key it holds (`ek`), and `Â` (`preparedArrs`). -/
def keyArrs : List Arr := "dk" :: "ek" :: preparedArrs

theorem mlkem512_decaps_prepared_keeps : ∀ a ∈ keyArrs, a ∉ (decapsPreparedProg mlkem512).wa := by
  decide +kernel
theorem mlkem768_decaps_prepared_keeps : ∀ a ∈ keyArrs, a ∉ (decapsPreparedProg mlkem768).wa := by
  decide +kernel
theorem mlkem1024_decaps_prepared_keeps :
    ∀ a ∈ keyArrs, a ∉ (decapsPreparedProg mlkem1024).wa := by
  decide +kernel

theorem decapsPrepared_keeps (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (a : Arr) (ha : a ∈ keyArrs) : a ∉ (decapsPreparedProg p).wa := by
  rcases hp with rfl | rfl | rfl
  · exact mlkem512_decaps_prepared_keeps a ha
  · exact mlkem768_decaps_prepared_keeps a ha
  · exact mlkem1024_decaps_prepared_keeps a ha

/-- ML-KEM-512, -768 and -1024: the prepared decapsulation leaves `dk`, `ek` and `Â` as they
were. -/
theorem run_decapsPrepared_keyArrs (p : Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (a : Arr) (ha : a ∈ keyArrs) (σ : State) : (run (decapsPreparedProg p) σ).arr a = σ.arr a :=
  run_arr_of_not_mem _ a (decapsPrepared_keeps p hp a ha) σ

/-- `run_decapsPrepared_keyArrs` for `exec`, the semantics of the constant-time theorems. -/
theorem exec_decapsPrepared_keyArrs (lk : LeakModel) (p : Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (a : Arr) (ha : a ∈ keyArrs) (σ : State) :
    (exec lk (decapsPreparedProg p) σ).1.arr a = σ.arr a :=
  exec_arr_of_not_mem lk _ a (decapsPrepared_keeps p hp a ha) σ

end KemImpl.MLKEM

namespace KemImpl.XWing
open CT

theorem xwing_decaps_prepared_keeps : ∀ a ∈ preparedArrs, a ∉ decapsPreparedProg.wa := by
  decide +kernel

/-- X-Wing: the prepared decapsulation leaves the five arrays of the prepared key as they were. -/
theorem run_decapsPrepared_preparedArrs (a : Arr) (ha : a ∈ preparedArrs) (σ : State) :
    (run decapsPreparedProg σ).arr a = σ.arr a :=
  run_arr_of_not_mem _ a (xwing_decaps_prepared_keeps a ha) σ

/-- `run_decapsPrepared_preparedArrs` for `exec`. -/
theorem exec_decapsPrepared_preparedArrs (lk : LeakModel) (a : Arr) (ha : a ∈ preparedArrs)
    (σ : State) : (exec lk decapsPreparedProg σ).1.arr a = σ.arr a :=
  exec_arr_of_not_mem lk _ a (xwing_decaps_prepared_keeps a ha) σ

end KemImpl.XWing

/-! ## Many ciphertexts -/

namespace KemImpl.Correct
open CT KemSpec
open KemImpl.MLKEM (sampleBlocks sampleFuel)
open KemSpec.MLKEM (mlkem512 mlkem768 mlkem1024)

/-- A receiver that decapsulates the ciphertexts `cs` in turn with one prepared key, as the
crate's `decaps_prepared` does: each run of `prog` starts from the arrays `keep` as the run
before left them (the first run, as `σ` holds them), the ciphertext in `ct`, every other array
empty and every variable 0, and returns the first 32 bytes of `ss`. -/
def scanPrepared (prog : Stmt) (keep : List Arr) (σ : State) : List Bytes → List Bytes
  | [] => []
  | c :: cs =>
    let τ := run prog (carryArrs keep σ (progInputs [("ct", c)]))
    progOutput τ "ss" 32 :: scanPrepared prog keep τ cs

theorem carryArrs_cons (b : Arr) (keep : List Arr) (σ τ : State) :
    carryArrs (b :: keep) σ τ = carryArrs keep σ (τ.setArr b (σ.arr b)) := rfl

theorem get_carryArrs (keep : List Arr) (σ : State) (x : Var) :
    ∀ τ, (carryArrs keep σ τ).get x = τ.get x := by
  induction keep with
  | nil => intro τ; rfl
  | cons b l ih => intro τ; rw [carryArrs_cons, ih]; rfl

/-- `carryArrs keep σ` reads only the arrays `keep` of `σ`. -/
theorem carryArrs_congr (keep : List Arr) (σ σ' : State) (h : ∀ a ∈ keep, σ.arr a = σ'.arr a) :
    ∀ τ, carryArrs keep σ τ = carryArrs keep σ' τ := by
  induction keep with
  | nil => intro τ; rfl
  | cons b l ih =>
    intro τ
    rw [carryArrs_cons, carryArrs_cons, h b List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- If `prog` writes none of the arrays `keep`, every run of `scanPrepared` starts from the
arrays `keep` as `σ` holds them, so it returns what one run from `σ` returns. -/
theorem scanPrepared_eq (prog : Stmt) (keep : List Arr) (hk : ∀ a ∈ keep, a ∉ prog.wa)
    (σ : State) (cs : List Bytes) :
    scanPrepared prog keep σ cs =
      cs.map fun c => progOutput (run prog (carryArrs keep σ (progInputs [("ct", c)]))) "ss" 32 := by
  suffices h : ∀ σ', (∀ a ∈ keep, σ'.arr a = σ.arr a) → scanPrepared prog keep σ' cs =
      cs.map fun c => progOutput (run prog (carryArrs keep σ (progInputs [("ct", c)]))) "ss" 32 from
    h σ (fun _ _ => rfl)
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    intro σ' h'
    simp only [scanPrepared, List.map_cons]
    rw [carryArrs_congr keep σ' σ h']
    refine congrArg _ (ih _ (fun a ha => ?_))
    rw [run_arr_of_not_mem prog a (hk a ha), arr_carryArrs, ite_eq_left ha]

/-- The contents of an array no input names: empty. -/
theorem arr_progInputs_not_mem (ins : List (Arr × Bytes)) (a : Arr) (h : a ∉ ins.map Prod.fst) :
    (progInputs ins).arr a = #[] := by
  unfold progInputs State.ofInputs
  rw [List.foldl_nil]
  have key : ∀ (l : List (Arr × Array Word)), a ∉ l.map Prod.fst → ∀ σ : State,
      (l.foldl (fun σ p => σ.setArr p.1 p.2) σ).arr a = σ.arr a := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons q l ih =>
      intro hl σ
      simp only [List.map_cons, List.mem_cons, not_or] at hl
      rw [List.foldl_cons, ih hl.2, arr_setArr, ite_eq_right (Ne.symm hl.1)]
  refine (key _ ?_ _).trans ?_
  · rw [List.map_map]; exact h
  · simp [State.arr]

theorem progOutput_agree {σ τ : State} (h : σ.Agree τ) (a : Arr) (n : Nat) :
    progOutput σ a n = progOutput τ a n := by
  unfold progOutput State.take; rw [h.2 a]

/-! ### ML-KEM -/

/-- The prepared ML-KEM key as a state, as the crate's `prepare` builds it: `dk`, the
encapsulation key it holds in `ek`, and `Â` in `MEA`, from `prepareProg p` on that `ek`. -/
def mlkemPrepare (p : MLKEM.Params) (dk : Bytes) : State :=
  let ek := dk.extract (384 * p.k) (768 * p.k + 32)
  carryArrs MLKEM.preparedArrs (run (MLKEM.prepareProg p) (progInputs [("ek", ek)]))
    (progInputs [("dk", dk), ("ek", ek)])

/-- A run of the prepared decapsulation from `mlkemPrepare p dk` and a ciphertext starts from a
state that agrees on every name with the one `progMLKEMPrepared p` starts from. -/
theorem mlkemPrepare_agree (p : MLKEM.Params) (dk c : Bytes) :
    (carryArrs MLKEM.keyArrs (mlkemPrepare p dk) (progInputs [("ct", c)])).Agree
      (carryArrs MLKEM.preparedArrs
        (run (MLKEM.prepareProg p) (progInputs [("ek", dk.extract (384 * p.k) (768 * p.k + 32))]))
        (progInputs [("dk", dk), ("ek", dk.extract (384 * p.k) (768 * p.k + 32)), ("ct", c)])) := by
  simp only [mlkemPrepare]
  generalize dk.extract (384 * p.k) (768 * p.k + 32) = ek
  generalize run (MLKEM.prepareProg p) (progInputs [("ek", ek)]) = σp
  refine ⟨fun x => by rw [get_carryArrs, get_carryArrs, get_progInputs, get_progInputs],
    fun a => ?_⟩
  have n2 := KPKE.nodup2 "dk" "ek" dk ek (by decide)
  have n3 := KPKE.nodup3 "dk" "ek" "ct" dk ek c (by decide) (by decide) (by decide)
  have n1 := XWingProof.nodup1 "ct" c
  rw [arr_carryArrs, arr_carryArrs, arr_carryArrs]
  by_cases hA : a ∈ MLKEM.preparedArrs
  · have hK : a ∈ MLKEM.keyArrs := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA)
    rw [ite_eq_left hK, ite_eq_left hA, ite_eq_left hA]
  · rw [ite_eq_right hA, ite_eq_right hA]
    by_cases hD : a = "dk"
    · subst hD
      rw [ite_eq_left (by decide), arr_progInputs _ _ dk n2 (by simp),
        arr_progInputs _ _ dk n3 (by simp)]
    by_cases hE : a = "ek"
    · subst hE
      rw [ite_eq_left (by decide), arr_progInputs _ _ ek n2 (by simp),
        arr_progInputs _ _ ek n3 (by simp)]
    have hK : a ∉ MLKEM.keyArrs := by
      simp only [MLKEM.keyArrs, List.mem_cons, not_or]; exact ⟨hD, hE, by simpa using hA⟩
    rw [ite_eq_right hK]
    by_cases hC : a = "ct"
    · subst hC
      rw [arr_progInputs _ _ c n1 (by simp), arr_progInputs _ _ c n3 (by simp)]
    rw [arr_progInputs_not_mem _ a (by simp [hC]),
      arr_progInputs_not_mem _ a (by simp [hD, hE, hC])]

/-- ML-KEM-512, -768 and -1024: decapsulating each ciphertext in turn with one prepared key
returns, for each, what decapsulation with a freshly prepared key returns. -/
theorem mlkem_scan_prepared (p : MLKEM.Params) (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024)
    (dk : Bytes) (cs : List Bytes) :
    scanPrepared (MLKEM.decapsPreparedProg p) MLKEM.keyArrs (mlkemPrepare p dk) cs =
      cs.map ((progMLKEMPrepared p).decaps dk) := by
  rw [scanPrepared_eq _ _ (MLKEM.decapsPrepared_keeps p hp)]
  exact List.map_congr_left fun c _ =>
    progOutput_agree (run_agree _ _ _ (mlkemPrepare_agree p dk c)) "ss" 32

/-- On the current domain, each decapsulation with one prepared key returns what the current
decapsulation (`progMLKEM p`) returns. -/
theorem mlkem_scan_prepared_refines_prog (p : MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (dk : Bytes) (cs : List Bytes)
    (hdk : dk.size = (MLKEM.sizes p).dk) (hc : ∀ c ∈ cs, c.size = (MLKEM.sizes p).ct)
    (hd : ∀ c ∈ cs, (MLKEM.domain p (sampleBlocks + sampleFuel)).decaps dk c) :
    scanPrepared (MLKEM.decapsPreparedProg p) MLKEM.keyArrs (mlkemPrepare p dk) cs =
      cs.map ((progMLKEM p).decaps dk) := by
  rw [mlkem_scan_prepared p hp]
  exact List.map_congr_left fun c h =>
    (mlkem_prepared_refines_prog p hp).decaps dk c hdk (hc c h) (hd c h)

/-- On the current domain, each decapsulation with one prepared key returns FIPS 203's
`Decaps_internal` (`MLKEM.det p`). -/
theorem mlkem_scan_prepared_refines (p : MLKEM.Params)
    (hp : p = mlkem512 ∨ p = mlkem768 ∨ p = mlkem1024) (dk : Bytes) (cs : List Bytes)
    (hdk : dk.size = (MLKEM.sizes p).dk) (hc : ∀ c ∈ cs, c.size = (MLKEM.sizes p).ct)
    (hd : ∀ c ∈ cs, (MLKEM.domain p (sampleBlocks + sampleFuel)).decaps dk c) :
    scanPrepared (MLKEM.decapsPreparedProg p) MLKEM.keyArrs (mlkemPrepare p dk) cs =
      cs.map ((MLKEM.det p).decaps dk) := by
  rw [mlkem_scan_prepared p hp]
  exact List.map_congr_left fun c h =>
    (mlkem_prepared_refines p hp).decaps dk c hdk (hc c h) (hd c h)

/-! ### X-Wing -/

/-- The prepared X-Wing key as a state: what `prepareProg` leaves from the seed `sk`. -/
def xwingPrepare (sk : Bytes) : State := run XWing.prepareProg (progInputs [("sk", sk)])

/-- X-Wing: decapsulating each ciphertext in turn with one prepared key returns, for each, what
decapsulation with a freshly prepared key returns. -/
theorem xwing_scan_prepared (sk : Bytes) (cs : List Bytes) :
    scanPrepared XWing.decapsPreparedProg XWing.preparedArrs (xwingPrepare sk) cs =
      cs.map (progXWingPrepared.decaps sk) :=
  scanPrepared_eq _ _ XWing.xwing_decaps_prepared_keeps _ _

/-- On the current domain, each decapsulation with one prepared key returns what the current
decapsulation (`progXWing`) returns. -/
theorem xwing_scan_prepared_refines_prog (sk : Bytes) (cs : List Bytes)
    (hs : sk.size = XWing.sizes.dk) (hc : ∀ c ∈ cs, c.size = XWing.sizes.ct)
    (hd : ∀ c ∈ cs, (XWing.domain (sampleBlocks + sampleFuel)).decaps sk c) :
    scanPrepared XWing.decapsPreparedProg XWing.preparedArrs (xwingPrepare sk) cs =
      cs.map (progXWing.decaps sk) := by
  rw [xwing_scan_prepared]
  exact List.map_congr_left fun c h =>
    xwing_prepared_refines_prog.decaps sk c hs (hc c h) (hd c h)

/-- On the current domain, each decapsulation with one prepared key returns draft-06's
`Decapsulate` (`XWing.det`). -/
theorem xwing_scan_prepared_refines (sk : Bytes) (cs : List Bytes)
    (hs : sk.size = XWing.sizes.dk) (hc : ∀ c ∈ cs, c.size = XWing.sizes.ct)
    (hd : ∀ c ∈ cs, (XWing.domain (sampleBlocks + sampleFuel)).decaps sk c) :
    scanPrepared XWing.decapsPreparedProg XWing.preparedArrs (xwingPrepare sk) cs =
      cs.map (XWing.det.decaps sk) := by
  rw [xwing_scan_prepared]
  exact List.map_congr_left fun c h =>
    xwing_prepared_refines.decaps sk c hs (hc c h) (hd c h)

end KemImpl.Correct
