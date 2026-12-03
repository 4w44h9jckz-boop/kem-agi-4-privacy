/-
  # The wallet's ML-KEM-1024 calls into SymCrypt, proved against FIPS 203

  `keygen`, `encaps` and `decaps` of wallet/src/suites/symcrypt.rs, written in Lean over
  SymCrypt's Aeneas translation of the functions they call (SymCRust/lean/Symcrust/Code at
  SymCrypt c2e575a, branch feature/verifiedcrypto). Each definition below has the shape Aeneas
  gives SymCrypt's own `alice_setup`, `bob_encapsulate` and `alice_decapsulate`
  (src/mlkem/workflow.rs) in Code/Funs.lean, at ML-KEM-1024 instead of ML-KEM-768 and with
  `FLAG_KEY_NO_FIPS` (256) as the import flag where SymCrypt's workflows pass 0. The Rust
  returns `None` where these return `Err`. These definitions are written by hand, not produced
  by Charon and Aeneas.

  The proofs are SymCrypt's proofs of those workflows (Symcrust/Properties/MLKEM/Workflow.lean),
  adapted to the parameter set, the flag and the encapsulation key check; SymCrypt's
  `encaps_keycheck_holds` (Encaps.lean) is private there, so it is restated here with its proof.
  SymCrypt's code is under the MIT license: Copyright (c) Microsoft Corporation.

  Check it from SymCrypt's Lean project, after `lake build` there:
    cd SymCRust/lean && lake env lean <this file>
  (wallet/scripts/symcrypt_proofs.py does this and prints the theorems' axioms).
-/
import Symcrust

open Aeneas Aeneas.Std Result
open Spec
open Spec.MLKEM
open symcrust
open symcrust.common

noncomputable section

namespace symcrust.wallet

/-- `keygen` of wallet/src/suites/symcrypt.rs. -/
def keygen (seed : Array Std.U8 64#usize) :
    Result (core.result.Result ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize)) common.Error) := do
  let r ← mlkem.key.key_allocate mlkem.key.Params.MlKem1024
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice seed)
    let (e, val1) ← mlkem.key_set_value s mlkem.key.Format.PrivateSeed 256#u32 val
    let r1 ← mlkem.workflow.ok_or e
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let enc := Array.repeat 1568#usize 0#u8
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut enc)
      let (e1, s2) ← mlkem.key_get_value val1 s1 mlkem.key.Format.EncapsulationKey 0#u32
      let r2 ← mlkem.workflow.ok_or e1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let dec := Array.repeat 3168#usize 0#u8
        let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut dec)
        let (e2, s4) ← mlkem.key_get_value val1 s3 mlkem.key.Format.DecapsulationKey 0#u32
        let r3 ← mlkem.workflow.ok_or e2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let enc1 := to_slice_mut_back s2
          let dec1 := to_slice_mut_back1 s4
          ok (core.result.Result.Ok (enc1, dec1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize))
            (core.convert.FromSame common.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize))
          (core.convert.FromSame common.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize))
        (core.convert.FromSame common.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize))
      (core.convert.FromSame common.Error) residual

/-- `encaps` of wallet/src/suites/symcrypt.rs. -/
def encaps (ek : Array Std.U8 1568#usize) (r : Array Std.U8 32#usize) :
    Result (core.result.Result ((Array Std.U8 32#usize) × (Array Std.U8 1568#usize)) common.Error) := do
  let r1 ← mlkem.key.key_allocate mlkem.key.Params.MlKem1024
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice ek)
    let (e, val1) ← mlkem.key_set_value s mlkem.key.Format.EncapsulationKey 256#u32 val
    let r2 ← mlkem.workflow.ok_or e
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let secret := Array.repeat 32#usize 0#u8
      let ct := Array.repeat 1568#usize 0#u8
      let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut secret)
      let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut ct)
      let (e1, s3, s4) ← mlkem.encapsulate_ex val1 r s1 s2
      let r3 ← mlkem.workflow.ok_or e1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let secret1 := to_slice_mut_back s3
        let ct1 := to_slice_mut_back1 s4
        ok (core.result.Result.Ok (secret1, ct1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U8 32#usize) × (Array Std.U8 1568#usize))
          (core.convert.FromSame common.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U8 32#usize) × (Array Std.U8 1568#usize))
        (core.convert.FromSame common.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 32#usize) × (Array Std.U8 1568#usize))
      (core.convert.FromSame common.Error) residual

/-- `decaps` of wallet/src/suites/symcrypt.rs. -/
def decaps (dk : Array Std.U8 3168#usize) (ct : Array Std.U8 1568#usize) :
    Result (core.result.Result (Array Std.U8 32#usize) common.Error) := do
  let r ← mlkem.key.key_allocate mlkem.key.Params.MlKem1024
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice dk)
    let (e, val1) ← mlkem.key_set_value s mlkem.key.Format.DecapsulationKey 256#u32 val
    let r1 ← mlkem.workflow.ok_or e
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let secret := Array.repeat 32#usize 0#u8
      let s1 ← lift (Array.to_slice ct)
      let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut secret)
      let (e1, s3) ← mlkem.decapsulate val1 s1 s2
      let r2 ← mlkem.workflow.ok_or e1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let secret1 := to_slice_mut_back s3
        ok (core.result.Result.Ok secret1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U8 32#usize) (core.convert.FromSame common.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 32#usize) (core.convert.FromSame common.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (Array Std.U8 32#usize) (core.convert.FromSame common.Error) residual

end symcrust.wallet

end

namespace Symcrust.Properties.MLKEM.Wallet

open Symcrust.Properties.MLKEM
open Symcrust.Properties.MLKEM.Bridges

/-- ML-KEM-1024's parameter set. -/
abbrev p1024 : ParameterSet := paramsToSpec mlkem.key.Params.MlKem1024

-- The next three lemmas are private in SymCrypt (Workflow.lean and Encaps.lean); restated here
-- with SymCrypt's proofs.

private theorem arrayToSpecBytes_eq_sliceToSpecBytes {m : Usize} (A : Array U8 m)
    (s : Slice U8) (h : s.length = m.val) (hval : A.val = s.val) :
    arrayToSpecBytes A = sliceToSpecBytes s m.val h := by
  unfold arrayToSpecBytes sliceToSpecBytes
  apply Vector.ext; intro i hi
  simp only [Vector.getElem_ofFn, hval]

private theorem sliceWindow_eq_slice_of_array {N : Usize} (a : Array U8 N)
    (s : Slice U8) (hs : s.val = a.val) (off m : ℕ) (hwin : off + m ≤ (N : ℕ))
    (h : off + m ≤ s.length) :
    s.toSpecWindow off m h = Spec.slice a.toSpec off m hwin := by
  apply Vector.ext; intro i hi
  simp only [Aeneas.Std.Slice.toSpecWindow, sliceWindowToSpecBytes,
    Aeneas.Std.Array.toSpec, arrayToSpecBytes, Spec.slice, Vector.getElem_ofFn, hs]

/-- Every key SymCrypt holds as an encapsulation key passes FIPS 203's modulus check
(SymCrypt's `encaps_keycheck_holds`, from `wfEncapKey`). -/
theorem keycheck_of_wfEncapKey {self : mlkem.key.Key} {params : ParameterSet}
    (h : wfEncapKey self params) :
    Encaps.KeyCheck params (encapsulationKey self params) = true := by
  obtain ⟨v_t, h_t_form, _⟩ := wfEncapKey.byte_form_t (self := self) (p := params) h
  have h_slice : slice (encapsulationKey self params) 0 (384 * (k params : ℕ))
      (by grind) = keyEncodedTPrefix self params := by
    unfold encapsulationKey
    apply Vector.ext
    intro i hi
    unfold slice
    simp only [Vector.getElem_ofFn]
    change (Vector.append (keyEncodedTPrefix self params) self.public_seed.toSpec)[0 + i] = _
    rw [show Vector.append (keyEncodedTPrefix self params) self.public_seed.toSpec
            = keyEncodedTPrefix self params ++ self.public_seed.toSpec from rfl]
    rw [Vector.getElem_append (i := 0 + i)]
    simp [hi]
  unfold Encaps.KeyCheck
  show (decide _) = true
  rw [h_slice, h_t_form,
      polyVector_byteDecode_byteEncode 12 ⟨by decide, by decide⟩ v_t]
  apply decide_eq_true
  apply Vector.ext; intro i hi
  simp

/-- `FLAG_KEY_NO_FIPS` alone passes `key_set_value`'s flag screening (the `InvalidArgument` arm of
`mlkem.key_set_value.spec` is false for it), as `0` does for SymCrypt's workflows. -/
theorem no_fips_flag_accepted :
    ¬ (256#u32 &&& ~~~(mlkem.FLAG_KEY_NO_FIPS ||| mlkem.FLAG_KEY_MINIMAL_VALIDATION) ≠ 0#u32 ∨
       (256#u32 &&& mlkem.FLAG_KEY_NO_FIPS = 0#u32 ∧
        256#u32 &&& mlkem.FLAG_KEY_MINIMAL_VALIDATION ≠ 0#u32)) := by
  unfold mlkem.FLAG_KEY_NO_FIPS mlkem.FLAG_KEY_MINIMAL_VALIDATION
  decide

set_option maxHeartbeats 1000000 in
/-- **`keygen`**: on success, the two exported blobs are FIPS 203's
`ML-KEM.KeyGen_internal(d, z)` for `d = seed[0:32]`, `z = seed[32:64]`. The only reachable
error is an allocation failure. -/
theorem keygen.spec (seed : Array U8 64#usize) :
    symcrust.wallet.keygen seed
      ⦃ (res : core.result.Result _ _) =>
          match res with
          | .Ok (ek, dk) =>
            (ek.toSpec, dk.toSpec) =
              let d := Spec.slice seed.toSpec 0 32
              let z := Spec.slice seed.toSpec 32 32
              MLKEM.KeyGen_internal p1024 d z
          | .Err _ => out_of_memory ⦄ := by
  unfold symcrust.wallet.keygen
  have _hflags := no_fips_flag_accepted
  step as ⟨r1, r1_post⟩
  match hr1 : r1 with
  | .Err e => step*
  | .Ok val =>
    obtain ⟨h_wfval, _⟩ := r1_post
    step*
    case params => exact p1024
    case h_wf => grind
    step as ⟨r2, hr2a, hr2b⟩
    by_cases he : e = common.Error.NoError
    · rw [hr2a he]
      subst he
      simp only [] at e_post4
      obtain ⟨_, h_pseed, h_prand, _, _, h_wfps⟩ := e_post4
      step*
      case params => exact p1024
      case h_wf => exact wfEncapKey_of_wfPrivateSeed h_wfps
      step as ⟨r3, hr3a, hr3b⟩
      by_cases he1 : e1 = common.Error.NoError
      · rw [hr3a he1]
        subst he1
        simp only [] at e1_post2
        obtain ⟨h_len_e, henc⟩ := e1_post2
        rw [Key.toSpec_EncapsulationKey] at henc
        step*
        case params => exact p1024
        case h_wf => exact wfDecapKey_of_wfPrivateSeed h_wfps
        step as ⟨r4, hr4a, hr4b⟩
        by_cases he2 : e2 = common.Error.NoError
        · rw [hr4a he2]
          subst he2
          simp only [] at e2_post2
          obtain ⟨h_len_d, hdec⟩ := e2_post2
          rw [Key.toSpec_DecapsulationKey] at hdec
          have hsval : s.val = seed.val := by rw [s_post]; exact Array.val_to_slice seed
          have hd : val1.private_seed.toSpec = Spec.slice seed.toSpec 0 32 := by
            grind [sliceWindow_eq_slice_of_array]
          have hz : val1.private_random.toSpec = Spec.slice seed.toSpec 32 32 := by
            grind [sliceWindow_eq_slice_of_array]
          have h_enc : (to_slice_mut_back s2).toSpec = encapsulationKey val1 p1024 := by
            have hv : (to_slice_mut_back s2).val = s2.val := by
              rw [congrFun s1_post2 s2]
              exact Array.from_slice_val _ s2 (by simpa [Slice.length, mlkem.key.Format.length] using h_len_e)
            rw [henc]
            exact arrayToSpecBytes_eq_sliceToSpecBytes (to_slice_mut_back s2) s2
              (by simpa [Slice.length, mlkem.key.Format.length] using h_len_e) hv
          have h_dec : (to_slice_mut_back1 s4).toSpec = decapsulationKey val1 p1024 := by
            have hv : (to_slice_mut_back1 s4).val = s4.val := by
              rw [congrFun s3_post2 s4]
              exact Array.from_slice_val _ s4 (by simpa [Slice.length, mlkem.key.Format.length] using h_len_d)
            rw [hdec]
            exact arrayToSpecBytes_eq_sliceToSpecBytes (to_slice_mut_back1 s4) s4
              (by simpa [Slice.length, mlkem.key.Format.length] using h_len_d) hv
          have hek := wfPrivateSeed.fc_encaps h_wfps
          have hks := wfPrivateSeed.fc_keys h_wfps
          have hhh := wfEncapKey.hash_pinned (wfEncapKey_of_wfPrivateSeed h_wfps)
          refine Prod.ext ?_ ?_
          · show (to_slice_mut_back s2).toSpec = _
            rw [h_enc]
            grind [KeyGen_internal]
          · show (to_slice_mut_back1 s4).toSpec = _
            rw [h_dec]
            unfold encapsulationKey at hek
            unfold decapsulationKey encapsulationKey
            grind [KeyGen_internal, H]
        · rw [hr4b he2]
          step*
          grind
      · rw [hr3b he1]
        step*
        grind
    · rw [hr2b he]
      step*
      grind

set_option maxHeartbeats 1000000 in
/-- **`encaps`**: on success, the key passed FIPS 203's modulus check and the returned
`(secret, ciphertext)` is `ML-KEM.Encaps_internal(ek, r)`, so it is also `ML-KEM.Encaps(ek)`
with `r` as its randomness. An error is an allocation failure or a key SymCrypt refuses. -/
theorem encaps.spec (ek : Array U8 1568#usize) (r : Array U8 32#usize) :
    symcrust.wallet.encaps ek r
      ⦃ (res : core.result.Result _ _) =>
          match res with
          | .Ok (secret, ct) =>
              Encaps.KeyCheck p1024 ek.toSpec = true ∧
              let (K, c) := MLKEM.Encaps_internal p1024 ek.toSpec r.toSpec
              K = secret.toSpec ∧ c = ct.toSpec
          | .Err e => out_of_memory ∨ e = common.Error.InvalidBlob ⦄ := by
  unfold symcrust.wallet.encaps
  have _hflags := no_fips_flag_accepted
  step as ⟨r1, r1_post⟩
  match hr1 : r1 with
  | .Err e =>
    step*
  | .Ok val =>
    obtain ⟨h_wfval, _⟩ := r1_post
    step*
    case params => exact p1024
    case h_wf => grind
    step as ⟨r2, hr2a, hr2b⟩
    by_cases he : e = common.Error.NoError
    · rw [hr2a he]
      subst he
      simp only [] at e_post4
      obtain ⟨_, _, _, _, _, _, h_wfek, h_enckey⟩ := e_post4
      step*
      have he1 : e1 = common.Error.NoError := by grind
      simp only [he1] at e1_post
      obtain ⟨h3len, h4len, hK, hC⟩ := e1_post
      have hcl : cipherlength p1024 = 1568 := by decide
      have hkey : val1.toPubKey p1024 = ek.toSpec := by
        subst s_post
        show encapsulationKey val1 p1024 = ek.toSpec
        rw [h_enckey]
        exact sliceToSpecBytes_to_slice_eq ek _
      have hcheck : Encaps.KeyCheck p1024 ek.toSpec = true := by
        rw [← hkey]
        exact keycheck_of_wfEncapKey h_wfek
      rw [hkey] at hK hC
      have hv3 : (to_slice_mut_back s3).val = s3.val := by
        rw [congrFun s1_post2 s3]
        exact Array.from_slice_val _ s3 (by simpa [Slice.length] using h3len)
      have hv4 : (to_slice_mut_back1 s4).val = s4.val := by
        rw [congrFun s2_post2 s4]
        exact Array.from_slice_val _ s4 (by rw [hcl] at h4len; simpa [Slice.length] using h4len)
      refine ⟨hcheck, ?_, ?_⟩
      · rw [hK]
        exact (arrayToSpecBytes_eq_sliceToSpecBytes (to_slice_mut_back s3) s3 (by grind) hv3).symm
      · rw [hC]
        exact (arrayToSpecBytes_eq_sliceToSpecBytes (to_slice_mut_back1 s4) s4
          (by rw [hcl] at h4len; simpa [Slice.length] using h4len) hv4).symm
      · grind [Aeneas.Std.Array.length_eq]
    · rw [hr2b he]
      step*
      grind [Aeneas.Std.Array.length_eq]

set_option maxHeartbeats 1000000 in
/-- **`decaps`**: on success, the returned secret is FIPS 203's `ML-KEM.Decaps(dk, c)`
(Algorithm 21, which includes the hash check of section 7.3) of the input blob `dk`. An error
is an allocation failure or a key SymCrypt refuses. -/
theorem decaps.spec (dk : Array U8 3168#usize) (ct : Array U8 1568#usize) :
    symcrust.wallet.decaps dk ct
      ⦃ (res : core.result.Result _ _ ) =>
          match res with
          | .Ok secret =>
            MLKEM.Decaps p1024 dk.toSpec ct.toSpec = some secret.toSpec
          | .Err e => out_of_memory ∨ e = common.Error.InvalidBlob ⦄ := by
  unfold symcrust.wallet.decaps
  have _hflags := no_fips_flag_accepted
  step as ⟨r1, r1_post⟩
  match hr1 : r1 with
  | .Err e => step*
  | .Ok val =>
    obtain ⟨h_wfval, _⟩ := r1_post
    step*
    case params => exact p1024
    case h_wf => grind
    have hcl : cipherlength p1024 = 1568 := by decide
    step as ⟨r2, hr2a, hr2b⟩
    by_cases he : e = common.Error.NoError
    · rw [hr2a he]
      subst he
      simp only [] at e_post4
      obtain ⟨h_len, h_keyS, h_t, h_pub, h_hash, _h_sha, h_rand, _hps, _hpk, h_wfdk⟩ := e_post4
      step*
      have he1 : e1 = common.Error.NoError := by grind
      rw [he1] at e1_post
      simp only [] at e1_post
      obtain ⟨h_s, h_c, hdec⟩ := e1_post
      subst s1_post
      have h_dk : decapsulationKey val1 p1024 = dk.toSpec := by
        subst s_post
        rw [mlkem.ksv_decapsulationKey_toSpec_eq val1 _ h_len h_keyS h_t h_pub h_hash h_rand]
        exact sliceToSpecBytes_to_slice_eq dk _
      have hbridge_ct : (Array.to_slice ct).toSpec (cipherlength p1024) h_c = ct.toSpec := by
        simp only [hcl] at h_c ⊢
        exact sliceToSpecBytes_to_slice_eq ct h_c
      have hs : to_slice_mut_back s3 = (Array.repeat 32#usize 0#u8).from_slice s3 :=
        congrFun s2_post2 s3
      have hv : (to_slice_mut_back s3).val = s3.val := by
        rw [hs]; exact Array.from_slice_val _ s3 (by simpa [Slice.length] using h_s)
      have hbridge_out : (to_slice_mut_back s3).toSpec = sliceToSpecBytes s3 32 h_s :=
        arrayToSpecBytes_eq_sliceToSpecBytes (to_slice_mut_back s3) s3
          (by simpa [Slice.length] using h_s) hv
      show MLKEM.Decaps p1024 dk.toSpec ct.toSpec = some (to_slice_mut_back s3).toSpec
      rw [← h_dk, hbridge_out, ← hbridge_ct]
      exact hdec
      · have hs2 : s2.length = 32 := by
          simp only [Slice.length, s2_post1, Aeneas.Std.Array.length_eq]; decide
        have hs1len : s1.length = cipherlength p1024 := by
          rw [hcl, s1_post]
          simp only [Slice.length, Array.to_slice, Aeneas.Std.Array.length_eq]; decide
        grind
    · rw [hr2b he]
      step*
      have hslen : s.length = 768 * (k p1024) + 96 := by
        rw [s_post]
        simp only [Slice.length, Array.to_slice, Aeneas.Std.Array.length_eq]
        decide
      grind

end Symcrust.Properties.MLKEM.Wallet
