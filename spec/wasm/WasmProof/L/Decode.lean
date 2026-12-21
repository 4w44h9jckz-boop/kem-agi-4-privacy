import WasmProof.Decode

/-!
# Reading back a module with `n` locals

`decode_encode_runN`: the module `runModuleN p n body` (`p` pages, `n` locals of type `i64`
after the parameter, the body `body`) is the module both emitters write; the first has
`n = 4` (`runModule`), the second `n = 4 + nslots`. When the body is in the subset `okL`,
`1 ≤ n ≤ 100000`, the pages fit 64 bits and the module has fewer than `2 ^ 32` bytes,
`decode (encode m) = .ok m`.

The proof is `Decode.lean`'s, with the locals declaration `[1, n, 0x7E]` (one group of `n`
locals of type `i64`, `n` in LEB128) in place of `[1, 4, 0x7E]`. The decoder refuses more than
100000 locals, so the bound on `n` is needed.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit

/-- A module of the shape both emitters write, with `n` `i64` locals. -/
def runModuleN (p n : Nat) (body : List Instr) : Module :=
  { types := [runType], funcs := [⟨0, List.replicate n .i64, body⟩], mems := [⟨p, none⟩],
    exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

/-- The function's locals (one group of `n` `i64`), its body and `end`. -/
def bodyCN (n : Nat) (body : List Instr) : List UInt8 :=
  [1] ++ ulebL n ++ [0x7E] ++ eL body ++ [0x0B]

/-- The code section's contents: one code entry. -/
def codeCN (n : Nat) (body : List Instr) : List UInt8 :=
  [1] ++ ulebL (bodyCN n body).length ++ bodyCN n body

theorem groupLocals_replicate (t : ValType) :
    ∀ n, 1 ≤ n → groupLocals (List.replicate n t) = [(n, t)]
  | 0, h => absurd h (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
    rw [List.replicate_succ, groupLocals, groupLocals_replicate t (n + 1) (by omega)]
    simp

theorem lst_funcsN (n : Nat) (body : List Instr) :
    Lst (WasmEmit.vec (fun b (f : Func) => uleb b f.type) .empty
      [⟨0, List.replicate n .i64, body⟩]) = funcC := by
  simp [WasmEmit.vec, ulebL_lt, funcC]

theorem lst_codesN {n : Nat} (hn : 1 ≤ n) (body : List Instr) :
    Lst (WasmEmit.vec code .empty [⟨0, List.replicate n .i64, body⟩]) = codeCN n body := by
  simp [WasmEmit.vec, WasmEmit.code, ulebL_lt, codeCN, bodyCN, lst_encInstrs,
    groupLocals_replicate .i64 n hn, size_encInstrs, WasmEmit.valType]
  congr 2; omega

theorem lst_encodeN (p : Nat) {n : Nat} (hn : 1 ≤ n) (body : List Instr) :
    Lst (encode (runModuleN p n body)) = magicL ++ secL 1 typeC ++ secL 3 funcC ++
      secL 5 (memC p) ++ secL 7 exportC ++ secL 10 (codeCN n body) := by
  simp only [encode, runModuleN]
  rw [lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp),
    lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp), lst_magic, lst_types, lst_funcsN,
    lst_mems, lst_exports, lst_codesN hn]

/-! ## The code entry -/

/-- The local declarations: one group of `n` `i64`. -/
theorem reads_declsN {n : Nat} (hn : n < 2 ^ 32) :
    Reads (Binary.vec (do let n ← u32; let t ← Binary.valType; return (n, t)))
      ([1] ++ ulebL n ++ [0x7E]) #[(n, some .i64)] := by
  have := reads_vec (do let n ← u32; let t ← Binary.valType; return (n, t))
    (fun _ => ulebL n ++ [0x7E]) [(n, some .i64)] (by simp) (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      refine Reads.cast (L := ulebL n ++ ([WasmEmit.valType .i64] ++ [])) ?_ (by rfl)
      exact Reads.bind (reads_u32 hn) (Reads.bind (reads_valType .i64) (Reads.pure _)))
  have h1 : ulebL 1 = [1] := by rw [ulebL]; rfl
  simpa [h1] using this

theorem reads_codeN {n : Nat} (body : List Instr) (hok : okL body = true) (h1 : 1 ≤ n)
    (hmax : n ≤ 100000) (hlen : (bodyCN n body).length < 2 ^ 32) :
    Reads Binary.code (ulebL (bodyCN n body).length ++ bodyCN n body)
      (.ok (List.replicate n .i64, body)) := by
  generalize hC : bodyCN n body = C at hlen ⊢
  have hD : ([1] ++ ulebL n ++ [0x7E] : List UInt8).length = (ulebL n).length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  unfold Binary.code
  refine Reads.bind (reads_u32 hlen) ?_
  intro B s hA hl ho
  have hd := (reads_declsN (n := n) (by omega)).runs
    (B := B) (s := { s with lim := s.pos + C.length, outside := none })
    (by subst hC; exact hA.left.left) (by subst hC; simp [bodyCN] <;> omega) rfl
  have hi : ∀ fuel, (eL body).length + 1 ≤ fuel →
      instrs fuel #[] B { s with pos := s.pos + ((ulebL n).length + 2), lim := s.pos + C.length,
                                 outside := none } =
        .ok (body, .end_)
          { s with lim := s.pos + C.length, outside := none, pos := s.pos + C.length } := by
    intro fuel hf
    have := (reads_instrs fuel body #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hok hf).runs
      (B := B) (s := { s with pos := s.pos + ((ulebL n).length + 2), lim := s.pos + C.length,
                              outside := none })
      (by
        subst hC
        have h2 : At B s.pos (([1] ++ ulebL n ++ [0x7E]) ++ (eL body ++ [0x0B])) := by
          simpa only [bodyCN, List.append_assoc] using hA
        have h3 := h2.right
        rw [hD] at h3
        exact h3)
      (by subst hC; simp [bodyCN] <;> omega) rfl
    rw [this]; subst hC; simp [bodyCN] <;> omega
  have hi' := hi (s.pos + C.length - (s.pos + ((ulebL n).length + 2)) + 1)
    (by subst hC; simp [bodyCN] <;> omega)
  rw [hD] at hd
  have hn32 : n < 2 ^ 32 := by omega
  have hgt : ¬ n > 100000 := by omega
  unfold RunsD
  simp only [bind, pure] at hd
  dec_simp [hl, hd, hi', ho, hn32, hgt, hmax, tryCatchThe, tryCatch, MonadExcept.tryCatch,
    MonadExceptOf.tryCatch, ReaderT.instMonadExceptOf, instMonadExceptOfMonadExceptOf,
    EStateM.instMonadExceptOfOfBacktrackable, EStateM.dummySave, EStateM.dummyRestore,
    EStateM.nonBacktrackable, EStateM.tryCatch, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, StateT.modifyGet]

theorem reads_codesN (d : Decoded) {n : Nat} {body : List Instr} (hok : okL body = true)
    (h1 : 1 ≤ n) (hmax : n ≤ 100000) (hlen : (bodyCN n body).length < 2 ^ 32) :
    Reads (sectionBody 10 d) (codeCN n body)
      { d with codes := #[.ok (List.replicate n .i64, body)] } := by
  have hv := reads_vec Binary.code (fun _ => ulebL (bodyCN n body).length ++ bodyCN n body)
    [.ok (List.replicate n .i64, body)] (by simp)
    (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact reads_codeN body hok h1 hmax hlen)
  unfold sectionBody
  refine Reads.cast (Reads.bind hv (Reads.pure _)) ?_
  simp [codeCN, ulebL_lt]

/-! ## The module -/

/-- What the decoder makes of `runModuleN p n body`. -/
def dRunN (p n : Nat) (body : List Instr) : Decoded :=
  { types := #[some runType], funcs := #[0], codes := #[.ok (List.replicate n .i64, body)],
    mems := #[⟨p, none⟩], exports := #[("run", some (.func 0)), ("memory", some (.mem 0))] }

theorem sections_runN {B : ByteArray} {p n : Nat} {body : List Instr} (hok : okL body = true)
    (h1 : 1 ≤ n) (hmax : n ≤ 100000) (hp : p < 2 ^ 64) (hsz : B.size < 2 ^ 32)
    (hB : Lst B = magicL ++ (secL 1 typeC ++ (secL 3 funcC ++ (secL 5 (memC p) ++
      (secL 7 exportC ++ secL 10 (codeCN n body)))))) :
    sections (B.size + 1) 0 {} B ⟨8, B.size, none, false, #[]⟩ =
      .ok (dRunN p n body) ⟨B.size, B.size, none, false, #[some runType]⟩ := by
  have hA : At B 0 (Lst B) := ⟨[], by simp⟩
  rw [hB] at hA
  have hsize := lst_length B
  rw [hB] at hsize
  have hlen1 : (secL 1 typeC).length = 7 := by simp [secL, typeC, ulebL_lt]
  have hlen3 : (secL 3 funcC).length = 4 := by simp [secL, funcC, ulebL_lt]
  have hlen7 : (secL 7 exportC).length = 18 := by simp [secL, exportC, ulebL_lt]
  simp only [List.length_append, hlen1, hlen3, hlen7, magicL, List.length_cons, List.length_nil] at hsize
  have h5 := secL_length 5 (memC p)
  have h10 := secL_length 10 (codeCN n body)
  have hA1 : At B 8 (secL 1 typeC) := hA.right.left
  have hA3 : At B 15 (secL 3 funcC) := by simpa [hlen1, magicL] using hA.right.right.left
  have hA5 : At B 19 (secL 5 (memC p)) := by
    simpa [hlen1, hlen3, magicL] using hA.right.right.right.left
  have hA7 : At B (19 + (secL 5 (memC p)).length) (secL 7 exportC) := by
    have := hA.right.right.right.right.left
    simp only [hlen1, hlen3] at this
    exact this
  have hA10 : At B (19 + (secL 5 (memC p)).length + 18) (secL 10 (codeCN n body)) := by
    have := hA.right.right.right.right.right
    simp only [hlen1, hlen3, hlen7] at this
    exact this
  have hc : (codeCN n body).length < 2 ^ 32 := by omega
  have hb : (bodyCN n body).length < 2 ^ 32 := by simp [codeCN] at hc; omega
  have hmem : (memC p).length < 2 ^ 32 := by omega
  obtain ⟨k, hk⟩ : ∃ k, B.size = k + 5 := ⟨B.size - 5, by omega⟩
  rw [show B.size + 1 = k + 5 + 1 by omega]
  refine sections_step (id := 1) (C := typeC) (ty := #[some runType]) (P := 10) (E := 15) (hA := hA1)
    (hid := by decide) (hrank := by decide) (hC := by decide) (hP := by simp [typeC, ulebL_lt])
    (hE := by simp [typeC]) (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := type_section (by simpa [typeC, ulebL_lt] using hA1.sec) rfl rfl) (hrest := ?_)
  refine sections_step (id := 3) (C := funcC) (P := 17) (E := 19) (hA := hA3)
    (hid := by decide) (hrank := by decide) (hC := by decide) (hP := by simp [funcC, ulebL_lt])
    (hE := by simp [funcC]) (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_funcs _) (by simpa [funcC, ulebL_lt] using hA3.sec)
      (by simp [funcC]) rfl) (hrest := ?_)
  refine sections_step (id := 5) (C := memC p) (E := 19 + (secL 5 (memC p)).length) (hA := hA5)
    (hid := by decide) (hrank := by decide) (hC := hmem) (hP := rfl) (hE := by dsimp only; omega)
    (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_mems _ hp) hA5.sec (by dsimp only; omega) rfl) (hrest := ?_)
  refine sections_step (id := 7) (C := exportC) (E := 19 + (secL 5 (memC p)).length + 18)
    (hA := hA7) (hid := by decide) (hrank := by decide) (hC := by decide) (hP := rfl)
    (hE := by dsimp only; simp [exportC, ulebL_lt]) (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_exports _) hA7.sec (by dsimp only; simp [exportC, ulebL_lt])
      rfl)
    (hrest := ?_)
  refine sections_step (id := 10) (C := codeCN n body) (E := B.size) (hA := hA10)
    (hid := by decide) (hrank := by decide) (hC := hc) (hP := rfl) (hE := by dsimp only; omega)
    (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_codesN _ hok h1 hmax hb) hA10.sec (by dsimp only; omega) rfl)
    (hrest := ?_)
  rw [sections_end (by simp)]
  rfl

theorem decodeModule_runN {p n : Nat} {body : List Instr} (hok : okL body = true) (h1 : 1 ≤ n)
    (hmax : n ≤ 100000) (hp : p < 2 ^ 64) (hsz : (encode (runModuleN p n body)).size < 2 ^ 32) :
    decodeModule (encode (runModuleN p n body)) = .ok (dRunN p n body) := by
  have hB := lst_encodeN p h1 body
  generalize encode (runModuleN p n body) = B at hsz hB ⊢
  simp only [List.append_assoc] at hB
  have hA : At B 0 (Lst B) := ⟨[], by simp⟩
  rw [hB] at hA
  have hm : At B 0 ([0x00, 0x61, 0x73, 0x6D] ++ [0x01, 0x00, 0x00, 0x00]) := hA.left
  have hsize := lst_length B
  rw [hB] at hsize
  simp only [List.length_append, magicL, List.length_cons, List.length_nil] at hsize
  have r1 := (reads_bytes [0x00, 0x61, 0x73, 0x6D]).runs (s := ⟨0, B.size, none, false, #[]⟩)
    hm.left (by simp; omega) rfl
  have r2 := (reads_bytes [0x01, 0x00, 0x00, 0x00]).runs (s := ⟨4, B.size, none, false, #[]⟩)
    hm.right (by simp; omega) rfl
  have r3 := sections_runN hok h1 hmax hp hsz hB
  simp only [List.length_cons, List.length_nil] at r1 r2
  have c1 : (ByteArray.mk [0x00, 0x61, 0x73, 0x6D].toArray).toList = [0x00, 0x61, 0x73, 0x6D] := by
    rw [byteArray_toList]
  have c2 : (ByteArray.mk [0x01, 0x00, 0x00, 0x00].toArray).toList = [0x01, 0x00, 0x00, 0x00] := by
    rw [byteArray_toList]
  unfold decodeModule
  dec_simp [ReaderT.run, EStateM.run, r1, r2, r3, c1, c2, dRunN]

theorem toModule_runN (p n : Nat) (body : List Instr) :
    (dRunN p n body).toModule = .ok (runModuleN p n body) := by
  rfl

/-- **The bytes of `runModuleN p n body` decode to it**, for a body in the subset `okL`, with
`1 ≤ n ≤ 100000` locals and fewer than `2 ^ 32` bytes in all. -/
theorem decode_encode_runN {p n : Nat} {body : List Instr} (hok : okL body = true) (h1 : 1 ≤ n)
    (hmax : n ≤ 100000) (hp : p < 2 ^ 64) (hsz : (encode (runModuleN p n body)).size < 2 ^ 32) :
    decode (encode (runModuleN p n body)) = .ok (runModuleN p n body) := by
  unfold decode
  rw [decodeModule_runN hok h1 hmax hp hsz]
  simp only [toModule_runN]

end WasmProof
