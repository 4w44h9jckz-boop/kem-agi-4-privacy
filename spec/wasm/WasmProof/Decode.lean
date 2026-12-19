import WasmProof.DecodeInstr
import WasmEmit.Emit

/-!
# Reading a module back

`decode_encode_run`: for the module `compile` writes (`runModule p body`, with `p` pages and
the body `body`), when the body is in the subset `okL`, the pages fit 64 bits and the module has
fewer than `2 ^ 32` bytes, `decode (encode m) = .ok m`.

- `lst_encode`: the module's bytes, section by section.
- `reads_code`: a function's code entry.
- `sections_step`, `sections_end`: the loop over the sections.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit

/-! ## The bytes of the module -/

/-- The module `compile` writes, for `p` pages and the body `body`. -/
def runModule (p : Nat) (body : List Instr) : Module :=
  { types := [runType], funcs := [⟨0, scratchLocals, body⟩], mems := [⟨p, none⟩],
    exports := [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩] }

theorem ulebL_lt {n : Nat} (h : n < 128) : ulebL n = [n.toUInt8] := by
  rw [ulebL]; simp [h]

/-- The bytes of a section. -/
def secL (id : UInt8) (C : List UInt8) : List UInt8 := id :: (ulebL C.length ++ C)

theorem lst_sect (b : ByteArray) (id : UInt8) (n : Nat) (c : ByteArray) (hn : n ≠ 0) :
    Lst (sect b id n c) = Lst b ++ secL id (Lst c) := by
  simp [sect, hn, secL, lst_length]

/-- The magic number and the version. -/
def magicL : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
/-- The type section's contents: one type, `[i32] → []`. -/
def typeC : List UInt8 := [1, 0x60, 1, 0x7F, 0]
/-- The function section's contents: one function, of type 0. -/
def funcC : List UInt8 := [1, 0]
/-- The memory section's contents: one memory of `p` pages, with no maximum. -/
def memC (p : Nat) : List UInt8 := [1, 0] ++ ulebL p
/-- The export section's contents: `"run"`, function 0, and `"memory"`, memory 0. -/
def exportC : List UInt8 :=
  [2, 3, 0x72, 0x75, 0x6E, 0x00, 0x00, 6, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00]
/-- The function's locals (four `i64`), its body and `end`. -/
def bodyC (body : List Instr) : List UInt8 := [1, 4, 0x7E] ++ eL body ++ [0x0B]
/-- The code section's contents: one code entry. -/
def codeC (body : List Instr) : List UInt8 := [1] ++ ulebL (bodyC body).length ++ bodyC body

theorem lst_magic : Lst magicVersion = magicL := rfl

theorem lst_types : Lst (WasmEmit.vec funcType .empty [runType]) = typeC := by
  simp [WasmEmit.vec, WasmEmit.funcType, runType, ulebL_lt, typeC, WasmEmit.valType]

theorem lst_funcs (body : List Instr) :
    Lst (WasmEmit.vec (fun b (f : Func) => uleb b f.type) .empty [⟨0, scratchLocals, body⟩]) =
      funcC := by
  simp [WasmEmit.vec, ulebL_lt, funcC]

theorem lst_mems (p : Nat) : Lst (WasmEmit.vec limits .empty [⟨p, none⟩]) = memC p := by
  simp [WasmEmit.vec, WasmEmit.limits, ulebL_lt, memC]

theorem lst_exports :
    Lst (WasmEmit.vec export_ .empty [⟨"run", .func 0⟩, ⟨"memory", .mem 0⟩]) = exportC := by
  have h1 : Lst "run".toUTF8 = [0x72, 0x75, 0x6E] := by decide
  have h2 : Lst "memory".toUTF8 = [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79] := by decide
  have h3 : "run".toUTF8.size = 3 := by decide
  have h4 : "memory".toUTF8.size = 6 := by decide
  simp only [WasmEmit.vec, export_, encName, List.foldl, lst_append, lst_push, lst_uleb, h1, h2,
    h3, h4, lst_empty, List.length_cons, List.length_nil]
  simp [ulebL_lt, exportC]

theorem size_encInstrs (b : ByteArray) (is : List Instr) :
    (encInstrs b is).size = (Lst b).length + (eL is).length := by
  rw [← lst_length, lst_encInstrs, List.length_append]

theorem lst_codes (body : List Instr) :
    Lst (WasmEmit.vec code .empty [⟨0, scratchLocals, body⟩]) = codeC body := by
  simp [WasmEmit.vec, WasmEmit.code, ulebL_lt, codeC, bodyC, lst_encInstrs, scratchLocals,
    groupLocals, size_encInstrs, WasmEmit.valType]
  congr 2; omega

theorem lst_encode (p : Nat) (body : List Instr) :
    Lst (encode (runModule p body)) = magicL ++ secL 1 typeC ++ secL 3 funcC ++ secL 5 (memC p) ++
      secL 7 exportC ++ secL 10 (codeC body) := by
  simp only [encode, runModule]
  rw [lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp),
    lst_sect _ _ _ _ (by simp), lst_sect _ _ _ _ (by simp), lst_magic, lst_types, lst_funcs,
    lst_mems, lst_exports, lst_codes]

/-! ## The code entry -/

theorem Reads.runs {α : Type} {p : Dec α} {L : List UInt8} {x : α} (h : Reads p L x) {B : ByteArray}
    {s : DState} (hA : At B s.pos L) (hl : s.pos + L.length ≤ s.lim) (ho : s.outside = none) :
    p B s = .ok x { s with pos := s.pos + L.length } := h B s hA hl ho

/-- The local declarations of `scratchLocals`. -/
theorem reads_decls : Reads (Binary.vec (do let n ← u32; let t ← Binary.valType; return (n, t)))
    [1, 4, 0x7E] #[(4, some .i64)] := by
  have := reads_vec (do let n ← u32; let t ← Binary.valType; return (n, t)) (fun _ => [4, 0x7E])
    [(4, some .i64)] (by decide) (by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      have h4 : ulebL 4 = [4] := by rw [ulebL]; rfl
      refine Reads.cast (L := ulebL 4 ++ ([WasmEmit.valType .i64] ++ [])) ?_ (by rw [h4]; rfl)
      exact Reads.bind (reads_u32 (by decide)) (Reads.bind (reads_valType .i64) (Reads.pure _)))
  have h1 : ulebL 1 = [1] := by rw [ulebL]; rfl
  simpa [h1] using this

theorem reads_code (body : List Instr) (hok : okL body = true)
    (hn : ([1, 4, 0x7E] ++ eL body ++ [0x0B] : List UInt8).length < 2 ^ 32) :
    Reads Binary.code (ulebL ([1, 4, 0x7E] ++ eL body ++ [0x0B] : List UInt8).length ++
      ([1, 4, 0x7E] ++ eL body ++ [0x0B])) (.ok (scratchLocals, body)) := by
  generalize hC : ([1, 4, 0x7E] ++ eL body ++ [0x0B] : List UInt8) = C at hn ⊢
  unfold Binary.code
  refine Reads.bind (reads_u32 hn) ?_
  intro B s hA hl ho
  have hd := reads_decls.runs (B := B) (s := { s with lim := s.pos + C.length, outside := none })
    (by subst hC; exact hA.left.left) (by subst hC; simp) rfl
  have hi : ∀ fuel, (eL body).length + 1 ≤ fuel →
      instrs fuel #[] B { s with lim := s.pos + C.length, outside := none, pos := s.pos + 3 } =
        .ok (body, .end_)
          { s with lim := s.pos + C.length, outside := none, pos := s.pos + C.length } := by
    intro fuel hf
    have := (reads_instrs fuel body #[] 0x0B .end_ (Or.inl ⟨rfl, rfl⟩) hok hf).runs
      (B := B) (s := { s with lim := s.pos + C.length, outside := none, pos := s.pos + 3 })
      (by subst hC; have := hA; rw [List.append_assoc] at this; exact this.right)
      (by subst hC; simp; omega) rfl
    rw [this]; subst hC; simp; omega
  have hi' := hi (s.pos + C.length - (s.pos + 3) + 1) (by subst hC; simp; omega)
  unfold RunsD
  simp only [bind, pure, List.length_cons, List.length_nil] at hd
  dec_simp [hl, hd, hi', scratchLocals, ho, tryCatchThe, tryCatch, MonadExcept.tryCatch,
    MonadExceptOf.tryCatch, ReaderT.instMonadExceptOf, instMonadExceptOfMonadExceptOf,
    EStateM.instMonadExceptOfOfBacktrackable, EStateM.dummySave, EStateM.dummyRestore,
    EStateM.nonBacktrackable, EStateM.tryCatch, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, StateT.modifyGet]

/-! ## Sections -/

theorem sections_end {B : ByteArray} {s : DState} {fuel last : Nat} {d : Decoded}
    (h : s.lim ≤ s.pos) : sections (fuel + 1) last d B s = .ok d s := by
  rw [sections]
  dec_simp [h]

theorem sections_step {B : ByteArray} {s : DState} {fuel last : Nat} {d d' dF : Decoded} {sF : DState}
    {id : Nat} {C : List UInt8} {ty : Array (Option FuncType)} {P E : Nat}
    (hA : At B s.pos (id.toUInt8 :: (ulebL C.length ++ C))) (hid : 1 ≤ id ∧ id ≤ 13)
    (hrank : last < rank id) (hC : C.length < 2 ^ 32)
    (hP : P = s.pos + 1 + (ulebL C.length).length) (hE : E = P + C.length)
    (hlim : E ≤ s.lim) (ho : s.outside = none)
    (hbody : sectionBody id d B { s with pos := P, lim := E } =
      .ok d' { s with pos := E, lim := E, types := ty })
    (hrest : sections fuel (rank id) d' B { s with pos := E, types := ty } = .ok dF sF) :
    sections (fuel + 1) last d B s = .ok dF sF := by
  have hb := At.get hA
  have hlt : s.pos < s.lim := by omega
  have hnl : ¬ s.lim ≤ s.pos := by omega
  have hu := (reads_u32 hC).runs (B := B) (s := { s with pos := s.pos + 1 })
    (by have := hA.right (L₁ := [id.toUInt8]); exact this.left) (by simp; omega) ho
  have hid' : id.toUInt8.toNat = id := toNat_toUInt8 (by omega)
  have h13 : ¬ 13 < id := by omega
  have hr : ¬ rank id ≤ last := by omega
  have hid0 : id ≠ 0 := by omega
  simp only [← hP] at hu
  have hle : P + C.length ≤ s.lim := by omega
  rw [sections]
  dec_simp [Binary.byte, hnl, hlt, hb, hid', hu, h13, hr, hid0, section_, hle, ← hE, hlim, hbody, hrest]


theorem body_of_reads {id : Nat} {d d' : Decoded} {C : List UInt8} (h : Reads (sectionBody id d) C d')
    {B : ByteArray} {s : DState} {P E : Nat} (hA : At B P C) (hE : E = P + C.length)
    (ho : s.outside = none) :
    sectionBody id d B { s with pos := P, lim := E } =
      .ok d' { s with pos := E, lim := E, types := s.types } := by
  have := h B { s with pos := P, lim := E } hA (by simp; omega) ho
  unfold RunsD at this
  rw [this]; subst hE; rfl

/-! ## The sections of `runModule` -/

theorem reads_funcType : Reads Binary.funcType [1, 0x7F, 0] (some runType) := by
  have hps : Reads (Binary.vec Binary.valType) [1, 0x7F] #[some .i32] := by
    have := reads_vec Binary.valType (fun _ => [0x7F]) [some .i32] (by decide)
      (by intro x hx; simp at hx; subst hx; exact reads_valType .i32)
    simpa [ulebL_lt] using this
  have hrs : Reads (Binary.vec Binary.valType) [0] #[] := by
    have := reads_vec Binary.valType (fun _ => [0x7F]) ([] : List (Option ValType)) (by decide)
      (by simp)
    simpa [ulebL_lt] using this
  unfold Binary.funcType
  refine Reads.cast (L := [1, 0x7F] ++ ([0] ++ [])) ?_ rfl
  refine Reads.bind hps (Reads.bind hrs ?_)
  simp only [Array.all_eq]
  simpa [runType] using Reads.pure (some runType)

theorem reads_recType : Reads Binary.recType [0x60, 1, 0x7F, 0] #[some runType] := by
  unfold Binary.recType
  refine Reads.byte_bind ?_
  simp only []
  exact Reads.cast (Reads.bind reads_funcType (Reads.pure _)) (by simp)

theorem type_section {B : ByteArray} {s : DState} {d : Decoded} {P E : Nat} (hA : At B P typeC)
    (hE : E = P + 5) (ho : s.outside = none) :
    sectionBody 1 d B { s with pos := P, lim := E } =
      .ok { d with types := #[some runType] } { s with pos := E, lim := E, types := #[some runType] } := by
  have hv : Reads (Binary.vec recType) typeC #[#[some runType]] := by
    have := reads_vec recType (fun _ => [0x60, 1, 0x7F, 0]) [#[some runType]] (by decide)
      (by intro x hx; simp at hx; subst hx; exact reads_recType)
    simpa [ulebL_lt, typeC] using this
  have := hv.runs (s := { s with pos := P, lim := E }) hA (by simp [typeC]; omega) ho
  simp only [typeC, List.length_cons, List.length_nil] at this
  unfold sectionBody
  dec_simp [this, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
  omega

theorem reads_funcs (d : Decoded) : Reads (sectionBody 3 d) funcC { d with funcs := #[0] } := by
  have hv := reads_vec u32 ulebL [0] (by decide) (by intro x hx; simp at hx; subst hx; exact reads_u32 (by decide))
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv
  unfold sectionBody
  refine Reads.cast (Reads.bind hv (Reads.pure _)) ?_
  simp [funcC, ulebL_lt]

theorem reads_limits {p : Nat} (hp : p < 2 ^ 64) :
    Reads Binary.limits ([0] ++ ulebL p) (false, ⟨p, none⟩) := by
  unfold Binary.limits
  refine Reads.byte_bind ?_
  simp only []
  exact Reads.cast (Reads.bind (reads_u64 hp) (Reads.pure _)) (by simp)

theorem reads_mems (d : Decoded) {p : Nat} (hp : p < 2 ^ 64) :
    Reads (sectionBody 5 d) (memC p) { d with mems := #[⟨p, none⟩] } := by
  have hv := reads_vec Binary.limits (fun _ => [0] ++ ulebL p) [(false, ⟨p, none⟩)] (by simp)
    (by intro x hx; simp at hx; subst hx; exact reads_limits hp)
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv
  unfold sectionBody
  refine Reads.cast (L := ulebL 1 ++ ([0] ++ ulebL p) ++ []) (Reads.bind hv ?_) (by simp [memC, ulebL_lt])
  simp
  exact Reads.pure _

theorem reads_export_run :
    Reads (do
      let n ← name
      let k ← Binary.byte
      let x ← u32
      match k with
      | 0 => return (n, some (ExportDesc.func x))
      | 2 => return (n, some (ExportDesc.mem x))
      | 1 | 3 | 4 => return (n, none)
      | _ => malformed "malformed export kind")
      [3, 0x72, 0x75, 0x6E, 0x00, 0x00] ("run", some (.func 0)) := by
  have hn := reads_name (L := [0x72, 0x75, 0x6E]) (str := "run") (by decide) (by decide) (by decide)
  refine Reads.cast (L := (ulebL [0x72, 0x75, 0x6E].length ++ [0x72, 0x75, 0x6E]) ++ (0x00 :: (ulebL 0 ++ []))) ?_
    (by simp [ulebL_lt])
  refine Reads.bind hn (Reads.byte_bind (Reads.bind (reads_u32 (by decide)) ?_))
  exact Reads.pure _

theorem reads_export_memory :
    Reads (do
      let n ← name
      let k ← Binary.byte
      let x ← u32
      match k with
      | 0 => return (n, some (ExportDesc.func x))
      | 2 => return (n, some (ExportDesc.mem x))
      | 1 | 3 | 4 => return (n, none)
      | _ => malformed "malformed export kind")
      [6, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00] ("memory", some (.mem 0)) := by
  have hn := reads_name (L := [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79]) (str := "memory") (by decide)
    (by decide) (by decide)
  refine Reads.cast (L := (ulebL [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79].length ++
    [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79]) ++ (0x02 :: (ulebL 0 ++ []))) ?_ (by simp [ulebL_lt])
  refine Reads.bind hn (Reads.byte_bind (Reads.bind (reads_u32 (by decide)) ?_))
  exact Reads.pure _

theorem reads_exports (d : Decoded) :
    Reads (sectionBody 7 d) exportC
      { d with exports := #[("run", some (.func 0)), ("memory", some (.mem 0))] } := by
  have hv := reads_vec _ (fun e : String × Option ExportDesc => if e.1 = "run" then
      [3, 0x72, 0x75, 0x6E, 0x00, 0x00] else [6, 0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x02, 0x00])
    [("run", some (.func 0)), ("memory", some (.mem 0))] (by decide) (by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · simpa using reads_export_run
      · simpa using reads_export_memory)
  unfold sectionBody
  refine Reads.cast (Reads.bind hv (Reads.pure _)) ?_
  simp [exportC, ulebL_lt]

theorem reads_codes (d : Decoded) {body : List Instr} (hok : okL body = true)
    (hn : (bodyC body).length < 2 ^ 32) :
    Reads (sectionBody 10 d) (codeC body) { d with codes := #[.ok (scratchLocals, body)] } := by
  have hv := reads_vec Binary.code (fun _ => ulebL (bodyC body).length ++ bodyC body)
    [.ok (scratchLocals, body)] (by simp)
    (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact reads_code body hok hn)
  unfold sectionBody
  refine Reads.cast (Reads.bind hv (Reads.pure _)) ?_
  simp [codeC, ulebL_lt]

/-- What the decoder makes of `runModule p body`. -/
def dRun (p : Nat) (body : List Instr) : Decoded :=
  { types := #[some runType], funcs := #[0], codes := #[.ok (scratchLocals, body)],
    mems := #[⟨p, none⟩], exports := #[("run", some (.func 0)), ("memory", some (.mem 0))] }

theorem secL_length (id : UInt8) (C : List UInt8) :
    (secL id C).length = 1 + (ulebL C.length).length + C.length := by
  simp [secL]; omega

theorem At.sec {B : ByteArray} {pos : Nat} {id : UInt8} {C : List UInt8} (h : At B pos (secL id C)) :
    At B (pos + 1 + (ulebL C.length).length) C :=
  (At.right (L₁ := [id]) h).right

theorem sections_run {B : ByteArray} {p : Nat} {body : List Instr} (hok : okL body = true)
    (hp : p < 2 ^ 64) (hsz : B.size < 2 ^ 32)
    (hB : Lst B = magicL ++ (secL 1 typeC ++ (secL 3 funcC ++ (secL 5 (memC p) ++
      (secL 7 exportC ++ secL 10 (codeC body)))))) :
    sections (B.size + 1) 0 {} B ⟨8, B.size, none, false, #[]⟩ =
      .ok (dRun p body) ⟨B.size, B.size, none, false, #[some runType]⟩ := by
  have hA : At B 0 (Lst B) := ⟨[], by simp⟩
  rw [hB] at hA
  have hsize := lst_length B
  rw [hB] at hsize
  have hlen1 : (secL 1 typeC).length = 7 := by simp [secL, typeC, ulebL_lt]
  have hlen3 : (secL 3 funcC).length = 4 := by simp [secL, funcC, ulebL_lt]
  have hlen7 : (secL 7 exportC).length = 18 := by simp [secL, exportC, ulebL_lt]
  simp only [List.length_append, hlen1, hlen3, hlen7, magicL, List.length_cons, List.length_nil] at hsize
  have h5 := secL_length 5 (memC p)
  have h10 := secL_length 10 (codeC body)
  have hA1 : At B 8 (secL 1 typeC) := hA.right.left
  have hA3 : At B 15 (secL 3 funcC) := by simpa [hlen1, magicL] using hA.right.right.left
  have hA5 : At B 19 (secL 5 (memC p)) := by simpa [hlen1, hlen3, magicL] using hA.right.right.right.left
  have hA7 : At B (19 + (secL 5 (memC p)).length) (secL 7 exportC) := by
    have := hA.right.right.right.right.left
    simp only [hlen1, hlen3] at this
    exact this
  have hA10 : At B (19 + (secL 5 (memC p)).length + 18) (secL 10 (codeC body)) := by
    have := hA.right.right.right.right.right
    simp only [hlen1, hlen3, hlen7] at this
    exact this
  have hc : (codeC body).length < 2 ^ 32 := by omega
  have hb : (bodyC body).length < 2 ^ 32 := by simp [codeC] at hc; omega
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
    (hbody := body_of_reads (reads_funcs _) (by simpa [funcC, ulebL_lt] using hA3.sec) (by simp [funcC])
      rfl) (hrest := ?_)
  refine sections_step (id := 5) (C := memC p) (E := 19 + (secL 5 (memC p)).length) (hA := hA5)
    (hid := by decide) (hrank := by decide) (hC := hmem) (hP := rfl) (hE := by dsimp only; omega)
    (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_mems _ hp) hA5.sec (by dsimp only; omega) rfl) (hrest := ?_)
  refine sections_step (id := 7) (C := exportC) (E := 19 + (secL 5 (memC p)).length + 18) (hA := hA7)
    (hid := by decide) (hrank := by decide) (hC := by decide) (hP := rfl)
    (hE := by dsimp only; simp [exportC, ulebL_lt]) (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_exports _) hA7.sec (by dsimp only; simp [exportC, ulebL_lt]) rfl)
    (hrest := ?_)
  refine sections_step (id := 10) (C := codeC body) (E := B.size) (hA := hA10)
    (hid := by decide) (hrank := by decide) (hC := hc) (hP := rfl) (hE := by dsimp only; omega)
    (hlim := by dsimp only; omega) (ho := rfl)
    (hbody := body_of_reads (reads_codes _ hok hb) hA10.sec (by dsimp only; omega) rfl) (hrest := ?_)
  rw [sections_end (by simp)]
  rfl

/-! ## The module -/

theorem decodeModule_run {p : Nat} {body : List Instr} (hok : okL body = true) (hp : p < 2 ^ 64)
    (hsz : (encode (runModule p body)).size < 2 ^ 32) :
    decodeModule (encode (runModule p body)) = .ok (dRun p body) := by
  have hB := lst_encode p body
  generalize encode (runModule p body) = B at hsz hB ⊢
  simp only [List.append_assoc] at hB
  have hA : At B 0 (Lst B) := ⟨[], by simp⟩
  rw [hB] at hA
  have hm : At B 0 ([0x00, 0x61, 0x73, 0x6D] ++ [0x01, 0x00, 0x00, 0x00]) := hA.left
  have hsize := lst_length B
  rw [hB] at hsize
  simp only [List.length_append, magicL, List.length_cons, List.length_nil] at hsize
  have r1 := (reads_bytes [0x00, 0x61, 0x73, 0x6D]).runs (s := ⟨0, B.size, none, false, #[]⟩) hm.left
    (by simp; omega) rfl
  have r2 := (reads_bytes [0x01, 0x00, 0x00, 0x00]).runs (s := ⟨4, B.size, none, false, #[]⟩) hm.right
    (by simp; omega) rfl
  have r3 := sections_run hok hp hsz hB
  simp only [List.length_cons, List.length_nil] at r1 r2
  have c1 : (ByteArray.mk [0x00, 0x61, 0x73, 0x6D].toArray).toList = [0x00, 0x61, 0x73, 0x6D] := by
    rw [byteArray_toList]
  have c2 : (ByteArray.mk [0x01, 0x00, 0x00, 0x00].toArray).toList = [0x01, 0x00, 0x00, 0x00] := by
    rw [byteArray_toList]
  unfold decodeModule
  dec_simp [ReaderT.run, EStateM.run, r1, r2, r3, c1, c2, dRun]

theorem toModule_run (p : Nat) (body : List Instr) : (dRun p body).toModule = .ok (runModule p body) := by
  rfl

/-- **The bytes of `runModule p body` decode to it**, for a body in the subset `okL`, with fewer
than `2 ^ 32` bytes in all. -/
theorem decode_encode_run {p : Nat} {body : List Instr} (hok : okL body = true) (hp : p < 2 ^ 64)
    (hsz : (encode (runModule p body)).size < 2 ^ 32) :
    decode (encode (runModule p body)) = .ok (runModule p body) := by
  unfold decode
  rw [decodeModule_run hok hp hsz]
  simp only [toModule_run]

end WasmProof
