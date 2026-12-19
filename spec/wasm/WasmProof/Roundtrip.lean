import WasmProof.Decode
import WasmProof.Main

/-!
# The bytes of a compiled module decode to it

- `okS`: the code `compileS` returns is in the subset `okL` that the decoder reads back: its
  local indices and branch labels are small, and its offsets lie inside the block, below
  `2 ^ 32`.
- `decode_encode`: for `compile L s = .ok M`, with the hypotheses of `emit_correct` on the
  layout, `decode (encode M) = .ok M` when the module has fewer than `2 ^ 32` bytes.
  `decode_encode_layout` is the same for the layout `emit-wasm` uses.
- `encode_size_lt`: a program of fewer than 200000 nodes (`sizeS`) compiles to fewer than
  `2 ^ 32` bytes: each node gives at most 100 instructions (`countS`), and each instruction at
  most 21 bytes (`eL_length`). `decode_encode_size` and `decode_encode_size_layout` use it in
  place of the size bound.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit CT

theorem okL_append (a b : List Instr) : okL (a ++ b) = (okL a && okL b) := by
  induction a with
  | nil => simp [okL]
  | cons i a ih => simp [okL, ih, Bool.and_assoc]

theorem okL_getSlot {off : Nat} (h : off < 2 ^ 64) : okL (getSlot off) = true := by
  simp [getSlot, okL, okI, okM, word, h, WasmEmit.base]

theorem okL_setSlot {off : Nat} {v : List Instr} (h : off < 2 ^ 64) (hv : okL v = true) :
    okL (setSlot off v) = true := by
  simp [setSlot, okL, okL_append, okI, okM, word, h, hv, WasmEmit.base]

theorem okL_binOp (op : BinOp) : okL (binOp op) = true := by
  cases op <;> rfl

theorem okL_loadAt {o cap : Nat} (h : o < 2 ^ 64) : okL (loadAt o cap) = true := by
  simp [loadAt, elemAddr, inCap, okL, okI, okM, word, h, WasmEmit.base, idx]

section
variable {L : Layout} (hL : LayoutWF L) (h32 : L.size < 2 ^ 32)
include hL h32

theorem varOff_lt {x : Var} {off : Nat} (h : varOff L x = .ok off) : off < 2 ^ 64 := by
  obtain ⟨k, hk, rfl⟩ := varOff_ok.1 h
  have := hL.slot_lt _ _ hk
  have := hL.hidden_le
  have := hL.size_ge
  omega

theorem arrOff_lt {a : Arr} {o cap : Nat} (h : arrInfo L a = .ok (o, cap)) : o < 2 ^ 64 := by
  have := (hL.arr_in _ _ _ (arrInfo_ok.1 h)).2.2.2
  omega

theorem hiddenOff_lt {depth k : Nat} (hk : k < 3) (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    hiddenOff L depth k < 2 ^ 64 := by
  have := hL.size_ge
  unfold hiddenOff
  omega

theorem okE : ∀ (e : Exp) (xs : List Instr), compileE L e = .ok xs → okL xs = true
  | .const w, xs, h => by rw [compileE_const h]; rfl
  | .var x, xs, h => by
    obtain ⟨off, h1, rfl⟩ := compileE_var h
    exact okL_getSlot (varOff_lt hL h32 h1)
  | .bin op a b, xs, h => by
    obtain ⟨ca, cb, h1, h2, rfl⟩ := compileE_bin h
    simp [okL_append, okE a ca h1, okE b cb h2, okL_binOp]
  | .un .not a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileE_not h
    simp [okL_append, okE a ca h1, okL, okI, i64op]
  | .un .neg a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileE_neg h
    simp [okL_append, okE a ca h1, okL, okI, i64op]

theorem okS : ∀ (s : Stmt) (depth : Nat) (xs : List Instr), compileS L depth s = .ok xs →
    L.hidden + 3 * (depth + loopDepth s) ≤ L.nslots → okL xs = true
  | .skip, depth, xs, h, _ => by rw [compileS_skip h]; rfl
  | .assign x e, depth, xs, h, _ => by
    obtain ⟨off, ce, h1, h2, rfl⟩ := compileS_assign h
    exact okL_setSlot (varOff_lt hL h32 h1) (okE hL h32 e ce h2)
  | .declassify x e, depth, xs, h, _ => by
    obtain ⟨off, ce, h1, h2, rfl⟩ := compileS_declassify h
    exact okL_setSlot (varOff_lt hL h32 h1) (okE hL h32 e ce h2)
  | .load x a i, depth, xs, h, _ => by
    obtain ⟨o, cap, ci, off, h1, h2, h3, rfl⟩ := compileS_load h
    simp [okL_append, okE hL h32 i ci h2, okL_setSlot (varOff_lt hL h32 h3)
      (okL_loadAt (arrOff_lt hL h32 h1)), okL, okI, idx]
  | .store a i e, depth, xs, h, _ => by
    obtain ⟨o, cap, ci, ce, h1, h2, h3, rfl⟩ := compileS_store h
    have ho := arrOff_lt hL h32 h1
    simp [okL_append, okE hL h32 i ci h2, okE hL h32 e ce h3, elemAddr, okL, okI, okM, word, ho,
      idx, WasmEmit.base]
  | .seq s t, depth, xs, h, hd => by
    obtain ⟨cs, ct, h1, h2, rfl⟩ := compileS_seq h
    simp only [loopDepth] at hd
    have e1 := Nat.le_max_left (loopDepth s) (loopDepth t)
    have e2 := Nat.le_max_right (loopDepth s) (loopDepth t)
    simp [okL_append, okS s depth cs h1 (by omega), okS t depth ct h2 (by omega)]
  | .ite c s t, depth, xs, h, hd => by
    obtain ⟨cc, cs, ct, h1, h2, h3, rfl⟩ := compileS_ite h
    simp only [loopDepth] at hd
    have e1 := Nat.le_max_left (loopDepth s) (loopDepth t)
    have e2 := Nat.le_max_right (loopDepth s) (loopDepth t)
    simp [okL_append, okE hL h32 c cc h1, okS s depth cs h2 (by omega),
      okS t depth ct h3 (by omega), okL, okI]
  | .loop i lo hi b, depth, xs, h, hd => by
    obtain ⟨offI, clo, chi, cb, h1, h2, h3, h4, rfl⟩ := compileS_loop h
    simp only [loopDepth] at hd
    have hd1 : L.hidden + 3 * (depth + 1) ≤ L.nslots := by omega
    have a0 := hiddenOff_lt hL h32 (k := 0) (by omega) hd1
    have a1 := hiddenOff_lt hL h32 (k := 1) (by omega) hd1
    have a2 := hiddenOff_lt hL h32 (k := 2) (by omega) hd1
    have hb := okS b (depth + 1) cb h4 (by omega)
    have hcl := okE hL h32 lo clo h2
    have hch := okE hL h32 hi chi h3
    have hi' := varOff_lt hL h32 h1
    simp [okL_append, loopInit, loopTop, loopNext, setSlot, getSlot, a0, a1, a2, hb, hcl,
      hch, hi', okL, okI, okM, word, i64op, WasmEmit.base]
  | .whl c fuel b, depth, xs, h, hd => by
    obtain ⟨_, cc, cb, h1, h2, rfl⟩ := compileS_whl h
    simp only [loopDepth] at hd
    have hd1 : L.hidden + 3 * (depth + 1) ≤ L.nslots := by omega
    have a0 := hiddenOff_lt hL h32 (k := 0) (by omega) hd1
    have hb := okS b (depth + 1) cb h2 (by omega)
    have hc := okE hL h32 c cc h1
    simp [okL_append, whlTop, setSlot, getSlot, a0, hb, hc, okL, okI, okM, word, i64op,
      WasmEmit.base]

end

theorem pagesFor_lt {n : Nat} (h : n < 2 ^ 32) : pagesFor n < 2 ^ 64 := by
  unfold pagesFor pageSize
  omega

/-- **The bytes of a compiled module decode to it**: for `compile L s = .ok M`, with the
layout's hypotheses of `emit_correct`, `decode (encode M) = .ok M` when the module has fewer
than `2 ^ 32` bytes. -/
theorem decode_encode {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    (hsz : (encode M).size < 2 ^ 32) : decode (encode M) = .ok M := by
  obtain ⟨h32, body, hb, rfl⟩ := compile_ok hc
  have hok := okS hL h32 s 0 body hb (by simpa using hd)
  exact decode_encode_run (p := pagesFor L.size) hok (pagesFor_lt h32) hsz

/-- `decode_encode` for the layout `emit-wasm` uses. -/
theorem decode_encode_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M) (hsz : (encode M).size < 2 ^ 32) :
    decode (encode M) = .ok M :=
  decode_encode (layout_wf s caps) (layout_hd s caps) hc hsz

/-! ## The module's size -/

theorem ulebL_length_le {n k : Nat} (h : n < 2 ^ (7 * k)) (hk : 1 ≤ k) : (ulebL n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    rw [ulebL]
    by_cases h1 : n < 128
    · simp [h1]; omega
    · simp only [h1, ite_false, List.length_cons]
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with h' | h'
        · have : k = 1 := by omega
          subst this; simp at h; omega
        · exact h'
      have hp : 2 ^ (7 * k) = 2 ^ (7 * (k - 1)) * 128 := by
        rw [show 7 * k = 7 * (k - 1) + 7 by omega, Nat.pow_add]; try simp
      have := ih (n / 128) (by omega) (k := k - 1) (by omega) (by omega)
      omega

theorem ulebL_length_le_self (n : Nat) : (ulebL n).length ≤ n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [ulebL]
    by_cases h1 : n < 128
    · simp [h1]
    · simp only [h1, ite_false, List.length_cons]
      have := ih (n / 128) (by omega)
      omega

theorem slebL_length : ∀ (fuel : Nat) (v : Int), (slebL fuel v).length ≤ fuel
  | 0, _ => by simp [slebL]
  | fuel + 1, v => by
    rw [slebL]
    split
    · simp
    · have := slebL_length fuel (v / 128)
      simp; omega

theorem memL_length {m : MemArg} (h : okM m = true) : (memL m).length ≤ 11 := by
  simp only [okM, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := ulebL_length_le (n := m.align) (k := 1) (by omega) (by omega)
  have h2 := ulebL_length_le (n := m.offset) (k := 10) (by omega) (by omega)
  simp [memL]; omega

mutual
theorem eI_length : ∀ (i : Instr), okI i = true → (eI i).length ≤ 21 * countI i
  | .block bt body, h => by
    have := eL_length body (by simpa [okI] using h)
    cases bt <;> simp [eI, countI, btL] <;> omega
  | .loop bt body, h => by
    have := eL_length body (by simpa [okI] using h)
    cases bt <;> simp [eI, countI, btL] <;> omega
  | .if_ bt thn els, h => by
    simp only [okI, Bool.and_eq_true] at h
    have h1 := eL_length thn h.1
    have h2 := eL_length els h.2
    cases els <;> cases bt <;> simp [eI, countI, btL] at h2 ⊢ <;> omega
  | .select_t _, h => by simp [okI] at h
  | .br_table _ _, h => by simp [okI] at h
  | .br l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .br_if l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .call l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .local_get l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .local_set l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .local_tee l, h => by
    simp only [okI, decide_eq_true_eq] at h
    have := ulebL_length_le (n := l) (k := 5) (by omega) (by omega)
    simp [eI, countI]; omega
  | .i32_load m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load8_u m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load32_u m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_store m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_store m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_store8 m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_store32 m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_load8_s m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_load8_u m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_load16_s m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_load16_u m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load8_s m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load16_s m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load16_u m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_load32_s m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_store8 m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_store16 m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i64_store16 m, h => by
    have := memL_length h
    simp [eI, countI]; omega
  | .i32_const v, _ => by
    have := slebL_length 10 (signed 32 v.toNat)
    simp [eI, countI]; omega
  | .i64_const v, _ => by
    have := slebL_length 10 (signed 64 v.toNat)
    simp [eI, countI]; omega
  | .unreachable, _ | .nop, _ | .drop, _ | .select, _ | .return_, _ | .memory_size, _
  | .memory_grow, _ | .iun _ _, _ | .ibin _ _, _ | .ieqz _, _ | .irel _ _, _ | .i32_wrap_i64, _
  | .i64_extend_i32_s, _ | .i64_extend_i32_u, _ | .i32_extend8_s, _ | .i32_extend16_s, _
  | .i64_extend8_s, _ | .i64_extend16_s, _ | .i64_extend32_s, _ => by simp [eI, countI]

theorem eL_length : ∀ (is : List Instr), okL is = true → (eL is).length ≤ 21 * countL is
  | [], _ => by simp [eL, countL]
  | i :: is, h => by
    simp only [okL, Bool.and_eq_true] at h
    have h1 := eI_length i h.1
    have h2 := eL_length is h.2
    simp [eL, countL]; omega
end

theorem encode_size_le (p : Nat) (body : List Instr) :
    (encode (runModule p body)).size ≤ 67 + 2 * p + 8 * (eL body).length := by
  rw [← lst_length, lst_encode]
  have h1 := ulebL_length_le_self p
  have h2 := ulebL_length_le_self (memC p).length
  have h3 := ulebL_length_le_self (bodyC body).length
  have h4 := ulebL_length_le_self (codeC body).length
  simp [secL, magicL, typeC, funcC, memC, exportC, codeC, bodyC, ulebL_lt] at h2 h3 h4 ⊢
  omega

/-- The nodes of an expression. -/
def sizeE : Exp → Nat
  | .const _ | .var _ => 1
  | .bin _ a b => sizeE a + sizeE b + 1
  | .un _ a => sizeE a + 1

/-- The nodes of a statement. -/
def sizeS : Stmt → Nat
  | .skip => 1
  | .assign _ e | .declassify _ e => sizeE e + 1
  | .load _ _ i => sizeE i + 1
  | .store _ i e => sizeE i + sizeE e + 1
  | .seq s t => sizeS s + sizeS t + 1
  | .ite c s t => sizeE c + sizeS s + sizeS t + 1
  | .loop _ lo hi b => sizeE lo + sizeE hi + sizeS b + 1
  | .whl c _ b => sizeE c + sizeS b + 1

theorem countL_append (a b : List Instr) : countL (a ++ b) = countL a + countL b := by
  induction a with
  | nil => simp [countL]
  | cons i a ih => simp [countL, ih, Nat.add_assoc]

theorem countL_binOp (op : BinOp) : countL (binOp op) ≤ 100 := by
  cases op <;> decide

@[simp] theorem countL_getSlot (off : Nat) : countL (getSlot off) = 2 := rfl

@[simp] theorem countL_setSlot (off : Nat) (v : List Instr) :
    countL (setSlot off v) = countL v + 2 := by
  simp [setSlot, countL_append, countL, countI]; omega

section
variable {L : Layout}

theorem countE : ∀ (e : Exp) (xs : List Instr), compileE L e = .ok xs → countL xs ≤ 100 * sizeE e
  | .const w, xs, h => by rw [compileE_const h]; simp [countL, countI, sizeE]
  | .var x, xs, h => by
    obtain ⟨off, _, rfl⟩ := compileE_var h
    simp [getSlot, countL, countI, sizeE]
  | .bin op a b, xs, h => by
    obtain ⟨ca, cb, h1, h2, rfl⟩ := compileE_bin h
    have := countE a ca h1
    have := countE b cb h2
    have := countL_binOp op
    simp [countL_append, sizeE]; omega
  | .un .not a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileE_not h
    have := countE a ca h1
    simp [countL_append, countL, countI, sizeE, i64op]; omega
  | .un .neg a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileE_neg h
    have := countE a ca h1
    simp [countL_append, countL, countI, sizeE, i64op]; omega

theorem countS : ∀ (s : Stmt) (depth : Nat) (xs : List Instr), compileS L depth s = .ok xs →
    countL xs ≤ 100 * sizeS s
  | .skip, depth, xs, h => by rw [compileS_skip h]; simp [countL, sizeS]
  | .assign x e, depth, xs, h => by
    obtain ⟨off, ce, _, h2, rfl⟩ := compileS_assign h
    have := countE e ce h2
    simp [sizeS]; omega
  | .declassify x e, depth, xs, h => by
    obtain ⟨off, ce, _, h2, rfl⟩ := compileS_declassify h
    have := countE e ce h2
    simp [sizeS]; omega
  | .load x a i, depth, xs, h => by
    obtain ⟨o, cap, ci, off, _, h2, _, rfl⟩ := compileS_load h
    have := countE i ci h2
    simp [loadAt, elemAddr, inCap, countL_append, countL, countI, sizeS]; omega
  | .store a i e, depth, xs, h => by
    obtain ⟨o, cap, ci, ce, _, h2, h3, rfl⟩ := compileS_store h
    have := countE i ci h2
    have := countE e ce h3
    simp [elemAddr, countL_append, countL, countI, sizeS]; omega
  | .seq s t, depth, xs, h => by
    obtain ⟨cs, ct, h1, h2, rfl⟩ := compileS_seq h
    have := countS s depth cs h1
    have := countS t depth ct h2
    simp [countL_append, sizeS]; omega
  | .ite c s t, depth, xs, h => by
    obtain ⟨cc, cs, ct, h1, h2, h3, rfl⟩ := compileS_ite h
    have := countE c cc h1
    have := countS s depth cs h2
    have := countS t depth ct h3
    simp [countL_append, countL, countI, sizeS]; omega
  | .loop i lo hi b, depth, xs, h => by
    obtain ⟨offI, clo, chi, cb, _, h2, h3, h4, rfl⟩ := compileS_loop h
    have := countE lo clo h2
    have := countE hi chi h3
    have := countS b (depth + 1) cb h4
    simp [loopInit, loopTop, loopNext, countL_append, countL, countI, sizeS, i64op]
    omega
  | .whl c fuel b, depth, xs, h => by
    obtain ⟨_, cc, cb, h1, h2, rfl⟩ := compileS_whl h
    have := countE c cc h1
    have := countS b (depth + 1) cb h2
    simp [whlTop, countL_append, countL, countI, sizeS, i64op]
    omega

end

theorem pagesFor_le {n : Nat} (h : n < 2 ^ 32) : pagesFor n ≤ 65536 := by
  unfold pagesFor pageSize
  omega

/-- A compiled program of fewer than 200000 nodes (`sizeS`) has fewer than `2 ^ 32` bytes. -/
theorem encode_size_lt {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    (hs : sizeS s < 200000) : (encode M).size < 2 ^ 32 := by
  obtain ⟨h32, body, hb, rfl⟩ := compile_ok hc
  have hok := okS hL h32 s 0 body hb (by simpa using hd)
  have h1 := eL_length body hok
  have h2 := countS s 0 body hb
  have h3 := encode_size_le (pagesFor L.size) body
  have h4 := pagesFor_le h32
  exact Nat.lt_of_le_of_lt h3 (by omega)

/-- `decode_encode` with the size bound from the program's size. -/
theorem decode_encode_size {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compile L s = .ok M)
    (hs : sizeS s < 200000) : decode (encode M) = .ok M :=
  decode_encode hL hd hc (encode_size_lt hL hd hc hs)

/-- `decode_encode_size` for the layout `emit-wasm` uses. -/
theorem decode_encode_size_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compile (layout s caps) s = .ok M) (hs : sizeS s < 200000) :
    decode (encode M) = .ok M :=
  decode_encode_size (layout_wf s caps) (layout_hd s caps) hc hs

end WasmProof
