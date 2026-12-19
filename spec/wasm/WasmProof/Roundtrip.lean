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

end WasmProof
