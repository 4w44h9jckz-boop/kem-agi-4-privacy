import WasmProof.L.Decode
import WasmProof.L.Main
import WasmProof.Roundtrip

/-!
# The bytes of a module of the second emitter decode to it

- `okSL`: the code `compileSL` returns is in the subset `okL` that the decoder reads back:
  its local indices are below `5 + nslots`, at most 50,004, and its offsets lie inside the
  block, below `2 ^ 32`. The prologue and the epilogue are too (`okL_prologue`,
  `okL_epilogue`).
- `decode_encodeL`: for `compileL L s = .ok M`, with the hypotheses of `emitL_correct` on the
  layout, `decode (encode M) = .ok M` when the module has fewer than `2 ^ 32` bytes. The
  module declares `4 + nslots` locals, which `compileL` keeps at most 50,000, below the
  decoder's limit of 100000. `decode_encodeL_layout` is the same for the layout `emit-wasm`
  uses.
- `encodeL_size_lt`: a program of fewer than 200000 nodes (`sizeS`) compiles to fewer than
  `2 ^ 32` bytes: each node gives at most 100 instructions (`countSL`), the prologue and the
  epilogue 3 per variable slot, and each instruction at most 21 bytes (`eL_length`).
  `decode_encodeL_size` and `decode_encodeL_size_layout` use it in place of the size bound.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit CT

theorem modOfL_eq (L : Layout) (body : List Instr) :
    modOfL L body =
      runModuleN (pagesFor L.size) (4 + L.nslots) (prologue L ++ body ++ epilogue L) := rfl

theorem okL_flatMap_range (f : Nat → List Instr) :
    ∀ n, (∀ k, k < n → okL (f k) = true) → okL ((List.range n).flatMap f) = true
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, okL_append,
      okL_flatMap_range f n (fun k hk => h k (by omega)), h n (by omega)]
    rfl

theorem countL_flatMap_range (f : Nat → List Instr) (c : Nat) (hf : ∀ k, countL (f k) = c) :
    ∀ n, countL ((List.range n).flatMap f) = c * n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, countL_append,
      countL_flatMap_range f c hf n, hf n, Nat.mul_succ]

section
variable {L : Layout} (hL : LayoutWF L) (h32 : L.size < 2 ^ 32)
  (hn : 4 + L.nslots ≤ maxLocals)
include hL h32 hn

omit hL h32 in
theorem slotLocal_lt {k : Nat} (hk : k < L.nslots) : slotLocal k < 2 ^ 32 := by
  simp only [slotLocal]; simp only [maxLocals] at hn; omega

omit h32 in
theorem varLocal_lt {x : Var} {n : Nat} (h : varLocal L x = .ok n) : n < 2 ^ 32 := by
  obtain ⟨k, hk, rfl⟩ := varLocal_ok h
  exact slotLocal_lt hn (hL.slot_lt_n hk)

omit hL h32 in
theorem hiddenLocal_lt {depth k : Nat} (hk : k < 3) (hd : L.hidden + 3 * (depth + 1) ≤ L.nslots) :
    hiddenLocal L depth k < 2 ^ 32 :=
  slotLocal_lt hn (by omega)

omit h32 in
theorem okEL : ∀ (e : Exp) (xs : List Instr), compileEL L e = .ok xs → okL xs = true
  | .const w, xs, h => by rw [compileEL_const h]; rfl
  | .var x, xs, h => by
    obtain ⟨n, h1, rfl⟩ := compileEL_var h
    simp [okL, okI, varLocal_lt hL hn h1]
  | .bin op a b, xs, h => by
    obtain ⟨ca, cb, h1, h2, rfl⟩ := compileEL_bin h
    simp [okL_append, okEL a ca h1, okEL b cb h2, okL_binOp]
  | .un .not a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileEL_not h
    simp [okL_append, okEL a ca h1, okL, okI, i64op]
  | .un .neg a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileEL_neg h
    simp [okL_append, okEL a ca h1, okL, okI, i64op]

theorem okSL : ∀ (s : Stmt) (depth : Nat) (xs : List Instr), compileSL L depth s = .ok xs →
    L.hidden + 3 * (depth + loopDepth s) ≤ L.nslots → okL xs = true
  | .skip, depth, xs, h, _ => by rw [compileSL_skip h]; rfl
  | .assign x e, depth, xs, h, _ => by
    obtain ⟨ce, n, h1, h2, rfl⟩ := compileSL_assign h
    simp [okL_append, okEL hL hn e ce h1, okL, okI, varLocal_lt hL hn h2]
  | .declassify x e, depth, xs, h, _ => by
    obtain ⟨ce, n, h1, h2, rfl⟩ := compileSL_declassify h
    simp [okL_append, okEL hL hn e ce h1, okL, okI, varLocal_lt hL hn h2]
  | .load x a i, depth, xs, h, _ => by
    obtain ⟨o, cap, ci, n, h1, h2, h3, rfl⟩ := compileSL_load h
    simp [okL_append, okEL hL hn i ci h2, okL_loadAt (arrOff_lt hL h32 h1), okL, okI, idx,
      varLocal_lt hL hn h3]
  | .store a i e, depth, xs, h, _ => by
    obtain ⟨o, cap, ci, ce, h1, h2, h3, rfl⟩ := compileSL_store h
    have ho := arrOff_lt hL h32 h1
    simp [okL_append, okEL hL hn i ci h2, okEL hL hn e ce h3, elemAddr, okL, okI, okM,
      word, ho, idx, WasmEmit.base]
  | .seq s t, depth, xs, h, hd => by
    obtain ⟨cs, ct, h1, h2, rfl⟩ := compileSL_seq h
    simp only [loopDepth] at hd
    have e1 := Nat.le_max_left (loopDepth s) (loopDepth t)
    have e2 := Nat.le_max_right (loopDepth s) (loopDepth t)
    simp [okL_append, okSL s depth cs h1 (by omega), okSL t depth ct h2 (by omega)]
  | .ite c s t, depth, xs, h, hd => by
    obtain ⟨cc, cs, ct, h1, h2, h3, rfl⟩ := compileSL_ite h
    simp only [loopDepth] at hd
    have e1 := Nat.le_max_left (loopDepth s) (loopDepth t)
    have e2 := Nat.le_max_right (loopDepth s) (loopDepth t)
    simp [okL_append, okEL hL hn c cc h1, okSL s depth cs h2 (by omega),
      okSL t depth ct h3 (by omega), okL, okI]
  | .loop i lo hi b, depth, xs, h, hd => by
    obtain ⟨xi, clo, chi, cb, h1, h2, h3, h4, rfl⟩ := compileSL_loop h
    simp only [loopDepth] at hd
    have hd1 : L.hidden + 3 * (depth + 1) ≤ L.nslots := by omega
    have a0 := hiddenLocal_lt hn (k := 0) (by omega) hd1
    have a1 := hiddenLocal_lt hn (k := 1) (by omega) hd1
    have a2 := hiddenLocal_lt hn (k := 2) (by omega) hd1
    have hb := okSL b (depth + 1) cb h4 (by omega)
    have hcl := okEL hL hn lo clo h2
    have hch := okEL hL hn hi chi h3
    have hi' := varLocal_lt hL hn h1
    simp [okL_append, loopInitL, loopTopL, loopNextL, a0, a1, a2, hb, hcl, hch, hi', okL, okI,
      i64op]
  | .whl c fuel b, depth, xs, h, hd => by
    obtain ⟨_, cc, cb, h1, h2, rfl⟩ := compileSL_whl h
    simp only [loopDepth] at hd
    have hd1 : L.hidden + 3 * (depth + 1) ≤ L.nslots := by omega
    have a0 := hiddenLocal_lt hn (k := 0) (by omega) hd1
    have hb := okSL b (depth + 1) cb h2 (by omega)
    have hc := okEL hL hn c cc h1
    simp [okL_append, whlTopL, a0, hb, hc, okL, okI, i64op]

theorem okL_prologue : okL (prologue L) = true := by
  have := hL.hidden_le
  have := hL.size_ge
  refine okL_flatMap_range _ _ (fun k hk => ?_)
  simp [loadSlot, okL, okI, okM, word, WasmEmit.base, slotLocal_lt hn (k := k) (by omega)]
  omega

theorem okL_epilogue : okL (epilogue L) = true := by
  have := hL.hidden_le
  have := hL.size_ge
  refine okL_flatMap_range _ _ (fun k hk => ?_)
  simp [storeSlot, okL, okI, okM, word, WasmEmit.base, slotLocal_lt hn (k := k) (by omega)]
  omega

end

/-- **The bytes of a module of the second emitter decode to it**: for `compileL L s = .ok M`,
with the layout's hypotheses of `emitL_correct`, `decode (encode M) = .ok M` when the module
has fewer than `2 ^ 32` bytes. -/
theorem decode_encodeL {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    (hsz : (encode M).size < 2 ^ 32) : decode (encode M) = .ok M := by
  obtain ⟨h32, hn, body, hb, rfl⟩ := compileL_ok hc
  have hok := okSL hL h32 hn s 0 body hb (by simpa using hd)
  rw [modOfL_eq] at hsz ⊢
  exact decode_encode_runN (by simp [okL_append, hok, okL_prologue hL h32 hn,
    okL_epilogue hL h32 hn]) (by omega) (by simp only [maxLocals] at hn; omega)
    (pagesFor_lt h32) hsz

/-- `decode_encodeL` for the layout `emit-wasm` uses. -/
theorem decode_encodeL_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M) (hsz : (encode M).size < 2 ^ 32) :
    decode (encode M) = .ok M :=
  decode_encodeL (layout_wf s caps) (layout_hd s caps) hc hsz

/-! ## The module's size -/

theorem encode_size_leN (p : Nat) {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 21) (body : List Instr) :
    (encode (runModuleN p n body)).size ≤ 100 + 2 * p + 8 * (eL body).length := by
  rw [← lst_length, lst_encodeN p h1]
  have h0 := ulebL_length_le (n := n) (k := 3) (by omega) (by omega)
  have h1 := ulebL_length_le_self p
  have h2 := ulebL_length_le_self (memC p).length
  have h3 := ulebL_length_le_self (bodyCN n body).length
  have h4 := ulebL_length_le_self (codeCN n body).length
  simp [secL, magicL, typeC, funcC, memC, exportC, codeCN, bodyCN, ulebL_lt] at h2 h3 h4 ⊢
  omega

theorem countEL {L : Layout} :
    ∀ (e : Exp) (xs : List Instr), compileEL L e = .ok xs → countL xs ≤ 100 * sizeE e
  | .const w, xs, h => by rw [compileEL_const h]; simp [countL, countI, sizeE]
  | .var x, xs, h => by
    obtain ⟨n, _, rfl⟩ := compileEL_var h
    simp [countL, countI, sizeE]
  | .bin op a b, xs, h => by
    obtain ⟨ca, cb, h1, h2, rfl⟩ := compileEL_bin h
    have := countEL a ca h1
    have := countEL b cb h2
    have := countL_binOp op
    simp [countL_append, sizeE]; omega
  | .un .not a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileEL_not h
    have := countEL a ca h1
    simp [countL_append, countL, countI, sizeE, i64op]; omega
  | .un .neg a, xs, h => by
    obtain ⟨ca, h1, rfl⟩ := compileEL_neg h
    have := countEL a ca h1
    simp [countL_append, countL, countI, sizeE, i64op]; omega

theorem countSL {L : Layout} : ∀ (s : Stmt) (depth : Nat) (xs : List Instr),
    compileSL L depth s = .ok xs → countL xs ≤ 100 * sizeS s
  | .skip, depth, xs, h => by rw [compileSL_skip h]; simp [countL, sizeS]
  | .assign x e, depth, xs, h => by
    obtain ⟨ce, n, h1, _, rfl⟩ := compileSL_assign h
    have := countEL e ce h1
    simp [countL_append, countL, countI, sizeS]; omega
  | .declassify x e, depth, xs, h => by
    obtain ⟨ce, n, h1, _, rfl⟩ := compileSL_declassify h
    have := countEL e ce h1
    simp [countL_append, countL, countI, sizeS]; omega
  | .load x a i, depth, xs, h => by
    obtain ⟨o, cap, ci, n, _, h2, _, rfl⟩ := compileSL_load h
    have := countEL i ci h2
    simp [loadAt, elemAddr, inCap, countL_append, countL, countI, sizeS]; omega
  | .store a i e, depth, xs, h => by
    obtain ⟨o, cap, ci, ce, _, h2, h3, rfl⟩ := compileSL_store h
    have := countEL i ci h2
    have := countEL e ce h3
    simp [elemAddr, countL_append, countL, countI, sizeS]; omega
  | .seq s t, depth, xs, h => by
    obtain ⟨cs, ct, h1, h2, rfl⟩ := compileSL_seq h
    have := countSL s depth cs h1
    have := countSL t depth ct h2
    simp [countL_append, sizeS]; omega
  | .ite c s t, depth, xs, h => by
    obtain ⟨cc, cs, ct, h1, h2, h3, rfl⟩ := compileSL_ite h
    have := countEL c cc h1
    have := countSL s depth cs h2
    have := countSL t depth ct h3
    simp [countL_append, countL, countI, sizeS]; omega
  | .loop i lo hi b, depth, xs, h => by
    obtain ⟨xi, clo, chi, cb, _, h2, h3, h4, rfl⟩ := compileSL_loop h
    have := countEL lo clo h2
    have := countEL hi chi h3
    have := countSL b (depth + 1) cb h4
    simp only [loopInitL, loopTopL, loopNextL, countL_append, countL, countI, sizeS, i64op]
    omega
  | .whl c fuel b, depth, xs, h => by
    obtain ⟨_, cc, cb, h1, h2, rfl⟩ := compileSL_whl h
    have := countEL c cc h1
    have := countSL b (depth + 1) cb h2
    simp [whlTopL, countL_append, countL, countI, sizeS, i64op]
    omega

/-- A program of fewer than 200000 nodes (`sizeS`) compiles to fewer than `2 ^ 32` bytes. -/
theorem encodeL_size_lt {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    (hs : sizeS s < 200000) : (encode M).size < 2 ^ 32 := by
  obtain ⟨h32, hn, body, hb, rfl⟩ := compileL_ok hc
  have hok := okSL hL h32 hn s 0 body hb (by simpa using hd)
  have hall : okL (prologue L ++ body ++ epilogue L) = true := by
    simp [okL_append, hok, okL_prologue hL h32 hn, okL_epilogue hL h32 hn]
  have h1 := eL_length _ hall
  have h2 := countSL s 0 body hb
  have hp : countL (prologue L) = 3 * L.hidden :=
    countL_flatMap_range loadSlot 3 (fun _ => rfl) L.hidden
  have he : countL (epilogue L) = 3 * L.hidden :=
    countL_flatMap_range storeSlot 3 (fun _ => rfl) L.hidden
  have hh := hL.hidden_le
  simp only [maxLocals] at hn
  have h3 := encode_size_leN (pagesFor L.size) (n := 4 + L.nslots) (by omega) (by omega)
    (prologue L ++ body ++ epilogue L)
  have h4 := pagesFor_le h32
  rw [countL_append, countL_append, hp, he] at h1
  rw [modOfL_eq]
  exact Nat.lt_of_le_of_lt h3 (by omega)

/-- `decode_encodeL` with the size bound from the program's size. -/
theorem decode_encodeL_size {L : Layout} {s : Stmt} {M : Module} (hL : LayoutWF L)
    (hd : L.hidden + 3 * loopDepth s ≤ L.nslots) (hc : compileL L s = .ok M)
    (hs : sizeS s < 200000) : decode (encode M) = .ok M :=
  decode_encodeL hL hd hc (encodeL_size_lt hL hd hc hs)

/-- `decode_encodeL_size` for the layout `emit-wasm` uses. -/
theorem decode_encodeL_size_layout {s : Stmt} {caps : List (Arr × Nat)} {M : Module}
    (hc : compileL (layout s caps) s = .ok M) (hs : sizeS s < 200000) :
    decode (encode M) = .ok M :=
  decode_encodeL_size (layout_wf s caps) (layout_hd s caps) hc hs

end WasmProof
