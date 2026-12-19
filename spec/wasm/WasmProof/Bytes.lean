import Wasm.Binary
import WasmEmit.Encode

/-!
# Reading bytes back

The first half of the proof that `Wasm.Binary.decode` reads back what `WasmEmit.encode` writes.

- `Lst b`: the bytes of `b` as a list. The encoder's functions append to a `ByteArray`; their
  `lst_` lemmas give the bytes they append as a list (`ulebL`, `slebL`).
- `Reads p L x`: the decoder `p`, run on any buffer that holds `L` at the position, inside the
  limit, reads `L` and returns `x`, and changes nothing in the state but the position.
  `Reads.bind` joins two of them.
- `reads_lebU`, `reads_lebS`: LEB128 numbers. `reads_u32`, `reads_u64`, `reads_s32`, `reads_s64`
  for the numbers the encoder writes; `i32_roundtrip` and `i64_roundtrip` for constants.
- `reads_bytes`, `reads_name`, `reads_vec`: raw bytes, names and vectors.
-/

namespace WasmProof

open Wasm Wasm.Binary WasmEmit

/-- `simp` with the definitions of the decoder's monad unfolded. -/
macro "dec_simp" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [get, set, read, readThe, getThe, MonadStateOf.get, MonadReaderOf.read,
      StateT.get, EStateM.get, EStateM.set, bind, EStateM.bind, ReaderT.bind, ReaderT.read, pure,
      EStateM.pure, ReaderT.pure, MonadStateOf.set, monadLift, MonadLift.monadLift,
      ReaderT.instMonadLift, liftM, $args,*])

/-- `p` run on the buffer `B` from the state `s` returns `x` in the state `s'`. -/
def RunsD {α : Type} (p : Dec α) (B : ByteArray) (s : DState) (x : α) (s' : DState) : Prop :=
  p B s = .ok x s'

/-! ## Byte lists -/

/-- The bytes of `b`, as a list. -/
def Lst (b : ByteArray) : List UInt8 := b.data.toList

@[simp] theorem lst_push (b : ByteArray) (x : UInt8) : Lst (b.push x) = Lst b ++ [x] := by
  simp [Lst, ByteArray.data_push]

@[simp] theorem lst_append (a b : ByteArray) : Lst (a ++ b) = Lst a ++ Lst b := by
  simp [Lst]

@[simp] theorem lst_empty : Lst ByteArray.empty = [] := rfl

theorem lst_length (b : ByteArray) : (Lst b).length = b.size := by
  simp only [Lst, Array.length_toList]; rfl

/-- `B` holds `L` at `pos`. -/
def At (B : ByteArray) (pos : Nat) (L : List UInt8) : Prop :=
  ∃ post, (Lst B).drop pos = L ++ post

theorem At.get {B : ByteArray} {pos : Nat} {x : UInt8} {L : List UInt8} (h : At B pos (x :: L)) :
    B.get! pos = x := by
  obtain ⟨post, h⟩ := h
  have : (Lst B)[pos]? = some x := by
    have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  simp only [Lst, Array.getElem?_toList] at this
  show B.data[pos]! = x
  rw [getElem!_def, this]

theorem At.left {B : ByteArray} {pos : Nat} {L₁ L₂ : List UInt8} (h : At B pos (L₁ ++ L₂)) :
    At B pos L₁ := by
  obtain ⟨post, h⟩ := h
  exact ⟨L₂ ++ post, by rw [h, List.append_assoc]⟩

theorem At.right {B : ByteArray} {pos : Nat} {L₁ L₂ : List UInt8} (h : At B pos (L₁ ++ L₂)) :
    At B (pos + L₁.length) L₂ := by
  obtain ⟨post, h⟩ := h
  refine ⟨post, ?_⟩
  rw [← List.drop_drop, h, List.append_assoc, List.drop_left]

theorem At.extract {B : ByteArray} {pos : Nat} {L : List UInt8} (h : At B pos L) :
    B.extract pos (pos + L.length) = ⟨L.toArray⟩ := by
  obtain ⟨post, h⟩ := h
  apply ByteArray.ext
  apply Array.ext'
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop]
  have : (Lst B).drop pos = L ++ post := h
  simp only [Lst] at this
  rw [Nat.add_sub_cancel_left, this, List.take_left]

/-! ## Decoders that read a list of bytes -/

/-- `p` reads the bytes `L` and returns `x`. -/
def Reads {α : Type} (p : Dec α) (L : List UInt8) (x : α) : Prop :=
  ∀ (B : ByteArray) (s : DState), At B s.pos L → s.pos + L.length ≤ s.lim → s.outside = none →
    RunsD p B s x { s with pos := s.pos + L.length }

theorem Reads.bind {α β : Type} {p : Dec α} {f : α → Dec β} {L₁ L₂ : List UInt8} {x : α} {y : β}
    (h₁ : Reads p L₁ x) (h₂ : Reads (f x) L₂ y) : Reads (p >>= f) (L₁ ++ L₂) y := by
  intro B s hA hl ho
  simp only [List.length_append] at hl
  have r₁ := h₁ B s hA.left (by omega) ho
  have r₂ := h₂ B { s with pos := s.pos + L₁.length } hA.right (by simp; omega) ho
  unfold RunsD at *
  change EStateM.bind (p B) (fun a => f a B) s = _
  simp only [EStateM.bind, r₁, r₂, List.length_append, Nat.add_assoc]

theorem Reads.pure {α : Type} (x : α) : Reads (Pure.pure x : Dec α) [] x := by
  intro B s _ _ _
  rfl

theorem Reads.cast {α : Type} {p : Dec α} {L L' : List UInt8} {x : α} (h : Reads p L x)
    (e : L = L') : Reads p L' x := e ▸ h

theorem Reads.byte (x : UInt8) : Reads Binary.byte [x] x := by
  intro B s hA hl _
  have hlt : s.pos < s.lim := by simp at hl; omega
  have hg := At.get hA
  unfold RunsD Binary.byte
  dec_simp [hlt, hg]

theorem Reads.peek {β : Type} {f : UInt8 → Dec β} {x : UInt8} {L : List UInt8} {y : β}
    (h : Reads (f x) (x :: L) y) : Reads (Binary.peek >>= f) (x :: L) y := by
  intro B s hA hl ho
  have hlt : s.pos < s.lim := by simp at hl; omega
  have hg := At.get hA
  have r := h B s hA hl ho
  unfold RunsD Binary.peek at *
  dec_simp [hlt, hg, r]

theorem reads_bytes (L : List UInt8) : Reads (bytes L.length) L ⟨L.toArray⟩ := by
  intro B s hA hl _
  have he := At.extract hA
  unfold RunsD bytes
  dec_simp [hl, he]

/-! ## Unsigned LEB128 -/

/-- The bytes of `uleb`. -/
def ulebL (n : Nat) : List UInt8 :=
  if n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: ulebL (n / 128)
termination_by n
decreasing_by omega

@[simp] theorem lst_uleb (n : Nat) : ∀ b, Lst (uleb b n) = Lst b ++ ulebL n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b
    rw [uleb, ulebL]
    by_cases h : n < 128
    · simp only [h, dite_true, ite_true, lst_push]
    · simp only [h, dite_false, ite_false]
      rw [ih (n / 128) (by omega), lst_push, List.append_assoc]
      rfl

theorem ulebL_ne_nil (n : Nat) : ulebL n ≠ [] := by
  rw [ulebL]; split <;> simp

theorem toNat_toUInt8 {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp [Nat.toUInt8_eq, Nat.mod_eq_of_lt h]

theorem reads_lebU (n : Nat) : ∀ (fuel bits acc mult : Nat), n < 2 ^ bits → bits ≤ 7 * fuel →
    1 ≤ fuel → Reads (lebU fuel bits acc mult) (ulebL n) (acc + n * mult) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro fuel bits acc mult hn hb hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [ulebL]
    by_cases h : n < 128
    · simp only [h, ite_true]
      have e : [n.toUInt8] = [n.toUInt8] ++ [] := rfl
      rw [e]
      unfold lebU
      refine Reads.bind (Reads.byte _) ?_
      simp only [toNat_toUInt8 (by omega : n < 256), h, ite_true, hn]
      exact Reads.pure _
    · simp only [h, ite_false]
      have hb8 : 7 < bits := by
        rcases Nat.lt_or_ge 7 bits with h' | h'
        · exact h'
        · have : 2 ^ bits ≤ 2 ^ 7 := Nat.pow_le_pow_right (by omega) h'
          omega
      have e : (n % 128 + 128).toUInt8 :: ulebL (n / 128) =
          [(n % 128 + 128).toUInt8] ++ ulebL (n / 128) := rfl
      rw [e]
      unfold lebU
      refine Reads.bind (Reads.byte _) ?_
      have hlt : ¬ (n % 128 + 128 < 128) := by omega
      simp only [toNat_toUInt8 (by omega : n % 128 + 128 < 256), hlt, ite_false, hb8, ite_true,
        Nat.add_sub_cancel]
      have hp : 2 ^ bits = 2 ^ (bits - 7) * 128 := by
        rw [show bits = (bits - 7) + 7 by omega, Nat.pow_add]; simp
      have := ih (n / 128) (by omega) fuel (bits - 7) (acc + n % 128 * mult) (mult * 128)
        (by omega) (by omega) (by omega)
      have e2 : acc + n % 128 * mult + n / 128 * (mult * 128) = acc + n * mult := by
        have := Nat.div_add_mod n 128
        rw [Nat.mul_comm mult 128, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul,
          Nat.mul_comm (n / 128) 128, Nat.add_comm (n % 128), this]
      rw [e2] at this
      exact this

theorem reads_u32 {n : Nat} (h : n < 2 ^ 32) : Reads u32 (ulebL n) n := by
  have := reads_lebU n 32 32 0 1 h (by omega) (by omega)
  unfold u32; simpa using this

theorem reads_u64 {n : Nat} (h : n < 2 ^ 64) : Reads u64 (ulebL n) n := by
  have := reads_lebU n 64 64 0 1 h (by omega) (by omega)
  unfold u64; simpa using this

/-! ## Signed LEB128 -/

/-- The bytes of `slebAux`. -/
def slebL : Nat → Int → List UInt8
  | 0, _ => []
  | fuel + 1, v =>
    if (v / 128 = 0 ∧ (v % 128).toNat < 64) ∨ (v / 128 = -1 ∧ 64 ≤ (v % 128).toNat) then
      [(v % 128).toNat.toUInt8]
    else ((v % 128).toNat + 128).toUInt8 :: slebL fuel (v / 128)

@[simp] theorem lst_slebAux : ∀ (fuel : Nat) (b : ByteArray) (v : Int),
    Lst (slebAux fuel b v) = Lst b ++ slebL fuel v
  | 0, b, v => by simp [slebAux, slebL]
  | fuel + 1, b, v => by
    rw [slebAux, slebL]
    split
    · simp
    · rw [lst_slebAux fuel, lst_push, List.append_assoc]; rfl

theorem reads_lebS : ∀ (fuelE fuelD bits : Nat) (acc : Int) (mult : Nat) (v : Int),
    -((2 ^ (bits - 1) : Nat) : Int) ≤ v → v < ((2 ^ (bits - 1) : Nat) : Int) →
    -((2 ^ (7 * fuelE - 1) : Nat) : Int) ≤ v → v < ((2 ^ (7 * fuelE - 1) : Nat) : Int) →
    bits ≤ 7 * fuelD → 1 ≤ bits → 1 ≤ fuelE →
    Reads (lebS fuelD bits acc mult) (slebL fuelE v) (acc + v * mult)
  | 0, _, _, _, _, _, _, _, _, _, _, _, hf => absurd hf (by omega)
  | fuelE + 1, fuelD, bits, acc, mult, v, h1, h2, h3, h4, hb, hb1, _ => by
    obtain ⟨fuelD, rfl⟩ : ∃ f, fuelD = f + 1 := ⟨fuelD - 1, by omega⟩
    rw [slebL]
    have hlow : 0 ≤ v % 128 := Int.emod_nonneg _ (by decide)
    have hlow' : v % 128 < 128 := Int.emod_lt_of_pos _ (by decide)
    have hv : v = 128 * (v / 128) + v % 128 := by omega
    have hn : (((v % 128).toNat : Nat) : Int) = v % 128 := Int.toNat_of_nonneg hlow
    split
    · rename_i hc
      have e : [(v % 128).toNat.toUInt8] = [(v % 128).toNat.toUInt8] ++ [] := rfl
      rw [e]
      unfold lebS
      refine Reads.bind (Reads.byte _) ?_
      rw [toNat_toUInt8 (by omega)]
      rcases hc with ⟨hr, hl⟩ | ⟨hr, hl⟩
      · have hlt : (v % 128).toNat < 2 ^ (bits - 1) := by omega
        simp only [hl, hlt, ite_true]
        have : acc + (((v % 128).toNat : Nat) : Int) * mult = acc + v * mult := by
          have hvv : v % 128 = v := by omega
          rw [hn, hvv]
        rw [this]; exact Reads.pure _
      · have hl2 : ¬ (v % 128).toNat < 64 := by omega
        have hl3 : (v % 128).toNat < 128 := by omega
        have hl4 : 128 ≤ (v % 128).toNat + 2 ^ (bits - 1) := by omega
        simp only [hl2, hl3, hl4, ite_true, ite_false]
        have : acc + ((((v % 128).toNat : Nat) : Int) - 128) * mult = acc + v * mult := by
          have hvv : v % 128 - 128 = v := by omega
          rw [hn, hvv]
        rw [this]; exact Reads.pure _
    · rename_i hc
      have e : ((v % 128).toNat + 128).toUInt8 :: slebL fuelE (v / 128) =
          [((v % 128).toNat + 128).toUInt8] ++ slebL fuelE (v / 128) := rfl
      rw [e]
      unfold lebS
      refine Reads.bind (Reads.byte _) ?_
      rw [toNat_toUInt8 (by omega)]
      have hb8 : bits > 7 := by
        rcases Nat.lt_or_ge 7 bits with h' | h'
        · exact h'
        · have : 2 ^ (bits - 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
          exfalso; apply hc; omega
      have hl2 : ¬ (v % 128).toNat + 128 < 64 := by omega
      have hl3 : ¬ (v % 128).toNat + 128 < 128 := by omega
      simp only [hl2, hl3, hb8, ite_true, ite_false, Nat.add_sub_cancel]
      have hp : 2 ^ (bits - 1) = 2 ^ (bits - 7 - 1) * 128 := by
        rw [show bits - 1 = (bits - 7 - 1) + 7 by omega, Nat.pow_add]; try simp
      have hf1 : 1 ≤ fuelE := by
        rcases Nat.lt_or_ge 0 fuelE with h' | h'
        · exact h'
        · exfalso; apply hc
          have : fuelE = 0 := by omega
          subst this
          simp at h3 h4
          omega
      have hq : 2 ^ (7 * (fuelE + 1) - 1) = 2 ^ (7 * fuelE - 1) * 128 := by
        rw [show 7 * (fuelE + 1) - 1 = (7 * fuelE - 1) + 7 by omega, Nat.pow_add]; try simp
      have := reads_lebS fuelE fuelD (bits - 7) (acc + (((v % 128).toNat : Nat) : Int) * mult)
        (mult * 128) (v / 128) (by push_cast [hp] at h1 ⊢; omega) (by push_cast [hp] at h2 ⊢; omega)
        (by push_cast [hq] at h3 ⊢; omega) (by push_cast [hq] at h4 ⊢; omega) (by omega) (by omega)
        hf1
      have e2 : acc + (((v % 128).toNat : Nat) : Int) * mult + v / 128 * ((mult * 128 : Nat) : Int)
          = acc + v * mult := by
        rw [hn]
        conv => rhs; rw [hv]
        push_cast
        rw [Int.add_mul, Int.mul_comm 128 (v / 128), Int.mul_assoc, Int.mul_comm 128]
        omega
      rw [e2] at this
      exact this

/-- The encoder's signed reading of a `bits`-bit word lies in the signed range. -/
theorem signed_range {bits n : Nat} (hb : 1 ≤ bits) (h : n < 2 ^ bits) :
    -((2 ^ (bits - 1) : Nat) : Int) ≤ signed bits n ∧ signed bits n < ((2 ^ (bits - 1) : Nat) : Int) := by
  have hp : (2 : Int) ^ bits = 2 ^ (bits - 1) * 2 := by
    rw [show bits = (bits - 1) + 1 by omega, Int.pow_succ]; try simp
  have h' : (n : Int) < 2 ^ bits := by exact_mod_cast h
  unfold signed
  push_cast
  split
  · rename_i hlt
    have : (n : Int) < 2 ^ (bits - 1) := by exact_mod_cast hlt
    omega
  · rename_i hlt
    have : ¬ (n : Int) < 2 ^ (bits - 1) := by exact_mod_cast hlt
    omega

theorem reads_s64 {n : Nat} (h : n < 2 ^ 64) : Reads s64 (slebL 10 (signed 64 n)) (signed 64 n) := by
  have hr := signed_range (bits := 64) (by omega) h
  have := reads_lebS 10 64 64 0 1 (signed 64 n) hr.1 hr.2 (by have := hr.1; simp at this ⊢; omega)
    (by have := hr.2; simp at this ⊢; omega) (by omega) (by omega) (by omega)
  unfold s64; simpa using this

theorem reads_s32 {n : Nat} (h : n < 2 ^ 32) : Reads s32 (slebL 10 (signed 32 n)) (signed 32 n) := by
  have hr := signed_range (bits := 32) (by omega) h
  have := reads_lebS 10 32 32 0 1 (signed 32 n) hr.1 hr.2 (by have := hr.1; simp at this ⊢; omega)
    (by have := hr.2; simp at this ⊢; omega) (by omega) (by omega) (by omega)
  unfold s32; simpa using this

theorem i64_roundtrip (w : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (signed 64 w.toNat)) = w := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofBitVec, BitVec.toNat_ofInt]
  have := w.toNat_lt
  unfold signed
  split <;> omega

theorem i32_roundtrip (w : UInt32) :
    UInt32.ofBitVec (BitVec.ofInt 32 (signed 32 w.toNat)) = w := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_ofBitVec, BitVec.toNat_ofInt]
  have := w.toNat_lt
  unfold signed
  split <;> omega

/-! ## Names and vectors -/

theorem byteArray_toList (b : ByteArray) : b.toList = b.data.toList := by
  have hlen : b.data.toList.length = b.size := by simp only [Array.length_toList]; rfl
  have key : ∀ k i (r : List UInt8), b.size - i = k →
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i r h
      rw [ByteArray.toList.loop]
      have h1 : ¬ i < b.size := by omega
      have h2 : b.data.toList.length ≤ i := by omega
      simp [h1, List.drop_eq_nil_of_le h2]
    | succ k ih =>
      intro i r h
      rw [ByteArray.toList.loop]
      have h1 : i < b.size := by omega
      simp only [h1, ite_true]
      rw [ih (i + 1) _ (by omega)]
      have h2 : i < b.data.toList.length := by omega
      rw [List.drop_eq_getElem_cons h2]
      have h3 : i < b.data.size := h1
      simp [ByteArray.get!, getElem!_pos b.data i h3]
  show ByteArray.toList.loop b 0 [] = _
  simpa using key _ 0 [] rfl


theorem reads_name {L : List UInt8} {str : String} (hn : L.length < 2 ^ 32) (hv : utf8Valid L = true)
    (hs : String.fromUTF8? ⟨L.toArray⟩ = some str) : Reads name (ulebL L.length ++ L) str := by
  unfold name
  refine Reads.cast (L := ulebL L.length ++ (L ++ [])) ?_ (by simp)
  refine Reads.bind (reads_u32 hn) ?_
  refine Reads.bind (reads_bytes L) ?_
  have hv' : utf8Valid (ByteArray.mk L.toArray).toList = true := by
    rw [byteArray_toList]; simpa using hv
  simp only [hv', ite_true, hs, Option.getD_some]
  exact Reads.pure _

theorem reads_forIn {α : Type} (p : Dec α) (enc : α → List UInt8) :
    ∀ (xs : List α) (start : Nat) (acc : Array α), (∀ x ∈ xs, Reads p (enc x) x) →
    Reads (forIn (m := Dec) (List.range' start xs.length) acc
      (fun _ (r : Array α) => do let y ← p; Pure.pure (ForInStep.yield (r.push y))))
      (xs.flatMap enc) (acc ++ xs.toArray)
  | [], start, acc, _ => by simpa using Reads.pure acc
  | x :: xs, start, acc, h => by
    simp only [List.length_cons, List.range'_succ, List.forIn_cons, List.flatMap_cons, bind_assoc,
      pure_bind]
    rw [show acc ++ (x :: xs).toArray = acc.push x ++ xs.toArray by simp]
    refine Reads.bind (h x (by simp)) ?_
    exact reads_forIn p enc xs (start + 1) (acc.push x) (fun y hy => h y (by simp [hy]))

theorem reads_vec {α : Type} (p : Dec α) (enc : α → List UInt8) (xs : List α)
    (hn : xs.length < 2 ^ 32) (h : ∀ x ∈ xs, Reads p (enc x) x) :
    Reads (Binary.vec p) (ulebL xs.length ++ xs.flatMap enc) xs.toArray := by
  unfold Binary.vec
  refine Reads.bind (reads_u32 hn) ?_
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have e : xs.flatMap enc = xs.flatMap enc ++ [] := by simp
  rw [e]
  refine Reads.bind ?_ (Reads.pure _)
  have := reads_forIn p enc xs 0 #[] h
  simpa [Std.Legacy.Range.size] using this

end WasmProof
