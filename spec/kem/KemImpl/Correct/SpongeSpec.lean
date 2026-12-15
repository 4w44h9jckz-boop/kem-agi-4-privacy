import KemImpl.Correct.Views

/-!
# The sponge of FIPS 202, byte by byte

Closed forms for `KemSpec.Keccak`'s sponge, for the proof that the program `spongeS` computes
it: `squeeze` as bytes of iterated permutations (`squeeze_eq`), `pad` as a function of the
index (`pad_data`), `absorb` as a fold of blocks XORed in byte by byte (`absorb_eq`).
-/

namespace KemImpl.Correct.Sponge
open KemSpec KemSpec.Keccak

def byteAt (s : Lanes) (j : Nat) : UInt8 := (s[j / 8]! >>> (8 * (j % 8)).toUInt64).toUInt8

def sqBody (rate n : Nat) (_ : Unit) (st : Bytes × Lanes) : Id (ForInStep (Bytes × Lanes)) :=
  if st.1.size < n then
    if (st.1 ++ lanesToBytes st.2 (min rate (n - st.1.size))).size < n then
      pure (.yield (st.1 ++ lanesToBytes st.2 (min rate (n - st.1.size)), keccakF st.2))
    else pure (.yield (st.1 ++ lanesToBytes st.2 (min rate (n - st.1.size)), st.2))
  else pure (.done st)

theorem squeeze_eq_loop (rate : Nat) (s : Lanes) (n : Nat) :
    squeeze rate s n = (Id.run (forIn Lean.Loop.mk (ByteArray.emptyWithCapacity n, s) (sqBody rate n))).1 := by
  rfl

theorem loop_step (rate n : Nat) (st : Bytes × Lanes) :
    Id.run (forIn Lean.Loop.mk st (sqBody rate n)) =
      match Id.run (sqBody rate n () st) with
      | .done v => v
      | .yield v => Id.run (forIn Lean.Loop.mk v (sqBody rate n)) := by
  rw [show forIn Lean.Loop.mk st (sqBody rate n) = Lean.Loop.forIn Lean.Loop.mk st (sqBody rate n) from rfl,
    Lean.Loop.forIn_eq_of_monadTail]
  simp only [Id.run, bind]
  generalize sqBody rate n () st = x
  cases x <;> rfl

/-- `keccakF` applied `t` times. -/
def iterF : Nat → Lanes → Lanes
  | 0, s => s
  | t + 1, s => iterF t (keccakF s)

/-- `r` bytes of output from state `s`: byte `i` is byte `i mod rate` of `keccakF^(i / rate) s`. -/
def sqOut (rate : Nat) (s : Lanes) (r : Nat) : Bytes :=
  ⟨Array.ofFn (n := r) fun i => byteAt (iterF (i.val / rate) s) (i.val % rate)⟩

theorem size_lanesToBytes (s : Lanes) (n : Nat) : (lanesToBytes s n).size = n := by
  simp [lanesToBytes, ByteArray.size]

theorem size_sqOut (rate : Nat) (s : Lanes) (r : Nat) : (sqOut rate s r).size = r := by
  simp [sqOut, ByteArray.size]

theorem bytes_ext {a b : Bytes} (h : a.data = b.data) : a = b := by
  cases a; cases b; simp_all

theorem sqOut_small (rate : Nat) (s : Lanes) (r : Nat) (hr : r ≤ rate) :
    lanesToBytes s r = sqOut rate s r := by
  apply bytes_ext
  simp only [lanesToBytes, sqOut]
  apply Array.ext (by simp)
  intro i h1 _
  simp only [Array.size_ofFn] at h1
  simp only [Array.getElem_ofFn, byteAt]
  rw [Nat.div_eq_of_lt (show i < rate by omega), Nat.mod_eq_of_lt (show i < rate by omega)]
  rfl

theorem sqOut_big (rate : Nat) (s : Lanes) (r : Nat) (hr : rate < r) (h0 : 0 < rate) :
    lanesToBytes s rate ++ sqOut rate (keccakF s) (r - rate) = sqOut rate s r := by
  apply bytes_ext
  simp only [ByteArray.data_append, lanesToBytes, sqOut]
  apply Array.ext (by simp; omega)
  intro i h1 _
  simp only [Array.size_append, Array.size_ofFn] at h1
  rw [Array.getElem_append]
  split
  · rename_i h
    simp only [Array.size_ofFn] at h
    simp only [Array.getElem_ofFn, byteAt]
    rw [Nat.div_eq_of_lt (show i < rate from h), Nat.mod_eq_of_lt (show i < rate from h)]
    rfl
  · rename_i h
    simp only [Array.size_ofFn] at h
    simp only [Array.getElem_ofFn, byteAt, Array.size_ofFn]
    have e1 : i / rate = (i - rate) / rate + 1 := Nat.div_eq_sub_div h0 (by omega)
    have e2 : i % rate = (i - rate) % rate := Nat.mod_eq_sub_mod (by omega)
    rw [e1, e2]; rfl

theorem loop_eq (rate n : Nat) (h0 : 0 < rate) : ∀ m (out : Bytes) (s : Lanes), n - out.size = m →
    (Id.run (forIn Lean.Loop.mk (out, s) (sqBody rate n))).1 = out ++ sqOut rate s (n - out.size) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
  intro out s hm
  rw [loop_step]
  by_cases h1 : out.size < n
  · by_cases h2 : (out ++ lanesToBytes s (min rate (n - out.size))).size < n
    · have hb : Id.run (sqBody rate n () (out, s)) =
          .yield (out ++ lanesToBytes s (min rate (n - out.size)), keccakF s) := by
        unfold sqBody; rw [ite_eq_left h1, ite_eq_left h2]; rfl
      rw [hb]
      dsimp only
      have hs := h2
      rw [ByteArray.size_append, size_lanesToBytes] at hs
      have hlt : rate < n - out.size := by omega
      have hsz : (out ++ lanesToBytes s (min rate (n - out.size))).size = out.size + rate := by
        rw [ByteArray.size_append, size_lanesToBytes, Nat.min_eq_left (by omega)]
      have hih := ih (n - (out ++ lanesToBytes s (min rate (n - out.size))).size)
        (by rw [hsz]; omega) (out ++ lanesToBytes s (min rate (n - out.size))) (keccakF s) rfl
      rw [hih, ByteArray.append_assoc, hsz, Nat.min_eq_left (Nat.le_of_lt hlt),
        show n - (out.size + rate) = n - out.size - rate by omega, sqOut_big _ _ _ hlt h0]
    · have hb : Id.run (sqBody rate n () (out, s)) =
          .yield (out ++ lanesToBytes s (min rate (n - out.size)), s) := by
        unfold sqBody; rw [ite_eq_left h1, ite_eq_right h2]; rfl
      rw [hb]
      dsimp only
      rw [loop_step]
      have hb2 : Id.run (sqBody rate n () (out ++ lanesToBytes s (min rate (n - out.size)), s)) =
          .done (out ++ lanesToBytes s (min rate (n - out.size)), s) := by
        unfold sqBody; rw [ite_eq_right h2]; rfl
      rw [hb2]
      dsimp only
      have hs := h2
      rw [ByteArray.size_append, size_lanesToBytes] at hs
      rw [Nat.min_eq_right (show n - out.size ≤ rate by omega),
        sqOut_small rate s (n - out.size) (by omega)]
  · have hb : Id.run (sqBody rate n () (out, s)) = .done (out, s) := by
      unfold sqBody; rw [ite_eq_right h1]; rfl
    rw [hb]
    dsimp only
    rw [show n - out.size = 0 by omega]
    apply bytes_ext
    simp [sqOut]

theorem squeeze_eq (rate : Nat) (s : Lanes) (n : Nat) (h0 : 0 < rate) :
    squeeze rate s n = sqOut rate s n := by
  rw [squeeze_eq_loop, loop_eq rate n h0 _ _ _ rfl]
  apply bytes_ext
  simp only [ByteArray.data_append, ByteArray.emptyWithCapacity, sqOut]
  exact Array.empty_append

theorem bsize (b : Bytes) : b.size = b.data.size := rfl
theorem bget! (b : Bytes) (i : Nat) : b[i]! = b.data[i]! := by
  by_cases h : i < b.size
  · rw [getElem!_pos b i h, getElem!_pos b.data i h]; rfl
  · rw [getElem!_neg b i h, getElem!_neg b.data i h]
theorem bset! (b : Bytes) (i : Nat) (x : UInt8) : (b.set! i x).data = b.data.set! i x := rfl

theorem foldl_push0 (l : List Nat) (p : Bytes) :
    (l.foldl (fun p _ => p.push 0) p).data = p.data ++ Array.replicate l.length 0 := by
  induction l generalizing p with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, ByteArray.data_push, List.length_cons]
    rw [Array.push_eq_append, Array.append_assoc]
    congr 1
    rw [Array.replicate_succ']

/-- The padded message's bytes. -/
def padByte (rate : Nat) (ds : UInt8) (m : Bytes) (i : Nat) : UInt8 :=
  if i < m.size then m[i]!
  else if i = m.size then (if rate - m.size % rate = 1 then ds ||| 0x80 else ds)
  else if i = m.size + (rate - m.size % rate) - 1 then 0x80 else 0

theorem pad_data (rate : Nat) (ds : UInt8) (m : Bytes) (hr : 0 < rate) :
    (pad rate ds m).data = Array.ofFn (n := m.size + (rate - m.size % rate))
      fun i => padByte rate ds m i.val := by
  have hloop : ∀ (q : Nat) (p : Bytes), (forIn (m := Id) [1:q] p (fun _ p => pure (ForInStep.yield (p.push 0)))).run.data
      = p.data ++ Array.replicate (q - 1) 0 := by
    intro q p
    rw [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
    simp only [Id.run_pure, foldl_push0, List.length_range']
    simp [Std.Legacy.Range.size]
  have hpad : pad rate ds m =
      (fun (P : Bytes) => P.set! (P.size - 1) (P[P.size - 1]! ||| 128))
        (forIn (m := Id) [1:rate - m.size % rate] (m.push ds)
          (fun _ p => pure (ForInStep.yield (p.push 0)))).run := rfl
  rw [hpad]
  unfold padByte
  obtain ⟨q, hq⟩ : ∃ q, q = rate - m.size % rate := ⟨_, rfl⟩
  rw [← hq]
  have hq1 : 1 ≤ q := by rw [hq]; have := Nat.mod_lt m.size hr; omega
  have hd := hloop q (m.push ds)
  generalize (forIn (m := Id) [1:q] (m.push ds) (fun _ p => pure (ForInStep.yield (p.push 0)))).run = P at hd
  dsimp only
  clear hpad hloop hq
  simp only [bsize, bget!, bset!, ByteArray.data_push] at hd ⊢
  rw [hd]
  have hms : m.size = m.data.size := rfl

  have hsz : (m.data.push ds ++ Array.replicate (q - 1) 0).size = m.data.size + q := by simp; omega
  have hget : ∀ j < m.data.size + q, (m.data.push ds ++ Array.replicate (q - 1) 0)[j]! =
      if j < m.data.size then m.data[j]! else if j = m.data.size then ds else 0 := by
    intro j hj
    rw [getElem!_pos _ j (by omega), Array.getElem_append]
    split
    · rename_i h3
      rw [Array.getElem_push]
      split
      · rename_i h4; rw [getElem!_pos m.data j h4]
      · rename_i h4; simp at h3; rw [ite_eq_left (by rw [← hms]; omega)]
    · rename_i h3
      simp at h3
      rw [Array.getElem_replicate, ite_eq_right (by omega), ite_eq_right (by omega)]
  generalize m.data.push ds ++ Array.replicate (q - 1) 0 = A at hsz hget
  rw [hsz]
  apply Array.ext
  · simp [hsz]
  · intro i h1 h2
    simp only [Array.size_ofFn] at h2
    rw [Array.getElem_ofFn]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds (by omega)]
    split
    · rename_i he
      rw [hget _ (by omega)]
      by_cases hq' : q = 1
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hq']
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
    · rename_i he
      rw [← getElem!_pos A i (by omega), hget i (by omega)]
      split
      · rfl
      · split
        · rw [ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega)]

/-! ## XOR into the state, byte by byte -/

/-- XOR byte `b` into byte `i` of the state (little-endian lanes). -/
def stepX (s : Lanes) (b : UInt8) (i : Nat) : Lanes :=
  s.set! (i / 8) (s[i / 8]! ^^^ (b.toUInt64 <<< (8 * (i % 8)).toUInt64))

theorem size_stepX (s : Lanes) (b : UInt8) (i : Nat) : (stepX s b i).size = s.size := by
  simp [stepX]

theorem stepX_get (s : Lanes) (b : UInt8) (i k : Nat) (hi : i / 8 < s.size) :
    (stepX s b i)[k]! = if k = i / 8 then s[i / 8]! ^^^ (b.toUInt64 <<< (8 * (i % 8)).toUInt64)
      else s[k]! := by
  unfold stepX
  generalize s[i / 8]! ^^^ (b.toUInt64 <<< (8 * (i % 8)).toUInt64) = w
  rw [Array.set!_eq_setIfInBounds]
  by_cases hk : k = i / 8
  · subst hk
    rw [ite_eq_left rfl, getElem!_pos (s.setIfInBounds (i / 8) w) (i / 8) (by simpa using hi),
      Array.getElem_setIfInBounds_self]
  · rw [ite_eq_right hk]
    by_cases hk2 : k < s.size
    · rw [getElem!_pos (s.setIfInBounds (i / 8) w) k (by simpa using hk2),
        Array.getElem_setIfInBounds_ne _ (Ne.symm hk), getElem!_pos s k hk2]
    · rw [getElem!_neg (s.setIfInBounds (i / 8) w) k (by simpa using hk2), getElem!_neg s k hk2]

theorem lanes_eq_of_get (a b : Lanes) (h1 : a.size = b.size) (h : ∀ k < a.size, a[k]! = b[k]!) :
    a = b := by
  apply Array.ext h1
  intro k hk1 hk2
  have := h k hk1
  rwa [getElem!_pos a k hk1, getElem!_pos b k hk2] at this

theorem stepX_zero (s : Lanes) (i : Nat) (hi : i / 8 < s.size) : stepX s 0 i = s := by
  apply lanes_eq_of_get _ _ (size_stepX _ _ _)
  intro k hk
  rw [stepX_get _ _ _ _ hi]
  split
  · rename_i h; subst h; simp
  · rfl

theorem stepX_stepX (s : Lanes) (a b : UInt8) (i : Nat) (hi : i / 8 < s.size) :
    stepX (stepX s a i) b i = stepX s (a ^^^ b) i := by
  apply lanes_eq_of_get _ _ (by simp [size_stepX])
  intro k hk
  rw [stepX_get (stepX s a i) b i k (by rw [size_stepX]; exact hi), stepX_get s (a ^^^ b) i k hi]
  split
  · rw [stepX_get s a i (i / 8) hi, ite_eq_left rfl, UInt8.toUInt64_xor, UInt64.shiftLeft_xor,
      UInt64.xor_assoc]
  · rename_i h
    rw [stepX_get s a i k hi, ite_eq_right h]

/-- The XOR of the bytes `bytes i` (`i < n`) into bytes `0 .. n` of the state. -/
def xorPrefix (s : Lanes) (bytes : Nat → UInt8) (n : Nat) : Lanes :=
  (List.range n).foldl (fun s i => stepX s (bytes i) i) s

theorem xorPrefix_succ (s : Lanes) (bytes : Nat → UInt8) (n : Nat) :
    xorPrefix s bytes (n + 1) = stepX (xorPrefix s bytes n) (bytes n) n := by
  simp [xorPrefix, List.range_succ, List.foldl_append]

theorem size_xorPrefix (s : Lanes) (bytes : Nat → UInt8) (n : Nat) :
    (xorPrefix s bytes n).size = s.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xorPrefix_succ, size_stepX, ih]

theorem xorPrefix_congr (s : Lanes) (f g : Nat → UInt8) (n : Nat) (h : ∀ i < n, f i = g i) :
    xorPrefix s f n = xorPrefix s g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorPrefix_succ, xorPrefix_succ, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Zero bytes change nothing. -/
theorem xorPrefix_zeros (s : Lanes) (f : Nat → UInt8) (a n : Nat) (hs : s.size = 25)
    (hn : n ≤ 200) (han : a ≤ n) (h0 : ∀ i, a ≤ i → i < n → f i = 0) :
    xorPrefix s f n = xorPrefix s f a := by
  induction n with
  | zero => rw [show a = 0 by omega]
  | succ n ih =>
    by_cases ha : a = n + 1
    · rw [ha]
    · rw [xorPrefix_succ, h0 n (by omega) (by omega),
        stepX_zero _ _ (by rw [size_xorPrefix, hs]; omega),
        ih (by omega) (by omega) (fun i h1 h2 => h0 i h1 (by omega))]

theorem xorBlock_eq (s : Lanes) (blk : Bytes) :
    xorBlock s blk = xorPrefix s (fun i => blk[i]!) blk.size := by
  unfold xorBlock xorPrefix stepX
  simp [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']

/-! ## Absorbing -/

theorem foldl_congr_mem {α β : Type} (f g : β → α → β) (l : List α) (init : β)
    (h : ∀ a ∈ l, ∀ b, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h a (by simp) init]
    exact ih _ (fun x hx b => h x (by simp [hx]) b)

/-- The state after absorbing the first `k` blocks of the padded message. -/
def absorbA (rate : Nat) (ds : UInt8) (m : Bytes) (k : Nat) : Lanes :=
  (List.range k).foldl
    (fun s b => keccakF (xorPrefix s (fun i => padByte rate ds m (b * rate + i)) rate))
    (Array.replicate 25 0)

theorem absorbA_succ (rate : Nat) (ds : UInt8) (m : Bytes) (k : Nat) :
    absorbA rate ds m (k + 1) =
      keccakF (xorPrefix (absorbA rate ds m k) (fun i => padByte rate ds m (k * rate + i)) rate) := by
  simp [absorbA, List.range_succ, List.foldl_append]

theorem absorb_eq (rate : Nat) (ds : UInt8) (m : Bytes) (hr : 0 < rate) :
    absorb rate ds m = absorbA rate ds m (m.size / rate + 1) := by
  have hp := pad_data rate ds m hr
  have hsz : (pad rate ds m).size = rate * (m.size / rate + 1) := by
    rw [bsize, hp, Array.size_ofFn]
    have := Nat.div_add_mod m.size rate
    have := Nat.mod_lt m.size hr
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hblk : (pad rate ds m).size / rate = m.size / rate + 1 := by
    rw [hsz, Nat.mul_div_cancel_left _ hr]
  unfold absorb absorbA
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, hblk,
    List.forIn_pure_yield_eq_foldl]
  simp only [pure_bind, Id.run_pure]
  refine foldl_congr_mem _ _ _ _ ?_
  intro b hb s
  rw [List.mem_range'] at hb
  have hb' : b < m.size / rate + 1 := by omega
  have hle : b * rate + rate ≤ (pad rate ds m).size := by
    rw [hsz, Nat.mul_comm rate, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb'
  have hes : (ByteArray.extract (pad rate ds m) (b * rate) (b * rate + rate)).size = rate := by
    rw [bsize, ByteArray.data_extract, Array.size_extract, ← bsize]; omega
  refine congrArg keccakF ?_
  rw [xorBlock_eq, hes]
  refine xorPrefix_congr _ _ _ _ ?_
  intro i hi
  have hlt : b * rate + i < (pad rate ds m).data.size := by rw [← bsize]; omega
  rw [bget!, ByteArray.data_extract,
    getElem!_pos _ i (by rw [Array.size_extract, ← bsize]; omega), Array.getElem_extract,
    ← getElem!_pos (pad rate ds m).data (b * rate + i) hlt, hp]
  rw [hp, Array.size_ofFn] at hlt
  rw [getElem!_pos _ _ (by rw [Array.size_ofFn]; exact hlt), Array.getElem_ofFn]

theorem xor80 (d : UInt8) (h : d.toNat < 0x80) : d ^^^ 0x80 = d ||| 0x80 := by
  have : ∀ d : UInt8, d.toNat < 0x80 → d ^^^ 0x80 = d ||| 0x80 := by decide +kernel
  exact this d h

/-- The last block of the padded message: its last `m.size % rate` bytes, then `ds` at byte
`m.size % rate` and `0x80` at byte `rate - 1`. -/
theorem lastBlock (s : Lanes) (rate : Nat) (ds : UInt8) (m : Bytes) (hs : s.size = 25)
    (hr0 : 0 < rate) (hr : rate ≤ 200) (hds : ds.toNat < 0x80) :
    xorPrefix s (fun i => padByte rate ds m (m.size / rate * rate + i)) rate =
      stepX (stepX (xorPrefix s (fun i => m[m.size / rate * rate + i]!) (m.size % rate))
        ds (m.size % rate)) 0x80 (rate - 1) := by
  have hdm := Nat.div_add_mod m.size rate
  have hml := Nat.mod_lt m.size hr0
  generalize hb : m.size / rate * rate = base
  generalize hrest : m.size % rate = rest at hml
  have hbase : base + rest = m.size := by rw [← hb, ← hrest, Nat.mul_comm]; exact hdm
  have hlow : ∀ i < rest, padByte rate ds m (base + i) = m[base + i]! := fun i hi => by
    unfold padByte; rw [ite_eq_left (by omega)]
  have hds' : padByte rate ds m (base + rest) =
      (if rate - rest = 1 then ds ||| 0x80 else ds) := by
    unfold padByte; rw [ite_eq_right (by omega), ite_eq_left (by omega), hrest]
  have hcongr := xorPrefix_congr s (fun i => padByte rate ds m (base + i))
    (fun i => m[base + i]!) rest hlow
  have hsz : ∀ n, (xorPrefix s (fun i => padByte rate ds m (base + i)) n).size = 25 := fun n => by
    rw [size_xorPrefix, hs]
  have hsplit : ∀ f : Nat → UInt8,
      xorPrefix s f rate = stepX (xorPrefix s f (rate - 1)) (f (rate - 1)) (rate - 1) := by
    intro f; rw [← xorPrefix_succ, Nat.sub_add_cancel hr0]
  rw [hsplit]
  by_cases hlast : rest = rate - 1
  · rw [← hlast, hds', ite_eq_left (by omega), hcongr,
      stepX_stepX _ _ _ _ (by rw [size_xorPrefix, hs]; omega), xor80 ds hds]
  · have h80 : padByte rate ds m (base + (rate - 1)) = 0x80 := by
      unfold padByte; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by rw [hrest]; omega)]
    have h0 : ∀ i, rest + 1 ≤ i → i < rate - 1 → padByte rate ds m (base + i) = 0 := fun i h1 h2 => by
      unfold padByte; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [hrest]; omega)]
    rw [h80, xorPrefix_zeros s _ (rest + 1) (rate - 1) hs (by omega) (by omega) h0, xorPrefix_succ,
      hds', ite_eq_right (by omega), hcongr]

theorem keccakF_iterF (t : Nat) (s : Lanes) : keccakF (iterF t s) = iterF (t + 1) s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => exact ih (keccakF s)

end KemImpl.Correct.Sponge
