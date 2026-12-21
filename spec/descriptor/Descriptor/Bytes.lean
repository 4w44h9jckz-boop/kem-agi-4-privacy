/-
Descriptor/Bytes.lean -- byte strings, `u16be`, taking a prefix, and the draft's hex form.

Byte strings are `List UInt8`, so that proofs work on lists. The draft writes them as `0x`
followed by lowercase hexadecimal, two digits per byte (Section 1).
-/

namespace Descriptor

/-- A byte string. -/
abbrev Bytes := List UInt8

/-! ## u16be -/

/-- `u16be n`: `n` as two bytes, big-endian. Meant for `n < 65536`. -/
def u16be (n : Nat) : Bytes := [UInt8.ofNat (n / 256), UInt8.ofNat n]

/-- Reads a `u16be` from the front of a byte string. -/
def readU16 : Bytes -> Option (Prod Nat Bytes)
  | hi :: lo :: rest => some (hi.toNat * 256 + lo.toNat, rest)
  | _ => none

theorem readU16_u16be (n : Nat) (h : n < 65536) (t : Bytes) :
    readU16 (u16be n ++ t) = some (n, t) := by
  simp only [u16be, List.cons_append, List.nil_append, readU16, UInt8.toNat_ofNat',
    Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem readU16_lt (b : Bytes) (n : Nat) (r : Bytes) (h : readU16 b = some (n, r)) :
    n < 65536 /\ u16be n ++ r = b := by
  match b, h with
  | hi :: lo :: rest, h =>
    simp only [readU16, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hh := UInt8.toNat_lt hi
    have hl := UInt8.toNat_lt lo
    refine ⟨by omega, ?_⟩
    simp only [u16be, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨?_, ?_, trivial⟩
    · apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega
    · apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega

/-! ## Taking a prefix -/

/-- The first `n` bytes and the rest, or nothing if there are fewer than `n`. -/
def takeN (n : Nat) (b : Bytes) : Option (Prod Bytes Bytes) :=
  if n <= b.length then some (b.take n, b.drop n) else none

theorem takeN_append (x t : Bytes) : takeN x.length (x ++ t) = some (x, t) := by
  simp [takeN, List.take_left', List.drop_left']

theorem takeN_append_of_length (x t : Bytes) (n : Nat) (h : x.length = n) :
    takeN n (x ++ t) = some (x, t) := by
  subst h
  exact takeN_append x t

theorem takeN_sound (n : Nat) (b x r : Bytes) (h : takeN n b = some (x, r)) :
    x.length = n /\ x ++ r = b := by
  unfold takeN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, List.take_append_drop n b⟩
    simp only [List.length_take]
    omega
  · cases h

/-- Two prefixes of one byte string: the shorter is a prefix of the longer. -/
theorem take_prefixes (b u v : Bytes) (hu : b.take u.length = u) (hv : b.take v.length = v)
    (h : u.length <= v.length) : v.take u.length = u := by
  rw [← hv, List.take_take, Nat.min_eq_left h, hu]

/-- A prefix of `x` stays a prefix of `x ++ r`. -/
theorem take_append_prefix (x r u : Bytes) (h : x.take u.length = u) : (x ++ r).take u.length = u := by
  have hl : u.length <= x.length := by
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  rw [List.take_append_of_le_length hl, h]

/-! ## Big-endian numbers -/

/-- A byte string as a big-endian number. -/
def beNat (b : Bytes) : Nat := b.foldl (fun acc x => acc * 256 + x.toNat) 0

/-! ## Hex (Section 1) -/

/-- A lowercase hexadecimal digit's value. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' <= c && c <= '9' then some (c.toNat - '0'.toNat)
  else if 'a' <= c && c <= 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Pairs of lowercase hex digits to bytes. -/
def hexPairs : List Char -> Option Bytes
  | [] => some []
  | a :: b :: rest =>
    match hexDigit? a, hexDigit? b, hexPairs rest with
    | some x, some y, some r => some (UInt8.ofNat (16 * x + y) :: r)
    | _, _, _ => none
  | [_] => none

/-- A byte string written as the draft writes it: `0x` and two lowercase hex digits per
byte. Anything else, uppercase digits included, is not a byte string. -/
def hexToBytes? (s : String) : Option Bytes :=
  match s.toList with
  | '0' :: 'x' :: rest => hexPairs rest
  | _ => none

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- The draft's text form of a byte string. -/
def toHex (b : Bytes) : String :=
  "0x" ++ String.ofList (b.flatMap fun x => [hexChar (x.toNat / 16), hexChar (x.toNat % 16)])

/-- The UTF-8 bytes of a string (a commitment's label). -/
def utf8 (s : String) : Bytes := s.toUTF8.toList

/-! ## Distinct elements, as a check -/

/-- No element twice. -/
def nodupB {a : Type} [DecidableEq a] : List a -> Bool
  | [] => true
  | x :: xs => !decide (x ∈ xs) && nodupB xs

theorem nodupB_iff {a : Type} [DecidableEq a] (l : List a) : nodupB l = true <-> l.Nodup := by
  induction l with
  | nil => simp [nodupB]
  | cons x xs ih => simp [nodupB, ih, List.nodup_cons]

end Descriptor
