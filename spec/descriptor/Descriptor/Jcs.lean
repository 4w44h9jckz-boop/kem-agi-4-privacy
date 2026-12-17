/-
Descriptor/Jcs.lean -- the canonical encoding (RFC 8785) and the ids of Section 1.

```
id = keccak256(UTF-8(JCS(identified part)))
```

The identified part of a KEM descriptor is its member `kem`, and of a profile its member
`profile`. `JV` is a JSON value of Section 1's subset: no floating point number, integers in
`[0, 2^53)`. On this subset RFC 8785 (JCS) writes:
- `null`, `true` and `false` as they are
- an integer in its shortest decimal form, i.e. without a sign, a fraction or leading zeros
  (`Nat.repr`), which is what ECMAScript's number serialization gives for an integer below 2^53
- a string between double quotes, with `"` and `\` escaped, the control characters U+0008,
  U+0009, U+000A, U+000C and U+000D as `\b`, `\t`, `\n`, `\f` and `\r`, the other control
  characters below U+0020 as `\u00xx` (lowercase hex), and every other character as itself
- an array's elements in their order, separated by commas
- an object's members sorted by their names' UTF-16 code units, each as its name, a colon and
  its value, separated by commas
with no whitespace. The UTF-8 bytes of that text are hashed. Section 1 also asks for ASCII member
names, and for those the UTF-16 order is the bytes' order.

`ofJson` reads core's `Lean.Json` into `JV` and rejects a number outside the subset (a fraction,
a negative number, or `2^53` and above). Core's parser reads `1e2` as the integer 100, and JCS
writes it `100`.

We prove that keccak256's output, thus every id, has 32 bytes (`idOf_length`), that an object's
members are written each once and in sorted order (`jcs_obj_sorted`), and that an array keeps its
order (`jcs_arr`). The escaping is checked by running only: the executable compares this
module's text with the `canonical` texts of `vectors.json` byte for byte.
-/
import Lean.Data.Json
import Descriptor.Keccak

namespace Descriptor

/-- A JSON value of Section 1's subset. -/
inductive JV where
  | null
  | bool (b : Bool)
  | int (n : Nat)
  | str (s : String)
  | arr (xs : List JV)
  | obj (kvs : List (Prod String JV))
  deriving Inhabited

/-! ## The order of members (RFC 8785, Section 3.2.3) -/

/-- A string's UTF-16 code units. -/
def utf16Units (s : String) : List Nat :=
  s.toList.flatMap fun c =>
    if c.toNat < 0x10000 then [c.toNat]
    else [0xD800 + (c.toNat - 0x10000) / 0x400, 0xDC00 + (c.toNat - 0x10000) % 0x400]

/-- Lexicographic order on code units; a prefix comes first. -/
def unitsLe : List Nat -> List Nat -> Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then unitsLe as bs else decide (a < b)

theorem unitsLe_trans : (a b c : List Nat) -> unitsLe a b = true -> unitsLe b c = true ->
    unitsLe a c = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [unitsLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [unitsLe] at h
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [unitsLe] at h1 h2 ⊢
    by_cases hab : a = b
    · subst hab
      by_cases hac : a = c
      · subst hac
        simp only [ite_true] at h1 h2 ⊢
        exact unitsLe_trans as bs cs h1 h2
      · simp only [hac, ite_false] at h2 ⊢
        exact h2
    · simp only [hab, ite_false, decide_eq_true_eq] at h1
      by_cases hbc : b = c
      · subst hbc
        simp only [hab, ite_false, decide_eq_true_eq]
        exact h1
      · simp only [hbc, ite_false, decide_eq_true_eq] at h2
        have hac : a ≠ c := by omega
        simp only [hac, ite_false, decide_eq_true_eq]
        omega

theorem unitsLe_total : (a b : List Nat) -> (unitsLe a b || unitsLe b a) = true
  | [], _ => by simp [unitsLe]
  | _ :: _, [] => by simp [unitsLe]
  | a :: as, b :: bs => by
    simp only [unitsLe]
    by_cases hab : a = b
    · subst hab
      simp only [ite_true]
      exact unitsLe_total as bs
    · have hba : b ≠ a := fun h => hab h.symm
      simp only [hab, hba, ite_false, Bool.or_eq_true, decide_eq_true_eq]
      omega

/-- One member before another: by their names' UTF-16 code units. -/
def memberLe {a : Type} (x y : Prod String a) : Bool := unitsLe (utf16Units x.1) (utf16Units y.1)

/-- An object's members in RFC 8785's order. -/
def sortMembers {a : Type} (l : List (Prod String a)) : List (Prod String a) :=
  l.mergeSort memberLe

theorem sortMembers_sorted {a : Type} (l : List (Prod String a)) :
    (sortMembers l).Pairwise (fun x y => memberLe x y = true) :=
  List.pairwise_mergeSort (le := memberLe)
    (fun x y z => unitsLe_trans (utf16Units x.1) (utf16Units y.1) (utf16Units z.1))
    (fun x y => unitsLe_total (utf16Units x.1) (utf16Units y.1)) l

theorem sortMembers_perm {a : Type} (l : List (Prod String a)) : (sortMembers l).Perm l :=
  List.mergeSort_perm l memberLe

/-! ## Strings (RFC 8785, Section 3.2.2.2) -/

def hexLower (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- One character of a string as JCS writes it. -/
def escapeChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c.toNat = 0x08 then ['\\', 'b']
  else if c.toNat = 0x09 then ['\\', 't']
  else if c.toNat = 0x0a then ['\\', 'n']
  else if c.toNat = 0x0c then ['\\', 'f']
  else if c.toNat = 0x0d then ['\\', 'r']
  else if c.toNat < 0x20 then ['\\', 'u', '0', '0', hexLower (c.toNat / 16), hexLower (c.toNat % 16)]
  else [c]

/-- A string between double quotes, escaped. -/
def quote (s : String) : String := String.ofList ('"' :: s.toList.flatMap escapeChar ++ ['"'])

/-! ## The canonical text -/

mutual
/-- `JCS(v)` for a value of Section 1's subset. -/
def jcs : JV -> String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => quote s
  | .arr xs => "[" ++ ",".intercalate (jcsList xs) ++ "]"
  | .obj kvs =>
    "{" ++ ",".intercalate ((sortMembers (jcsMembers kvs)).map fun m => quote m.1 ++ ":" ++ m.2) ++ "}"

/-- The elements' texts, in order. -/
def jcsList : List JV -> List String
  | [] => []
  | x :: xs => jcs x :: jcsList xs

/-- Each member's name with its value's text, in the given order. -/
def jcsMembers : List (Prod String JV) -> List (Prod String String)
  | [] => []
  | (k, v) :: rest => (k, jcs v) :: jcsMembers rest
end

theorem jcsList_eq (xs : List JV) : jcsList xs = xs.map jcs := by
  induction xs with
  | nil => simp [jcsList]
  | cons x xs ih => simp [jcsList, ih]

theorem jcsMembers_eq (kvs : List (Prod String JV)) :
    jcsMembers kvs = kvs.map fun m => (m.1, jcs m.2) := by
  induction kvs with
  | nil => simp [jcsMembers]
  | cons kv kvs ih =>
    obtain ⟨k, v⟩ := kv
    simp [jcsMembers, ih]

/-- An array is written as its elements' texts in their order. -/
theorem jcs_arr (xs : List JV) : jcs (.arr xs) = "[" ++ ",".intercalate (xs.map jcs) ++ "]" := by
  simp [jcs, jcsList_eq]

/-- An object is written as its members, each a name and its value's text, every member once
(`Perm`) and sorted by the names' UTF-16 code units (`Pairwise`). -/
theorem jcs_obj_sorted (kvs : List (Prod String JV)) :
    ∃ ms : List (Prod String String),
      jcs (.obj kvs) = "{" ++ ",".intercalate (ms.map fun m => quote m.1 ++ ":" ++ m.2) ++ "}" /\
      ms.Perm (kvs.map fun m => (m.1, jcs m.2)) /\
      ms.Pairwise (fun x y => memberLe x y = true) := by
  refine ⟨sortMembers (kvs.map fun m => (m.1, jcs m.2)), ?_, sortMembers_perm _, sortMembers_sorted _⟩
  simp [jcs, jcsMembers_eq]

/-! ## Ids -/

/-- Section 1's id of an identified part. -/
def idOf (v : JV) : Bytes := keccak256 (utf8 (jcs v))

/-- Every id has 32 bytes. -/
theorem idOf_length (v : JV) : (idOf v).length = 32 := keccak256_length _

/-- `2^53`, the bound of Section 1's integers. -/
def intBound : Int := 9007199254740992

/-- Reads core's JSON into Section 1's subset, to the depth `d`. -/
def ofJsonD : Nat -> Lean.Json -> Except String JV
  | 0, _ => .error "nested deeper than the reader's bound"
  | d + 1, j =>
    match j with
    | .null => pure .null
    | .bool b => pure (.bool b)
    | .num n =>
      if n.exponent == 0 && n.mantissa >= 0 && n.mantissa < intBound then pure (.int n.mantissa.toNat)
      else .error s!"the number {n.mantissa}e-{n.exponent} is not an integer in [0, 2^53)"
    | .str s => pure (.str s)
    | .arr xs => .arr <$> xs.toList.mapM (ofJsonD d)
    | .obj kvs => .obj <$> kvs.toList.mapM (fun kv => do pure (kv.1, ← ofJsonD d kv.2))

def ofJson (j : Lean.Json) : Except String JV := ofJsonD 256 j

/-- The identified part of a descriptor: `kem` of a `kem/v1`, `profile` of a
`delivery-profile/v1`. -/
def identifiedPart (doc : Lean.Json) : Except String Lean.Json :=
  match doc.getObjVal? "descriptor" with
  | .ok (.str "kem/v1") => doc.getObjVal? "kem"
  | .ok (.str "delivery-profile/v1") => doc.getObjVal? "profile"
  | _ => .error "not a KEM descriptor or a profile"

/-- The canonical text of a descriptor's identified part. -/
def canonicalOf (doc : Lean.Json) : Except String String := do
  pure (jcs (← ofJson (← identifiedPart doc)))

/-- A descriptor's id. -/
def descriptorId (doc : Lean.Json) : Except String Bytes := do
  pure (idOf (← ofJson (← identifiedPart doc)))

end Descriptor
