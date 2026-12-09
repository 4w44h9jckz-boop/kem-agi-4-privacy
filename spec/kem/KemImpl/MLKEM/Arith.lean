import CT.Lib
import KemSpec.MLKEM

/-!
# ML-KEM arithmetic in the constant-time language

Coefficients are kept in canonical form, in `[0, q)`, in 64-bit words. Two reductions:

- `modqE x = x − ⌊x·M / 2^40⌋·q` with `M = ⌈2^40 / q⌉`: a Barrett reduction whose quotient is
  exact for every `x < 2^28`, so no correction step is needed. Products of two canonical
  coefficients are below `q² < 2^24`, and the sums the programs form stay below `2^28`.
- `csubqE x = x mod q` for `x < 2q`: a branch-free conditional subtraction of `q`.

Compress_d and Decompress_d (FIPS 203 (4.7), (4.8)) use multiplication and shifts only, never
division, so they are constant time on secret inputs (the KyberSlash fix):

- `Compress_d(x) = ⌊(2^d·x + 1664) / q⌋ mod 2^d`, the division done as in `modqE`;
- `Decompress_d(y) = ⌊(q·y + 2^(d−1)) / 2^d⌋`.

The theorems at the end prove each of these equal to the specification on every input in
range: `modqE` on `[0, 2^28)` (by `omega`), `csubqE` on `[0, 2q)`, `compressE d` on `[0, q)`
and `decompressE d` on `[0, 2^d)` for `d ∈ {1, 4, 5, 10, 11}` (each input checked by the kernel).
-/

namespace KemImpl.MLKEM
open CT

def q : Nat := 3329
def qE : Exp := .const 3329

/-- `M = ⌈2^40 / q⌉`. -/
def barrettM : UInt64 := 330282857

theorem barrettM_def : barrettM.toNat = (2 ^ 40 + q - 1) / q := by decide

/-- `⌊x / q⌋` for `x < 2^28`: `⌊x·M / 2^40⌋`. -/
def divqE (x : Exp) : Exp := (x * .const barrettM) >>> 40

/-- `x mod q` for `x < 2^28`. `x` is evaluated twice: pass a variable. -/
def modqE (x : Exp) : Exp := x - divqE x * qE

/-- `x mod q` for `x < 2q`: subtract `q`, and add it back if that went below zero. `x` is
evaluated twice: pass a variable. -/
def csubqE (x : Exp) : Exp := (x - qE) + (qE &&& sar (x - qE) 63)

/-- Compress_d (4.7), for `x < q`. -/
def compressE (d : Nat) (x : Exp) : Exp :=
  divqE ((x <<< .const d.toUInt64) + 1664) &&& .const (2 ^ d - 1).toUInt64

/-- Decompress_d (4.8), for `y < 2^d` and `d ≥ 1`. -/
def decompressE (d : Nat) (y : Exp) : Exp :=
  (y * qE + .const (2 ^ (d - 1)).toUInt64) >>> .const d.toUInt64

/-! ## The same functions on words -/

def modqW (x : UInt64) : UInt64 := x - ((x * barrettM) >>> 40) * 3329
def csubqW (x : UInt64) : UInt64 := (x - 3329) + (3329 &&& sarW (x - 3329) 63)
def compressW (d : Nat) (x : UInt64) : UInt64 :=
  ((((x <<< d.toUInt64) + 1664) * barrettM) >>> 40) &&& (2 ^ d - 1).toUInt64
def decompressW (d : Nat) (y : UInt64) : UInt64 :=
  (y * 3329 + (2 ^ (d - 1)).toUInt64) >>> d.toUInt64

theorem eval_modqE (σ : State) (e : Exp) : eval σ (modqE e) = modqW (eval σ e) := rfl
theorem eval_csubqE (σ : State) (e : Exp) : eval σ (csubqE e) = csubqW (eval σ e) := rfl
theorem eval_compressE (σ : State) (d : Nat) (e : Exp) :
    eval σ (compressE d e) = compressW d (eval σ e) := rfl
theorem eval_decompressE (σ : State) (d : Nat) (e : Exp) :
    eval σ (decompressE d e) = decompressW d (eval σ e) := rfl

/-! ## Proofs against the specification -/

/-- `checkRange f lo c` checks `f` on `[lo, lo + c)`; the kernel evaluates it without deep
recursion. -/
def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, c + 1 => f lo && checkRange f (lo + 1) c

theorem checkRange_spec (f : Nat → Bool) :
    ∀ c lo, checkRange f lo c = true → ∀ n, lo ≤ n → n < lo + c → f n = true := by
  intro c
  induction c with
  | zero => intro lo _ n h1 h2; omega
  | succ c ih =>
    intro lo h n h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hn : n = lo
    · subst hn; exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

/-- The Barrett quotient is exact below `2^28`. -/
theorem divq_word (x : UInt64) (h : x.toNat < 2 ^ 28) :
    ((x * barrettM) >>> 40).toNat = x.toNat / 3329 := by
  rw [UInt64.toNat_shiftRight, UInt64.toNat_mul, Nat.shiftRight_eq_div_pow]
  have h1 : barrettM.toNat = 330282857 := rfl
  have h2 : (40 : UInt64).toNat % 64 = 40 := rfl
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The Barrett reduction is `x mod q` on `[0, 2^28)`. -/
theorem modqW_spec (x : UInt64) (h : x.toNat < 2 ^ 28) : (modqW x).toNat = x.toNat % q := by
  unfold modqW
  have hd := divq_word x h
  generalize (x * barrettM) >>> 40 = t at hd
  have ht : (t * 3329).toNat = x.toNat / 3329 * 3329 := by
    rw [UInt64.toNat_mul]
    show t.toNat * 3329 % 2 ^ 64 = _
    rw [hd]; apply Nat.mod_eq_of_lt; omega
  have hle : t * 3329 ≤ x := by
    rw [UInt64.le_iff_toNat_le, ht]; exact Nat.div_mul_le_self _ _
  rw [UInt64.toNat_sub_of_le _ _ hle, ht]
  show x.toNat - x.toNat / 3329 * 3329 = x.toNat % 3329
  omega

theorem csubqW_check :
    checkRange (fun n => (csubqW (UInt64.ofNat n)).toNat == n % q) 0 (2 * q) = true := by
  decide +kernel

/-- The conditional subtraction is `x mod q` on `[0, 2q)`. -/
theorem csubqW_spec (x : UInt64) (h : x.toNat < 2 * q) : (csubqW x).toNat = x.toNat % q := by
  have := checkRange_spec _ _ _ csubqW_check x.toNat (Nat.zero_le _) (by simpa using h)
  simpa using this

/-- `compressW d` agrees with Compress_d on `[0, q)`, from a kernel check of each input. -/
theorem compressW_spec_of_check (d : Nat)
    (hc : checkRange (fun n => (compressW d (UInt64.ofNat n)).toNat == KemSpec.MLKEM.compress d n)
      0 q = true)
    (x : UInt64) (h : x.toNat < q) : (compressW d x).toNat = KemSpec.MLKEM.compress d x.toNat := by
  have := checkRange_spec _ _ _ hc x.toNat (Nat.zero_le _) (by simpa using h)
  simpa using this

/-- `decompressW d` agrees with Decompress_d on `[0, 2^d)`, from a kernel check of each input. -/
theorem decompressW_spec_of_check (d : Nat)
    (hc : checkRange
      (fun n => (decompressW d (UInt64.ofNat n)).toNat == KemSpec.MLKEM.decompress d n) 0 (2 ^ d)
      = true)
    (y : UInt64) (h : y.toNat < 2 ^ d) :
    (decompressW d y).toNat = KemSpec.MLKEM.decompress d y.toNat := by
  have := checkRange_spec _ _ _ hc y.toNat (Nat.zero_le _) (by simpa using h)
  simpa using this

/-- Compress_d in the language equals the specification's Compress_d on every input below `q`,
for the five values of `d` ML-KEM uses. -/
theorem compressW_spec (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (x : UInt64) (h : x.toNat < q) :
    (compressW d x).toNat = KemSpec.MLKEM.compress d x.toNat := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    exact compressW_spec_of_check _ (by decide +kernel) x h

/-- Decompress_d in the language equals the specification's Decompress_d on every input below
`2^d`, for the five values of `d` ML-KEM uses. -/
theorem decompressW_spec (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (y : UInt64) (h : y.toNat < 2 ^ d) :
    (decompressW d y).toNat = KemSpec.MLKEM.decompress d y.toNat := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    exact decompressW_spec_of_check _ (by decide +kernel) y h

/-- The same statements about the expressions the programs use. -/
theorem eval_modqE_spec (σ : State) (e : Exp) (h : (eval σ e).toNat < 2 ^ 28) :
    (eval σ (modqE e)).toNat = (eval σ e).toNat % q := modqW_spec _ h

theorem eval_csubqE_spec (σ : State) (e : Exp) (h : (eval σ e).toNat < 2 * q) :
    (eval σ (csubqE e)).toNat = (eval σ e).toNat % q := csubqW_spec _ h

theorem eval_compressE_spec (σ : State) (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (e : Exp)
    (h : (eval σ e).toNat < q) :
    (eval σ (compressE d e)).toNat = KemSpec.MLKEM.compress d (eval σ e).toNat :=
  compressW_spec d hd _ h

theorem eval_decompressE_spec (σ : State) (d : Nat) (hd : d ∈ [1, 4, 5, 10, 11]) (e : Exp)
    (h : (eval σ e).toNat < 2 ^ d) :
    (eval σ (decompressE d e)).toNat = KemSpec.MLKEM.decompress d (eval σ e).toNat :=
  decompressW_spec d hd _ h

end KemImpl.MLKEM
