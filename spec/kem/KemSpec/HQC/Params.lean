/-!
# HQC parameter sets

From *Hamming Quasi-Cyclic (HQC)*, specification of 22/08/2025, by P. Gaborit, C. Aguilar-Melchor,
N. Aragon, S. Bettaieb, L. Bidoux, O. Blazy, J.-C. Deneuville, E. Persichetti, G. Zémor et al.
Section 4.1 (Table 5), Section 3.4 (Tables 3 and 4) and Section 4.2 (sizes).
-/

namespace KemSpec.HQC

structure Params where
  name : String
  /-- `n`: length of the ambient space, the smallest primitive prime above `n1 n2`. -/
  n : Nat
  /-- `n1`: length of the external (shortened) Reed–Solomon code. -/
  n1 : Nat
  /-- Multiplicity of the internal Reed–Muller code RM(1,7) (Table 4): `n2 = 128 · mult`. -/
  mult : Nat
  /-- `k`: message length in bits; the Reed–Solomon dimension is `k / 8` bytes. -/
  k : Nat
  /-- `ω`: weight of `x` and `y`. -/
  omega : Nat
  /-- `ω_r = ω_e`: weight of `r1`, `r2` and `e`. -/
  omegaR : Nat
  /-- `δ`: correction capacity of the Reed–Solomon code (Table 3). -/
  delta : Nat

namespace Params

def n2 (P : Params) : Nat := 128 * P.mult
def n1n2 (P : Params) : Nat := P.n1 * P.n2
/-- Reed–Solomon dimension in bytes, `k / 8`; also `|m|` and `|σ|`. -/
def kBytes (P : Params) : Nat := P.k / 8
def omegaE (P : Params) : Nat := P.omegaR
/-- `⌈n/8⌉` -/
def nBytes (P : Params) : Nat := (P.n + 7) / 8
/-- `⌈n1 n2 / 8⌉` -/
def n1n2Bytes (P : Params) : Nat := (P.n1n2 + 7) / 8

/-- `|seed|`, `|salt|`, `|K|` (Section 4.2). -/
def seedBytes : Nat := 32
def saltBytes : Nat := 16
def ssBytes : Nat := 32

/-- `|ek_KEM| = |seed| + ⌈n/8⌉` -/
def pkBytes (P : Params) : Nat := seedBytes + P.nBytes
/-- `|dk_KEM| = |ek_KEM| + |seed| + ⌈k/8⌉ + |seed|` (default format) -/
def skBytes (P : Params) : Nat := P.pkBytes + seedBytes + P.kBytes + seedBytes
/-- `|c_KEM| = ⌈n/8⌉ + ⌈n1 n2 / 8⌉ + |salt|` -/
def ctBytes (P : Params) : Nat := P.nBytes + P.n1n2Bytes + saltBytes

end Params

def hqc1 : Params :=
  { name := "HQC-1", n := 17669, n1 := 46, mult := 3, k := 128, omega := 66, omegaR := 75, delta := 15 }
def hqc3 : Params :=
  { name := "HQC-3", n := 35851, n1 := 56, mult := 5, k := 192, omega := 100, omegaR := 114, delta := 16 }
def hqc5 : Params :=
  { name := "HQC-5", n := 57637, n1 := 90, mult := 5, k := 256, omega := 131, omegaR := 149, delta := 29 }

/-! Table 6 sizes. -/
example : (hqc1.pkBytes, hqc1.skBytes, hqc1.ctBytes) = (2241, 2321, 4433) := by decide
example : (hqc3.pkBytes, hqc3.skBytes, hqc3.ctBytes) = (4514, 4602, 8978) := by decide
example : (hqc5.pkBytes, hqc5.skBytes, hqc5.ctBytes) = (7237, 7333, 14421) := by decide
/-! Table 3: the shortened codes RS-S1, RS-S2, RS-S3 have `n − k = 2δ`. -/
example : hqc1.n1 - hqc1.kBytes = 2 * hqc1.delta ∧ hqc3.n1 - hqc3.kBytes = 2 * hqc3.delta ∧
    hqc5.n1 - hqc5.kBytes = 2 * hqc5.delta := by decide

end KemSpec.HQC
