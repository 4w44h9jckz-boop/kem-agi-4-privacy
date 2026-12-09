import KemSpec.Keccak

/-!
# TurboSHAKE (RFC 9861)

Kopis hashes with TurboSHAKE128 and TurboSHAKE256 (RFC 9861 §2). They are the sponge of FIPS 202
with Keccak-p[1600, 12] in place of Keccak-f[1600]: the last 12 of the 24 rounds, round indices
12 to 23 (FIPS 202 §3.3: Keccak-p[b, n_r] runs rounds 12 + 2ℓ − n_r to 12 + 2ℓ − 1, with ℓ = 6).
The capacity is 256 bits for TurboSHAKE128 (rate 168 bytes) and 512 bits for TurboSHAKE256
(rate 136 bytes). The message is padded by appending the domain byte `D ∈ [0x01, 0x7F]`, then
zero bytes up to the end of a block, and XORing `0x80` into the last byte of that block
(RFC 9861 §2.2). This reuses θ, ρ, π, χ and ι from `KemSpec.Keccak`.

The argument order follows the Kopis document: `TurboSHAKE256(M, L, D)`.
-/

namespace KemSpec.Kopis.TurboShake
open KemSpec.Keccak

/-- Keccak-p[1600, 12]: rounds 12 to 23 of Keccak-f[1600]. -/
def keccakP12 (a : Lanes) : Lanes := Id.run do
  let mut s := a
  for ir in [12:24] do
    s := iota ir (chi (pi (rho (theta s))))
  return s

/-- Absorb `M || D || 0* ` with the last byte of the final block XORed with `0x80`. -/
def absorb (rate : Nat) (d : UInt8) (m : Bytes) : Lanes := Id.run do
  let p := pad rate d m
  let mut s : Lanes := Array.replicate 25 0
  for b in [0:p.size / rate] do
    s := keccakP12 (xorBlock s (p.extract (b * rate) (b * rate + rate)))
  return s

/-- `n` bytes of output: the first `rate` bytes of the state, then permute, and so on. -/
def squeeze (rate : Nat) (s : Lanes) (n : Nat) : Bytes := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut s := s
  for _ in [0:(n + rate - 1) / rate] do
    out := out ++ lanesToBytes s (min rate (n - out.size))
    s := keccakP12 s
  return out

/-- TurboSHAKE128(M, L, D), RFC 9861 §2.2. -/
def turboShake128 (m : Bytes) (l : Nat) (d : UInt8) : Bytes := squeeze 168 (absorb 168 d m) l

/-- TurboSHAKE256(M, L, D), RFC 9861 §2.2. -/
def turboShake256 (m : Bytes) (l : Nat) (d : UInt8) : Bytes := squeeze 136 (absorb 136 d m) l

end KemSpec.Kopis.TurboShake
