/-
Descriptor/Keccak.lean -- keccak256, the hash of the draft's ids (Section 1), and SHA3-256.

keccak256 is the Keccak sponge of `spec/kem/KemSpec/Keccak.lean` with rate 136 bytes, Keccak's
original padding (the domain byte `0x01`, where SHA3-256 has `0x06`) and 32 bytes of output.
`spec/kem` writes `sponge rate ds m n` as `squeeze rate (absorb rate ds m) n`. For `n = 32`,
below the rate, the squeeze's loop runs once and returns the first 32 bytes of the state after
absorbing (`lanesToBytes`). We write `keccak256` with that one step, since the loop is a
`partial` function that a proof cannot unfold. The executable checks on every input it hashes
that the result equals `sponge 136 0x01 m 32`.

SHA3-256, a commitment's hash, is the same with the domain byte `0x06`, and the executable
checks that it equals spec/kem's `sha3_256` on every input it hashes.
-/
import KemSpec.Keccak
import Descriptor.Bytes

namespace Descriptor

/-- keccak256 of a byte string: absorb with rate 136 and domain byte `0x01`, then take the
first 32 bytes of the state. -/
def keccak256 (m : Bytes) : Bytes :=
  (KemSpec.Keccak.lanesToBytes (KemSpec.Keccak.absorb 136 0x01 ⟨m.toArray⟩) 32).data.toList

/-- spec/kem's sponge with keccak256's parameters, as the executable runs it. -/
def keccak256Sponge (m : Bytes) : Bytes :=
  (KemSpec.Keccak.sponge 136 0x01 ⟨m.toArray⟩ 32).data.toList

/-- keccak256's output has 32 bytes, whatever its input. -/
theorem keccak256_length (m : Bytes) : (keccak256 m).length = 32 := by
  simp [keccak256, KemSpec.Keccak.lanesToBytes]

/-- SHA3-256 of a byte string: absorb with rate 136 and domain byte `0x06`, then take the first
32 bytes of the state. -/
def sha3_256 (m : Bytes) : Bytes :=
  (KemSpec.Keccak.lanesToBytes (KemSpec.Keccak.absorb 136 0x06 ⟨m.toArray⟩) 32).data.toList

/-- spec/kem's SHA3-256, as the executable runs it. -/
def sha3_256Sponge (m : Bytes) : Bytes := (KemSpec.Keccak.sha3_256 ⟨m.toArray⟩).data.toList

theorem sha3_256_length (m : Bytes) : (sha3_256 m).length = 32 := by
  simp [sha3_256, KemSpec.Keccak.lanesToBytes]

end Descriptor
