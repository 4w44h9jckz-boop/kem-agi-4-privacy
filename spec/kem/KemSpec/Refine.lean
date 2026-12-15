import KemSpec.XWing.Instance

/-!
# What a correct KEM implementation computes

`DetKEM` is a KEM's three algorithms with their randomness passed in as bytes: key generation
from `keyCoins` bytes, encapsulation from an encapsulation key and `encCoins` bytes,
decapsulation from a decapsulation key and a ciphertext. `RefinesOn sz D impl spec` says that
`impl` returns what `spec` returns on every input of the lengths in `sz` that lies in the
domain `D`. An implementation, a Lean function or a program of the constant-time language read
through `KemImpl.Correct.Refine`, is correct when it refines the specification here.

`MLKEM.det p` is FIPS 203's `ML-KEM.KeyGen_internal`, `ML-KEM.Encaps_internal` and
`ML-KEM.Decaps_internal` (Algorithms 16 to 18) for parameter set `p`, with the 64 key-generation
coins read as `d ‖ z`. The input checks of §7.2 and §7.3 and the random bit generator of
`ML-KEM.KeyGen`/`ML-KEM.Encaps` are outside it. `XWing.det` is draft-06's
`GenerateKeyPairDerand`, `EncapsulateDerand` and `Decapsulate` over that ML-KEM-768 and RFC 7748's
X25519 (`XWing.spec`); its decapsulation key is the 32-byte seed.

## Domains

SampleNTT (Algorithm 7) reads three-byte groups of a SHAKE128 stream until it has accepted
256 coefficients. Nothing bounds that number of groups for every input, so an implementation
that stops after some number of SHAKE128 blocks agrees with the specification only on the
inputs where SampleNTT finishes within those blocks. `MLKEM.domain p nb` holds the inputs
where every entry of `Â` finishes within `nb` blocks. For `nb = 5` the share of seeds outside
is below `2^-261` per entry (FIPS 203 Appendix B, Table 4), and it shrinks as `nb` grows.
`Domain.all` is the domain of an implementation with no such bound.
-/

namespace KemSpec

/-- A KEM with its randomness passed in as bytes. `keyGen coins = (ek, dk)`,
`encaps ek coins = (ss, ct)`, `decaps dk ct = ss`. -/
structure DetKEM where
  keyGen : Bytes → Bytes × Bytes
  encaps : Bytes → Bytes → Bytes × Bytes
  decaps : Bytes → Bytes → Bytes

/-- Input lengths in bytes. -/
structure KemSizes where
  keyCoins : Nat
  ek : Nat
  dk : Nat
  encCoins : Nat
  ct : Nat

/-- The inputs on which an implementation is required to agree with the specification. -/
structure Domain where
  keyGen : Bytes → Prop
  encaps : Bytes → Bytes → Prop
  decaps : Bytes → Bytes → Prop

def Domain.all : Domain := ⟨fun _ => True, fun _ _ => True, fun _ _ => True⟩

/-- `D'` is contained in `D`. -/
structure Domain.Sub (D' D : Domain) : Prop where
  keyGen : ∀ c, D'.keyGen c → D.keyGen c
  encaps : ∀ ek c, D'.encaps ek c → D.encaps ek c
  decaps : ∀ dk ct, D'.decaps dk ct → D.decaps dk ct

/-- `impl` returns what `spec` returns on every input of the lengths `sz` in `D`. -/
structure RefinesOn (sz : KemSizes) (D : Domain) (impl spec : DetKEM) : Prop where
  keyGen : ∀ c, c.size = sz.keyCoins → D.keyGen c → impl.keyGen c = spec.keyGen c
  encaps : ∀ ek c, ek.size = sz.ek → c.size = sz.encCoins → D.encaps ek c →
    impl.encaps ek c = spec.encaps ek c
  decaps : ∀ dk ct, dk.size = sz.dk → ct.size = sz.ct → D.decaps dk ct →
    impl.decaps dk ct = spec.decaps dk ct

/-- Refinement on every input of the right lengths. -/
abbrev Refines (sz : KemSizes) (impl spec : DetKEM) : Prop := RefinesOn sz Domain.all impl spec

namespace RefinesOn

variable {sz : KemSizes} {D D' : Domain} {a b c : DetKEM}

theorem refl : RefinesOn sz D a a := ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- An optimized implementation that agrees with a reference one, which agrees with the
specification, agrees with the specification. -/
theorem trans (h₁ : RefinesOn sz D a b) (h₂ : RefinesOn sz D b c) : RefinesOn sz D a c where
  keyGen x hx hd := (h₁.keyGen x hx hd).trans (h₂.keyGen x hx hd)
  encaps ek x he hx hd := (h₁.encaps ek x he hx hd).trans (h₂.encaps ek x he hx hd)
  decaps dk ct hd hc hD := (h₁.decaps dk ct hd hc hD).trans (h₂.decaps dk ct hd hc hD)

theorem symm (h : RefinesOn sz D a b) : RefinesOn sz D b a where
  keyGen x hx hd := (h.keyGen x hx hd).symm
  encaps ek x he hx hd := (h.encaps ek x he hx hd).symm
  decaps dk ct hd hc hD := (h.decaps dk ct hd hc hD).symm

theorem mono (hs : Domain.Sub D' D) (h : RefinesOn sz D a b) : RefinesOn sz D' a b where
  keyGen x hx hd := h.keyGen x hx (hs.keyGen x hd)
  encaps ek x he hx hd := h.encaps ek x he hx (hs.encaps ek x hd)
  decaps dk ct hd hc hD := h.decaps dk ct hd hc (hs.decaps dk ct hD)

theorem of_refines (h : Refines sz a b) : RefinesOn sz D a b :=
  mono ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩ h

end RefinesOn

/-! ## ML-KEM -/

namespace MLKEM

/-- Candidate `c` of SampleNTT on the byte stream `C`: `d₁` (even `c`) or `d₂` (odd `c`) of the
three-byte group `c / 2` (Algorithm 7 steps 5 and 6). -/
def candidate (C : Bytes) (c : Nat) : Nat :=
  let g := 3 * (c / 2)
  if c % 2 = 0 then C[g]!.toNat + 256 * (C[g + 1]!.toNat % 16)
  else C[g + 1]!.toNat / 16 + 16 * C[g + 2]!.toNat

/-- How many of the first `n` candidates are below `q`. -/
def accepted (C : Bytes) (n : Nat) : Nat := ((List.range n).filter fun c => candidate C c < q).length

/-- SampleNTT(B) accepts 256 coefficients within the first `nb` SHAKE128 blocks of 168 bytes,
`112 nb` candidates. -/
def SampleWithin (nb : Nat) (B : Bytes) : Prop :=
  256 ≤ accepted (Keccak.shake128 B (168 * nb)) (112 * nb)

instance (nb : Nat) (B : Bytes) : Decidable (SampleWithin nb B) := Nat.decLe _ _

/-- Every entry `Â[i, j] = SampleNTT(ρ ‖ j ‖ i)` finishes within `nb` blocks. -/
def MatrixWithin (nb k : Nat) (ρ : Bytes) : Prop :=
  ∀ i < k, ∀ j < k, SampleWithin nb ((ρ.push j.toUInt8).push i.toUInt8)

/-- `ρ` of key generation from coins `d ‖ z` (Algorithm 13 step 1). -/
def keyGenRho (p : Params) (c : Bytes) : Bytes := (G ((c.extract 0 32).push p.k.toUInt8)).1

def sizes (p : Params) : KemSizes := ⟨64, p.ekLen, p.dkLen, 32, p.ctLen⟩

/-- Algorithms 16 to 18. Key generation reads its 64 coins as `d ‖ z`. -/
def det (p : Params) : DetKEM where
  keyGen c := keyGenInternal p (c.extract 0 32) (c.extract 32 64)
  encaps := encapsInternal p
  decaps := decapsInternal p

/-- The inputs whose matrix `Â` SampleNTT expands within `nb` blocks: `ρ` comes from `G` in key
generation, from `ek[384k : 384k + 32]` in encapsulation, and from the copy of `ek` in `dk` in
decapsulation (which re-encrypts). -/
def domain (p : Params) (nb : Nat) : Domain where
  keyGen c := MatrixWithin nb p.k (keyGenRho p c)
  encaps ek _ := MatrixWithin nb p.k (ek.extract (384 * p.k) (384 * p.k + 32))
  decaps dk _ := MatrixWithin nb p.k (dk.extract (768 * p.k) (768 * p.k + 32))

end MLKEM

/-! ## X-Wing -/

namespace XWing

/-- The ML-KEM-768 coins `d ‖ z` that X-Wing's seed `sk` expands to (draft-06 section 5.2). -/
def mlkemCoins (sk : Bytes) : Bytes := (Keccak.shake256 sk 96).extract 0 64

def sizes : KemSizes := ⟨32, 1216, 32, 64, 1120⟩

/-- Draft-06 sections 5.2 to 5.5 over `spec`. Key generation returns `(pk, sk)`, the seed being
the decapsulation key. -/
def det : DetKEM where
  keyGen sk := ((generateKeyPairDerand spec sk).2, (generateKeyPairDerand spec sk).1)
  encaps := encapsulateDerand spec
  decaps dk ct := decapsulate spec ct dk

/-- As `MLKEM.domain` for the ML-KEM-768 half: `ρ` comes from the expanded seed in key generation
and decapsulation, and from `pk[1152 : 1184]` in encapsulation. -/
def domain (nb : Nat) : Domain where
  keyGen sk := MLKEM.MatrixWithin nb 3 (MLKEM.keyGenRho MLKEM.mlkem768 (mlkemCoins sk))
  encaps pk _ := MLKEM.MatrixWithin nb 3 (pk.extract 1152 1184)
  decaps sk _ := MLKEM.MatrixWithin nb 3 (MLKEM.keyGenRho MLKEM.mlkem768 (mlkemCoins sk))

end XWing

end KemSpec
