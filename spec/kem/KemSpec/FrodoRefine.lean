import KemSpec.Refine
import KemSpec.Frodo

/-!
# FrodoKEM as a `DetKEM`

`Frodo.det p` is salted FrodoKEM, or eFrodoKEM, for parameter set `p`
(draft-longa-cfrg-frodokem-04, Section 7) with its randomness passed in as bytes, in the form
`KemSpec.RefinesOn` compares implementations with: key generation from `s || seedSE || z`
(`Frodo.keyGen`), encapsulation from a public key and `u || salt` (`Frodo.encaps`, which returns
`(ct, ss)`; a `DetKEM` returns `(ss, ct)`), and decapsulation (`Frodo.decaps`). Sampling reads a
fixed number of SHAKE output bits and has no rejection loop, so no domain is needed: an
implementation is correct when it refines `Frodo.det p` on `Domain.all`.
-/

namespace KemSpec.Frodo

/-- Key generation reads `lensec + lenSE + lenA` bytes of randomness, encapsulation
`lensec + lensalt`. -/
def sizes (p : Params) : KemSizes :=
  ⟨p.lenSec + p.lenSE + p.lenA, p.pkBytes, p.skBytes, p.lenSec + p.lenSalt, p.ctBytes⟩

/-- Sections 7.1 to 7.3, with encapsulation's output in the order `(ss, ct)`. -/
def det (p : Params) : DetKEM where
  keyGen := keyGen p
  encaps pk c := ((encaps p pk c).2, (encaps p pk c).1)
  decaps := decaps p

end KemSpec.Frodo
