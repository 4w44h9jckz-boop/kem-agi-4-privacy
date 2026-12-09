import KemSpec.XWing
import KemSpec.MLKEM
import KemSpec.X25519

/-!
# X-Wing over the ML-KEM-768 and X25519 specifications

`spec` fills `XWing.Parts` with FIPS 203's internal algorithms for ML-KEM-768 and RFC 7748's
X25519. Draft-06 calls ML-KEM-768.Decaps (FIPS 203 Algorithm 21), whose input checks hold for
every decapsulation key that `expandDecapsulationKey` produces and every 1088-byte ciphertext,
so `Decaps_internal` (Algorithm 18) stands in for it.
-/

namespace KemSpec.XWing

def spec : Parts where
  mlkemKeyGen := MLKEM.keyGenInternal MLKEM.mlkem768
  mlkemEncaps := MLKEM.encapsInternal MLKEM.mlkem768
  mlkemDecaps := MLKEM.decapsInternal MLKEM.mlkem768
  x25519 := X25519.x25519

end KemSpec.XWing
