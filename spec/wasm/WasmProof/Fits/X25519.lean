import WasmProof.Bound
import KemImpl.X25519

/-!
# X25519: every store within capacity

`caps` is the list of capacities `emit-wasm` gives the arrays of X25519's scalar multiplication
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`x25519.layout.json`. `x25519_storesFit` says that the interval analysis of `WasmProof/Bound.lean`
passes on the program with these capacities, so that every store of every run lands below its
array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a file of its
own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.X25519

open CT

/-- The capacities `emit-wasm` gives the arrays of scalar multiplication, in words. -/
def caps : List (Arr × Nat) :=
  [("k", 32), ("u", 32), ("out", 32), ("x_ks", 32)]

/-- The analysis passes on scalar multiplication with `caps`. -/
theorem x25519_storesFit :
    Bound.storesFit (KemImpl.X25519.x25519Prog) caps = true := by
  decide +kernel

end WasmProof.X25519
