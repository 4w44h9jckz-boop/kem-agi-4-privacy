import WasmProof.Bound
import KemImpl.HQC

/-!
# HQC-1 key generation: every store within capacity

`caps_hqc1_keygen` is the list of capacities `emit-wasm` gives the arrays of HQC-1's key generation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`hqc1_keygen.layout.json`. `hqc1_keygen_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.HQC

open CT

/-- The capacities `emit-wasm` gives the arrays of key generation, in words. -/
def caps_hqc1_keygen : List (Arr × Nat) :=
  [("seed", 32), ("pk", 2241), ("sk", 2321), ("hb", 2209), ("hin", 33), ("hw", 277), ("k_S", 25),
   ("k_f_RC", 24), ("mA", 554), ("mT", 554), ("rb", 408), ("sd", 64), ("sw", 277), ("sx", 66),
   ("sy", 66), ("xo", 48)]

/-- The analysis passes on key generation with `caps_hqc1_keygen`. -/
theorem hqc1_keygen_storesFit :
    Bound.storesFit (KemImpl.HQC.keygen KemSpec.HQC.hqc1) caps_hqc1_keygen = true := by
  decide +kernel

end WasmProof.HQC
