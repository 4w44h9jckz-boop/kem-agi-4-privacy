import WasmProof.Bound
import KemImpl.MLKEMPrepared

/-!
# ML-KEM-1024 preparation of a key: every store within capacity

`capsP` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-1024's preparation program
(`prepareProg`, PLAN 16.1): for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem1024_prepare.layout.json`. `prepare_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.MLKEM1024

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of preparation, in words. -/
def capsP : List (Arr × Nat) :=
  [("ek", 1568), ("MEA", 4096), ("MEaB", 34), ("MEaC", 168), ("MEaS", 25), ("MEaW", 560),
   ("MEahfB", 25), ("MEahfC", 5), ("MEahfK", 24)]

/-- The analysis passes on preparation with `capsP`. -/
theorem prepare_storesFit :
    Bound.storesFit (KemImpl.MLKEM.prepareProg mlkem1024) capsP = true := by
  decide +kernel

end WasmProof.MLKEM1024
