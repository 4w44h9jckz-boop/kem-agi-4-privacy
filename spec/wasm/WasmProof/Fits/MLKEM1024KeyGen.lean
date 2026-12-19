import WasmProof.Bound
import KemImpl.MLKEM

/-!
# ML-KEM-1024 key generation: every store within capacity

`capsK` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-1024's key generation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem1024_keygen.layout.json`. `keyGen_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every
run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by
`decide +kernel` in a file of its own, so that `lake` checks the three programs in parallel.
-/

namespace WasmProof.MLKEM1024

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of key generation, in words. -/
def capsK : List (Arr × Nat) :=
  [("d", 32), ("z", 32), ("ek", 1568), ("dk", 3168), ("MG", 128), ("MHS", 25), ("MHfRC", 24),
   ("MKA", 4096), ("MKT", 1024), ("MKV", 2048), ("MKaB", 34), ("MKaC", 168), ("MKaS", 25),
   ("MKaW", 560), ("MKahfB", 25), ("MKahfC", 5), ("MKahfK", 24), ("MKrO", 128), ("MKrP", 33),
   ("MZ", 128), ("Mgi", 33), ("Mgo", 64)]

/-- The analysis passes on key generation with `capsK`. -/
theorem keyGen_storesFit :
    Bound.storesFit (KemImpl.MLKEM.keyGenProg mlkem1024) capsK = true := by
  decide +kernel

end WasmProof.MLKEM1024
