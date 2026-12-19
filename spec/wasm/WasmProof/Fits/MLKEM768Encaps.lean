import WasmProof.Bound
import KemImpl.MLKEM

/-!
# ML-KEM-768 encapsulation: every store within capacity

`capsE` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-768's encapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem768_encaps.layout.json`. `encaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every
run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by
`decide +kernel` in a file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.MLKEM768

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def capsE : List (Arr × Nat) :=
  [("ek", 1184), ("m", 32), ("ct", 1088), ("ss", 32), ("MEA", 2304), ("MEE", 1024), ("MEM", 256),
   ("MET", 768), ("MEU", 768), ("MEW", 256), ("MEY", 768), ("MEaB", 34), ("MEaC", 168),
   ("MEaS", 25), ("MEaW", 560), ("MEahfB", 25), ("MEahfC", 5), ("MEahfK", 24), ("MEqO", 128),
   ("MEqP", 33), ("MErO", 128), ("MErP", 33), ("MG", 128), ("MHS", 25), ("MHfRC", 24), ("MZ", 128),
   ("Mgi", 64), ("Mgo", 64)]

/-- The analysis passes on encapsulation with `capsE`. -/
theorem encaps_storesFit :
    Bound.storesFit (KemImpl.MLKEM.encapsProg mlkem768) capsE = true := by
  decide +kernel

end WasmProof.MLKEM768
