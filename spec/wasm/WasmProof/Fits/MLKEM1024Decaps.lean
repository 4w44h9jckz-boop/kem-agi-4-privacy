import WasmProof.Bound
import KemImpl.MLKEM

/-!
# ML-KEM-1024 decapsulation: every store within capacity

`capsD` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-1024's decapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem1024_decaps.layout.json`. `decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every
run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by
`decide +kernel` in a file of its own, so that `lake` checks the three programs in parallel.
-/

namespace WasmProof.MLKEM1024

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def capsD : List (Arr × Nat) :=
  [("dk", 3168), ("ek", 1568), ("ct", 1568), ("ss", 32), ("MDS", 1024), ("MDU", 1024),
   ("MDW", 256), ("MDX", 256), ("MEA", 4096), ("MEE", 1280), ("MEM", 256), ("MET", 1024),
   ("MEU", 1024), ("MEW", 256), ("MEY", 1024), ("MEaB", 34), ("MEaC", 168), ("MEaS", 25),
   ("MEaW", 560), ("MEahfB", 25), ("MEahfC", 5), ("MEahfK", 24), ("MEqO", 128), ("MEqP", 33),
   ("MErO", 128), ("MErP", 33), ("MG", 128), ("MHS", 25), ("MHfRC", 24), ("MZ", 128),
   ("Mc2", 1568), ("Mgi", 64), ("Mgo", 64), ("Mji", 1600), ("Mkb", 32)]

/-- The analysis passes on decapsulation with `capsD`. -/
theorem decaps_storesFit :
    Bound.storesFit (KemImpl.MLKEM.decapsProg mlkem1024) capsD = true := by
  decide +kernel

end WasmProof.MLKEM1024
