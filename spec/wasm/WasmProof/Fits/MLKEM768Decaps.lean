import WasmProof.Bound
import KemImpl.MLKEM

/-!
# ML-KEM-768 decapsulation: every store within capacity

`capsD` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-768's decapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem768_decaps.layout.json`. `decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every
run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by
`decide +kernel` in a file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.MLKEM768

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def capsD : List (Arr × Nat) :=
  [("dk", 2400), ("ek", 1184), ("ct", 1088), ("ss", 32), ("MDS", 768), ("MDU", 768), ("MDW", 256),
   ("MDX", 256), ("MEA", 2304), ("MEE", 1024), ("MEM", 256), ("MET", 768), ("MEU", 768),
   ("MEW", 256), ("MEY", 768), ("MEaB", 34), ("MEaC", 168), ("MEaS", 25), ("MEaW", 560),
   ("MEahfB", 25), ("MEahfC", 5), ("MEahfK", 24), ("MEqO", 128), ("MEqP", 33), ("MErO", 128),
   ("MErP", 33), ("MG", 128), ("MHS", 25), ("MHfRC", 24), ("MZ", 128), ("Mc2", 1088), ("Mgi", 64),
   ("Mgo", 64), ("Mji", 1120), ("Mkb", 32)]

/-- The analysis passes on decapsulation with `capsD`. -/
theorem decaps_storesFit :
    Bound.storesFit (KemImpl.MLKEM.decapsProg mlkem768) capsD = true := by
  decide +kernel

end WasmProof.MLKEM768
