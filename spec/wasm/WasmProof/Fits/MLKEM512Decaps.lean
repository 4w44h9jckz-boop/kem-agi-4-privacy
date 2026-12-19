import WasmProof.Bound
import KemImpl.MLKEM

/-!
# ML-KEM-512 decapsulation: every store within capacity

`capsD` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-512's decapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`mlkem512_decaps.layout.json`. `decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every
run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by
`decide +kernel` in a file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.MLKEM512

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def capsD : List (Arr × Nat) :=
  [("dk", 1632), ("ek", 800), ("ct", 768), ("ss", 32), ("MDS", 512), ("MDU", 512), ("MDW", 256),
   ("MDX", 256), ("MEA", 1024), ("MEE", 768), ("MEM", 256), ("MET", 512), ("MEU", 512),
   ("MEW", 256), ("MEY", 512), ("MEaB", 34), ("MEaC", 168), ("MEaS", 25), ("MEaW", 560),
   ("MEahfB", 25), ("MEahfC", 5), ("MEahfK", 24), ("MEqO", 128), ("MEqP", 33), ("MErO", 192),
   ("MErP", 33), ("MG", 128), ("MHS", 25), ("MHfRC", 24), ("MZ", 128), ("Mc2", 768), ("Mgi", 64),
   ("Mgo", 64), ("Mji", 800), ("Mkb", 32)]

/-- The analysis passes on decapsulation with `capsD`. -/
theorem decaps_storesFit :
    Bound.storesFit (KemImpl.MLKEM.decapsProg mlkem512) capsD = true := by
  decide +kernel

end WasmProof.MLKEM512
