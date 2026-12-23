import WasmProof.Bound
import KemImpl.MLKEMPrepared

/-!
# ML-KEM-512 decapsulation with a prepared key: every store within capacity

`capsDP` is the list of capacities `emit-wasm` gives the arrays of ML-KEM-512's decapsulation
program with a prepared key (`decapsPreparedProg`, PLAN 16.1): for each array, the size its run of
the IR reaches on the test input of `WasmEmit/Entries.lean` (`capacities` in
`WasmEmit/Harness.lean`), as written to `mlkem512_decaps_prepared.layout.json`.
`decapsPrepared_storesFit` says that the interval analysis of `WasmProof/Bound.lean` passes on the
program with these capacities, so that every store of every run lands below its array's capacity
(`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a file of its own, so that `lake`
checks the programs in parallel.
-/

namespace WasmProof.MLKEM512

open CT KemSpec.MLKEM

/-- The capacities `emit-wasm` gives the arrays of decapsulation with a prepared key, in words. -/
def capsDP : List (Arr × Nat) :=
  [("dk", 1632), ("ek", 800), ("MEA", 1024), ("ct", 768), ("ss", 32), ("MDS", 512), ("MDU", 512),
   ("MDW", 256), ("MDX", 256), ("MEE", 768), ("MEM", 256), ("MET", 512), ("MEU", 512), ("MEW", 256),
   ("MEY", 512), ("MEqO", 128), ("MEqP", 33), ("MErO", 192), ("MErP", 33), ("MG", 128), ("MHS", 25),
   ("MHfRC", 24), ("MZ", 128), ("Mc2", 768), ("Mgi", 64), ("Mgo", 64), ("Mji", 800), ("Mkb", 32)]

/-- The analysis passes on decapsulation with a prepared key with `capsDP`. -/
theorem decapsPrepared_storesFit :
    Bound.storesFit (KemImpl.MLKEM.decapsPreparedProg mlkem512) capsDP = true := by
  decide +kernel

end WasmProof.MLKEM512
