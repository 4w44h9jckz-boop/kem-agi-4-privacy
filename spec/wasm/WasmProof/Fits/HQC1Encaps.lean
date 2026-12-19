import WasmProof.Bound
import KemImpl.HQC

/-!
# HQC-1 encapsulation: every store within capacity

`caps_hqc1_encaps` is the list of capacities `emit-wasm` gives the arrays of HQC-1's encapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`hqc1_encaps.layout.json`. `hqc1_encaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.HQC

open CT

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def caps_hqc1_encaps : List (Arr × Nat) :=
  [("pk", 2241), ("m", 16), ("salt", 16), ("ct", 4433), ("ss", 32), ("hb", 2209), ("hek", 32),
   ("hin", 2242), ("hw", 277), ("k_S", 25), ("k_f_RC", 24), ("kt", 64), ("mA", 554), ("mT", 554),
   ("r1", 75), ("r2", 75), ("re", 75), ("rsc", 46), ("rsg", 31), ("sw", 277), ("tb", 900),
   ("tw", 277), ("uw", 277), ("vw", 276)]

/-- The analysis passes on encapsulation with `caps_hqc1_encaps`. -/
theorem hqc1_encaps_storesFit :
    Bound.storesFit (KemImpl.HQC.encaps KemSpec.HQC.hqc1) caps_hqc1_encaps = true := by
  decide +kernel

end WasmProof.HQC
