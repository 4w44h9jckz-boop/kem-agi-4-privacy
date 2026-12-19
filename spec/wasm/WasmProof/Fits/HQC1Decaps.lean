import WasmProof.Bound
import KemImpl.HQC

/-!
# HQC-1 decapsulation: every store within capacity

`caps_hqc1_decaps` is the list of capacities `emit-wasm` gives the arrays of HQC-1's decapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`hqc1_decaps.layout.json`. `hqc1_decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.HQC

open CT

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def caps_hqc1_decaps : List (Arr × Nat) :=
  [("sk", 2321), ("ct", 4433), ("ss", 32), ("Sy", 30), ("bo", 31), ("bs", 31), ("bx", 31),
   ("c2", 4433), ("ce", 46), ("dF", 128), ("dG", 128), ("hb", 2209), ("hek", 32), ("hin", 4482),
   ("hw", 277), ("k_S", 25), ("k_f_RC", 24), ("kt", 64), ("mA", 554), ("mT", 554), ("mp", 16),
   ("r1", 75), ("r2", 75), ("rb", 408), ("re", 75), ("rsc", 46), ("rsg", 31), ("rsr", 46),
   ("sw", 277), ("sy", 66), ("tb", 900), ("tw", 277), ("uw", 277), ("vw", 276), ("zz", 31)]

/-- The analysis passes on decapsulation with `caps_hqc1_decaps`. -/
theorem hqc1_decaps_storesFit :
    Bound.storesFit (KemImpl.HQC.decaps KemSpec.HQC.hqc1) caps_hqc1_decaps = true := by
  decide +kernel

end WasmProof.HQC
