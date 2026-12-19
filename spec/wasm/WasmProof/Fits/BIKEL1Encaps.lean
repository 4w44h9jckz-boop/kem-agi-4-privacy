import WasmProof.Bound
import KemImpl.BIKE

/-!
# BIKE-L1 encapsulation: every store within capacity

`caps_bike_l1_encaps` is the list of capacities `emit-wasm` gives the arrays of BIKE-L1's
encapsulation program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`bike_l1_encaps.layout.json`. `bike_l1_encaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.BIKE

open CT

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def caps_bike_l1_encaps : List (Arr × Nat) :=
  [("pk", 1541), ("rand", 64), ("ct", 1573), ("ss", 32), ("en_C0", 193), ("en_D", 449),
   ("en_E", 386), ("en_HP", 193), ("en_KB", 1605), ("en_KS", 25), ("en_Kf_RC", 24), ("en_L", 32),
   ("en_M", 32), ("en_T", 321), ("en_hWL", 134), ("en_hstr", 536), ("en_hxS", 25),
   ("en_hxf_RC", 24), ("en_lbuf", 3082), ("en_lhS", 25), ("en_lhf_RC", 24)]

/-- The analysis passes on encapsulation with `caps_bike_l1_encaps`. -/
theorem bike_l1_encaps_storesFit :
    Bound.storesFit (KemImpl.BIKE.encaps KemSpec.BIKE.L1) caps_bike_l1_encaps = true := by
  decide +kernel

end WasmProof.BIKE
