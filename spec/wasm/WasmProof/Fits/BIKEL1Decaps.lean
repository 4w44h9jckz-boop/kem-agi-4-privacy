import WasmProof.Bound
import KemImpl.BIKE

/-!
# BIKE-L1 decapsulation: every store within capacity

`caps_bike_l1_decaps` is the list of capacities `emit-wasm` gives the arrays of BIKE-L1's
decapsulation program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`bike_l1_decaps.layout.json`. `bike_l1_decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.BIKE

open CT

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def caps_bike_l1_decaps : List (Arr × Nat) :=
  [("ct", 1573), ("sk", 5223), ("ss", 32), ("de_C0", 193), ("de_E", 386), ("de_E2", 386),
   ("de_KB", 1605), ("de_KS", 25), ("de_Kf_RC", 24), ("de_L", 32), ("de_M", 32), ("de_S", 193),
   ("de_W", 142), ("de_fD", 449), ("de_fMSK", 772), ("de_fT", 321), ("de_fUPC", 1544),
   ("de_hWL", 134), ("de_hstr", 536), ("de_hxS", 25), ("de_hxf_RC", 24), ("de_lbuf", 3082),
   ("de_lhS", 25), ("de_lhf_RC", 24), ("de_sD", 449), ("de_sT", 321), ("de_sX", 193)]

/-- The analysis passes on decapsulation with `caps_bike_l1_decaps`. -/
theorem bike_l1_decaps_storesFit :
    Bound.storesFit (KemImpl.BIKE.decaps KemSpec.BIKE.L1) caps_bike_l1_decaps = true := by
  decide +kernel

end WasmProof.BIKE
