import WasmProof.Bound
import KemImpl.BIKE

/-!
# BIKE-L1 key generation: every store within capacity

`caps_bike_l1_keygen` is the list of capacities `emit-wasm` gives the arrays of BIKE-L1's key
generation program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`bike_l1_keygen.layout.json`. `bike_l1_keygen_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.BIKE

open CT

/-- The capacities `emit-wasm` gives the arrays of key generation, in words. -/
def caps_bike_l1_keygen : List (Arr × Nat) :=
  [("rand", 64), ("pk", 1541), ("sk", 5223), ("kg_D", 449), ("kg_H", 193), ("kg_H0", 193),
   ("kg_H1", 193), ("kg_T", 321), ("kg_W", 142), ("kg_iF", 193), ("kg_iG", 193), ("kg_iT", 193),
   ("kg_iX", 193), ("kg_iY", 193), ("kg_imA0", 208), ("kg_imA1", 312), ("kg_imA2", 468),
   ("kg_imA3", 702), ("kg_imA4", 1053), ("kg_imB0", 208), ("kg_imB1", 312), ("kg_imB2", 468),
   ("kg_imB3", 702), ("kg_imB4", 1053), ("kg_imP0", 416), ("kg_imP1", 624), ("kg_imP2", 936),
   ("kg_imP3", 1404), ("kg_imP4", 2106), ("kg_inv", 193), ("kg_isched", 32), ("kg_seed", 32),
   ("kg_str", 568), ("kg_xS", 25), ("kg_xf_RC", 24)]

/-- The analysis passes on key generation with `caps_bike_l1_keygen`. -/
theorem bike_l1_keygen_storesFit :
    Bound.storesFit (KemImpl.BIKE.keygen KemSpec.BIKE.L1) caps_bike_l1_keygen = true := by
  decide +kernel

end WasmProof.BIKE
