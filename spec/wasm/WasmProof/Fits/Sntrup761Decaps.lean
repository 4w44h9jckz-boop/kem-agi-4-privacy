import WasmProof.Bound
import KemImpl.NTRUPrime

/-!
# sntrup761 decapsulation: every store within capacity

`caps_sntrup761_decaps` is the list of capacities `emit-wasm` gives the arrays of sntrup761's
decapsulation program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`sntrup761_decaps.layout.json`. `sntrup761_decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.NTRUPrime

open CT

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def caps_sntrup761_decaps : List (Arr × Nat) :=
  [("sk", 1763), ("ct", 1039), ("ss", 32), ("c", 761), ("cW", 761), ("cf", 761), ("cnew", 1039),
   ("dhhB", 256), ("dhhH", 8), ("dhhK", 80), ("dhhW", 80), ("dhhbuf", 192), ("dsB", 1152),
   ("dsH", 8), ("dsK", 80), ("dsW", 80), ("dsbuf", 192), ("e", 761), ("ev", 761), ("f", 761),
   ("fg", 1521), ("h", 761), ("hW", 761), ("hr", 761), ("hx", 1072), ("r", 761), ("renc", 191),
   ("vv", 761)]

/-- The analysis passes on decapsulation with `caps_sntrup761_decaps`. -/
theorem sntrup761_decaps_storesFit :
    Bound.storesFit (KemImpl.NTRUPrime.decaps KemSpec.NTRUPrime.sntrup761) caps_sntrup761_decaps = true := by
  decide +kernel

end WasmProof.NTRUPrime
