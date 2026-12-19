import WasmProof.Bound
import KemImpl.NTRU

/-!
# NTRU-HPS-2048-509 decapsulation: every store within capacity

`caps_hps2048509_decaps` is the list of capacities `emit-wasm` gives the arrays of
NTRU-HPS-2048-509's decapsulation program: for each array, the size its run of the IR reaches on the
test input of `WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`ntru_hps2048509_decaps.layout.json`. `ntru_hps2048509_decaps_storesFit` says that the interval
analysis of `WasmProof/Bound.lean` passes on the program with these capacities, so that every store
of every run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide
+kernel` in a file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.NTRU

open CT

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def caps_hps2048509_decaps : List (Arr × Nat) :=
  [("sk", 935), ("ct", 699), ("ss", 32), ("b", 509), ("buf", 731), ("c", 509), ("cf", 509),
   ("dh_S", 25), ("dh_f_RC", 24), ("f", 509), ("fg", 1017), ("finv3", 509), ("invh", 509),
   ("liftm", 509), ("m", 509), ("mf", 509), ("r", 509), ("rk", 32), ("rm", 204)]

/-- The analysis passes on decapsulation with `caps_hps2048509_decaps`. -/
theorem ntru_hps2048509_decaps_storesFit :
    Bound.storesFit (KemImpl.NTRU.decaps KemSpec.NTRU.hps2048509) caps_hps2048509_decaps = true := by
  decide +kernel

end WasmProof.NTRU
