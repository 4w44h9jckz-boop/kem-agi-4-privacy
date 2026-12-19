import WasmProof.Bound
import KemImpl.McEliece.Encap

/-!
# Classic-McEliece-348864 encapsulation: every store within capacity

`caps_mceliece348864_encaps` is the list of capacities `emit-wasm` gives the arrays of
Classic-McEliece-348864's encapsulation program: for each array, the size its run of the IR reaches
on the test input of `WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written
to `mceliece348864_encaps.layout.json`. `mceliece348864_encaps_storesFit` says that the interval
analysis of `WasmProof/Bound.lean` passes on the program with these capacities, so that every store
of every run lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide
+kernel` in a file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.McEliece

open CT

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def caps_mceliece348864_encaps : List (Arr × Nat) :=
  [("pk", 261120), ("rnd", 65536), ("ct", 96), ("ss", 32), ("a", 64), ("e", 436), ("h_S", 25),
   ("h_f_RC", 24), ("hin", 533)]

/-- The analysis passes on encapsulation with `caps_mceliece348864_encaps`. -/
theorem mceliece348864_encaps_storesFit :
    Bound.storesFit (KemImpl.McEliece.encap KemSpec.McEliece.mceliece348864) caps_mceliece348864_encaps = true := by
  decide +kernel

end WasmProof.McEliece
