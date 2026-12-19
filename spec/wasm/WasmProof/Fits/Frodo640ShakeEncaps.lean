import WasmProof.Bound
import KemImpl.Frodo.ConstantTime

/-!
# FrodoKEM-640-SHAKE encapsulation: every store within capacity

`capsE` is the list of capacities `emit-wasm` gives the arrays of FrodoKEM-640-SHAKE's encapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`frodo640shake_encaps.layout.json`. `encaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.Frodo

open CT

/-- The capacities `emit-wasm` gives the arrays of encapsulation, in words. -/
def capsE : List (Arr × Nat) :=
  [("pk", 9616), ("rand", 48), ("ct", 9752), ("ss", 16), ("Arow", 640), ("Bpk", 5120),
   ("Bpp", 5120), ("Cpp", 64), ("Enc", 64), ("Epp", 64), ("Sp", 5120), ("fin", 9768), ("g", 48),
   ("ga_in", 18), ("ga_out", 1280), ("gin", 64), ("h_S", 25), ("h_f_RC", 24), ("rb", 20608),
   ("sein", 33)]

/-- The analysis passes on encapsulation with `capsE`. -/
theorem encaps_storesFit :
    Bound.storesFit (KemImpl.Frodo.encaps KemImpl.Frodo.frodo640shake) capsE = true := by
  decide +kernel

end WasmProof.Frodo
