import WasmProof.Bound
import KemImpl.Frodo.ConstantTime

/-!
# FrodoKEM-640-SHAKE decapsulation: every store within capacity

`capsD` is the list of capacities `emit-wasm` gives the arrays of FrodoKEM-640-SHAKE's decapsulation
program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`frodo640shake_decaps.layout.json`. `decaps_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.Frodo

open CT

/-- The capacities `emit-wasm` gives the arrays of decapsulation, in words. -/
def capsD : List (Arr × Nat) :=
  [("ct", 9752), ("sk_s", 16), ("pk", 9616), ("sk_ST", 10240), ("pkh", 16), ("ss", 16),
   ("Arow", 640), ("Bp", 5120), ("Bpk", 5120), ("Bpp", 5120), ("Cm", 64), ("Cpp", 64), ("Enc", 64),
   ("Epp", 64), ("M", 64), ("ST", 5120), ("Sp", 5120), ("fin", 9768), ("g", 48), ("ga_in", 18),
   ("ga_out", 1280), ("gin", 64), ("h_S", 25), ("h_f_RC", 24), ("kh", 16), ("kp", 16),
   ("rb", 20608), ("sein", 33)]

/-- The analysis passes on decapsulation with `capsD`. -/
theorem decaps_storesFit :
    Bound.storesFit (KemImpl.Frodo.decaps KemImpl.Frodo.frodo640shake) capsD = true := by
  decide +kernel

end WasmProof.Frodo
