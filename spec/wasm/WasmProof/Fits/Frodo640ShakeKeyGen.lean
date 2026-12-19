import WasmProof.Bound
import KemImpl.Frodo.ConstantTime

/-!
# FrodoKEM-640-SHAKE key generation: every store within capacity

`capsK` is the list of capacities `emit-wasm` gives the arrays of FrodoKEM-640-SHAKE's key
generation program: for each array, the size its run of the IR reaches on the test input of
`WasmEmit/Entries.lean` (`capacities` in `WasmEmit/Harness.lean`), as written to
`frodo640shake_keygen.layout.json`. `keyGen_storesFit` says that the interval analysis of
`WasmProof/Bound.lean` passes on the program with these capacities, so that every store of every run
lands below its array's capacity (`Bound.fits_of_storesFit`). It is checked by `decide +kernel` in a
file of its own, so that `lake` checks the programs in parallel.
-/

namespace WasmProof.Frodo

open CT

/-- The capacities `emit-wasm` gives the arrays of key generation, in words. -/
def capsK : List (Arr × Nat) :=
  [("rand", 64), ("pk", 9616), ("sk", 19888), ("Arow", 640), ("Bm", 5120), ("E", 5120),
   ("ST", 5120), ("ga_in", 18), ("ga_out", 1280), ("h_S", 25), ("h_f_RC", 24), ("pkhA", 16),
   ("rb", 20480), ("seedA", 16), ("sein", 33)]

/-- The analysis passes on key generation with `capsK`. -/
theorem keyGen_storesFit :
    Bound.storesFit (KemImpl.Frodo.keyGen KemImpl.Frodo.frodo640shake) capsK = true := by
  decide +kernel

end WasmProof.Frodo
