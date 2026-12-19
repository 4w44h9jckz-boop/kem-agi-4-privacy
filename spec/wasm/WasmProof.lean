import WasmProof.Run
import WasmProof.Defs
import WasmProof.Instr
import WasmProof.Block
import WasmProof.Compile
import WasmProof.IR
import WasmProof.Layout
import WasmProof.Pieces
import WasmProof.Mulhi
import WasmProof.Expr
import WasmProof.Stmt
import WasmProof.Loop
import WasmProof.Trace
import WasmProof.Main
import WasmProof.Bytes
import WasmProof.DecodeInstr
import WasmProof.Decode
import WasmProof.Roundtrip
import WasmProof.Bound
import WasmProof.Kem
import WasmProof.Fits.MLKEM512KeyGen
import WasmProof.Fits.MLKEM512Encaps
import WasmProof.Fits.MLKEM512Decaps
import WasmProof.Fits.MLKEM768KeyGen
import WasmProof.Fits.MLKEM768Encaps
import WasmProof.Fits.MLKEM768Decaps
import WasmProof.Fits.MLKEM1024KeyGen
import WasmProof.Fits.MLKEM1024Encaps
import WasmProof.Fits.MLKEM1024Decaps
import WasmProof.MLKEM
import WasmProof.BoundSplit
import WasmProof.Fits.XWingKeyGen
import WasmProof.Fits.XWingEncaps
import WasmProof.Fits.XWingDecaps
import WasmProof.XWing
import WasmProof.Fits.Frodo640ShakeKeyGen
import WasmProof.Fits.Frodo640ShakeEncaps
import WasmProof.Fits.Frodo640ShakeDecaps
import WasmProof.Frodo

/-!
# The Wasm emitter proved (PLAN 14.3)

`WasmProof/` proves `WasmEmit.compile` correct against the semantics of `Wasm/Exec.lean`, and
`WasmEmit.encode` against the decoder of `Wasm/Binary.lean`.

- `emit_correct`, `emit_trace`, `emit_ct` (`Main.lean`), with `_layout` forms for the layout
  `emit-wasm` uses.
- `decode_encode`, `decode_encode_layout` (`Roundtrip.lean`): the bytes of a compiled module
  decode to it.
- `fits_of_storesFit` (`Bound.lean`): an interval analysis of a program's store indices, checked
  by `decide +kernel`, that shows every store of every run lands below its array's capacity.
  `Fits/` runs it on each program with the capacities `emit-wasm` gives it, one program per file.
  `BoundSplit.lean` runs the same analysis in pieces, for the programs too large to check in one
  (`fits_of_chain`).
- `Kem.lean`: the emitter's theorems in the form the KEM files use.
- `MLKEM.lean`: ML-KEM-512's, ML-KEM-768's and ML-KEM-1024's key generation, encapsulation and
  decapsulation, which return on every input and give FIPS 203's outputs when the matrix is
  sampled within the programs' bound.
- `XWing.lean`: X-Wing's key generation, encapsulation and decapsulation, the same.
- `Frodo.lean`: FrodoKEM-640-SHAKE's key generation, encapsulation and decapsulation, which
  return on every input and give the specification's outputs on every input of the right sizes.
-/
