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
import WasmProof.Fits.X25519
import WasmProof.X25519
import WasmProof.Fits.NTRUHps2048509Decaps
import WasmProof.NTRU
import WasmProof.Fits.Sntrup761Decaps
import WasmProof.NTRUPrime
import WasmProof.Kopis
import WasmProof.CSIDH
import WasmProof.Fits.HQC1KeyGen
import WasmProof.Fits.HQC1Encaps
import WasmProof.Fits.HQC1Decaps
import WasmProof.HQC
import WasmProof.Fits.McEliece348864Encaps
import WasmProof.McEliece
import WasmProof.Fits.BIKEL1KeyGen
import WasmProof.Fits.BIKEL1Encaps
import WasmProof.Fits.BIKEL1Decaps
import WasmProof.BIKE
import WasmProof.Fits.MLKEM512Prepare
import WasmProof.Fits.MLKEM512DecapsPrepared
import WasmProof.Fits.MLKEM768Prepare
import WasmProof.Fits.MLKEM768DecapsPrepared
import WasmProof.Fits.MLKEM1024Prepare
import WasmProof.Fits.MLKEM1024DecapsPrepared
import WasmProof.Fits.XWingPrepare
import WasmProof.Fits.XWingDecapsPrepared
import WasmProof.Prepared
import WasmProof.L.Frame
import WasmProof.L.Defs
import WasmProof.L.Sim
import WasmProof.L.Loop
import WasmProof.L.Trace
import WasmProof.L.Main
import WasmProof.L.Decode
import WasmProof.L.Roundtrip
import WasmProof.L.Kem
import WasmProof.L.MLKEM
import WasmProof.L.XWing
import WasmProof.L.Frodo
import WasmProof.L.Prepared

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
- `Prepared.lean`: the receiver's two programs of PLAN 16.1 for ML-KEM and X-Wing, the
  preparation of a key and decapsulation with the prepared key (PLAN 16.5). Both return on every
  input, the two run one after the other give FIPS 203's or draft-06's shared secret when the
  matrix is sampled within the programs' bound, and both are constant time for the prepared
  policies.
- `Frodo.lean`: FrodoKEM-640-SHAKE's key generation, encapsulation and decapsulation, which
  return on every input and give the specification's outputs on every input of the right sizes.
- `X25519.lean`, `NTRU.lean`, `NTRUPrime.lean`, `Kopis.lean`, `CSIDH.lean`, `HQC.lean`,
  `McEliece.lean`, `BIKE.lean`: the other programs `emit-wasm` emits, constant time, and for
  those the analysis passes on (X25519, NTRU-HPS-2048-509's and sntrup761's decapsulation, HQC-1,
  Classic-McEliece-348864's encapsulation and BIKE-L1), no trap on any input.
- `L/`: the same theorems for the second emitter, `WasmEmit.compileL`, which keeps the
  variables in Wasm locals (PLAN 14.8): `emitL_correct`, `emitL_trace`, `emitL_ct`
  (`L/Main.lean`), `decode_encodeL` (`L/Roundtrip.lean`), and the KEM theorems for its modules
  in `L/MLKEM.lean`, `L/XWing.lean`, `L/Frodo.lean` and `L/Prepared.lean` (namespaces
  `WasmProof.L.MLKEM`, `WasmProof.L.MLKEM1024`, `WasmProof.L.XWing`, `WasmProof.L.Frodo` and the
  others).
-/
