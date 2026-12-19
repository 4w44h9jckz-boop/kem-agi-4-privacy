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
import WasmProof.MLKEM

/-!
# The Wasm emitter proved (PLAN 14.3)

`WasmProof/` proves `WasmEmit.compile` correct against the semantics of `Wasm/Exec.lean`, and
`WasmEmit.encode` against the decoder of `Wasm/Binary.lean`.

- `emit_correct`, `emit_trace`, `emit_ct` (`Main.lean`), with `_layout` forms for the layout
  `emit-wasm` uses.
- `decode_encode`, `decode_encode_layout` (`Roundtrip.lean`): the bytes of a compiled module
  decode to it.
- `MLKEM.lean`: ML-KEM-1024's key generation, encapsulation and decapsulation.
-/
