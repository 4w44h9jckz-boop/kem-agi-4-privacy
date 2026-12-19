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
import WasmProof.MLKEM

/-!
# The Wasm emitter proved (PLAN 14.3)

`WasmProof/` proves `WasmEmit.compile` correct against the semantics of `Wasm/Exec.lean`.
-/
