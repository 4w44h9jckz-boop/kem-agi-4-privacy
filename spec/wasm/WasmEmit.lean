import Wasm.Syntax
import CT.Lang

/-!
# Emitting spec/kem's programs as WebAssembly (PLAN 14.2)

`WasmEmit/` holds the emitter from `CT.Stmt` to `Wasm.Module`, the encoder to bytes and the
harness. This root imports what the emitter builds on.
-/
