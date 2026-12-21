import Wasm.Syntax
import CT.Lang
import WasmEmit.Layout
import WasmEmit.Emit
import WasmEmit.Encode
import WasmEmit.Wat
import WasmEmit.Harness
import WasmEmit.Tests
import WasmEmit.Entries
import WasmEmit.EmitL

/-!
# Emitting spec/kem's programs as WebAssembly (PLAN 14.2)

`WasmEmit/` holds the emitter from `CT.Stmt` to `Wasm.Module`, the encoder to bytes and the
harness:

- `Layout.lean`: the context block's layout, copied from `spec/a64`;
- `Emit.lean`: `compile`, one clear case per construct of the language;
- `Encode.lean`: the binary format; `Wat.lean`: the text format;
- `Harness.lean`, `Tests.lean`, `Entries.lean`: what `emit-wasm` (`EmitWasm.lean`) writes, for
  `check.py` (`wasm-tools`) and `v8.py` (Node's V8).
-/
