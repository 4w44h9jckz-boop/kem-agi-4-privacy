// Run one module emit-wasm wrote in Node's V8 (PLAN 14.2), for v8.py.
//
// Usage: node run.mjs MODULE.wasm BLOCK_BYTES [BASE]
//
// The module exports `run(base : i32)` and its memory. run.mjs instantiates it once (no
// imports), grows the memory if the block at BASE (default 0, a multiple of 8) does not fit,
// then reads records from stdin until it ends, as spec/x86/stub.s does for one record:
//
//   stdin, per record:  an 8-byte little-endian iteration count n >= 1, then the initial block
//                       (BLOCK_BYTES bytes)
//   stdout, per record: the block after the last call (BLOCK_BYTES bytes), then the start and
//                       end times as two (seconds, nanoseconds) pairs of 8-byte little-endian
//                       words, from the monotonic clock, read just before the first copy and
//                       just after the last call
//
// Each iteration copies the initial block to BASE in the module's memory and calls run(BASE).
// A trap (a store past an array's capacity reaches `unreachable`) prints "trap: " and the
// error, for example "trap: RuntimeError: unreachable", to stderr and exits with status 3.
// Bad arguments or input exit with status 2.
import { readFileSync } from "node:fs";

function fail(msg) {
  process.stderr.write(`run.mjs: ${msg}\n`);
  process.exit(2);
}

const [path, sizeArg, baseArg = "0"] = process.argv.slice(2);
const size = Number(sizeArg);
const base = Number(baseArg);
if (!path || !Number.isSafeInteger(size) || size < 0 || size % 8 !== 0)
  fail("usage: node run.mjs MODULE.wasm BLOCK_BYTES [BASE]");
if (!Number.isSafeInteger(base) || base < 0 || base % 8 !== 0 || base + size > 2 ** 32)
  fail(`bad base ${baseArg}`);

const { instance } = await WebAssembly.instantiate(readFileSync(path), {});
const { run, memory } = instance.exports;
if (typeof run !== "function" || !(memory instanceof WebAssembly.Memory))
  fail("the module does not export run and memory");
if (memory.buffer.byteLength < base + size)
  memory.grow(Math.ceil((base + size - memory.buffer.byteLength) / 65536));

const input = readFileSync(0);
const outs = [];
let off = 0;
while (off < input.length) {
  if (input.length - off < 8 + size) fail("a record is cut short");
  const n = input.readBigUInt64LE(off);
  const init = input.subarray(off + 8, off + 8 + size);
  off += 8 + size;
  if (n < 1n) fail("the iteration count must be at least 1");
  const block = new Uint8Array(memory.buffer, base, size);
  const t0 = process.hrtime.bigint();
  try {
    for (let k = 0n; k < n; k++) {
      block.set(init);
      run(base);
    }
  } catch (e) {
    process.stderr.write(`trap: ${e}\n`);
    process.exit(3);
  }
  const t1 = process.hrtime.bigint();
  const out = Buffer.alloc(size + 32);
  out.set(new Uint8Array(memory.buffer, base, size));
  out.writeBigUInt64LE(t0 / 1000000000n, size);
  out.writeBigUInt64LE(t0 % 1000000000n, size + 8);
  out.writeBigUInt64LE(t1 / 1000000000n, size + 16);
  out.writeBigUInt64LE(t1 % 1000000000n, size + 24);
  outs.push(out);
}
process.stdout.write(Buffer.concat(outs));
