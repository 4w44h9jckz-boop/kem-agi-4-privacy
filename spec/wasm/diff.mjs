// Run one module's invocations in Node's V8, for diff.py (PLAN 14.9). The counterpart of
// `wasm-diff run` (WasmDiff.lean): it reads the same job and prints the same JSON lines.
//
// Usage: node diff.mjs JOB.json [TIME_LIMIT_MS]
//
// JOB.json: {"module": PATH, "grow": PAGES, "invocations": [{"export": NAME, "args": ["i32:N",
// "i64:N", ...], "results": ["i32" | "i64", ...]}, ...]}, values as unsigned decimals. The
// module is compiled and instantiated (no imports) in a worker thread, which grows the exported
// memory by `grow` pages (0 if absent) with WebAssembly.Memory.prototype.grow, then calls each
// export in order on that one instance and posts one record per call; the main thread prints
// them, one JSON line each:
//
//   {"module": "ok"} or {"module": "error", "error": MESSAGE} (compile, instantiate, grow), then
//   per invocation {"n": K, "outcome": ..., "mem_size": BYTES, "mem_hash": HEX16}, where outcome is
//   "values" (with "values": ["i32:N", ...]), "trap" (with "trap", the cause named as
//   Wasm/Exec.lean's Trap.message names it), "stack overflow" (V8's RangeError), "error" (any
//   other exception, with "error"), or "timeout" (no mem_size, mem_hash).
//
// The memory is the exported one (diff.py's smith configuration exports everything); mem_hash
// is FNV-1a 64 over its bytes, 16 hexadecimal digits, as in WasmDiff.lean; without a memory,
// mem_size is 0 and mem_hash the offset basis. The time limit (default 2000 ms) runs from the
// start of the worker to the first record and from each record to the next; when it expires the
// worker is terminated, the current invocation is reported as "timeout" and the rest are not run.
// The run also stops after a stack overflow, as WasmDiff.lean stops after `exhausted`.
import { readFileSync } from "node:fs";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";

// FNV-1a 64 on 32-bit halves: the prime is 2^40 + 0x1b3, and every intermediate sum stays below
// 2^53, so the doubles are exact.
function fnv1a64(u8) {
  let lo = 0x84222325, hi = 0xcbf29ce4;
  for (let i = 0; i < u8.length; i++) {
    const l = (lo ^ u8[i]) >>> 0;
    const a = l * 0x1b3;
    lo = a >>> 0;
    hi = (hi * 0x1b3 + Math.floor(a / 4294967296) + ((l << 8) >>> 0)) >>> 0;
  }
  return hi.toString(16).padStart(8, "0") + lo.toString(16).padStart(8, "0");
}

const TRAPS = {
  "unreachable": "unreachable",
  "memory access out of bounds": "out of bounds memory access",
  "divide by zero": "integer divide by zero",
  "remainder by zero": "integer divide by zero",
  "divide result unrepresentable": "integer overflow",
};

function toJs(s) {
  const [t, n] = s.split(":");
  const v = BigInt(n);
  if (t === "i32") return Number(BigInt.asIntN(32, v));
  if (t === "i64") return BigInt.asIntN(64, v);
  throw new Error(`bad value ${s}`);
}

function fromJs(v, t) {
  if (t === "i32") return `i32:${v >>> 0}`;
  if (t === "i64") return `i64:${BigInt.asUintN(64, v)}`;
  throw new Error(`bad type ${t}`);
}

function worker() {
  const { bytes, grow, invocations } = workerData;
  let instance, memory;
  try {
    instance = new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
    memory = Object.values(instance.exports).find((x) => x instanceof WebAssembly.Memory);
    if (grow > 0) {
      if (!memory) throw new Error("no exported memory to grow");
      memory.grow(grow);
    }
  } catch (e) {
    parentPort.postMessage({ module: "error", error: String(e) });
    return;
  }
  parentPort.postMessage({ module: "ok" });
  for (let n = 0; n < invocations.length; n++) {
    const inv = invocations[n];
    let rec;
    try {
      const r = instance.exports[inv.export](...inv.args.map(toJs));
      const rs = inv.results.length === 0 ? [] : inv.results.length === 1 ? [r] : r;
      rec = { n, outcome: "values", values: inv.results.map((t, i) => fromJs(rs[i], t)) };
    } catch (e) {
      if (e instanceof WebAssembly.RuntimeError)
        rec = { n, outcome: "trap", trap: TRAPS[e.message] ?? e.message };
      else if (e instanceof RangeError && e.message === "Maximum call stack size exceeded")
        rec = { n, outcome: "stack overflow" };
      else rec = { n, outcome: "error", error: String(e) };
    }
    const u8 = memory ? new Uint8Array(memory.buffer) : new Uint8Array(0);
    rec.mem_size = u8.length;
    rec.mem_hash = fnv1a64(u8);
    parentPort.postMessage(rec);
    if (rec.outcome === "stack overflow") break;
  }
  parentPort.postMessage({ done: true });
}

function main() {
  const [jobPath, limitArg = "2000"] = process.argv.slice(2);
  const limit = Number(limitArg);
  if (!jobPath || !Number.isSafeInteger(limit) || limit <= 0) {
    process.stderr.write("usage: node diff.mjs JOB.json [TIME_LIMIT_MS]\n");
    process.exitCode = 2;
    return;
  }
  const job = JSON.parse(readFileSync(jobPath, "utf8"));
  const bytes = readFileSync(job.module);
  const out = (o) => process.stdout.write(JSON.stringify(o) + "\n");
  const w = new Worker(new URL(import.meta.url), {
    workerData: { bytes, grow: job.grow ?? 0, invocations: job.invocations },
  });
  let next = 0; // the index of the invocation running now
  let started = false; // whether the module compiled and was instantiated
  let finished = false;
  let timer;
  const finish = () => {
    finished = true;
    clearTimeout(timer);
    w.terminate();
  };
  const arm = () => {
    clearTimeout(timer);
    timer = setTimeout(() => {
      if (finished) return;
      if (!started) out({ module: "timeout" });
      else if (next < job.invocations.length) out({ n: next, outcome: "timeout" });
      finish();
    }, limit);
  };
  arm();
  w.on("message", (m) => {
    if (finished) return;
    if (m.done) return finish();
    out(m);
    if (m.module === "error") return finish();
    if (m.module === "ok") started = true;
    if (m.n !== undefined) next = m.n + 1;
    arm();
  });
  w.on("error", (e) => {
    if (finished) return;
    out({ n: next, outcome: "error", error: String(e) });
    finish();
  });
  w.on("exit", () => {
    if (!finished) {
      out({ n: next, outcome: "error", error: "the worker exited" });
      finish();
    }
  });
}

if (isMainThread) main();
else worker();
