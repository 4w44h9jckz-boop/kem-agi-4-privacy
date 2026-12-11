// Runs a wasm32-wasip1 test binary in Node's WASI: `node scripts/wasi-run.mjs FILE.wasm [ARGS]`.
// If KEM_VECTORS is set, that directory is made visible to the program at /vectors and
// KEM_VECTORS is set to /vectors inside it.
import { readFile } from 'node:fs/promises';
import { WASI } from 'node:wasi';
import { argv, env, exit } from 'node:process';

const [file, ...args] = argv.slice(2);
const preopens = {};
const wenv = {};
if (env.KEM_VECTORS) {
  preopens['/vectors'] = env.KEM_VECTORS;
  wenv.KEM_VECTORS = '/vectors';
}
for (const k of ['KEM_DIFF_N', 'KEM_DIFF_SEED']) if (env[k]) wenv[k] = env[k];
const wasi = new WASI({ version: 'preview1', args: [file, ...args], env: wenv, preopens, returnOnExit: true });
const mod = await WebAssembly.compile(await readFile(file));
const inst = await WebAssembly.instantiate(mod, wasi.getImportObject());
exit(wasi.start(inst));
