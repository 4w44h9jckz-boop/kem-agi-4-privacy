// The noble-post-quantum side of the KEM differential test (wallet/src/bin/kemdiff.rs):
// noble-post-quantum (pure JavaScript, pinned in package-lock.json) recomputes the wallet's
// X-Wing (its ml_kem768_x25519), ML-KEM-768 and ML-KEM-1024 cases, with the optional `msg`
// argument of encapsulate for deterministic encapsulation, and encapsulates N times per KEM with
// its own randomness for the wallet to decapsulate.
//
// Usage: node kemdiff.mjs CASES N    (prints a JSON report)

import { readFileSync } from 'node:fs';
import { ml_kem768, ml_kem1024 } from '@noble/post-quantum/ml-kem.js';
import { ml_kem768_x25519 } from '@noble/post-quantum/hybrid.js';

const version = JSON.parse(
  readFileSync(new URL('./node_modules/@noble/post-quantum/package.json', import.meta.url), 'utf8'),
).version;
const impl = `noble-post-quantum ${version} (Node ${process.version})`;
const kems = { mlkem768: ml_kem768, mlkem1024: ml_kem1024, xwing: ml_kem768_x25519 };

const [casesPath, nArg] = process.argv.slice(2);
const n = Number(nArg);
const unhex = (s) => Uint8Array.from(Buffer.from(s, 'hex'));
const hex = (b) => Buffer.from(b).toString('hex');
const attempt = (f) => {
  try {
    return f();
  } catch {
    return undefined;
  }
};

const checks = {};
const observed = {};
const mismatches = [];
const encaps = [];
const done = {};
const tally = (k, check, ok, source) => {
  checks[k] ??= {};
  const c = (checks[k][check] ??= [0, 0]);
  if (ok) c[0]++;
  else mismatches.push(`${impl}: ${k} ${source} ${check}`);
  c[1]++;
};
const observe = (k, what) => {
  observed[k] ??= {};
  observed[k][what] = (observed[k][what] ?? 0) + 1;
};
// A key is refused if encapsulating to it throws.
const verdict = (kem, pk) => (attempt(() => kem.encapsulate(pk)) ? 'accept' : 'reject');
const decap = (kem, ct, sk) => {
  const s = attempt(() => kem.decapsulate(ct, sk));
  return s ? hex(s) : 'err';
};

for (const line of readFileSync(casesPath, 'utf8').split('\n')) {
  if (!line) continue;
  const x = line.split(' ');
  const [name, source] = x;
  const kem = kems[name];
  const seed = unhex(x[2]);
  const keys = attempt(() => kem.keygen(seed));
  tally(name, 'keygen', !!keys && hex(keys.publicKey) === x[3], source);
  if (!keys) continue;
  tally(name, 'decaps', decap(kem, unhex(x[5]), keys.secretKey) === x[6], source);
  tally(name, 'rejection',
    decap(kem, unhex(x[7]), keys.secretKey) === x[8] && decap(kem, unhex(x[9]), keys.secretKey) === x[10], source);
  const det = attempt(() => kem.encapsulate(unhex(x[3]), unhex(x[4])));
  tally(name, 'encaps_det', !!det && hex(det.cipherText) === x[5] && hex(det.sharedSecret) === x[6], source);
  const v = verdict(kem, unhex(x[11]));
  tally(name, 'bad_pk', v === x[12], source);
  observe(name, `bad_pk ${v === 'reject' ? 'refused at encapsulation' : 'accepted'}`);
  if (name === 'xwing') {
    const got = decap(kem, unhex(x[13]), keys.secretKey);
    tally(name, 'low_order', got === x[14], source);
    observe(name, `low_order_ct decapsulation ${got === 'err' ? 'fails' : 'returns a secret'}`);
    const vl = verdict(kem, unhex(x[15]));
    tally(name, 'low_order_pk', vl === x[16], source);
    observe(name, `low_order_pk ${vl === 'reject' ? 'refused at encapsulation' : 'accepted'}`);
  }
  if (source.startsWith('label/') && (done[name] ?? 0) < n) {
    const r = kem.encapsulate(unhex(x[3]));
    encaps.push({ kem: name, seed: x[2], ct: hex(r.cipherText), ss: hex(r.sharedSecret) });
    done[name] = (done[name] ?? 0) + 1;
  }
}

console.log(JSON.stringify({ impl, checks, observed, mismatches, encaps }, null, 1));
