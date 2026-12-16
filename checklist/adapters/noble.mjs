// The checklist kit's reference KEMs for step 11: noble-post-quantum (pure JavaScript, the copy
// pinned in wallet/diff/noble/package-lock.json, which wallet/src/bin/kemdiff.rs also uses),
// answering the kit's `kem` requests on each KEM's own inputs: FIPS 203's d || z and m for
// ML-KEM, X-Wing's 32-byte seed and 64-byte eseed. One JSON object per line on stdin and stdout.
//
// Install once: (cd wallet/diff/noble && npm ci). Usage: node checklist/adapters/noble.mjs

import { createInterface } from 'node:readline';
import { readFileSync } from 'node:fs';

const base = new URL('../../wallet/diff/noble/node_modules/@noble/post-quantum/', import.meta.url);
const { ml_kem768, ml_kem1024 } = await import(new URL('ml-kem.js', base));
const { ml_kem768_x25519 } = await import(new URL('hybrid.js', base));
const version = JSON.parse(readFileSync(new URL('package.json', base), 'utf8')).version;
const kems = { 'ML-KEM-768': ml_kem768, 'ML-KEM-1024': ml_kem1024, 'X-Wing': ml_kem768_x25519 };
const unhex = (s) => Uint8Array.from(Buffer.from(String(s).replace(/^0x/, ''), 'hex'));
const hex = (b) => Buffer.from(b).toString('hex');

function handle(req) {
  if (req.op === 'hello') {
    return { name: `noble-post-quantum ${version} (Node ${process.version})`, kems: Object.keys(kems).map((name) => ({ name, native: true })), ops: ['kem'] };
  }
  if (req.op !== 'kem' || !kems[req.kem]) return { unsupported_or_bad_request: `${req.op} ${req.kem}` };
  const k = kems[req.kem];
  try {
    if (req.do === 'keygen') {
      const { publicKey, secretKey } = k.keygen(unhex(req.seed));
      return { pk: hex(publicKey), sk: hex(secretKey) };
    }
    if (req.do === 'encaps') {
      const { cipherText, sharedSecret } = k.encapsulate(unhex(req.pk), unhex(req.m));
      return { ct: hex(cipherText), ss: hex(sharedSecret) };
    }
    if (req.do === 'decaps') return { ss: hex(k.decapsulate(unhex(req.ct), unhex(req.sk))) };
  } catch (e) {
    return { error: String(e.message || e).slice(0, 200) };
  }
  return { unsupported_or_bad_request: req.do };
}

for await (const line of createInterface({ input: process.stdin })) {
  if (line.trim()) process.stdout.write(`${JSON.stringify(handle(JSON.parse(line)))}\n`);
}
