// An independent check of the vectors of the delivery descriptor draft and of its agility part,
// in JavaScript: the canonical encoding by `canonicalize` (RFC 8785, by one of its authors),
// keccak256, SHA-256 and SHA3-256 by @noble/hashes, and JSON Schema validation by Ajv (draft
// 2020-12). The number rule, the list encoding, the secp256k1 point check and the commitment are
// written here again. It shares no code with checklist/kitlib.py.
//
//   (cd erc/assets/delivery-descriptor/crosscheck && npm ci) && node erc/assets/delivery-descriptor/crosscheck/crosscheck.mjs
//
// It prints one JSON object; `ok` is true when every id, canonical encoding, number verdict, list,
// commitment and schema result agrees with both vectors.json files and the descriptor files.
import { readFileSync, readdirSync } from 'node:fs';
import { dirname, join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const canonicalize = require('canonicalize');
const Ajv2020 = require('ajv/dist/2020').default;
const { keccak_256, sha3_256 } = require('@noble/hashes/sha3');
const { sha256 } = require('@noble/hashes/sha2');
const { bytesToHex, hexToBytes } = require('@noble/hashes/utils');

const here = dirname(fileURLToPath(import.meta.url));
const assets = join(here, '..');
const repo = join(assets, '..', '..', '..');
const agilityDir = join(repo, 'erc', 'assets', 'agile-kem-suites');
const readText = (p) => readFileSync(p, 'utf8');
const read = (p) => JSON.parse(readText(p));
const enc = new TextEncoder();
const id = (obj) => '0x' + bytesToHex(keccak_256(enc.encode(canonicalize(obj))));
const unhex = (x) => hexToBytes(x.startsWith('0x') ? x.slice(2) : x);
const hex = (b) => '0x' + bytesToHex(b);
const hexid = (i, width) => '0x' + i.toString(16).padStart(2 * width, '0');
const concat = (...a) => {
  const out = new Uint8Array(a.reduce((n, x) => n + x.length, 0));
  let at = 0;
  for (const x of a) { out.set(x, at); at += x.length; }
  return out;
};

// ------------------------------------------------------------------------------- the number rule

// A1: every number token of a JSON text is an integer without a sign, a fraction or an exponent,
// below 2^53, and the text then meets `section1`. The tokenizer skips strings (with their escapes) and reads each number token by the
// JSON grammar; JSON.parse then checks the rest of the text.
const numberRule = (text) => {
  for (let i = 0; i < text.length;) {
    const c = text[i];
    if (c === '"') {
      for (i += 1; text[i] !== '"'; i += text[i] === '\\' ? 2 : 1) {
        if (i >= text.length) return 'an unterminated string';
      }
      i += 1;
    } else if (c === '-' || (c >= '0' && c <= '9')) {
      const m = /^-?(0|[1-9][0-9]*)(\.[0-9]+)?([eE][+-]?[0-9]+)?/.exec(text.slice(i));
      if (!m) return `a malformed number at ${i}`;
      const tok = m[0];
      if (tok.startsWith('-')) return `an integer with a sign: ${tok}`;
      if (m[2] || m[3]) return `a fraction or an exponent: ${tok}`;
      if (BigInt(tok) >= 2n ** 53n) return `2^53 or more: ${tok}`;
      i += tok.length;
    } else i += 1;
  }
  let doc;
  try { doc = JSON.parse(text); } catch (e) { return `not JSON: ${e.message}`; }
  return section1(doc);
};

// The rest of Section 1's reading rules: member names are ASCII, and no string holds a lone
// surrogate, which I-JSON (RFC 7493) excludes. JSON.parse keeps an escaped lone surrogate as one
// UTF-16 code unit, so a string with one is not well formed.
const section1 = (x, path = '(root)') => {
  if (typeof x === 'string') return x.isWellFormed() ? null : `${path}: a lone surrogate`;
  if (Array.isArray(x)) {
    for (let i = 0; i < x.length; i += 1) { const e = section1(x[i], `${path}/${i}`); if (e) return e; }
    return null;
  }
  if (x !== null && typeof x === 'object') {
    for (const [k, v] of Object.entries(x)) {
      if (!/^[\x00-\x7f]*$/.test(k)) return `${path}: a member name outside ASCII`;
      const e = section1(v, `${path}/${k}`);
      if (e) return e;
    }
  }
  return null;
};

// ------------------------------------------------------------------------------- schemas

const ajv = new Ajv2020({ allErrors: true, strict: false });
const base = {};
for (const [fmt, file] of [['kem/v1', 'kem.schema.json'], ['delivery-profile/v1', 'delivery-profile.schema.json'], ['receiver/v1', 'receiver.schema.json']]) {
  base[fmt] = ajv.compile(read(join(assets, 'schema', file)));
}
ajv.addSchema(read(join(agilityDir, 'agility.schema.json')));
const agilityPart = ajv.getSchema('agility.schema.json#/$defs/agility');
const suitesPart = ajv.getSchema('agility.schema.json#/$defs/suites');
// A document is valid under the base draft's schema, and its profile's `agility` member or its
// receiver's part's `suites` member under the agility part's definitions.
const schemaOk = (doc) => {
  const v = base[doc?.descriptor];
  if (!v || !v(doc)) return false;
  if (doc.descriptor === 'delivery-profile/v1' && doc.profile && 'agility' in doc.profile && !agilityPart(doc.profile.agility)) return false;
  if (doc.descriptor === 'receiver/v1' && doc.receiver && 'suites' in doc.receiver && !suitesPart(doc.receiver.suites)) return false;
  return true;
};
const schemaText = (doc) => [base[doc?.descriptor], agilityPart, suitesPart].map((v) => v?.errors && ajv.errorsText(v.errors)).filter(Boolean).join('; ');

// ------------------------------------------------------------------------------- lists and keys

const P = 2n ** 256n - 2n ** 32n - 977n;
const modpow = (b, e, m) => {
  let r = 1n;
  for (b %= m; e > 0n; e >>= 1n, b = (b * b) % m) if (e & 1n) r = (r * b) % m;
  return r;
};
const sec1 = (k) => {
  if (k.length !== 33 || (k[0] !== 2 && k[0] !== 3)) return false;
  const x = BigInt('0x' + bytesToHex(k.slice(1)));
  return x < P && modpow((x * x * x + 7n) % P, (P - 1n) / 2n, P) === 1n;
};

// count(1) || count x (id(width) || u16be(len) || key), the whole of `b`.
const decodeList = (b, width, reserved, known) => {
  if (b.length < 1) return { error: 'truncated' };
  const n = b[0];
  if (n === 0) return { error: 'count 0' };
  let at = 1;
  const seen = new Set();
  const entries = [];
  for (let j = 0; j < n; j += 1) {
    if (at + width + 2 > b.length) return { error: 'truncated' };
    let sid = 0;
    for (let q = 0; q < width; q += 1) sid = sid * 256 + b[at + q];
    const len = b[at + width] * 256 + b[at + width + 1];
    at += width + 2;
    if (at + len > b.length) return { error: 'truncated' };
    const key = b.slice(at, at + len);
    at += len;
    const h = hexid(sid, width);
    if (seen.has(sid)) return { error: 'duplicate' };
    if (reserved.includes(h)) return { error: 'reserved' };
    if (known[h]) {
      if (len !== known[h].bytes) return { error: 'key length' };
      if (known[h].encoding === 'sec1-compressed-secp256k1' && !sec1(key)) return { error: 'key encoding' };
    }
    seen.add(sid);
    entries.push({ id: h, key: hex(key) });
  }
  if (at !== b.length) return { error: 'trailing' };
  return { entries };
};

const digests = { 'SHA3-256': sha3_256, 'SHA-256': sha256, keccak256: keccak_256 };
const commitment = (c, b) => concat(unhex(c.value), digests[c.hash](concat(enc.encode(c.label), b)).slice(0, c.take));

// ------------------------------------------------------------------------------- the checks

const vec = read(join(assets, 'vectors.json'));
const ag = read(join(agilityDir, 'vectors.json'));
const wrong = [];
const out = {
  kems: 0, profiles: 0, descriptor_texts_under_the_number_rule: 0, same_id: 0, numbers: 0, receivers: 0, commitments: 0, lists: 0,
  valid_schema_valid: 0, invalid_rejected_by_schema: 0, invalid_schema_valid: [],
};

const dir = (d) => readdirSync(join(repo, d)).filter((f) => f.endsWith('.json')).map((f) => join(repo, d, f));
const files = { kems: dir('checklist/descriptors/kems'), profiles: dir('checklist/descriptors/profiles') };
for (const part of ['kems', 'profiles']) {
  for (const path of files[part]) {
    const text = readText(path);
    const doc = JSON.parse(text);
    const file = relative(repo, path);
    const nr = numberRule(text);
    if (nr) wrong.push(`${file}: number rule: ${nr}`);
    out.descriptor_texts_under_the_number_rule += 1;
    const v = vec[part].find((x) => x.file === file);
    const body = part === 'kems' ? doc.kem : doc.profile;
    if (!v) wrong.push(`${file}: not in vectors.json`);
    else {
      if (canonicalize(body) !== v.canonical) wrong.push(`${file}: canonical encoding differs`);
      if (id(body) !== v.id) wrong.push(`${file}: id differs`);
    }
    if (!schemaOk(doc)) wrong.push(`${file}: schema: ${schemaText(doc)}`);
    out[part] += 1;
  }
  if (vec[part].length !== files[part].length) wrong.push(`${part}: vectors.json lists ${vec[part].length}, the folder holds ${files[part].length}`);
}
// The descriptors the experiments read are under the number rule too.
for (const path of dir('checklist/experiments/profiles').concat(dir('checklist/experiments/kems'))) {
  const nr = numberRule(readText(path));
  if (nr) wrong.push(`${relative(repo, path)}: number rule: ${nr}`);
  out.descriptor_texts_under_the_number_rule += 1;
}
for (const s of vec.same_id) {
  if (numberRule(s.text)) wrong.push(`same_id: ${s.what}: number rule`);
  if (id(JSON.parse(s.text)) !== s.id) wrong.push(`same_id: ${s.what}`);
  out.same_id += 1;
}
for (const c of vec.numbers) {
  const got = numberRule(c.text) === null ? 'accepts' : 'rejects';
  if (got !== c.reader) wrong.push(`numbers: ${c.case}: ${got}, the vector says ${c.reader}`);
  out.numbers += 1;
}
const wallet = read(join(repo, 'checklist/descriptors/profiles/wallet.json'));
for (const r of vec.receivers) {
  if (!schemaOk(r.receiver)) wrong.push(`receiver ${r.case}: schema: ${schemaText(r.receiver)}`);
  if (r.receiver.receiver.profile !== id(wallet.profile)) wrong.push(`receiver ${r.case}: profile id`);
  const c = wallet.profile.address.commitment;
  if (c.over.includes(r.form)) {
    const want = hex(commitment(c, unhex(r.meta)));
    if (r.receiver.receiver.commitment !== want) wrong.push(`receiver ${r.case}: commitment`);
    if (r.commitment_in_meta_address_vectors !== null && '0x' + r.commitment_in_meta_address_vectors !== want) wrong.push(`receiver ${r.case}: commitment differs from meta_address.json`);
  }
  out.receivers += 1;
}
for (const c of vec.commitments) {
  if (hex(commitment(c, unhex(c.bytes))) !== c.commitment) wrong.push(`commitments: ${c.case}`);
  out.commitments += 1;
}
for (const c of ag.lists) {
  const got = decodeList(unhex(c.bytes), c.width, c.reserved, c.known);
  if (JSON.stringify(got) !== JSON.stringify(c.result)) wrong.push(`lists: ${c.case}: ${JSON.stringify(got)}`);
  out.lists += 1;
}
// Ajv judges the schema half of each case. A valid case is valid under the schemas; some invalid
// cases break a rule the schemas cannot state (a level, a concatenation, a reference to another
// document), which kitlib.py judges, and vectors.py compares this list with jsonschema's.
for (const [src, v] of [['base', vec], ['agility', ag]]) {
  for (const c of v.valid) {
    const doc = c.file ? read(join(repo, c.file)) : c.document;
    if (schemaOk(doc)) out.valid_schema_valid += 1;
    else wrong.push(`${src} valid: ${c.case}: schema: ${schemaText(doc)}`);
  }
  for (const c of v.invalid) {
    if (schemaOk(c.document)) out.invalid_schema_valid.push(`${src}: ${c.case}`);
    else out.invalid_rejected_by_schema += 1;
  }
}
out.invalid_schema_valid.sort();
out.ok = wrong.length === 0;
out.wrong = wrong;
const version = (name) => read(join(here, 'node_modules', name, 'package.json')).version;
out.versions = { canonicalize: version('canonicalize'), ajv: version('ajv'), '@noble/hashes': version('@noble/hashes') };
console.log(JSON.stringify(out, null, 1));
