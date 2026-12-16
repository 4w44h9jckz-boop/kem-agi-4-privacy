// An independent check of the delivery descriptor draft's vectors, in JavaScript: the canonical
// encoding by `canonicalize` (RFC 8785, by one of its authors), keccak256 by @noble/hashes, and
// JSON Schema validation by Ajv (draft 2020-12). It shares no code with checklist/kitlib.py.
//
//   (cd erc/assets/delivery-descriptor/crosscheck && npm ci) && node erc/assets/delivery-descriptor/crosscheck/crosscheck.mjs
//
// It prints one JSON object; `ok` is true when every id, canonical encoding and schema result
// agrees with vectors.json and the descriptor files.
import { readFileSync, readdirSync } from 'node:fs';
import { dirname, join, relative } from 'node:path';
import { fileURLToPath } from 'node:url';
import { createRequire } from 'node:module';

const require = createRequire(import.meta.url);
const canonicalize = require('canonicalize');
const Ajv2020 = require('ajv/dist/2020').default;
const { keccak_256 } = require('@noble/hashes/sha3');
const { bytesToHex } = require('@noble/hashes/utils');

const here = dirname(fileURLToPath(import.meta.url));
const assets = join(here, '..');
const repo = join(assets, '..', '..', '..');
const read = (p) => JSON.parse(readFileSync(p, 'utf8'));
const id = (obj) => '0x' + bytesToHex(keccak_256(new TextEncoder().encode(canonicalize(obj))));

const ajv = new Ajv2020({ allErrors: true, strict: false });
const schemas = {};
for (const [fmt, file] of [['kem/v1', 'kem.schema.json'], ['delivery-profile/v1', 'delivery-profile.schema.json'], ['receiver/v1', 'receiver.schema.json']]) {
  schemas[fmt] = ajv.compile(read(join(assets, 'schema', file)));
}
const schemaOk = (doc) => {
  const v = schemas[doc.descriptor];
  return v ? v(doc) : false;
};

const vec = read(join(assets, 'vectors.json'));
const wrong = [];
const out = { kems: 0, profiles: 0, same_id: 0, receivers: 0, invalid_rejected_by_schema: 0, invalid_schema_valid: [] };

const dir = (d) => readdirSync(join(repo, d)).filter((f) => f.endsWith('.json')).map((f) => join(repo, d, f));
const files = { kems: dir('checklist/descriptors/kems'), profiles: dir('checklist/descriptors/profiles') };
for (const part of ['kems', 'profiles']) {
  for (const path of files[part]) {
    const doc = read(path);
    const file = relative(repo, path);
    const v = vec[part].find((x) => x.file === file);
    const body = part === 'kems' ? doc.kem : doc.profile;
    if (!v) wrong.push(`${file}: not in vectors.json`);
    else {
      if (canonicalize(body) !== v.canonical) wrong.push(`${file}: canonical encoding differs`);
      if (id(body) !== v.id) wrong.push(`${file}: id differs`);
    }
    if (!schemaOk(doc)) wrong.push(`${file}: schema: ${ajv.errorsText(schemas[doc.descriptor]?.errors)}`);
    out[part] += 1;
  }
  if (vec[part].length !== files[part].length) wrong.push(`${part}: vectors.json lists ${vec[part].length}, the folder holds ${files[part].length}`);
}
for (const s of vec.same_id) {
  if (id(JSON.parse(s.text)) !== s.id) wrong.push(`same_id: ${s.what}`);
  out.same_id += 1;
}
for (const r of vec.receivers) {
  if (!schemaOk(r.receiver)) wrong.push(`receiver ${r.case}: schema`);
  out.receivers += 1;
}
// Ajv judges the schema half of each invalid case; some cases break a rule the schema cannot
// state (a level, a concatenation, a reference to another document), which kitlib.py judges.
for (const c of vec.invalid) {
  if (schemaOk(c.document)) out.invalid_schema_valid.push(c.case);
  else out.invalid_rejected_by_schema += 1;
}
out.ok = wrong.length === 0;
out.wrong = wrong;
const version = (name) => read(join(here, 'node_modules', name, 'package.json')).version;
out.versions = { canonicalize: version('canonicalize'), ajv: version('ajv'), '@noble/hashes': version('@noble/hashes') };
console.log(JSON.stringify(out, null, 1));
