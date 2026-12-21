'use strict';
// The delivery profiles this drill's deliveries run under, and the bytes a run records for
// checklist/experiments/check.py to read under them (PLAN 12.3):
//   checklist/descriptors/profiles/railgun.json     the hybrid suites 0xf1 and 0xf2: the envelope
//                                                   is `memo`, the address is version 2 with a
//                                                   commitment to a suite list delivered off chain
//   checklist/descriptors/profiles/railgun-v1.json  today's delivery, for receivers without a
//                                                   suite list: one KEM (Railgun ECDH), address
//                                                   version 1
// A record names each profile it runs under with the id computed here, and lists one `envelope`
// item per output whose CommitmentCiphertext the run produced and one `address` item per receiver
// address it used, each with the verdict the run expects under the profile (check.py's docstring
// has the format).

const fs = require('fs');
const path = require('path');
const { ethers } = require('ethers');
const { bech32m } = require('@scure/base');
const { REPO_ROOT } = require('./env');

const HYBRID = 'checklist/descriptors/profiles/railgun.json';
const TODAY = 'checklist/descriptors/profiles/railgun-v1.json';

/**
 * RFC 8785 for these documents: object keys sorted by UTF-16 code units (JavaScript's default
 * sort, as RFC 8785 asks), strings, integers and literals as JSON.stringify writes them, no
 * whitespace. The documents hold no floats.
 */
function canonical(x) {
  if (Array.isArray(x)) return `[${x.map(canonical).join(',')}]`;
  if (x !== null && typeof x === 'object') {
    return `{${Object.keys(x).sort().map((k) => `${JSON.stringify(k)}:${canonical(x[k])}`).join(',')}}`;
  }
  if (typeof x === 'number' && !Number.isInteger(x)) throw new Error('a profile holds no floats');
  return JSON.stringify(x);
}

/** A profile's id: keccak256 of the canonical JSON of the document's `profile` member. */
function profileId(rel) {
  const doc = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, rel), 'utf8'));
  return ethers.keccak256(Buffer.from(canonical(doc.profile), 'utf8'));
}

/** {repository-relative path: id} for the profiles a run names. */
function profileIds(rels) {
  return Object.fromEntries(rels.map((rel) => [rel, profileId(rel)]));
}

const toBytes = (x) => Buffer.from(ethers.getBytes(typeof x === 'string' && !x.startsWith('0x') ? `0x${x}` : x));
const hex = (b) => ethers.hexlify(b);

function word(x, what) {
  const b = toBytes(x);
  if (b.length !== 32) throw new Error(`${what} is ${b.length} bytes, not 32`);
  return b;
}

/**
 * The envelope of one output's CommitmentCiphertext (`cc`, as in boundParams), as the profile's
 * `notification.fields` places the envelope's fields in the event's:
 *   railgun.json: `memo` alone is the envelope, suite_id || kem_ct || the engine's own memo bytes.
 *     The other fields go alongside as extra keys: the blinded viewing keys are the ciphertext of
 *     the hybrid's ECDH component, the ciphertext words are the note sealed under the hybrid's
 *     key, and annotationData, which the profile names as outside the delivery, is kept as the
 *     event has it.
 *   railgun-v1.json: kem_ct is blindedSenderViewingKey || blindedReceiverViewingKey (64 bytes),
 *     then sealed_note is ciphertext[0] || ciphertext[1] || ciphertext[2] || ciphertext[3] ||
 *     memo, the event fields in the order the profile names them. annotationData, which the
 *     profile names as the engine's annotation data under the sender's viewing key and not part
 *     of the delivery, goes alongside as an extra key.
 */
function envelope(profile, cc) {
  const words = cc.ciphertext.map((w, i) => word(w, `ciphertext[${i}]`));
  const bsvk = word(cc.blindedSenderViewingKey, 'blindedSenderViewingKey');
  const brvk = word(cc.blindedReceiverViewingKey, 'blindedReceiverViewingKey');
  if (profile === HYBRID) {
    return {
      bytes: hex(toBytes(cc.memo)),
      blindedSenderViewingKey: hex(bsvk), blindedReceiverViewingKey: hex(brvk),
      ciphertext: words.map(hex), annotationData: hex(toBytes(cc.annotationData)),
    };
  }
  if (profile === TODAY) {
    return {
      bytes: hex(Buffer.concat([bsvk, brvk, ...words, toBytes(cc.memo)])),
      annotationData: hex(toBytes(cc.annotationData)),
    };
  }
  throw new Error(`no envelope layout for ${profile}`);
}

/**
 * The data of a 0zk bech32m address, as the profile's address form lays it out: engine version 1
 * (address-v1) is 0x01 || master_pk || network_id || viewing_pk; the drill's version 2
 * (address-v2, src/pq.js) is 0x02 || the same three fields || the 31-byte commitment. Both are
 * byte for byte the forms' field order, so the decoded data is recorded as it is.
 */
function addressBytes(address) {
  return Buffer.from(bech32m.fromWords(bech32m.decode(address, Math.max(90, address.length)).words));
}

/** The `produced` list of a record: envelopes in the order they were made, then addresses. */
class Produced {
  constructor() {
    this.envelopes = [];
    this.addresses = new Map();
  }

  /** One output's CommitmentCiphertext under `profile`; `extra` holds expect, note and any other keys. */
  envelope(profile, where, cc, { expect = 'valid', ...extra } = {}) {
    this.envelopes.push({ kind: 'envelope', profile, where, expect, ...envelope(profile, cc), ...extra });
  }

  /**
   * A receiver address under `profile`, with `list` the suite list it commits to (railgun.json).
   * An address used again with the same list adds `where` to its item's `used_in`.
   */
  address(profile, where, address, { list, expect = 'valid', ...extra } = {}) {
    const bytes = hex(addressBytes(address));
    const key = `${profile} ${bytes} ${list ? hex(list) : ''} ${expect}`;
    const it = this.addresses.get(key);
    if (it) {
      if (!it.used_in.includes(where)) it.used_in.push(where);
      Object.assign(it, extra);
      return;
    }
    this.addresses.set(key, { kind: 'address', profile, where, expect, bytes, ...(list ? { list: hex(list) } : {}), used_in: [where], ...extra });
  }

  items() {
    return [...this.envelopes, ...this.addresses.values()];
  }
}

module.exports = { HYBRID, TODAY, canonical, profileId, profileIds, envelope, addressBytes, Produced };
