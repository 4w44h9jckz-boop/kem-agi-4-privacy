#!/usr/bin/env python3
"""Simulation of threshold delivery of stealth-payment envelopes.

Usage, from the repository root on a clean worktree: python3 -I -B delivery/sim.py [seed]

It follows erc/erc-threshold-envelope-delivery.md end to end on an in-memory public channel and a
registry of in-process servers, and writes bench/results/<date>-delivery-sim.json with the commit
and command. What is real and what stands in:

- real: Shamir sharing over GF(2^8) (bytewise, polynomial 0x11d), a systematic Reed-Solomon
  erasure code over the same field, SHA3-256 and SHAKE256, ChaCha20-Poly1305 and X25519 (written
  from RFC 8439 and RFC 7748 in delivery/prims.py and checked against their test vectors on every
  run), the stake-weighted Select of the draft's Section 4, the locator, handle and deletion
  encodings, the transport-suite choice with a deny list, and the suites ERC's derivations of
  `ss`, the view tag, the note key and the tweak;
- stand-ins: the KEM is a Diffie-Hellman KEM over X25519 under the experimental suite id 0xf0,
  in place of X-Wing (the wallet crate implements the real suites), a payment's address is a hash
  of the spending key and the tweak, and a registry entry's weight is a number, not a proved
  effective balance;
- not modelled: the transport channels themselves, payment for servers, a chain.

Standard library only.
"""
import hashlib, itertools, json, math, os, random, struct, sys

sys.path.insert(0, "bench/data")
sys.path.insert(0, "delivery")
from _snapshot import write_snapshot
from prims import BASE, aead_decrypt, aead_encrypt, selftest, x25519

ZERO_NONCE = bytes(12)
SUITE = b"\xf0"  # experimental id: a DH-KEM stand-in, never on a public network
XWING_ENVELOPE, XWING_CT = 1190, 1120  # wallet/ record 2026-11-30-wallet-suites-6.json, 52-byte note


def H(*parts):
    return hashlib.sha3_256(b"".join(parts)).digest()


def XOF(label, data, n):
    return hashlib.shake_256(label + data).digest(n)


def u32(x):
    return struct.pack(">I", x)


def u64(x):
    return struct.pack(">Q", x)


# ---------------------------------------------------------------- GF(2^8), polynomial 0x11d

EXP = [0] * 512
LOG = [0] * 256
_x = 1
for _i in range(255):
    EXP[_i] = _x
    LOG[_x] = _i
    _x <<= 1
    if _x & 0x100:
        _x ^= 0x11D
for _i in range(255, 512):
    EXP[_i] = EXP[_i - 255]


def gmul(a, b):
    return 0 if a == 0 or b == 0 else EXP[LOG[a] + LOG[b]]


def ginv(a):
    return EXP[255 - LOG[a]]


def lagrange(xs, x0):
    out = []
    for j, xj in enumerate(xs):
        num, den = 1, 1
        for m, xm in enumerate(xs):
            if m != j:
                num = gmul(num, x0 ^ xm)
                den = gmul(den, xj ^ xm)
        out.append(gmul(num, ginv(den)))
    return out


def combine(coeffs, vectors):
    out = bytearray(len(vectors[0]))
    for c, v in zip(coeffs, vectors):
        if c == 0:
            continue
        lc = LOG[c]
        for k, b in enumerate(v):
            if b:
                out[k] ^= EXP[lc + LOG[b]]
    return bytes(out)


def shamir_split(secret, t, n):
    coeffs = [os.urandom(len(secret)) for _ in range(t - 1)]
    shares = []
    for x in range(1, n + 1):
        y = bytearray(secret)
        xp = 1
        for a in coeffs:
            xp = gmul(xp, x)
            for k, b in enumerate(a):
                y[k] ^= gmul(b, xp)
        shares.append(bytes(y))
    return shares


def rs_encode(data, t, n):
    size = -(-len(data) // t)
    padded = data + bytes(size * t - len(data))
    chunks = [padded[i * size:(i + 1) * size] for i in range(t)]
    base = list(range(1, t + 1))
    return [chunks[x - 1] if x <= t else combine(lagrange(base, x), chunks) for x in range(1, n + 1)]


def rs_decode(xs, fragments, t, length):
    return b"".join(combine(lagrange(xs, j), fragments) for j in range(1, t + 1))[:length]


# ---------------------------------------------------------------- the KEM stand-in and the suites ERC

class Keys:
    def __init__(self):
        self.view_sk = os.urandom(32)
        self.view_pk = x25519(self.view_sk, BASE)
        self.spend_pk = os.urandom(33)  # stand-in for a compressed secp256k1 key


def encaps(view_pk):
    e = os.urandom(32)
    ct = x25519(e, BASE)
    return ct, H(b"stand-in/dhkem", x25519(e, view_pk), ct, view_pk)


def decaps(view_sk, view_pk, ct):
    return H(b"stand-in/dhkem", x25519(view_sk, ct), ct, view_pk)


def derive(view_pk, ct, ss_kem):
    ss = H(b"pqsap/kdf/v1", SUITE, H(view_pk), u32(len(ct)), ct, ss_kem)
    return ss, H(b"pqsap/tag/v1", ss)[:1], H(b"pqsap/note/v1", ss), H(b"pqsap/tweak/v1", ss)


def address(spend_pk, tweak):
    return H(b"stand-in/address", spend_pk, tweak)[:20]


def make_envelope(keys, note):
    ct, ss_kem = encaps(keys.view_pk)
    ss, tag, note_key, tweak = derive(keys.view_pk, ct, ss_kem)
    addr = address(keys.spend_pk, tweak)
    return SUITE + ct + tag + aead_encrypt(note_key, ZERO_NONCE, note, SUITE + ct + tag + addr), addr


def open_envelope(keys, envelope):
    ct, tag, sealed = envelope[1:33], envelope[33:34], envelope[34:]
    ss, want, note_key, tweak = derive(keys.view_pk, ct, decaps(keys.view_sk, keys.view_pk, ct))
    if want != tag:
        return None
    addr = address(keys.spend_pk, tweak)
    try:
        return addr, aead_decrypt(note_key, ZERO_NONCE, sealed, SUITE + ct + tag + addr)
    except ValueError:
        return None


# ---------------------------------------------------------------- the threshold layer

def split_envelope(envelope, t, n):
    key, nonce = os.urandom(32), os.urandom(12)
    c = nonce + aead_encrypt(key, nonce, envelope, b"pqsap/share-envelope/v1")
    keys, frags = shamir_split(key, t, n), rs_encode(c, t, n)
    return c, [bytes([i + 1]) + keys[i] + frags[i] for i in range(n)]


def join_shares(shares, t, length, digest):
    """Recover the envelope from t shares whose ciphertext hashes right, leaving out first no
    share, then each one, then each pair and so on, so one corrupt share costs at most one try
    per share."""
    for drop in range(0, len(shares) - t + 1):
        for left_out in itertools.combinations(range(len(shares)), drop):
            subset = [s for i, s in enumerate(shares) if i not in left_out][:t]
            envelope = _join(subset, t, length, digest)
            if envelope is not None:
                return envelope
    return None


def _join(subset, t, length, digest):
    xs = [s[0] for s in subset]
    key = combine(lagrange(xs, 0), [s[1:33] for s in subset])
    c = rs_decode(xs, [s[33:] for s in subset], t, length)
    if H(c) != digest:
        return None
    try:
        return aead_decrypt(key, c[:12], c[12:], b"pqsap/share-envelope/v1")
    except ValueError:
        return None


class Server:
    def __init__(self, sid, weight, endpoint, suites=(b"\xf1", b"\xf0"), max_retention=30 * 86400):
        self.sid, self.weight, self.endpoint = sid, weight, endpoint
        self.suites, self.max_retention = list(suites), max_retention
        self.behaviour = "honest"
        self.store, self.ever_held, self.retain, self.used_suite = {}, {}, set(), {}

    def keeps(self, handle):
        return self.behaviour == "retain" or handle in self.retain

    def upload(self, handle, del_hash, expiry, share, suite):
        self.store[handle] = (del_hash, expiry, share)
        self.ever_held[handle] = share
        self.used_suite[handle] = suite

    def fetch(self, handle, now):
        if self.behaviour == "withhold" or handle not in self.store:
            return None
        del_hash, expiry, share = self.store[handle]
        if now > expiry:
            return None
        if self.behaviour == "corrupt":
            return share[:-1] + bytes([share[-1] ^ 1])  # one byte of the fragment
        return share

    def delete(self, handle, d):
        if handle in self.store and H(d) == self.store[handle][0]:
            del self.store[handle]
            if not self.keeps(handle):
                self.ever_held.pop(handle, None)

    def tick(self, now):
        for h in [h for h, v in self.store.items() if now > v[1]]:
            del self.store[h]
            if not self.keeps(h):
                self.ever_held.pop(h, None)


def select(seed, registry, n, expiry, ts):
    """Section 4's Select over a registry snapshot (the block's timestamp is ts)."""
    entries = sorted((s for s in registry if s.max_retention >= expiry - ts), key=lambda s: s.sid)
    stream = XOF(b"pqsap/select/v1", seed, 8 * (len(entries) + 1))
    picked, pos, endpoints = [], 0, set()
    while len(picked) < n:
        if not entries:
            return None
        weight = sum(s.weight for s in entries)
        r = int.from_bytes(stream[pos:pos + 8], "big")
        pos += 8
        x, run = (r * weight) >> 64, 0
        for k, s in enumerate(entries):
            run += s.weight
            if run > x:
                break
        entries.pop(k)
        if s.endpoint not in endpoints:
            endpoints.add(s.endpoint)
            picked.append(s)
    return picked


def handle(seed, i):
    return H(b"pqsap/handle/v1", seed, u32(i))[:16]


def transport_suite(server, deny):
    return next((s for s in server.suites if s not in deny), None)


class World:
    def __init__(self, registry):
        self.registry = registry
        self.txs, self.now, self.blocks = [], 0, {0: 0}

    def block(self):
        b = len(self.blocks)
        self.blocks[b] = self.now
        return b

    def send(self, items):
        self.txs.append((len(self.txs), self.now, items))

    def advance(self, dt):
        self.now += dt
        for s in self.registry:
            s.tick(self.now)


def pay_threshold(world, keys, note, t, n, ttl, rng, together=False, deny=frozenset()):
    envelope, addr = make_envelope(keys, note)
    c, shares = split_envelope(envelope, t, n)
    b, expiry = world.block(), world.now + ttl
    tries = 0
    while True:
        tries += 1
        seed = os.urandom(32)
        picked = select(seed, world.registry, n, expiry, world.blocks[b])
        if picked and all(transport_suite(s, deny) for s in picked):
            break
    ct, ss_kem = encaps(keys.view_pk)
    ss, tag, _, _ = derive(keys.view_pk, ct, ss_kem)
    loc = bytes([t, n]) + u32(len(c)) + u64(expiry) + H(c) + u64(b) + seed
    pointer = SUITE + ct + tag + aead_encrypt(H(b"pqsap/locator/v1", ss), ZERO_NONCE, loc, SUITE + ct + tag)
    placed = []
    for i, (s, share) in enumerate(zip(picked, shares), start=1):
        h, d = handle(seed, i), H(b"pqsap/delete/v1", ss, seed, u32(i))
        s.upload(h, H(d), expiry, share, transport_suite(s, deny))
        placed.append((s, h))
    if together:
        world.send([("pay", addr), ("pointer", pointer)])
    else:
        world.send([("pay", addr)])
        world.advance(rng.randint(60, 3600))
        world.send([("pointer", pointer)])
    return {"address": addr, "locator_len": len(loc), "pointer_len": len(pointer),
            "placed": placed, "seeds_tried": tries}


def open_pointer(world, keys, pointer):
    ct, tag, sealed = pointer[1:33], pointer[33:34], pointer[34:]
    ss, want, _, _ = derive(keys.view_pk, ct, decaps(keys.view_sk, keys.view_pk, ct))
    if want != tag:
        return None
    try:
        loc = aead_decrypt(H(b"pqsap/locator/v1", ss), ZERO_NONCE, sealed, SUITE + ct + tag)
    except ValueError:
        return None
    t, n = loc[0], loc[1]
    length, expiry = struct.unpack(">I", loc[2:6])[0], struct.unpack(">Q", loc[6:14])[0]
    digest, b, seed = loc[14:46], struct.unpack(">Q", loc[46:54])[0], loc[54:86]
    servers = select(seed, world.registry, n, expiry, world.blocks[b])
    entries = [(s, handle(seed, i), H(b"pqsap/delete/v1", ss, seed, u32(i))) for i, s in enumerate(servers, start=1)]
    return t, length, digest, entries


def receive(world, keys):
    paid = {a for _, _, items in world.txs for k, a in items if k == "pay"}
    found = []
    for _, _, items in world.txs:
        for kind, data in items:
            if kind != "pointer":
                continue
            opened = open_pointer(world, keys, data)
            if opened is None:
                continue
            t, length, digest, entries = opened
            got = [s.fetch(h, world.now) for s, h, _ in entries]
            envelope = join_shares([g for g in got if g is not None], t, length, digest)
            res = open_envelope(keys, envelope) if envelope else None
            if res is None or res[0] not in paid:
                found.append(("lost" if envelope is None else "bad", entries))
                continue
            for s, h, d in entries:
                s.delete(h, d)
            found.append(("found", entries))
    return found


def harvest(world, keys, envelopes_public=False):
    """An adversary that later holds the receiver's view key (a KEM break), the whole public
    channel, and whatever the servers kept."""
    linked, read = set(), 0
    for _, _, items in world.txs:
        pays = [a for k, a in items if k == "pay"]
        for kind, data in items:
            if kind == "envelope" and envelopes_public:
                res = open_envelope(keys, data)
                if res:
                    linked.add(res[0]); read += 1
            if kind != "pointer":
                continue
            opened = open_pointer(world, keys, data)
            if opened is None:
                continue
            t, length, digest, entries = opened
            if pays:
                linked.update(pays)
            held = [s.ever_held.get(h) for s, h, _ in entries]
            envelope = join_shares([x for x in held if x is not None], t, length, digest)
            if envelope is not None:
                res = open_envelope(keys, envelope)
                if res:
                    linked.add(res[0]); read += 1
    return len(linked), read


def registry_of(size, rng, shared_endpoints=0.0, weights=(32,)):
    """Entries with weights drawn from `weights`; a fraction share an endpoint with the previous
    entry, as validators run by one node do."""
    out = []
    for i in range(size):
        endpoint = out[-1].endpoint if out and rng.random() < shared_endpoints else i
        out.append(Server(i, rng.choice(weights), endpoint))
    return out


# ---------------------------------------------------------------- scenarios

def scenario_delivery(rng, t, n, size):
    out = {}
    for label, behaviour, count in [("all honest", None, 0), (f"{n - t} withhold", "withhold", n - t),
                                    (f"{n - t + 1} withhold", "withhold", n - t + 1), ("1 corrupt", "corrupt", 1)]:
        world, keys = World(registry_of(size, rng, 0.2)), Keys()
        p = pay_threshold(world, keys, b"note: invoice 42", t, n, 18 * 86400, rng)
        for s, _ in p["placed"][:count]:
            s.behaviour = behaviour
        res = receive(world, keys)
        out[label] = res[0][0]
        out[label + ", servers recomputed"] = [s.sid for s, _, _ in res[0][1]] == [s.sid for s, _ in p["placed"]]
        out[label + ", distinct endpoints"] = len({s.endpoint for s, _ in p["placed"]}) == n
    return out


def scenario_deny(rng, t, n):
    """Half the servers offer only the stand-in transport suite 0xf0, which the sender denies."""
    reg = registry_of(40, rng)
    for s in reg[::2]:
        s.suites = [b"\xf0"]
    world, keys = World(reg), Keys()
    p = pay_threshold(world, keys, b"deny", t, n, 86400, rng, deny=frozenset({b"\xf0"}))
    res = receive(world, keys)
    return {"delivered": res[0][0], "seeds_tried": p["seeds_tried"],
            "all_uploads_on_0xf1": all(s.used_suite[h] == b"\xf1" for s, h in p["placed"])}


def scenario_expiry(rng, t, n):
    world, keys = World(registry_of(20, rng)), Keys()
    pay_threshold(world, keys, b"late", t, n, 86400, rng)
    world.advance(2 * 86400)
    return receive(world, keys)[0][0]


def scenario_harvest(rng, t, n, size, keeper_counts, payments=4):
    rows = []
    for keepers in keeper_counts:
        world, keys = World(registry_of(size, rng)), Keys()
        placed = [pay_threshold(world, keys, b"note %d" % k, t, n, 86400, rng)["placed"] for k in range(payments)]
        for s, h in placed[0][:keepers]:
            s.retain.add(h)
        found = receive(world, keys)
        world.advance(2 * 86400)
        linked, read = harvest(world, keys)
        rows.append({"t": t, "n": n, "servers_of_one_payment_that_kept_shares": keepers, "payments": payments,
                     "delivered": sum(1 for f in found if f[0] == "found"),
                     "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_baseline_and_timing(rng, t, n, payments=4):
    rows = []
    world, keys = World(registry_of(20, rng)), Keys()
    for k in range(payments):
        envelope, addr = make_envelope(keys, b"note %d" % k)
        world.send([("pay", addr), ("envelope", envelope)])
    linked, read = harvest(world, keys, envelopes_public=True)
    rows.append({"case": "envelope announced with the payment (suites ERC alone)", "payments": payments,
                 "linked_to_receiver": linked, "notes_read": read})
    world, keys = World(registry_of(20, rng)), Keys()
    for k in range(payments):
        pay_threshold(world, keys, b"note %d" % k, t, n, 86400, rng, together=True)
    receive(world, keys)
    world.advance(2 * 86400)
    linked, read = harvest(world, keys)
    rows.append({"case": "pointer in the paying transaction, shares deleted", "payments": payments,
                 "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_sizes(t, n):
    c, shares = split_envelope(os.urandom(XWING_ENVELOPE), t, n)
    return {"t": t, "n": n, "envelope_bytes": XWING_ENVELOPE, "shared_ciphertext_bytes": len(c),
            "share_bytes": len(shares[0]), "stored_total_bytes": sum(len(x) for x in shares),
            "stored_over_envelope": round(sum(len(x) for x in shares) / XWING_ENVELOPE, 3),
            "locator_bytes": 86, "pointer_bytes_xwing": 1 + XWING_CT + 1 + 86 + 16}


def monte_carlo(rng, trials=1500, size=300):
    """Stake-weighted Select over a registry of mixed weights (32 and 2048, as after
    consolidation), with one adversary holding a share f of the weight."""
    rows = []
    reg = registry_of(size, rng, 0.0, weights=(32, 32, 32, 2048))
    total = sum(s.weight for s in reg)
    order = sorted(reg, key=lambda s: rng.random())
    for f in (0.2, 1 / 3):
        bad, acc = set(), 0
        for s in order:
            if acc + s.weight <= f * total:
                bad.add(s.sid); acc += s.weight
        fa = acc / total
        for t, n in [(3, 5), (17, 32)]:
            collude = withhold = 0
            for _ in range(trials):
                picked = select(rng.randbytes(32), reg, n, 0, 0)
                k = sum(1 for s in picked if s.sid in bad)
                collude += k >= t
                withhold += k >= n - t + 1
            tail = lambda k0: sum(math.comb(n, k) * fa ** k * (1 - fa) ** (n - k) for k in range(k0, n + 1))
            rows.append({"t": t, "n": n, "f_weight": round(fa, 4), "registry": size, "trials": trials,
                         "p_collude": round(collude / trials, 4), "p_withhold": round(withhold / trials, 4),
                         "binomial_collude": round(tail(t), 4), "binomial_withhold": round(tail(n - t + 1), 4)})
    return rows


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261203
    rng = random.Random(seed)
    vectors = selftest()
    assert all(vectors.values()), vectors
    result = {
        "rfc_vectors": vectors,
        "parameters": {"seed": seed},
        "delivery_3_of_5": scenario_delivery(rng, 3, 5, 20),
        "delivery_17_of_32": scenario_delivery(rng, 17, 32, 64),
        "deny_list": scenario_deny(rng, 3, 5),
        "expired_share": scenario_expiry(rng, 3, 5),
        "sizes_xwing_envelope": [scenario_sizes(t, n) for t, n in [(3, 5), (17, 32), (33, 64)]],
        "harvest": scenario_harvest(rng, 3, 5, 20, range(0, 6)) + scenario_harvest(rng, 17, 32, 64, [16, 17]),
        "harvest_baseline_and_timing": scenario_baseline_and_timing(rng, 3, 5),
        "selection": monte_carlo(rng),
    }
    checks = {}
    for key, (t, n) in [("delivery_3_of_5", (3, 5)), ("delivery_17_of_32", (17, 32))]:
        d = result[key]
        checks[f"{key}: delivered, all honest and {n - t} withholding"] = d["all honest"] == d[f"{n - t} withhold"] == "found"
        checks[f"{key}: lost with {n - t + 1} withholding"] = d[f"{n - t + 1} withhold"] == "lost"
        checks[f"{key}: corrupt share recovered"] = d["1 corrupt"] == "found"
        checks[f"{key}: receiver recomputes the servers"] = all(v for k, v in d.items() if k.endswith("recomputed"))
        checks[f"{key}: distinct endpoints"] = all(v for k, v in d.items() if k.endswith("endpoints"))
    checks["deny list: delivered, uploads on 0xf1 only"] = (result["deny_list"]["delivered"] == "found"
                                                           and result["deny_list"]["all_uploads_on_0xf1"])
    checks["lost after expiry"] = result["expired_share"] == "lost"
    checks["no link below t keepers"] = all(r["linked_to_receiver"] == 0 for r in result["harvest"]
                                            if r["servers_of_one_payment_that_kept_shares"] < r["t"])
    checks["one payment linked and read at t keepers"] = all(
        r["linked_to_receiver"] == 1 and r["notes_read"] == 1 for r in result["harvest"]
        if r["servers_of_one_payment_that_kept_shares"] >= r["t"])
    checks["all delivered in harvest runs"] = all(r["delivered"] == r["payments"] for r in result["harvest"])
    b = result["harvest_baseline_and_timing"]
    checks["public envelopes all linked and read"] = b[0]["linked_to_receiver"] == 4 and b[0]["notes_read"] == 4
    checks["pointer in paying tx links without reading"] = b[1]["linked_to_receiver"] == 4 and b[1]["notes_read"] == 0
    result["checks"], result["all_pass"] = checks, all(checks.values())
    path = write_snapshot("delivery-sim", {
        "inputs": {"erc": "erc/erc-threshold-envelope-delivery.md"},
        "stand_ins": "DH-KEM over X25519 for the KEM (suite 0xf0); a hash for the payment address; numeric weights",
        **result,
    })
    print(json.dumps({k: result[k] for k in ("deny_list", "sizes_xwing_envelope", "selection")}, indent=1))
    print("checks:", json.dumps(checks, indent=1))
    print("all_pass:", result["all_pass"], "wrote", path)


if __name__ == "__main__":
    main()
