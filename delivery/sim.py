#!/usr/bin/env python3
"""Simulation of threshold delivery of stealth-payment envelopes.

Usage, from the repository root: python3 -I delivery/sim.py [seed]

It follows erc/erc-threshold-envelope-delivery.md end to end on an in-memory public channel and a
registry of in-process servers, and writes bench/results/<date>-delivery-sim.json with the commit
and command. What is real and what stands in:

- real: Shamir sharing over GF(2^8) (bytewise, polynomial 0x11d), a systematic Reed-Solomon
  erasure code over the same field, SHA3-256, ChaCha20-Poly1305 and X25519 (written from RFC 8439
  and RFC 7748 in delivery/prims.py and checked against their test vectors on every run), the
  locator and share encodings, the deletion secrets, and the suites ERC's derivations of `ss`,
  the view tag, the note key and the tweak;
- stand-ins: the KEM is a Diffie-Hellman KEM over X25519 under the experimental suite id 0xf0,
  in place of X-Wing (the wallet crate implements the real suites), and a payment's address is a
  hash of the spending key and the tweak, in place of address(spend_pk + H(ss) * G);
- not modelled: transport channels, payment for servers, timing beyond a clock, and a chain.

Scenarios: delivery with withholding and corrupt servers, deletion and expiry, what an adversary
that later breaks the receiver's KEM recovers from the public channel and from servers that kept
their shares, and a Monte Carlo of random server selection with Sybil servers. Standard library
only.
"""
import hashlib, itertools, json, math, os, random, struct, sys

sys.path.insert(0, "bench/data")
sys.path.insert(0, "delivery")
from _snapshot import write_snapshot
from prims import BASE, aead_decrypt, aead_encrypt, selftest, x25519

ZERO_NONCE = bytes(12)
SUITE = b"\xf0"  # experimental id: a DH-KEM stand-in, never on a public network


def H(*parts):
    return hashlib.sha3_256(b"".join(parts)).digest()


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
    """Coefficients that evaluate, at x0, the polynomial through the points at xs."""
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


def shamir_recover(xs, ys):
    return combine(lagrange(xs, 0), ys)


def rs_encode(data, t, n):
    size = -(-len(data) // t)
    padded = data + bytes(size * t - len(data))
    chunks = [padded[i * size:(i + 1) * size] for i in range(t)]
    base = list(range(1, t + 1))
    return [chunks[x - 1] if x <= t else combine(lagrange(base, x), chunks) for x in range(1, n + 1)]


def rs_decode(xs, fragments, t, length):
    chunks = [combine(lagrange(xs, j), fragments) for j in range(1, t + 1)]
    return b"".join(chunks)[:length]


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
    sealed = aead_encrypt(note_key, ZERO_NONCE, note, SUITE + ct + tag + addr)
    return SUITE + ct + tag + sealed, addr


def open_envelope(keys, envelope):
    ct, tag, sealed = envelope[1:33], envelope[33:34], envelope[34:]
    ss, want, note_key, tweak = derive(keys.view_pk, ct, decaps(keys.view_sk, keys.view_pk, ct))
    if want != tag:
        return None
    addr = address(keys.spend_pk, tweak)
    try:
        note = aead_decrypt(note_key, ZERO_NONCE, sealed, SUITE + ct + tag + addr)
    except Exception:
        return None
    return addr, note


# ---------------------------------------------------------------- the threshold layer

def split_envelope(envelope, t, n):
    key, nonce = os.urandom(32), os.urandom(12)
    c = nonce + aead_encrypt(key, nonce, envelope, b"pqsap/share-envelope/v1")
    keys, frags = shamir_split(key, t, n), rs_encode(c, t, n)
    shares = [bytes([i + 1]) + keys[i] + frags[i] for i in range(n)]
    return c, shares


def join_shares(shares, t, length, digest):
    """Recover c from any t shares that hash right, trying subsets if a share is corrupt."""
    for subset in itertools.combinations(shares, t):
        xs = [s[0] for s in subset]
        key = shamir_recover(xs, [s[1:33] for s in subset])
        c = rs_decode(xs, [s[33:] for s in subset], t, length)
        if H(c) != digest:
            continue
        try:
            return aead_decrypt(key, c[:12], c[12:], b"pqsap/share-envelope/v1")
        except Exception:
            continue
    return None


class Server:
    def __init__(self, sid, operator, behaviour="honest"):
        self.sid, self.operator, self.behaviour = sid, operator, behaviour
        self.store = {}
        self.ever_held = {}  # what a server that keeps shares still has
        self.retain = set()  # handles this server keeps after deletion or expiry

    def keeps(self, handle):
        return self.behaviour == "retain" or handle in self.retain

    def upload(self, handle, del_hash, expiry, share):
        self.store[handle] = (del_hash, expiry, share)
        self.ever_held[handle] = share

    def fetch(self, handle, now):
        if self.behaviour == "withhold" or handle not in self.store:
            return None
        del_hash, expiry, share = self.store[handle]
        if now > expiry:
            return None
        if self.behaviour == "corrupt":
            return share[:40] + bytes([share[40] ^ 1]) + share[41:]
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


def make_pointer(keys, servers, handles, c, t, expiry):
    ct, ss_kem = encaps(keys.view_pk)
    ss, tag, _, _ = derive(keys.view_pk, ct, ss_kem)
    loc = bytes([t, len(servers)]) + u32(len(c)) + u64(expiry) + H(c)
    loc += b"".join(u32(s.sid) + h for s, h in zip(servers, handles))
    sealed = aead_encrypt(H(b"pqsap/locator/v1", ss), ZERO_NONCE, loc, SUITE + ct + tag)
    dels = [H(b"pqsap/delete/v1", ss, u32(s.sid), h) for s, h in zip(servers, handles)]
    return SUITE + ct + tag + sealed, dels, len(loc)


def open_pointer(keys, pointer):
    ct, tag, sealed = pointer[1:33], pointer[33:34], pointer[34:]
    ss, want, _, _ = derive(keys.view_pk, ct, decaps(keys.view_sk, keys.view_pk, ct))
    if want != tag:
        return None
    try:
        loc = aead_decrypt(H(b"pqsap/locator/v1", ss), ZERO_NONCE, sealed, SUITE + ct + tag)
    except Exception:
        return None
    t, n = loc[0], loc[1]
    length, expiry, digest = struct.unpack(">I", loc[2:6])[0], struct.unpack(">Q", loc[6:14])[0], loc[14:46]
    entries = [(struct.unpack(">I", loc[46 + 20 * i:50 + 20 * i])[0], loc[50 + 20 * i:66 + 20 * i]) for i in range(n)]
    dels = [H(b"pqsap/delete/v1", ss, u32(sid), h) for sid, h in entries]
    return t, length, expiry, digest, entries, dels


class World:
    """A public channel, a registry, a clock."""

    def __init__(self, servers):
        self.servers = {s.sid: s for s in servers}
        self.txs = []  # (tx id, time, [("pay", address) | ("pointer", bytes) | ("envelope", bytes)])
        self.now = 0

    def send(self, items):
        self.txs.append((len(self.txs), self.now, items))

    def advance(self, dt):
        self.now += dt
        for s in self.servers.values():
            s.tick(self.now)


def pay_threshold(world, rng, keys, note, t, n, ttl, together=False):
    envelope, addr = make_envelope(keys, note)
    c, shares = split_envelope(envelope, t, n)
    picked = rng.sample(sorted(world.servers.values(), key=lambda s: s.sid), n)
    handles = [os.urandom(16) for _ in range(n)]
    pointer, dels, loc_len = make_pointer(keys, picked, handles, c, t, world.now + ttl)
    for s, h, d, sh in zip(picked, handles, dels, shares):
        s.upload(h, H(d), world.now + ttl, sh)
    if together:
        world.send([("pay", addr), ("pointer", pointer)])
    else:
        world.send([("pay", addr)])
        world.advance(rng.randint(60, 3600))
        world.send([("pointer", pointer)])
    return {"address": addr, "envelope_len": len(envelope), "c_len": len(c),
            "share_lens": [len(s) for s in shares], "pointer_len": len(pointer), "locator_len": loc_len,
            "placed": list(zip(picked, handles))}


def receive(world, keys):
    """The receiver scans pointers, fetches, rebuilds, checks the payment and deletes."""
    paid = {a for _, _, items in world.txs for k, a in items if k == "pay"}
    found = []
    for _, _, items in world.txs:
        for kind, data in items:
            if kind != "pointer":
                continue
            opened = open_pointer(keys, data)
            if opened is None:
                continue
            t, length, expiry, digest, entries, dels = opened
            got = [world.servers[sid].fetch(h, world.now) for sid, h in entries]
            envelope = join_shares([g for g in got if g is not None], t, length, digest)
            if envelope is None:
                found.append(("lost", None))
                continue
            res = open_envelope(keys, envelope)
            if res is None or res[0] not in paid:
                found.append(("bad", None))
                continue
            for (sid, h), d in zip(entries, dels):
                world.servers[sid].delete(h, d)
            found.append(("found", res))
    return found


def harvest(world, keys, envelopes_public=False):
    """An adversary that later holds the receiver's view key (a KEM break), the whole public
    channel, and whatever the servers still hold or kept."""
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
            opened = open_pointer(keys, data)
            if opened is None:
                continue
            t, length, expiry, digest, entries, dels = opened
            if pays:  # the pointer rode in the paying transaction
                linked.update(pays)
            held = [world.servers[sid].ever_held.get(h) for sid, h in entries]
            envelope = join_shares([x for x in held if x is not None], t, length, digest)
            if envelope is not None:
                res = open_envelope(keys, envelope)
                if res:
                    linked.add(res[0]); read += 1
    return len(linked), read


# ---------------------------------------------------------------- scenarios

def scenario_delivery(rng, t, n):
    out = {}
    for label, behaviours in [
        ("all honest", []),
        (f"{n - t} withhold", ["withhold"] * (n - t)),
        (f"{n - t + 1} withhold", ["withhold"] * (n - t + 1)),
        ("1 corrupt", ["corrupt"]),
    ]:
        servers = [Server(i, i) for i in range(n)]
        for s, b in zip(servers, behaviours):
            s.behaviour = b
        world, keys = World(servers), Keys()
        pay_threshold(world, rng, keys, b"note: invoice 42", t, n, ttl=18 * 86400)
        res = receive(world, keys)
        out[label] = res[0][0]
    return out


def scenario_sizes(rng, t, n):
    world, keys = World([Server(i, i) for i in range(n)]), Keys()
    p = pay_threshold(world, rng, keys, bytes(52), t, n, 86400)
    return {"envelope_bytes": p["envelope_len"], "shared_ciphertext_bytes": p["c_len"],
            "share_bytes": p["share_lens"][0], "stored_total_bytes": sum(p["share_lens"]),
            "stored_over_envelope": round(sum(p["share_lens"]) / p["envelope_len"], 3),
            "pointer_bytes": p["pointer_len"], "locator_bytes": p["locator_len"]}


def scenario_sizes_at(envelope_len, t, n, kem_ct_len):
    """The split's sizes for an envelope of a given length, such as an X-Wing envelope (1,190
    bytes with a 52-byte note, wallet/ record 2026-11-30-wallet-suites-6.json), split for real; the
    pointer's length follows from the locator encoding and the KEM ciphertext length."""
    c, shares = split_envelope(os.urandom(envelope_len), t, n)
    locator = 46 + 20 * n
    return {"envelope_bytes": envelope_len, "shared_ciphertext_bytes": len(c), "share_bytes": len(shares[0]),
            "stored_total_bytes": sum(len(x) for x in shares),
            "stored_over_envelope": round(sum(len(x) for x in shares) / envelope_len, 3),
            "pointer_bytes": 1 + kem_ct_len + 1 + locator + 16, "locator_bytes": locator}


def scenario_harvest(rng, t, n, payments=4):
    """For k = 0 .. n, k of the servers holding the first payment's shares keep those shares past
    deletion. The adversary then breaks the receiver's KEM."""
    rows = []
    for keepers in range(0, n + 1):
        world, keys = World([Server(i, i) for i in range(20)]), Keys()
        placed = [pay_threshold(world, rng, keys, b"note %d" % k, t, n, ttl=86400)["placed"]
                  for k in range(payments)]
        for server, handle in placed[0][:keepers]:
            server.retain.add(handle)
        found = receive(world, keys)
        world.advance(2 * 86400)
        linked, read = harvest(world, keys)
        rows.append({"servers_of_one_payment_that_kept_shares": keepers, "payments": payments,
                     "delivered": sum(1 for f in found if f[0] == "found"),
                     "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_baseline_and_timing(rng, t, n, payments=4):
    rows = []
    world, keys = World([Server(i, i) for i in range(20)]), Keys()
    for k in range(payments):
        envelope, addr = make_envelope(keys, b"note %d" % k)
        world.send([("pay", addr), ("envelope", envelope)])
    linked, read = harvest(world, keys, envelopes_public=True)
    rows.append({"case": "envelope announced with the payment (suites ERC alone)", "payments": payments,
                 "linked_to_receiver": linked, "notes_read": read})
    world, keys = World([Server(i, i) for i in range(20)]), Keys()
    for k in range(payments):
        pay_threshold(world, rng, keys, b"note %d" % k, t, n, ttl=86400, together=True)
    receive(world, keys)
    world.advance(2 * 86400)
    linked, read = harvest(world, keys)
    rows.append({"case": "pointer in the paying transaction, shares deleted", "payments": payments,
                 "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_expiry(rng, t, n):
    world, keys = World([Server(i, i) for i in range(n)]), Keys()
    pay_threshold(world, rng, keys, b"late", t, n, ttl=86400)
    world.advance(2 * 86400)
    return receive(world, keys)[0][0]


def monte_carlo(rng, registry=100, trials=20000):
    rows = []
    for t, n in [(3, 5), (5, 9)]:
        for f in (0.1, 0.2, 1 / 3):
            bad = round(f * registry)
            ids = list(range(registry))
            collude = withhold = 0
            for _ in range(trials):
                k = sum(1 for x in rng.sample(ids, n) if x < bad)
                collude += k >= t
                withhold += k >= n - t + 1
            binom = sum(math.comb(n, k) * f ** k * (1 - f) ** (n - k) for k in range(t, n + 1))
            rows.append({"t": t, "n": n, "f": round(bad / registry, 4), "registry": registry, "trials": trials,
                         "p_collude": round(collude / trials, 4), "p_withhold": round(withhold / trials, 4),
                         "binomial": round(binom, 4)})
    return rows


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261203
    rng = random.Random(seed)
    t, n = 3, 5
    vectors = selftest()
    assert all(vectors.values()), vectors
    result = {
        "rfc_vectors": vectors,
        "parameters": {"t": t, "n": n, "seed": seed},
        "delivery": scenario_delivery(rng, t, n),
        "expired_share": scenario_expiry(rng, t, n),
        "sizes": scenario_sizes(rng, t, n),
        "sizes_xwing_envelope": {f"{tt}-of-{nn}": scenario_sizes_at(1190, tt, nn, 1120)
                                 for tt, nn in [(3, 5), (5, 9)]},
        "harvest": scenario_harvest(rng, t, n),
        "harvest_baseline_and_timing": scenario_baseline_and_timing(rng, t, n),
        "selection": monte_carlo(rng),
    }
    print(json.dumps(result, indent=1))
    checks = {
        "delivers with all honest": result["delivery"]["all honest"] == "found",
        "delivers with n-t withholding": result["delivery"][f"{n - t} withhold"] == "found",
        "lost with n-t+1 withholding": result["delivery"][f"{n - t + 1} withhold"] == "lost",
        "corrupt share recovered": result["delivery"]["1 corrupt"] == "found",
        "lost after expiry": result["expired_share"] == "lost",
        "no link with fewer than t keepers": all(r["linked_to_receiver"] == 0 for r in result["harvest"]
                                                 if r["servers_of_one_payment_that_kept_shares"] < t),
        "all four delivered in every harvest run": all(r["delivered"] == 4 for r in result["harvest"]),
        "one payment linked with t keepers": all(r["linked_to_receiver"] == 1 and r["notes_read"] == 1
                                                 for r in result["harvest"]
                                                 if r["servers_of_one_payment_that_kept_shares"] >= t),
        "public envelopes all linked": result["harvest_baseline_and_timing"][0]["linked_to_receiver"] == 4,
        "pointer in paying tx links without reading": (result["harvest_baseline_and_timing"][1]["linked_to_receiver"] == 4
                                                       and result["harvest_baseline_and_timing"][1]["notes_read"] == 0),
    }
    result["checks"] = checks
    result["all_pass"] = all(checks.values())
    path = write_snapshot("delivery-sim", {
        "inputs": {"erc": "erc/erc-threshold-envelope-delivery.md"},
        "stand_ins": "DH-KEM over X25519 for the KEM (suite 0xf0); a hash for the payment address",
        **result,
    })
    print("checks:", json.dumps(checks, indent=1))
    print("all_pass:", result["all_pass"], "wrote", path)


if __name__ == "__main__":
    main()
