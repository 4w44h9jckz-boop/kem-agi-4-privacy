#!/usr/bin/env python3
"""Simulation of threshold delivery of a payment's ciphertext.

Usage, from the repository root on a clean worktree: python3 -I -B delivery/sim.py [seed]

It follows erc/erc-threshold-envelope-delivery.md end to end on an in-memory public channel and a
set of in-process servers, and writes bench/results/<date>-delivery-sim.json with the commit and
command. What is real and what stands in:

- real: the padded ciphertext encrypted under a fresh key with ChaCha20-Poly1305, the key split
  t-of-n by Shamir's scheme over GF(2^8) (bytewise, polynomial 0x11d), and the encrypted ciphertext
  either erasure-coded across the same servers by a systematic Reed-Solomon code over that field
  or published; the beacon chain's swap-or-not shuffle (compute_shuffled_index and compute_shuffled_permutation
  of consensus-specs phase0: SHA-256, 90 rounds, little-endian encodings) under the sender's seed;
  the blinding of each share with a SHAKE256 stream (hashed mode) or ChaCha20-Poly1305 (sealed
  mode); the handles, deletion secrets and pointer of the draft; an epoch-based server set with a
  lookahead on joins and exits and retention counted in epochs; SHA3-256, SHAKE256,
  ChaCha20-Poly1305 and X25519 (written from RFC 8439 and RFC 7748 in delivery/prims.py and checked
  against their test vectors on every run);
- stand-ins: the KEM, for the payment's ciphertext and for the pointer, is a Diffie-Hellman KEM over
  X25519; the payment's ciphertext C is a KEM ciphertext, a view tag and a sealed note, as a stealth
  payment's announcement carries them; a payment's address is a hash of the spending key and the
  tweak;
- not modelled: the transport channels, payment for storage, a chain, and how servers are admitted.

Standard library only.
"""
import hashlib, itertools, json, math, os, random, struct, sys

sys.path.insert(0, "bench/data")
sys.path.insert(0, "delivery")
from _snapshot import write_snapshot
from prims import BASE, aead_decrypt, aead_encrypt, selftest, x25519

ZERO_NONCE = bytes(12)
HASHED, SEALED = 0, 1
ON_SERVERS, PUBLIC = 0, 1  # where the encrypted ciphertext C' lives
VERSION = 2
WRAP_AD = b"pqsap/delivery/v2"
PAD = 256          # C is padded to a multiple of this many bytes
RETENTION = 17     # epochs a share is kept after its epoch e; accepted from the start of e, it lives
                   # at most 18 epochs, within EIP-4844's 4,096-epoch blob window (about 18.2 days)
LOOKAHEAD = 2      # a join or exit requested in epoch e takes effect at e + LOOKAHEAD
ROUNDS = 90        # SHUFFLE_ROUND_COUNT of consensus-specs phase0
XWING_ENVELOPE, XWING_CT = 1190, 1120  # wallet/ record 2026-11-30-wallet-suites-6.json, 52-byte note


def H(*parts):
    return hashlib.sha3_256(b"".join(parts)).digest()


def XOF(label, data, n):
    return hashlib.shake_256(label + data).digest(n)


def sha256(b):
    return hashlib.sha256(b).digest()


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
    """Shares at x = 1 .. n of a random polynomial of degree t - 1 per byte, with the secret at 0."""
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


def shamir_join(points):
    """points: [(x, share)], at least t of them; returns the secret."""
    return combine(lagrange([x for x, _ in points], 0), [s for _, s in points])


def pad(c):
    p = c + b"\x80"
    return p + bytes(-len(p) % PAD)


def unpad(p):
    q = p.rstrip(b"\x00")
    return q[:-1] if q.endswith(b"\x80") else None


def rs_encode(data, t, n):
    """Systematic Reed-Solomon over GF(2^8): the data, padded with zero bytes to t equal chunks, are
    the values at x = 1..t of one polynomial per byte position; fragment x is its value at x."""
    size = -(-len(data) // t)
    padded = data + bytes(size * t - len(data))
    chunks = [padded[i * size:(i + 1) * size] for i in range(t)]
    base = list(range(1, t + 1))
    return [chunks[x - 1] if x <= t else combine(lagrange(base, x), chunks) for x in range(1, n + 1)]


def rs_decode(points, t, length):
    """points: [(x, fragment)], t of them; returns the first `length` bytes of the data."""
    xs, frags = [x for x, _ in points], [f for _, f in points]
    return b"".join(combine(lagrange(xs, j), frags) for j in range(1, t + 1))[:length]


def wrap(c, key=None, nonce=None):
    """Section 3: C' = nonce || ChaCha20-Poly1305(K, nonce, pad(C), ad = "pqsap/delivery/v2")."""
    key, nonce = key or os.urandom(32), nonce or os.urandom(12)
    return key, nonce + aead_encrypt(key, nonce, pad(c), WRAP_AD)


def unwrap(key, cp):
    try:
        return unpad(aead_decrypt(key, cp[:12], cp[12:], WRAP_AD))
    except ValueError:
        return None


def make_shares(key_shares, cp, t, n, placement):
    """Share i is the key share k_i followed by the fragment f_i of C', or k_i alone when C' is
    published."""
    if placement == PUBLIC:
        return list(key_shares)
    return [k + f for k, f in zip(key_shares, rs_encode(cp, t, n))]


def rebuild(points, t, placement, cp_len, public_cp=None):
    """points: [(x, share)], t of them; returns C, or None if it does not decrypt."""
    key = shamir_join([(x, s[:32]) for x, s in points])
    cp = public_cp if placement == PUBLIC else rs_decode([(x, s[32:]) for x, s in points], t, cp_len)
    return unwrap(key, cp) if cp is not None else None


# ---------------------------------------------------------------- the beacon chain's shuffle

def shuffled_index(index, count, seed, cache=None):
    """compute_shuffled_index of consensus-specs phase0, one index at a time; `cache` keeps the
    pivots and source hashes of one seed across calls."""
    assert index < count
    cache = {} if cache is None else cache
    for r in range(ROUNDS):
        rb = bytes([r])
        if ("p", r) not in cache:
            cache[("p", r)] = int.from_bytes(sha256(seed + rb)[:8], "little") % count
        flip = (cache[("p", r)] + count - index) % count
        position = max(index, flip)
        b = position // 256
        if ("s", r, b) not in cache:
            cache[("s", r, b)] = sha256(seed + rb + b.to_bytes(4, "little"))
        bit = (cache[("s", r, b)][(position % 256) // 8] >> (position % 8)) % 2
        index = flip if bit else index
    return index


def shuffled_permutation(count, seed):
    """compute_shuffled_permutation, as consensus-specs master writes it, transcribed separately."""
    indices = list(range(count))
    for r in range(ROUNDS):
        rb = bytes([r])
        pivot = int.from_bytes(sha256(seed + rb)[:8], "little") % count
        source = {}
        for i in range(count):
            flip = (pivot + count - indices[i]) % count
            position = max(indices[i], flip)
            b = position // 256
            if b not in source:
                source[b] = sha256(seed + rb + b.to_bytes(4, "little"))
            bit = (source[b][(position % 256) // 8] >> (position % 8)) % 2
            indices[i] = flip if bit else indices[i]
    return indices


def select(seed, epoch, n, active):
    """Section 4: the first n servers of the epoch's ordered set, shuffled under the sender's seed."""
    if n > len(active):
        return None
    s, cache = H(b"pqsap/select/v1", seed, u64(epoch)), {}
    return [active[shuffled_index(i, len(active), s, cache)] for i in range(n)]


def handle(seed, i):
    return H(b"pqsap/handle/v1", seed, u32(i))[:16]


def blind_key(seed, i):
    return H(b"pqsap/blind/v1", seed, u32(i))


def delete_secret(seed, i):
    return H(b"pqsap/delete/v1", seed, u32(i))


def salt(seed):
    return H(b"pqsap/salt/v1", seed)


def blind(mode, key, h, share):
    if mode == SEALED:
        return aead_encrypt(key, ZERO_NONCE, share, h)
    stream = XOF(b"pqsap/blind-stream/v1", key, len(share))
    return bytes(a ^ b for a, b in zip(share, stream))


def unblind(mode, key, h, blob):
    if mode == SEALED:
        try:
            return aead_decrypt(key, ZERO_NONCE, blob, h)
        except ValueError:
            return None
    return blind(HASHED, key, h, blob)


# ---------------------------------------------------------------- the KEM stand-in and the payment

class Keys:
    def __init__(self):
        self.view_sk = os.urandom(32)
        self.view_pk = x25519(self.view_sk, BASE)
        self.spend_pk = os.urandom(33)  # stand-in for a compressed secp256k1 key


def encaps(pk, e=None):
    e = e or os.urandom(32)
    ct = x25519(e, BASE)
    return ct, H(b"stand-in/dhkem", x25519(e, pk), ct, pk)


def decaps(sk, pk, ct):
    return H(b"stand-in/dhkem", x25519(sk, ct), ct, pk)


def address(spend_pk, tweak):
    return H(b"stand-in/address", spend_pk, tweak)[:20]


def payment_ciphertext(keys, note, e=None):
    """C, as the payment protocol would otherwise announce it, and the address it pays. Given the
    encapsulation randomness e, C is a function of the receiver's public keys and the note."""
    ct, ss = encaps(keys.view_pk, e)
    tag, note_key, tweak = H(b"pay/tag", ss)[:1], H(b"pay/note", ss), H(b"pay/tweak", ss)
    addr = address(keys.spend_pk, tweak)
    return ct + tag + aead_encrypt(note_key, ZERO_NONCE, note, ct + tag + addr), addr


def open_payment(keys, c):
    ct, tag, sealed = c[:32], c[32:33], c[33:]
    ss = decaps(keys.view_sk, keys.view_pk, ct)
    if H(b"pay/tag", ss)[:1] != tag:
        return None
    addr = address(keys.spend_pk, H(b"pay/tweak", ss))
    try:
        return addr, aead_decrypt(H(b"pay/note", ss), ZERO_NONCE, sealed, ct + tag + addr)
    except ValueError:
        return None


def make_pointer(keys, body):
    ct, ss = encaps(keys.view_pk)
    tag = H(b"pqsap/pointer-tag/v1", ss)[:1]
    return ct + tag + aead_encrypt(H(b"pqsap/pointer/v1", ss), ZERO_NONCE, body, ct + tag)


def body_ok(body):
    """Section 6: a body that decrypts but is malformed fails to open, as one that does not decrypt."""
    if len(body) < 81 or body[0] != VERSION:
        return False
    mode, placement, t, n = body[1], body[2], body[3], body[4]
    cp_len = struct.unpack(">I", body[5:9])[0]
    return (mode in (HASHED, SEALED) and placement in (ON_SERVERS, PUBLIC) and 1 <= t <= n
            and len(body) == 81 + (32 * n if mode == HASHED else 0)
            and cp_len >= 28 + PAD and (cp_len - 28) % PAD == 0)


def open_pointer(keys, pointer):
    ct, tag, sealed = pointer[:32], pointer[32:33], pointer[33:]
    ss = decaps(keys.view_sk, keys.view_pk, ct)
    if H(b"pqsap/pointer-tag/v1", ss)[:1] != tag:
        return None
    try:
        body = aead_decrypt(H(b"pqsap/pointer/v1", ss), ZERO_NONCE, sealed, ct + tag)
    except ValueError:
        return None
    if not body_ok(body):
        return None
    mode, placement, t, n = body[1], body[2], body[3], body[4]
    p = {"mode": mode, "placement": placement, "t": t, "n": n,
         "cp_len": struct.unpack(">I", body[5:9])[0], "epoch": struct.unpack(">Q", body[9:17])[0],
         "seed": body[17:49], "hc": body[49:81], "hashes": None}
    if mode == HASHED:
        p["hashes"] = [body[81 + 32 * i:113 + 32 * i] for i in range(n)]
    return p


# ---------------------------------------------------------------- servers, the server set, the world

class Server:
    def __init__(self, sid, world):
        self.sid, self.world = sid, world
        self.activation, self.exit = 0, math.inf
        self.behaviour = "honest"
        self.store, self.ever, self.retain = {}, {}, set()

    def keeps(self, h):
        return self.behaviour == "retain" or h in self.retain

    def upload(self, src, h, del_hash, last_epoch, blob):
        self.world.log.append((src, "server", "upload"))
        self.store[h] = (del_hash, last_epoch, blob)
        self.ever[h] = blob

    def fetch(self, src, h):
        self.world.log.append((src, "server", "fetch"))
        if self.behaviour == "withhold" or h not in self.store:
            return None
        blob = self.store[h][2]
        if self.behaviour == "corrupt":
            return blob[:-1] + bytes([blob[-1] ^ 1])
        return blob

    def delete(self, src, h, d):
        self.world.log.append((src, "server", "delete"))
        if h in self.store and H(d) == self.store[h][0]:
            self._drop(h)

    def tick(self, epoch):
        for h in [h for h, v in self.store.items() if epoch > v[1]]:
            self._drop(h)

    def _drop(self, h):
        del self.store[h]
        if not self.keeps(h):
            self.ever.pop(h, None)


class World:
    def __init__(self, size):
        self.epoch, self.txs, self.log = 0, [], []
        self.servers = {i: Server(i, self) for i in range(size)}

    def active(self, epoch):
        return sorted(s.sid for s in self.servers.values() if s.activation <= epoch < s.exit)

    def join(self):
        sid = max(self.servers) + 1
        self.servers[sid] = Server(sid, self)
        self.servers[sid].activation = self.epoch + LOOKAHEAD
        return sid

    def leave(self, sid):
        self.servers[sid].exit = self.epoch + LOOKAHEAD

    def send(self, items):
        self.txs.append((len(self.txs), self.epoch, items))

    def advance(self, epochs=1):
        for _ in range(epochs):
            self.epoch += 1
            for s in self.servers.values():
                s.tick(self.epoch)


def pay(world, keys, note, t, n, mode=HASHED, placement=ON_SERVERS, together=False, announce_c=False):
    c, addr = payment_ciphertext(keys, note)
    if announce_c:  # the baseline: the payment protocol announces C on the public channel
        world.send([("pay", addr), ("ciphertext", c)])
        return {"address": addr}
    seed, e = os.urandom(32), world.epoch
    ids = select(seed, e, n, world.active(e))
    key, cp = wrap(c)
    shares = make_shares(shamir_split(key, t, n), cp, t, n, placement)
    blobs, placed = [], []
    for i, (sid, share) in enumerate(zip(ids, shares), start=1):
        h = handle(seed, i)
        blob = blind(mode, blind_key(seed, i), h, share)
        world.servers[sid].upload("sender", h, H(delete_secret(seed, i)), e + RETENTION, blob)
        blobs.append(blob)
        placed.append((sid, h))
    body = (bytes([VERSION, mode, placement, t, n]) + u32(len(cp)) + u64(e) + seed + H(c)
            + (b"".join(H(b) for b in blobs) if mode == HASHED else b""))
    pointer = make_pointer(keys, body)
    items = [("pointer", pointer)] + ([("wrapped", cp)] if placement == PUBLIC else [])
    if together:
        world.send([("pay", addr)] + items)
    else:
        world.send([("pay", addr)])
        world.send([("other", b"")])
        world.send(items)
    return {"address": addr, "placed": placed, "seed": seed, "blobs": blobs, "c": c, "cp": cp,
            "body_bytes": len(body), "pointer_bytes": len(pointer)}


def receive(world, keys):
    paid = {a for _, _, items in world.txs for k, a in items if k == "pay"}
    out = []
    for _, _, items in world.txs:
        for kind, data in items:
            if kind != "pointer":
                continue
            p = open_pointer(keys, data)
            if p is None:
                continue
            public = next((d for k, d in items if k == "wrapped"), None)
            if p["n"] > len(world.active(p["epoch"])) or (
                    p["placement"] == PUBLIC and (public is None or len(public) != p["cp_len"])):
                continue  # malformed in the context of the set or the announcement: skipped
            seed, mode, t = p["seed"], p["mode"], p["t"]
            ids = select(seed, p["epoch"], p["n"], world.active(p["epoch"]))
            good, fetched, rejected = [], 0, 0
            for i, sid in enumerate(ids, start=1):
                if len(good) == t:
                    break
                h = handle(seed, i)
                blob = world.servers[sid].fetch("receiver", h)
                fetched += 1
                if blob is None:
                    continue
                if mode == HASHED and H(blob) != p["hashes"][i - 1]:
                    rejected += 1
                    continue
                share = unblind(mode, blind_key(seed, i), h, blob)
                if share is None:
                    rejected += 1
                    continue
                good.append((i, share))
            row = {"servers": ids, "fetched": fetched, "rejected": rejected}
            if len(good) < t:
                out.append(dict(row, status="lost"))
                continue
            c = rebuild(good, t, p["placement"], p["cp_len"], public)
            res = open_payment(keys, c) if c is not None and H(c) == p["hc"] else None
            if res is None or res[0] not in paid:
                out.append(dict(row, status="bad"))
                continue
            for i, sid in enumerate(ids, start=1):
                world.servers[sid].delete("receiver", handle(seed, i), delete_secret(seed, i))
            out.append(dict(row, status="found", note=res[1]))
    return out


def harvest(world, keys):
    """An adversary that later holds the receiver's view key (a KEM break), the whole public
    channel, the history of the server set, and whatever the servers kept."""
    linked, read = set(), 0
    for _, _, items in world.txs:
        pays = [a for k, a in items if k == "pay"]
        for kind, data in items:
            if kind == "ciphertext":
                res = open_payment(keys, data)
                if res:
                    linked.add(res[0])
                    read += 1
            if kind != "pointer":
                continue
            p = open_pointer(keys, data)
            if p is None:
                continue
            linked.update(pays)
            seed = p["seed"]
            good = []
            for i, sid in enumerate(select(seed, p["epoch"], p["n"], world.active(p["epoch"])), start=1):
                blob = world.servers[sid].ever.get(handle(seed, i))
                share = unblind(p["mode"], blind_key(seed, i), handle(seed, i), blob) if blob else None
                if share is not None:
                    good.append((i, share))
            if len(good) >= p["t"]:
                public = next((d for k, d in items if k == "wrapped"), None)
                c = rebuild(good[:p["t"]], p["t"], p["placement"], p["cp_len"], public)
                res = open_payment(keys, c) if c else None
                if res:
                    linked.add(res[0])
                    read += 1
    return len(linked), read


# ---------------------------------------------------------------- scenarios

def scenario_shuffle(rng):
    rows = {}
    for count in (1, 2, 7, 300, 1000):
        seed = rng.randbytes(32)
        perm = shuffled_permutation(count, seed)
        single = [shuffled_index(i, count, seed) for i in range(count)]
        rows[f"count {count}: a permutation"] = sorted(perm) == list(range(count))
        rows[f"count {count}: index form equals permutation form"] = perm == single
    return rows


def scenario_delivery(t, n, size, mode, placement=ON_SERVERS):
    out = {}
    for label, behaviour, count in [("all honest", None, 0), (f"{n - t} withhold", "withhold", n - t),
                                    (f"{n - t + 1} withhold", "withhold", n - t + 1), ("1 corrupt", "corrupt", 1)]:
        world, keys = World(size), Keys()
        p = pay(world, keys, b"note: invoice 42", t, n, mode, placement)
        for sid, _ in p["placed"][:count]:
            world.servers[sid].behaviour = behaviour
        res = receive(world, keys)[0]
        out[label] = res["status"]
        out[label + ", fetched"] = res["fetched"]
        out[label + ", rejected"] = res["rejected"]
        out[label + ", servers recomputed"] = res["servers"] == [sid for sid, _ in p["placed"]]
        out[label + ", distinct servers"] = len(set(res["servers"])) == n
    return out


def scenario_rotation():
    world, keys = World(30), Keys()
    p = pay(world, keys, b"rotation", 3, 5)
    payment_servers = [sid for sid, _ in p["placed"]]
    joined = [world.join() for _ in range(5)]
    left = payment_servers[:1] + [s for s in range(30) if s not in payment_servers][:2]
    for sid in left:
        world.leave(sid)
    world.advance(3)
    set_changed = world.active(0) != world.active(world.epoch)
    res = receive(world, keys)[0]
    late_world, late_keys = World(30), Keys()
    pay(late_world, late_keys, b"late", 3, 5)
    late_world.advance(RETENTION + 1)
    late = receive(late_world, late_keys)[0]
    held_after = sum(len(s.store) for s in late_world.servers.values())
    return {"set changed between the payment's epoch and the fetch": set_changed,
            "joined": len(joined), "left, one of them a server of the payment": len(left),
            "receiver resolves the sender's servers from the pointer's epoch": res["servers"] == payment_servers,
            "delivered three epochs later, an exited server still serving": res["status"],
            f"fetched after {RETENTION + 1} epochs": late["status"],
            "shares held by honest servers after retention": held_after}


def scenario_no_broadcast(t, n, payments=5):
    world, keys = World(40), Keys()
    for k in range(payments):
        pay(world, keys, b"note %d" % k, t, n)
    got = receive(world, keys)
    count = lambda kind: sum(1 for src, dst, k in world.log if k == kind)
    return {"payments": payments, "delivered": sum(r["status"] == "found" for r in got),
            "pointers on the public channel": sum(1 for _, _, items in world.txs for k, _ in items if k == "pointer"),
            "uploads": count("upload"), "fetches": count("fetch"), "deletes": count("delete"),
            "messages from a server to a server": sum(1 for src, dst, _ in world.log if src == "server")}


def scenario_linkage(rng, t=3, n=5, payments=4):
    """A coalition holding t + 1 shares of each of several payments, mixed, and told each share's x
    (the worst case), looks for subsets of t + 1 shares that lie on one polynomial."""
    rows = []
    for label, blinded in [("plain Shamir shares", False), ("blinded shares", True)]:
        pool = []
        for pid in range(payments):
            seed = os.urandom(32)
            key, cp = wrap(os.urandom(200))
            shares = make_shares(shamir_split(key, t, n), cp, t, n, ON_SERVERS)
            for x in rng.sample(range(1, n + 1), t + 1):
                s = shares[x - 1]
                if blinded:
                    s = blind(HASHED, blind_key(seed, x), handle(seed, x), s)
                pool.append((pid, x, s[:16]))
        tested = consistent = true_groups = 0
        for combo in itertools.combinations(range(len(pool)), t + 1):
            xs = [pool[k][1] for k in combo]
            if len(set(xs)) < t + 1:
                continue
            tested += 1
            base, last = combo[:t], combo[t]
            pred = combine(lagrange([pool[k][1] for k in base], pool[last][1]), [pool[k][2] for k in base])
            if pred == pool[last][2]:
                consistent += 1
                true_groups += len({pool[k][0] for k in combo}) == 1
        rows.append({"shares": label, "payments": payments, "pool": len(pool), "subsets_tested": tested,
                     "consistent_subsets": consistent, "of_them_one_payment": true_groups})
    world, keys = World(20), Keys()
    p = pay(world, keys, b"coalition", t, n)
    joined = rebuild([(i, b) for i, b in enumerate(p["blobs"], start=1)][:t], t, ON_SERVERS, len(p["cp"]))
    rows.append({"all n servers of a payment pool their blinded shares": True,
                 "handles distinct": len({h for _, h in p["placed"]}) == n,
                 "stored blobs distinct": len(set(p["blobs"])) == n,
                 "rebuilt value equals C": joined == p["c"]})
    return rows


def scenario_harvest(t, n, size, keeper_counts, payments=4, placement=ON_SERVERS):
    rows = []
    for keepers in keeper_counts:
        world, keys = World(size), Keys()
        placed = [pay(world, keys, b"note %d" % k, t, n, placement=placement)["placed"] for k in range(payments)]
        for sid, h in placed[0][:keepers]:
            world.servers[sid].retain.add(h)
        found = receive(world, keys)
        world.advance(RETENTION + 1)
        linked, read = harvest(world, keys)
        rows.append({"t": t, "n": n, "placement": "public" if placement == PUBLIC else "on servers",
                     "servers_of_one_payment_that_kept_shares": keepers, "payments": payments,
                     "delivered": sum(1 for f in found if f["status"] == "found"),
                     "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_baseline_and_timing(t, n, payments=4):
    rows = []
    for case, kwargs in [("C announced with the payment", {"announce_c": True}),
                         ("pointer in the paying transaction, shares deleted", {"together": True}),
                         ("pointer apart from the paying transaction, shares deleted", {})]:
        world, keys = World(20), Keys()
        for k in range(payments):
            pay(world, keys, b"note %d" % k, t, n, **kwargs)
        receive(world, keys)
        world.advance(RETENTION + 1)
        linked, read = harvest(world, keys)
        rows.append({"case": case, "payments": payments, "linked_to_receiver": linked, "notes_read": read})
    return rows


def scenario_commitment():
    """A hiding commitment to C for a third party, and its opening on a challenge."""
    keys, e, note, seed = Keys(), os.urandom(32), b"escrow", os.urandom(32)
    c, _ = payment_ciphertext(keys, note, e)
    com = H(b"pqsap/commit/v1", salt(seed), c)
    recomputed, _ = payment_ciphertext(keys, note, e)
    garbage = os.urandom(len(c))
    com_garbage = H(b"pqsap/commit/v1", salt(seed), garbage)
    return {"a holder of C without the salt matches the commitment": H(b"pqsap/commit/v1", bytes(32), c) == com,
            "honest opening (salt, randomness, note) verifies": H(b"pqsap/commit/v1", salt(seed), recomputed) == com,
            "a sender that committed to garbage opens it": H(b"pqsap/commit/v1", salt(seed), recomputed) == com_garbage}


def scenario_malformed():
    """Section 6: pointers whose body decrypts but is malformed are skipped; well-formed ones open."""
    keys, seed, hc = Keys(), os.urandom(32), os.urandom(32)

    def body(version=VERSION, mode=SEALED, placement=ON_SERVERS, t=3, n=5, cp_len=28 + 5 * PAD, extra=b""):
        b = bytes([version, mode, placement, t, n]) + u32(cp_len) + u64(0) + seed + hc
        return b + (os.urandom(32 * n) if mode == HASHED else b"") + extra

    opens = {"well formed, mode 1": body(), "well formed, mode 0": body(mode=HASHED),
             "well formed, placement 1": body(placement=PUBLIC),
             "version 1": body(version=1), "mode 2": body(mode=2), "placement 2": body(placement=2),
             "t = 0": body(t=0), "t > n": body(t=6), "mode 0 without its hashes": body(mode=HASHED)[:81],
             "a trailing byte": body(extra=b"\x00"), "len(C') not 28 + k PAD": body(cp_len=28 + 5 * PAD + 1),
             "len(C') of an empty ciphertext": body(cp_len=28)}
    out = {k: open_pointer(keys, make_pointer(keys, v)) is not None for k, v in opens.items()}
    world = World(4)  # n = 5 > len(S_e) = 4, and a placement 1 pointer whose C' has the wrong length
    world.send([("pointer", make_pointer(keys, body()))])
    world.send([("pointer", make_pointer(keys, body(placement=PUBLIC, n=3))), ("wrapped", bytes(28 + 5 * PAD - 1))])
    out["receive: n above the set, and a C' of the wrong length, skipped"] = receive(world, keys) == []
    return out


def scenario_sizes():
    """Bytes for a 1,190-byte X-Wing envelope, measured on a real split, with the pointer counted
    for a receiver with several suites (a suite id before X-Wing's 1,120-byte ciphertext)."""
    rows = []
    padded = len(pad(bytes(XWING_ENVELOPE)))
    for t, n in [(3, 5), (5, 9), (17, 32)]:
        key, cp = wrap(os.urandom(XWING_ENVELOPE))
        on_servers = make_shares(shamir_split(key, t, n), cp, t, n, ON_SERVERS)
        published = make_shares(shamir_split(key, t, n), cp, t, n, PUBLIC)
        body_h, body_s = 81 + 32 * n, 81
        stored_h = sum(len(s) for s in on_servers)
        rows.append({"t": t, "n": n, "c_bytes": XWING_ENVELOPE, "padded_bytes": padded, "wrapped_bytes": len(cp),
                     "on_servers_stored_hashed": stored_h, "on_servers_stored_sealed": stored_h + 16 * n,
                     "on_servers_stored_over_c": round(stored_h / XWING_ENVELOPE, 2),
                     "public_stored_on_servers_hashed": sum(len(s) for s in published),
                     "public_published_bytes": len(cp),
                     "splitting_c_itself_for_comparison": n * padded,
                     "pointer_body_hashed": body_h, "pointer_body_sealed": body_s,
                     "pointer_xwing_hashed": 1 + XWING_CT + 1 + body_h + 16,
                     "pointer_xwing_sealed": 1 + XWING_CT + 1 + body_s + 16})
    return rows


def tail_binomial(n, f, k0):
    return sum(math.comb(n, k) * f ** k * (1 - f) ** (n - k) for k in range(k0, n + 1))


def tail_hypergeometric(big_n, big_k, n, k0):
    return sum(math.comb(big_k, k) * math.comb(big_n - big_k, n - k) for k in range(k0, n + 1)) / math.comb(big_n, n)


def odds():
    rows = []
    for t, n in [(3, 5), (5, 9), (9, 16), (17, 32)]:
        for f in (0.1, 0.2, 1 / 3):
            rows.append({"t": t, "n": n, "f": round(f, 4),
                         "collude": float(f"{tail_binomial(n, f, t):.3e}"),
                         "withhold": float(f"{tail_binomial(n, f, n - t + 1):.3e}")})
    return rows


def monte_carlo(rng, trials=3000, size=1000):
    """Select over a set of `size` servers, a random fraction f of them one adversary's."""
    rows = []
    ids = list(range(size))
    for f in (0.2, 1 / 3):
        bad = set(rng.sample(ids, round(f * size)))
        for t, n in [(3, 5), (17, 32)]:
            collude = withhold = 0
            for _ in range(trials):
                k = sum(1 for s in select(rng.randbytes(32), 0, n, ids) if s in bad)
                collude += k >= t
                withhold += k >= n - t + 1
            rows.append({"t": t, "n": n, "f": round(len(bad) / size, 4), "servers": size, "trials": trials,
                         "p_collude": round(collude / trials, 4), "p_withhold": round(withhold / trials, 4),
                         "exact_collude": round(tail_hypergeometric(size, len(bad), n, t), 4),
                         "exact_withhold": round(tail_hypergeometric(size, len(bad), n, n - t + 1), 4)})
    return rows


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 20261203
    rng = random.Random(seed)
    vectors = selftest()
    assert all(vectors.values()), vectors
    result = {
        "rfc_vectors": vectors,
        "parameters": {"seed": seed, "pad": PAD, "retention_epochs": RETENTION, "lookahead_epochs": LOOKAHEAD},
        "shuffle": scenario_shuffle(rng),
        "delivery_3_of_5_hashed": scenario_delivery(3, 5, 20, HASHED),
        "delivery_3_of_5_sealed": scenario_delivery(3, 5, 20, SEALED),
        "delivery_3_of_5_hashed_public": scenario_delivery(3, 5, 20, HASHED, PUBLIC),
        "delivery_17_of_32_hashed": scenario_delivery(17, 32, 64, HASHED),
        "delivery_17_of_32_sealed": scenario_delivery(17, 32, 64, SEALED),
        "rotation": scenario_rotation(),
        "no_broadcast": scenario_no_broadcast(3, 5),
        "linkage_before_a_break": scenario_linkage(rng),
        "harvest": (scenario_harvest(3, 5, 20, range(0, 6)) + scenario_harvest(17, 32, 64, [16, 17])
                    + scenario_harvest(3, 5, 20, [2, 3], placement=PUBLIC)),
        "harvest_baseline_and_timing": scenario_baseline_and_timing(3, 5),
        "commitment": scenario_commitment(),
        "malformed": scenario_malformed(),
        "sizes_xwing": scenario_sizes(),
        "odds_binomial": odds(),
        "selection_monte_carlo": monte_carlo(rng),
    }
    checks = {}
    checks["shuffle: permutation, both forms agree"] = all(result["shuffle"].values())
    for key, (t, n) in [("delivery_3_of_5_hashed", (3, 5)), ("delivery_3_of_5_sealed", (3, 5)),
                        ("delivery_3_of_5_hashed_public", (3, 5)),
                        ("delivery_17_of_32_hashed", (17, 32)), ("delivery_17_of_32_sealed", (17, 32))]:
        d = result[key]
        checks[f"{key}: delivered, all honest and {n - t} withholding"] = d["all honest"] == d[f"{n - t} withhold"] == "found"
        checks[f"{key}: lost with {n - t + 1} withholding"] = d[f"{n - t + 1} withhold"] == "lost"
        checks[f"{key}: corrupt share rejected on its own, t + 1 fetches"] = (
            d["1 corrupt"] == "found" and d["1 corrupt, rejected"] == 1 and d["1 corrupt, fetched"] == t + 1)
        checks[f"{key}: receiver recomputes n distinct servers"] = all(
            v for k, v in d.items() if k.endswith("recomputed") or k.endswith("distinct servers"))
    r = result["rotation"]
    checks["rotation: set changed, servers resolved from the pointer's epoch, delivered"] = (
        r["set changed between the payment's epoch and the fetch"]
        and r["receiver resolves the sender's servers from the pointer's epoch"]
        and r["delivered three epochs later, an exited server still serving"] == "found")
    checks["rotation: lost after retention, honest servers hold nothing"] = (
        r[f"fetched after {RETENTION + 1} epochs"] == "lost" and r["shares held by honest servers after retention"] == 0)
    b = result["no_broadcast"]
    checks["no broadcast: n uploads, t fetches, n deletes, one pointer per payment, no server-to-server message"] = (
        b["delivered"] == b["payments"] == b["pointers on the public channel"] and b["uploads"] == 5 * b["payments"]
        and b["fetches"] == 3 * b["payments"] and b["deletes"] == 5 * b["payments"]
        and b["messages from a server to a server"] == 0)
    lk = result["linkage_before_a_break"]
    checks["linkage: plain shares grouped by consistency"] = (lk[0]["of_them_one_payment"] == lk[0]["payments"]
                                                              and lk[0]["consistent_subsets"] == lk[0]["payments"])
    checks["linkage: blinded shares give no consistent subset"] = lk[1]["consistent_subsets"] == 0
    checks["linkage: all n blinded shares of a payment do not rebuild C, handles and blobs distinct"] = (
        not lk[2]["rebuilt value equals C"] and lk[2]["handles distinct"] and lk[2]["stored blobs distinct"])
    checks["harvest: no link below t keepers"] = all(
        x["linked_to_receiver"] == 0 for x in result["harvest"] if x["servers_of_one_payment_that_kept_shares"] < x["t"])
    checks["harvest: one payment linked and read at t keepers"] = all(
        x["linked_to_receiver"] == 1 and x["notes_read"] == 1 for x in result["harvest"]
        if x["servers_of_one_payment_that_kept_shares"] >= x["t"])
    checks["harvest: all delivered"] = all(x["delivered"] == x["payments"] for x in result["harvest"])
    hb = result["harvest_baseline_and_timing"]
    checks["baseline: C on the public channel, all linked and read"] = hb[0]["linked_to_receiver"] == 4 == hb[0]["notes_read"]
    checks["timing: pointer in the paying transaction links without reading"] = (
        hb[1]["linked_to_receiver"] == 4 and hb[1]["notes_read"] == 0)
    checks["timing: pointer apart links nothing"] = hb[2]["linked_to_receiver"] == 0 == hb[2]["notes_read"]
    cm = result["commitment"]
    checks["commitment: hiding without the salt, honest opening verifies, garbage does not"] = (
        not cm["a holder of C without the salt matches the commitment"]
        and cm["honest opening (salt, randomness, note) verifies"]
        and not cm["a sender that committed to garbage opens it"])
    mf = result["malformed"]
    checks["malformed: well-formed bodies open, every malformed body is skipped"] = all(
        v == k.startswith("well formed") for k, v in mf.items() if not k.startswith("receive"))
    checks["malformed: n above the set, or a C' of the wrong length, skipped by the receiver"] = (
        mf["receive: n above the set, and a C' of the wrong length, skipped"])
    checks["selection: Monte Carlo within 0.03 of the exact hypergeometric odds"] = all(
        abs(x["p_collude"] - x["exact_collude"]) < 0.03 and abs(x["p_withhold"] - x["exact_withhold"]) < 0.03
        for x in result["selection_monte_carlo"])
    result["checks"], result["all_pass"] = checks, all(checks.values())
    path = write_snapshot("delivery-sim", {
        "inputs": {"erc": "erc/erc-threshold-envelope-delivery.md",
                   "shuffle": "consensus-specs master, specs/phase0/beacon-chain.md, compute_shuffled_permutation, read 2026-12-03"},
        "stand_ins": "DH-KEM over X25519 for the payment's ciphertext and the pointer; a hash for the payment address",
        **result,
    })
    print(json.dumps({k: result[k] for k in ("sizes_xwing", "linkage_before_a_break", "selection_monte_carlo")}, indent=1))
    print("checks:", json.dumps(checks, indent=1))
    print("all_pass:", result["all_pass"], "wrote", path)


if __name__ == "__main__":
    main()
