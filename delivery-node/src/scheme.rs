//! The cryptography of the delivery draft, Sections 3 to 6 and 8. Every function here is
//! checked against erc/assets/delivery-vectors/ by [`crate::conformance`].

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::ChaCha20Poly1305;
use sha2::Sha256;
use sha3::digest::{Digest, ExtendableOutput, Update, XofReader};
use sha3::{Sha3_256, Shake256};

pub const VERSION: u8 = 0x02;
/// Mode 0: shares blinded with a SHAKE256 stream, their hashes in the pointer.
pub const HASHED: u8 = 0;
/// Mode 1: shares sealed with ChaCha20-Poly1305 under their handle.
pub const SEALED: u8 = 1;
/// Placement 0: the wrapped ciphertext `C'` erasure-coded across the payment's servers.
pub const ON_SERVERS: u8 = 0;
/// Placement 1: `C'` published with the pointer; the servers hold key shares only.
pub const PUBLIC: u8 = 1;
/// The associated data of the wrap.
pub const WRAP_AD: &[u8] = b"pqsap/delivery/v2";
/// `C` is padded to a multiple of this many bytes (Section 9).
pub const PAD: usize = 256;
/// `SHUFFLE_ROUND_COUNT` of the consensus-specs phase0.
pub const SHUFFLE_ROUND_COUNT: u8 = 90;
/// The reference implementation's `POINTER_SCHEME_ID` (Section 9).
pub const POINTER_SCHEME_ID: u64 = 0x5051_4150;
/// The pointer body's fixed part: version, mode, placement, t, n, `len(C')`, epoch, seed and `H(C)`.
pub const BODY_FIXED: usize = 81;

/// `H`: SHA3-256 of the concatenation.
pub fn h(parts: &[&[u8]]) -> [u8; 32] {
    let mut d = Sha3_256::new();
    for p in parts {
        Digest::update(&mut d, p);
    }
    d.finalize().into()
}

/// `XOF(label, x, len)`: `len` bytes of SHAKE256 of `label || x`.
pub fn xof(label: &[u8], x: &[u8], len: usize) -> Vec<u8> {
    let mut s = Shake256::default();
    s.update(label);
    s.update(x);
    let mut out = vec![0u8; len];
    s.finalize_xof().read(&mut out);
    out
}

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut d = Sha256::new();
    for p in parts {
        Digest::update(&mut d, p);
    }
    d.finalize().into()
}

// ---------------------------------------------------------------- Section 3, step 1: padding

/// `C || 0x80 || 0x00 ...`, of the smallest length that is a multiple of `PAD`.
pub fn pad(c: &[u8]) -> Vec<u8> {
    let mut p = c.to_vec();
    p.push(0x80);
    p.resize(p.len().div_ceil(PAD) * PAD, 0);
    p
}

/// Removes the padding, or `None` if there is none.
pub fn unpad(p: &[u8]) -> Option<Vec<u8>> {
    let end = p.iter().rposition(|&b| b != 0)?;
    (p[end] == 0x80).then(|| p[..end].to_vec())
}

// ---------------------------------------------------------------- Section 3, step 2: Shamir over GF(2^8), 0x11d

struct Gf {
    exp: [u8; 512],
    log: [u8; 256],
}

const fn gf_tables() -> Gf {
    let mut exp = [0u8; 512];
    let mut log = [0u8; 256];
    let mut x: u16 = 1;
    let mut i = 0;
    while i < 255 {
        exp[i] = x as u8;
        log[x as usize] = i as u8;
        x <<= 1;
        if x & 0x100 != 0 {
            x ^= 0x11d;
        }
        i += 1;
    }
    while i < 512 {
        exp[i] = exp[i - 255];
        i += 1;
    }
    Gf { exp, log }
}

static GF: Gf = gf_tables();

pub fn gmul(a: u8, b: u8) -> u8 {
    if a == 0 || b == 0 {
        0
    } else {
        GF.exp[GF.log[a as usize] as usize + GF.log[b as usize] as usize]
    }
}

fn ginv(a: u8) -> u8 {
    GF.exp[255 - GF.log[a as usize] as usize]
}

/// The shares at `x = 1 .. n` of the polynomial `secret + sum_j coeffs[j] * x^(j+1)`, byte by
/// byte. `coeffs` has `t - 1` entries, each as long as the secret.
pub fn split_with(secret: &[u8], n: u8, coeffs: &[Vec<u8>]) -> Vec<Vec<u8>> {
    (1..=n)
        .map(|x| {
            let mut y = secret.to_vec();
            let mut xp = 1u8;
            for a in coeffs {
                xp = gmul(xp, x);
                for (k, b) in a.iter().enumerate() {
                    y[k] ^= gmul(*b, xp);
                }
            }
            y
        })
        .collect()
}

/// Shamir's scheme with fresh random coefficients of degree `t - 1` (Section 3, step 2).
pub fn split(secret: &[u8], t: u8, n: u8) -> Vec<Vec<u8>> {
    let coeffs: Vec<Vec<u8>> = (1..t)
        .map(|_| {
            let mut a = vec![0u8; secret.len()];
            rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, &mut a);
            a
        })
        .collect();
    split_with(secret, n, &coeffs)
}

/// The Lagrange coefficients of the points `xs` for the value at `x0`.
fn lagrange(xs: &[u8], x0: u8) -> Vec<u8> {
    xs.iter()
        .enumerate()
        .map(|(j, xj)| {
            let (mut num, mut den) = (1u8, 1u8);
            for (m, xm) in xs.iter().enumerate() {
                if m != j {
                    num = gmul(num, x0 ^ xm);
                    den = gmul(den, xj ^ xm);
                }
            }
            gmul(num, ginv(den))
        })
        .collect()
}

/// The value at `x0` of the polynomials, one per byte position, through `points`.
pub fn interpolate(points: &[(u8, Vec<u8>)], x0: u8) -> Vec<u8> {
    let xs: Vec<u8> = points.iter().map(|p| p.0).collect();
    let mut out = vec![0u8; points.first().map_or(0, |p| p.1.len())];
    for (c, (_, v)) in lagrange(&xs, x0).into_iter().zip(points) {
        for (k, b) in v.iter().enumerate() {
            out[k] ^= gmul(c, *b);
        }
    }
    out
}

/// Lagrange interpolation at 0 from `t` points `(x, share)` with distinct `x`.
pub fn join(points: &[(u8, Vec<u8>)]) -> Vec<u8> {
    interpolate(points, 0)
}

// ---------------------------------------------------------------- Section 3: the wrap and the erasure code

/// `C' = nonce || ChaCha20-Poly1305(K, nonce, pad(C), ad = "pqsap/delivery/v2")`.
pub fn wrap(c: &[u8], key: &[u8; 32], nonce: &[u8; 12]) -> Vec<u8> {
    let sealed = ChaCha20Poly1305::new(key.into()).encrypt(nonce.into(), Payload { msg: &pad(c), aad: WRAP_AD }).expect("wrap");
    [&nonce[..], &sealed].concat()
}

/// `C` from `C'`, or `None` if it does not open or has no padding.
pub fn unwrap(key: &[u8; 32], cp: &[u8]) -> Option<Vec<u8>> {
    if cp.len() < 12 {
        return None;
    }
    let p = ChaCha20Poly1305::new(key.into()).decrypt(cp[..12].into(), Payload { msg: &cp[12..], aad: WRAP_AD }).ok()?;
    unpad(&p)
}

/// The systematic Reed-Solomon code of Section 3: `data`, padded with zero bytes to `t` equal
/// chunks, are the values at `x = 1 .. t` of one polynomial per byte position; fragment `x` is
/// its value at `x`, for `x = 1 .. n`.
pub fn rs_encode(data: &[u8], t: u8, n: u8) -> Vec<Vec<u8>> {
    let size = data.len().div_ceil(t as usize);
    let mut padded = data.to_vec();
    padded.resize(size * t as usize, 0);
    let chunks: Vec<(u8, Vec<u8>)> = (1..=t).map(|x| (x, padded[(x as usize - 1) * size..x as usize * size].to_vec())).collect();
    (1..=n).map(|x| if x <= t { chunks[x as usize - 1].1.clone() } else { interpolate(&chunks, x) }).collect()
}

/// The first `length` bytes of the data from `t` fragments `(x, fragment)`.
pub fn rs_decode(points: &[(u8, Vec<u8>)], t: u8, length: usize) -> Vec<u8> {
    let mut out: Vec<u8> = (1..=t).flat_map(|x| interpolate(points, x)).collect();
    out.truncate(length);
    out
}

/// The length of a share: the key share, and in placement 0 a fragment of `C'`.
pub fn share_len(placement: u8, t: u8, cp_len: usize) -> usize {
    32 + if placement == ON_SERVERS { cp_len.div_ceil(t as usize) } else { 0 }
}

/// `len(C')` for a `C` of `c_len` bytes: the nonce, `pad(C)` and the tag.
pub fn cp_len_for(c_len: usize) -> usize {
    12 + (c_len / PAD + 1) * PAD + 16
}

/// Section 6: a `len(C')` is 28 bytes more than a positive multiple of `PAD`.
pub fn cp_len_ok(cp_len: usize) -> bool {
    cp_len > 28 && (cp_len - 28) % PAD == 0
}

/// The length of a blinded share `b_i`, which a sender keeps at most `maxShareBytes`
/// (Section 4): the share, and in mode 1 the tag.
pub fn blob_len(mode: u8, placement: u8, t: u8, cp_len: usize) -> usize {
    share_len(placement, t, cp_len) + if mode == SEALED { 16 } else { 0 }
}

/// Share `i` is key share `K_i` followed by fragment `F_i` of `C'`, or `K_i` alone when `C'` is
/// published.
pub fn make_shares(key_shares: &[Vec<u8>], cp: &[u8], t: u8, n: u8, placement: u8) -> Vec<Vec<u8>> {
    if placement == PUBLIC {
        return key_shares.to_vec();
    }
    key_shares.iter().zip(rs_encode(cp, t, n)).map(|(k, f)| [&k[..], &f].concat()).collect()
}

/// `C` from `t` shares: `K` by interpolation at 0 of the key shares, `C'` from the fragments (or
/// the published copy), then the unwrap. `None` if anything does not fit or open.
pub fn rebuild(points: &[(u8, Vec<u8>)], t: u8, placement: u8, cp_len: usize, published: Option<&[u8]>) -> Option<Vec<u8>> {
    let want = share_len(placement, t, cp_len);
    if points.len() != t as usize || points.iter().any(|p| p.1.len() != want) {
        return None;
    }
    let key: [u8; 32] = join(&points.iter().map(|(x, s)| (*x, s[..32].to_vec())).collect::<Vec<_>>()).try_into().ok()?;
    let cp = if placement == PUBLIC {
        published.filter(|p| p.len() == cp_len)?.to_vec()
    } else {
        rs_decode(&points.iter().map(|(x, s)| (*x, s[32..].to_vec())).collect::<Vec<_>>(), t, cp_len)
    };
    unwrap(&key, &cp)
}

// ---------------------------------------------------------------- Section 4: the shuffle and Select

/// `compute_shuffled_index` of the consensus-specs phase0: the swap-or-not shuffle with
/// SHA-256 and `SHUFFLE_ROUND_COUNT` rounds, little-endian encodings.
pub fn compute_shuffled_index(mut index: u64, count: u64, seed: &[u8; 32]) -> u64 {
    assert!(index < count);
    for r in 0..SHUFFLE_ROUND_COUNT {
        let pivot = u64::from_le_bytes(sha256(&[seed, &[r]])[..8].try_into().unwrap()) % count;
        let flip = (pivot + count - index) % count;
        let position = index.max(flip);
        let source = sha256(&[seed, &[r], &((position / 256) as u32).to_le_bytes()]);
        let byte = source[((position % 256) / 8) as usize];
        if (byte >> (position % 8)) & 1 == 1 {
            index = flip;
        }
    }
    index
}

/// `KDF("pqsap/select/v1", seed || u64be(e))`, the shuffle's seed.
pub fn select_seed(seed: &[u8; 32], epoch: u64) -> [u8; 32] {
    h(&[b"pqsap/select/v1", seed, &epoch.to_be_bytes()])
}

/// `Select(seed, e, n)` over the epoch's ordered set `active`; `None` if `n > N`.
pub fn select(seed: &[u8; 32], epoch: u64, n: u8, active: &[u64]) -> Option<Vec<u64>> {
    let count = active.len() as u64;
    if n as u64 > count {
        return None;
    }
    let sel = select_seed(seed, epoch);
    Some((0..n as u64).map(|j| active[compute_shuffled_index(j, count, &sel) as usize]).collect())
}

// ---------------------------------------------------------------- Section 3, step 4: derivations

pub fn handle(seed: &[u8; 32], i: u32) -> [u8; 16] {
    h(&[b"pqsap/handle/v1", seed, &i.to_be_bytes()])[..16].try_into().unwrap()
}

pub fn blind_key(seed: &[u8; 32], i: u32) -> [u8; 32] {
    h(&[b"pqsap/blind/v1", seed, &i.to_be_bytes()])
}

pub fn delete_secret(seed: &[u8; 32], i: u32) -> [u8; 32] {
    h(&[b"pqsap/delete/v1", seed, &i.to_be_bytes()])
}

/// Section 8: the salt of the commitment.
pub fn salt(seed: &[u8; 32]) -> [u8; 32] {
    h(&[b"pqsap/salt/v1", seed])
}

/// Section 8: `com = KDF("pqsap/commit/v1", salt || C)`.
pub fn commitment(salt: &[u8; 32], c: &[u8]) -> [u8; 32] {
    h(&[b"pqsap/commit/v1", salt, c])
}

// ---------------------------------------------------------------- Section 3, step 5: blinding

pub fn aead_seal(key: &[u8; 32], msg: &[u8], ad: &[u8]) -> Vec<u8> {
    ChaCha20Poly1305::new(key.into()).encrypt(&[0u8; 12].into(), Payload { msg, aad: ad }).expect("seal")
}

pub fn aead_open(key: &[u8; 32], ct: &[u8], ad: &[u8]) -> Option<Vec<u8>> {
    ChaCha20Poly1305::new(key.into()).decrypt(&[0u8; 12].into(), Payload { msg: ct, aad: ad }).ok()
}

/// `b_i` from `s_i`: mode 0 XORs a SHAKE256 stream, mode 1 seals with the handle as `ad`.
pub fn blind(mode: u8, key: &[u8; 32], handle: &[u8; 16], share: &[u8]) -> Vec<u8> {
    if mode == SEALED {
        return aead_seal(key, share, handle);
    }
    let stream = xof(b"pqsap/blind-stream/v1", key, share.len());
    share.iter().zip(stream).map(|(a, b)| a ^ b).collect()
}

/// `s_i` from `b_i`, or `None` if a sealed share does not open.
pub fn unblind(mode: u8, key: &[u8; 32], handle: &[u8; 16], blob: &[u8]) -> Option<Vec<u8>> {
    if mode == SEALED {
        return aead_open(key, blob, handle);
    }
    Some(blind(HASHED, key, handle, blob))
}

// ---------------------------------------------------------------- Section 5: the pointer body

/// `0x02 || mode || placement || t || n || u32be(len(C')) || u64be(e) || seed || H(C) ||
/// [H(b_1) || .. || H(b_n)]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Body {
    pub mode: u8,
    pub placement: u8,
    pub t: u8,
    pub n: u8,
    pub cp_len: u32,
    pub epoch: u64,
    pub seed: [u8; 32],
    pub hc: [u8; 32],
    /// The share hashes, in mode 0 only.
    pub hashes: Vec<[u8; 32]>,
}

impl Body {
    pub fn encode(&self) -> Vec<u8> {
        let mut v = vec![VERSION, self.mode, self.placement, self.t, self.n];
        v.extend(self.cp_len.to_be_bytes());
        v.extend(self.epoch.to_be_bytes());
        v.extend(self.seed);
        v.extend(self.hc);
        for x in &self.hashes {
            v.extend(x);
        }
        v
    }
    /// Decodes a body; `None` unless it is version 2 with a known mode and placement,
    /// `1 <= t <= n`, exactly the length its mode and `n` give, and a `len(C')` that is 28
    /// bytes more than a positive multiple of `PAD` (Section 6). Whether `n` fits `S_e` is the
    /// scanner's check, which needs the set.
    pub fn decode(b: &[u8]) -> Option<Body> {
        if b.len() < BODY_FIXED || b[0] != VERSION || b[1] > SEALED || b[2] > PUBLIC {
            return None;
        }
        let (mode, placement, t, n) = (b[1], b[2], b[3], b[4]);
        let want = BODY_FIXED + if mode == HASHED { 32 * n as usize } else { 0 };
        if t == 0 || t > n || b.len() != want || !cp_len_ok(u32::from_be_bytes(b[5..9].try_into().unwrap()) as usize) {
            return None;
        }
        Some(Body {
            mode,
            placement,
            t,
            n,
            cp_len: u32::from_be_bytes(b[5..9].try_into().unwrap()),
            epoch: u64::from_be_bytes(b[9..17].try_into().unwrap()),
            seed: b[17..49].try_into().unwrap(),
            hc: b[49..81].try_into().unwrap(),
            hashes: b[81..].chunks(32).map(|c| c.try_into().unwrap()).collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `len(C')` from `len(C)` is the wrap's length, and passes Section 6's rule; others fail it.
    #[test]
    fn wrapped_lengths() {
        for k in [0usize, 1, 255, 256, 1190, 65_400] {
            let cp = wrap(&vec![1u8; k], &[2; 32], &[3; 12]);
            assert_eq!(cp.len(), cp_len_for(k));
            assert!(cp_len_ok(cp.len()));
        }
        assert!(cp_len_ok(284) && !cp_len_ok(28) && !cp_len_ok(1300) && !cp_len_ok(0));
        assert_eq!(blob_len(SEALED, ON_SERVERS, 3, 1308), 32 + 436 + 16);
        assert_eq!(blob_len(HASHED, PUBLIC, 3, 1308), 32);
    }

    #[test]
    fn pad_roundtrip() {
        for k in [0usize, 1, 254, 255, 256, 1190] {
            let c: Vec<u8> = (0..k).map(|i| (i % 251) as u8 + 1).collect();
            let p = pad(&c);
            assert_eq!(p.len() % PAD, 0);
            assert_eq!(unpad(&p).unwrap(), c);
        }
    }

    #[test]
    fn shamir_any_t() {
        let secret = pad(b"a payment's ciphertext");
        let shares = split(&secret, 3, 5);
        for subset in [[1u8, 2, 3], [3, 4, 5], [1, 3, 5], [5, 2, 4]] {
            let pts: Vec<_> = subset.iter().map(|&x| (x, shares[x as usize - 1].clone())).collect();
            assert_eq!(join(&pts), secret);
        }
    }

    #[test]
    fn wrap_split_rebuild() {
        let c: Vec<u8> = (0..1190u32).map(|i| (i % 253) as u8).collect();
        let (key, nonce) = ([3u8; 32], [4u8; 12]);
        let cp = wrap(&c, &key, &nonce);
        assert_eq!(unwrap(&key, &cp).unwrap(), c);
        for placement in [ON_SERVERS, PUBLIC] {
            let shares = make_shares(&split(&key, 3, 5), &cp, 3, 5, placement);
            for subset in [[1u8, 2, 3], [3, 4, 5], [5, 1, 4]] {
                let pts: Vec<_> = subset.iter().map(|&x| (x, shares[x as usize - 1].clone())).collect();
                assert_eq!(rebuild(&pts, 3, placement, cp.len(), Some(&cp)).unwrap(), c);
            }
        }
    }

    #[test]
    fn select_distinct() {
        let active: Vec<u64> = (0..40).collect();
        let s = select(&[7u8; 32], 3, 17, &active).unwrap();
        let mut d = s.clone();
        d.sort();
        d.dedup();
        assert_eq!(d.len(), 17);
        assert!(select(&[7u8; 32], 3, 41, &active).is_none());
    }
}
