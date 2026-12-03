//! The cryptography of the delivery draft, Sections 3 to 6 and 8. Every function here is
//! checked against erc/assets/delivery-vectors/ by [`crate::conformance`].

use chacha20poly1305::aead::{Aead, KeyInit, Payload};
use chacha20poly1305::ChaCha20Poly1305;
use sha2::Sha256;
use sha3::digest::{Digest, ExtendableOutput, Update, XofReader};
use sha3::{Sha3_256, Shake256};

pub const VERSION: u8 = 0x01;
/// Mode 0: shares blinded with a SHAKE256 stream, their hashes in the pointer.
pub const HASHED: u8 = 0;
/// Mode 1: shares sealed with ChaCha20-Poly1305 under their handle.
pub const SEALED: u8 = 1;
/// `C` is padded to a multiple of this many bytes (Section 9).
pub const PAD: usize = 256;
/// `SHUFFLE_ROUND_COUNT` of the consensus-specs phase0.
pub const SHUFFLE_ROUND_COUNT: u8 = 90;
/// The reference implementation's `POINTER_SCHEME_ID` (Section 9).
pub const POINTER_SCHEME_ID: u64 = 0x5051_4150;
/// The pointer body's fixed part: version, mode, t, n, epoch, seed and `H(C)`.
pub const BODY_FIXED: usize = 76;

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

/// Lagrange interpolation at 0 from `t` points `(x, share)` with distinct `x`.
pub fn join(points: &[(u8, Vec<u8>)]) -> Vec<u8> {
    let len = points.first().map_or(0, |p| p.1.len());
    let mut out = vec![0u8; len];
    for (j, (xj, sj)) in points.iter().enumerate() {
        let mut num = 1u8;
        let mut den = 1u8;
        for (m, (xm, _)) in points.iter().enumerate() {
            if m != j {
                num = gmul(num, *xm);
                den = gmul(den, xj ^ xm);
            }
        }
        let c = gmul(num, ginv(den));
        for (k, b) in sj.iter().enumerate() {
            out[k] ^= gmul(c, *b);
        }
    }
    out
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

/// `0x01 || mode || t || n || u64be(e) || seed || H(C) || [H(b_1) || .. || H(b_n)]`.
#[derive(Clone, Debug, PartialEq)]
pub struct Body {
    pub mode: u8,
    pub t: u8,
    pub n: u8,
    pub epoch: u64,
    pub seed: [u8; 32],
    pub hc: [u8; 32],
    /// The share hashes, in mode 0 only.
    pub hashes: Vec<[u8; 32]>,
}

impl Body {
    pub fn encode(&self) -> Vec<u8> {
        let mut v = vec![VERSION, self.mode, self.t, self.n];
        v.extend(self.epoch.to_be_bytes());
        v.extend(self.seed);
        v.extend(self.hc);
        for x in &self.hashes {
            v.extend(x);
        }
        v
    }
    /// Decodes a body; `None` unless it is version 1 with a known mode, `1 <= t <= n` and
    /// exactly the length its mode and `n` give.
    pub fn decode(b: &[u8]) -> Option<Body> {
        if b.len() < BODY_FIXED || b[0] != VERSION || b[1] > SEALED {
            return None;
        }
        let (mode, t, n) = (b[1], b[2], b[3]);
        let want = BODY_FIXED + if mode == HASHED { 32 * n as usize } else { 0 };
        if t == 0 || t > n || b.len() != want {
            return None;
        }
        Some(Body {
            mode,
            t,
            n,
            epoch: u64::from_be_bytes(b[4..12].try_into().unwrap()),
            seed: b[12..44].try_into().unwrap(),
            hc: b[44..76].try_into().unwrap(),
            hashes: b[76..].chunks(32).map(|c| c.try_into().unwrap()).collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
