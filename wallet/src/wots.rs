//! WOTS+ one-time signatures over keccak256, the signer side of
//! contracts/WotsValidator.yul, and a reference verifier that mirrors it.
//!
//! Parameters (RFC 8391 Section 3.1.1; FIPS 205 Table 2 for its 256-bit sets):
//! n = 32 bytes, w = 16, len1 = ceil(8n / lg w) = 64,
//! len2 = floor(lg(len1 (w - 1)) / lg w) + 1 = 3, len = 67.
//!
//! The tweakable hash is SPHINCS+'s "simple" one, the form FIPS 205 standardizes,
//! with keccak256 in place of SHAKE256. It is keyed by a per-key public seed `P`
//! and FIPS 205's 32-byte address `ADRS`, so every hash call of every key has
//! its own tweak, the countermeasure to multi-target attacks of Hulsing,
//! Rijneveld and Song (PKC 2016):
//!   F(P, ADRS, X)  = keccak256(P || ADRS || X)
//!   commitment     = keccak256(P || ADRS(WOTS_PK) || pk_0 || ... || pk_66)
//!   digest         = keccak256(P || ADRS(MSG) || commitment || sig_hash)
//!   sk_i           = keccak256(P || ADRS(WOTS_PRF, chain i) || SK.seed)
//! `sig_hash` is the frame transaction's canonical signature hash, which covers
//! the frame that installs the next commitment. A signature is `P || sigma_0 ..
//! sigma_66`, 2,176 bytes, carried as an ARBITRARY signature entry.
//!
//! A `KeyChain` derives key `k`'s seeds from one secret and the index, and
//! signs with each index once: `sign_next` refuses a spent index.
//!
//! Claimed security, from the sources and not checked here: n = 32 gives WOTS+
//! 256-bit classical and 128-bit quantum security (RFC 8391 Section 5; FIPS 205
//! puts n = 32, lg w = 4 in its category 5 sets, Table 2), with keccak256
//! modeled as a random function as those analyses model SHA-2 and SHAKE. The
//! account also relies on keccak256 over the signature hash, as every scheme
//! that signs it does: an attacker who can choose what the account signs needs
//! a collision, 2^128 classically, and about 2^85 quantum queries by Brassard,
//! Hoyer and Tapp (1998), an attack Bernstein (2009) argues costs no less than
//! the classical one.

use sha3::{Digest, Keccak256};
use zeroize::Zeroize;

pub const N: usize = 32;
pub const W: usize = 16;
pub const LEN1: usize = 64;
pub const LEN2: usize = 3;
pub const LEN: usize = LEN1 + LEN2;
/// `P || sigma_0 .. sigma_66`.
pub const SIG_LEN: usize = N + LEN * N;

/// ADRS types: FIPS 205 Table 1's WOTS_HASH, WOTS_PK and WOTS_PRF, and 16 for
/// the message digest, a value FIPS 205 does not use.
pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const WOTS_PRF: u32 = 5;
pub const MSG: u32 = 16;

/// FIPS 205's address with layer, tree and key pair 0.
pub fn adrs(typ: u32, chain: u32, hash: u32) -> [u8; 32] {
    let mut a = [0u8; 32];
    a[16..20].copy_from_slice(&typ.to_be_bytes());
    a[24..28].copy_from_slice(&chain.to_be_bytes());
    a[28..32].copy_from_slice(&hash.to_be_bytes());
    a
}

fn th(p: &[u8; 32], a: &[u8; 32], m: &[u8]) -> [u8; 32] {
    let mut h = Keccak256::new();
    h.update(p);
    h.update(a);
    h.update(m);
    h.finalize().into()
}

/// `steps` applications of F to `x` along chain `i`, from position `start`.
fn chain(p: &[u8; 32], i: usize, start: usize, steps: usize, x: &[u8; 32]) -> [u8; 32] {
    let mut v = *x;
    for j in start..start + steps {
        v = th(p, &adrs(WOTS_HASH, i as u32, j as u32), &v);
    }
    v
}

pub fn digest(p: &[u8; 32], commitment: &[u8; 32], sig_hash: &[u8; 32]) -> [u8; 32] {
    th(p, &adrs(MSG, 0, 0), &[commitment.as_slice(), sig_hash].concat())
}

/// The 67 chain positions: the digest's nibbles, most significant first, then
/// the 3 nibbles of the checksum sum(15 - d_i).
pub fn positions(m: &[u8; 32]) -> [usize; LEN] {
    let mut d = [0usize; LEN];
    for (i, b) in m.iter().enumerate() {
        d[2 * i] = (b >> 4) as usize;
        d[2 * i + 1] = (b & 15) as usize;
    }
    let csum: usize = d[..LEN1].iter().map(|x| W - 1 - x).sum();
    d[LEN1] = csum >> 8;
    d[LEN1 + 1] = (csum >> 4) & 15;
    d[LEN1 + 2] = csum & 15;
    d
}

/// The number of F calls a verifier makes for digest `m`: sum of (15 - d_i).
pub fn verify_steps(m: &[u8; 32]) -> usize {
    positions(m).iter().map(|d| W - 1 - d).sum()
}

fn compress(p: &[u8; 32], pk: &[[u8; 32]; LEN]) -> [u8; 32] {
    th(p, &adrs(WOTS_PK, 0, 0), &pk.concat())
}

/// Whether `c` is a commitment the account accepts: a bit above bit 159 set, so
/// it never equals a secp256k1 address in the account's signer slot.
pub fn is_commitment(c: &[u8; 32]) -> bool {
    c[..12].iter().any(|&b| b != 0)
}

/// One WOTS+ key pair.
pub struct OneTimeKey {
    sk_seed: [u8; 32],
    pub pub_seed: [u8; 32],
}

impl Drop for OneTimeKey {
    fn drop(&mut self) {
        self.sk_seed.zeroize();
    }
}

impl OneTimeKey {
    pub fn from_seeds(sk_seed: [u8; 32], pub_seed: [u8; 32]) -> Self {
        Self { sk_seed, pub_seed }
    }
    fn sk(&self, i: usize) -> [u8; 32] {
        th(&self.pub_seed, &adrs(WOTS_PRF, i as u32, 0), &self.sk_seed)
    }
    /// The public key's commitment, the value the account stores.
    pub fn commitment(&self) -> [u8; 32] {
        let mut pk = [[0u8; 32]; LEN];
        for (i, v) in pk.iter_mut().enumerate() {
            let mut s = self.sk(i);
            *v = chain(&self.pub_seed, i, 0, W - 1, &s);
            s.zeroize();
        }
        compress(&self.pub_seed, &pk)
    }
    /// A signature over the frame transaction's signature hash.
    pub fn sign(&self, sig_hash: &[u8; 32]) -> Vec<u8> {
        let d = positions(&digest(&self.pub_seed, &self.commitment(), sig_hash));
        let mut out = self.pub_seed.to_vec();
        for (i, &di) in d.iter().enumerate() {
            let mut s = self.sk(i);
            out.extend_from_slice(&chain(&self.pub_seed, i, 0, di, &s));
            s.zeroize();
        }
        out
    }
}

/// The reference verifier: what WotsValidator.yul computes.
pub fn verify(commitment: &[u8; 32], sig_hash: &[u8; 32], sig: &[u8]) -> bool {
    if sig.len() != SIG_LEN {
        return false;
    }
    let p: [u8; 32] = sig[..N].try_into().unwrap();
    let d = positions(&digest(&p, commitment, sig_hash));
    let mut pk = [[0u8; 32]; LEN];
    for (i, &di) in d.iter().enumerate() {
        let s: [u8; 32] = sig[N + i * N..N + (i + 1) * N].try_into().unwrap();
        pk[i] = chain(&p, i, di, W - 1 - di, &s);
    }
    &compress(&p, &pk) == commitment
}

/// A chain of one-time keys from one secret: key `k`'s seeds are keccak256 of a
/// label, the secret and `k`. `next` is the first key not yet used to sign, and
/// `sign_next` is the only way this type signs.
pub struct KeyChain {
    secret: [u8; 32],
    pub next: u64,
}

impl Drop for KeyChain {
    fn drop(&mut self) {
        self.secret.zeroize();
    }
}

impl KeyChain {
    pub fn new(secret: [u8; 32]) -> Self {
        Self { secret, next: 0 }
    }
    /// Key `k`.
    pub fn key(&self, k: u64) -> OneTimeKey {
        let seed = |label: &[u8]| -> [u8; 32] {
            let mut h = Keccak256::new();
            h.update(label);
            h.update(self.secret);
            h.update(k.to_be_bytes());
            h.finalize().into()
        };
        OneTimeKey::from_seeds(seed(b"pqsap/wots/sk-seed"), seed(b"pqsap/wots/pk-seed"))
    }
    /// Key `k`'s commitment. The account refuses one whose top 96 bits are all 0
    /// (`is_commitment`), which happens with probability 2^-96 per key; a wallet
    /// that met one would start a chain from another secret.
    pub fn commitment(&self, k: u64) -> [u8; 32] {
        self.key(k).commitment()
    }
    /// Signs with the current key and moves to the next; the caller has put
    /// `commitment(next + 1)` in the transaction the signature hash covers.
    pub fn sign_next(&mut self, sig_hash: &[u8; 32]) -> Vec<u8> {
        let sig = self.key(self.next).sign(sig_hash);
        self.next += 1;
        sig
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parameters() {
        // RFC 8391 Section 3.1.1 for n = 32, w = 16.
        let lg_w = 4usize;
        assert_eq!(LEN1, (8 * N).div_ceil(lg_w));
        assert_eq!(LEN2, ((LEN1 * (W - 1)) as f64).log2().floor() as usize / lg_w + 1);
        assert_eq!(LEN, 67);
        assert_eq!(SIG_LEN, 2176);
    }

    #[test]
    fn signs_and_verifies_and_refuses() {
        let mut ch = KeyChain::new([7u8; 32]);
        let c0 = ch.commitment(0);
        let c1 = ch.commitment(1);
        assert_ne!(c0, c1);
        let h = [0x42u8; 32];
        let sig = ch.sign_next(&h);
        assert_eq!(ch.next, 1);
        assert!(verify(&c0, &h, &sig));
        // Another message, another key, a flipped byte: refused.
        assert!(!verify(&c0, &[0x43u8; 32], &sig));
        assert!(!verify(&c1, &h, &sig));
        let mut bad = sig.clone();
        bad[100] ^= 1;
        assert!(!verify(&c0, &h, &bad));
        let mut bad_seed = sig.clone();
        bad_seed[0] ^= 1;
        assert!(!verify(&c0, &h, &bad_seed));
        // The next key verifies under the next commitment.
        let sig1 = ch.sign_next(&h);
        assert!(verify(&c1, &h, &sig1));
    }

    #[test]
    fn checksum_bounds_the_steps() {
        // All digits 0: checksum 960 = 0x3c0, so the checksum chains need 12 + 3 + 15 steps.
        let m = [0u8; 32];
        assert_eq!(positions(&m)[64..], [3, 12, 0]);
        assert_eq!(verify_steps(&m), 960 + 30);
        // All digits 15: no message steps, checksum 0, 45 checksum steps.
        assert_eq!(verify_steps(&[0xffu8; 32]), 45);
    }

    #[test]
    fn address_layout() {
        let a = adrs(WOTS_HASH, 66, 14);
        assert_eq!(a[..16], [0u8; 16]);
        assert_eq!(u32::from_be_bytes(a[24..28].try_into().unwrap()), 66);
        assert_eq!(u32::from_be_bytes(a[28..32].try_into().unwrap()), 14);
        assert_eq!(u32::from_be_bytes(adrs(MSG, 0, 0)[16..20].try_into().unwrap()), 16);
    }
}
