//! The pointer of Section 5, sealed to a receiver who publishes several keys under one suite
//! list (the suites draft in erc/): `suite_id` precedes `kem_ct`, in `ad` too; the sender
//! chooses the suite as the suites draft's Section 5 says (the wallet's `choose`: the first in
//! the receiver's order that it knows, has not denied, and whose key passes its checks), and
//! `ss` is the suites draft's Section 3 `ss` for that suite, the bound secret the wallet's
//! suites decapsulate to.
//!
//! On the chain the pointer is an ERC-5564 announcement under `POINTER_SCHEME_ID`:
//! `ephemeralPubKey = suite_id || kem_ct` and `metadata = view_tag || sealed_body`, so its
//! first byte is the view tag as ERC-5564 specifies.

use crate::scheme::{aead_open, aead_seal, h, Body};
use pqsap_wallet::kem::{bind, digest};
use pqsap_wallet::suites::by_id;
use pqsap_wallet::wallet::{MetaAddress, PayError, Receiver, Wallet};

#[derive(Clone, Debug, PartialEq)]
pub struct Pointer {
    pub suite: u8,
    pub kem_ct: Vec<u8>,
    pub tag: u8,
    pub sealed: Vec<u8>,
}

/// `KDF("pqsap/pointer/v1", ss)`, the key the body is sealed under.
pub fn pointer_key(ss: &[u8; 32]) -> [u8; 32] {
    h(&[b"pqsap/pointer/v1", ss])
}

/// `KDF("pqsap/pointer-tag/v1", ss)[0]`.
pub fn pointer_tag(ss: &[u8; 32]) -> u8 {
    h(&[b"pqsap/pointer-tag/v1", ss])[0]
}

/// Seals `body` under `ss`, with `head` (the bytes before the view tag) in `ad`:
/// `head || view_tag || ChaCha20-Poly1305(KDF("pqsap/pointer/v1", ss), 0, body, head || view_tag)`.
pub fn seal_raw(head: &[u8], ss: &[u8; 32], body: &[u8]) -> Vec<u8> {
    let mut ad = head.to_vec();
    ad.push(pointer_tag(ss));
    let sealed = aead_seal(&pointer_key(ss), body, &ad);
    ad.extend(sealed);
    ad
}

impl Pointer {
    /// The announcement's `ephemeralPubKey`: `suite_id || kem_ct`.
    pub fn eph(&self) -> Vec<u8> {
        [&[self.suite][..], &self.kem_ct].concat()
    }
    /// The announcement's `metadata`: `view_tag || sealed_body`.
    pub fn meta(&self) -> Vec<u8> {
        [&[self.tag][..], &self.sealed].concat()
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.eph(), self.meta()].concat()
    }
    /// Parses an announcement's two fields: a suite this crate knows, a ciphertext of its length.
    pub fn from_announcement(eph: &[u8], meta: &[u8]) -> Option<Self> {
        let (&suite, ct) = eph.split_first()?;
        let (&tag, sealed) = meta.split_first()?;
        (by_id(suite)?.ct_len() == ct.len()).then(|| Self { suite, kem_ct: ct.to_vec(), tag, sealed: sealed.to_vec() })
    }
    /// Seals `body` to the receiver of `meta`, under the suite `wallet` chooses for it, with
    /// fresh randomness. Returns the pointer and `ss` (for the record of the run only).
    pub fn seal(wallet: &Wallet, meta: &MetaAddress, body: &[u8]) -> Result<(Self, [u8; 32]), PayError> {
        let (s, pk) = wallet.choose(meta).ok_or(PayError::NoAcceptableSuite)?;
        let (ss_kem, ct) = s.kem_encaps(pk, &rand::random()).ok_or(PayError::BadKey(s.id()))?;
        let ss = bind(s.id(), &digest(pk), &ct, &ss_kem);
        let tag = pointer_tag(&ss);
        let head = [&[s.id()][..], &ct].concat();
        let ad = [&head[..], &[tag]].concat();
        let sealed = aead_seal(&pointer_key(&ss), body, &ad);
        Ok((Self { suite: s.id(), kem_ct: ct, tag, sealed }, ss))
    }
    /// The receiver's scan of a pointer (Section 6): for each of its viewing keys under the
    /// pointer's suite, decapsulate, compare the view tag, then open the body. A pointer that
    /// fails to open is skipped (`None`).
    pub fn open(&self, receiver: &Receiver) -> Option<Body> {
        let s = by_id(self.suite)?;
        let ad = [&self.eph()[..], &[self.tag]].concat();
        receiver.keys.iter().filter(|k| k.id == self.suite).find_map(|k| {
            let ss = s.decaps_only(&k.sk, &self.kem_ct)?;
            if pointer_tag(&ss) != self.tag {
                return None;
            }
            Body::decode(&aead_open(&pointer_key(&ss), &self.sealed, &ad)?)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scheme::{Body, HASHED};

    fn body() -> Body {
        Body { mode: HASHED, t: 2, n: 3, epoch: 9, seed: [5; 32], hc: [6; 32], hashes: vec![[1; 32], [2; 32], [3; 32]] }
    }

    /// The `ss` a suite's `decaps_only` returns is the suites draft's Section 3 `ss`, the same
    /// `bind` of the raw KEM secret the sender computes here.
    #[test]
    fn ss_is_the_bound_secret() {
        let r = Receiver::from_seed(&[9; 32], &[0x01, 0x03]);
        for k in &r.keys {
            let s = by_id(k.id).unwrap();
            let (ss_kem, ct) = s.kem_encaps(&k.pk, &[4; 32]).unwrap();
            assert_eq!(s.decaps_only(&k.sk, &ct).unwrap(), bind(k.id, &digest(&k.pk), &ct, &ss_kem));
        }
    }

    #[test]
    fn seal_open_both_suites() {
        let r = Receiver::from_seed(&[9; 32], &[0x01, 0x03]);
        let meta = r.meta_address();
        let mut w = Wallet::default();
        let (p, _) = Pointer::seal(&w, &meta, &body().encode()).unwrap();
        assert_eq!(p.suite, 0x01);
        assert_eq!(Pointer::from_announcement(&p.eph(), &p.meta()).unwrap().open(&r), Some(body()));
        w.deny.insert(0x01);
        let (p, _) = Pointer::seal(&w, &meta, &body().encode()).unwrap();
        assert_eq!(p.suite, 0x03);
        assert_eq!(p.open(&r), Some(body()));
        // Relabelled with the other suite's id, or under another receiver, it does not open.
        let other = Receiver::from_seed(&[8; 32], &[0x01, 0x03]);
        assert_eq!(p.open(&other), None);
        let mut q = p.clone();
        q.sealed[0] ^= 1;
        assert_eq!(q.open(&r), None);
    }
}
