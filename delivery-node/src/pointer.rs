//! The pointer of Section 5, sealed to a receiver who publishes several keys under one suite
//! list (the suites draft in erc/): `suite_id` precedes `kem_ct`, in `ad` too; the sender
//! chooses the suite as the suites draft's Section 5 says (the wallet's `choose`: the first in
//! the receiver's order that it knows, has not denied, and whose key passes its checks), and
//! `ss` is the suites draft's Section 3 `ss` for that suite, the bound secret the wallet's
//! suites decapsulate to.
//!
//! On the chain the pointer is an ERC-5564 announcement under `POINTER_SCHEME_ID`:
//! `ephemeralPubKey = suite_id || kem_ct` and `metadata = view_tag || sealed_body`, or, in
//! placement 1, `view_tag || u16be(len(sealed_body)) || sealed_body || C'`; its first byte is the
//! view tag as ERC-5564 specifies. A scanner learns the placement only from the body, so it tries
//! the placement 0 reading first and then the placement 1 reading, after one decapsulation, and
//! keeps the one whose body opens and names that placement.

use crate::scheme::{aead_open, aead_seal, h, Body, ON_SERVERS, PUBLIC};
use pqsap_wallet::kem::{bind, digest};
use pqsap_wallet::suites::by_id;
use pqsap_wallet::wallet::{MetaAddress, PayError, Receiver, Wallet};

#[derive(Clone, Debug, PartialEq)]
pub struct Pointer {
    pub suite: u8,
    pub kem_ct: Vec<u8>,
    pub tag: u8,
    pub sealed: Vec<u8>,
    /// `C'`, published with the pointer in placement 1.
    pub published: Option<Vec<u8>>,
}

/// An opened pointer: the body, and `C'` if it was published with it.
#[derive(Clone, Debug, PartialEq)]
pub struct Opened {
    pub body: Body,
    pub published: Option<Vec<u8>>,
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
    /// The announcement's `metadata`: `view_tag || sealed_body`, or in placement 1
    /// `view_tag || u16be(len(sealed_body)) || sealed_body || C'`.
    pub fn meta(&self) -> Vec<u8> {
        match &self.published {
            None => [&[self.tag][..], &self.sealed].concat(),
            Some(cp) => [&[self.tag][..], &(self.sealed.len() as u16).to_be_bytes(), &self.sealed, cp].concat(),
        }
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        [self.eph(), self.meta()].concat()
    }
    /// Parses an announcement's two fields: a suite this crate knows, a ciphertext of its length.
    /// Everything after the view tag is kept as `sealed` until the pointer is opened.
    pub fn from_announcement(eph: &[u8], meta: &[u8]) -> Option<Self> {
        let (&suite, ct) = eph.split_first()?;
        let (&tag, sealed) = meta.split_first()?;
        (by_id(suite)?.ct_len() == ct.len()).then(|| Self { suite, kem_ct: ct.to_vec(), tag, sealed: sealed.to_vec(), published: None })
    }
    /// Seals `body` to the receiver of `meta`, under the suite `wallet` chooses for it, with
    /// fresh randomness, publishing `C'` with it in placement 1. Returns the pointer and `ss`
    /// (for the record of the run only).
    pub fn seal(wallet: &Wallet, meta: &MetaAddress, body: &[u8], published: Option<&[u8]>) -> Result<(Self, [u8; 32]), PayError> {
        let (s, pk) = wallet.choose(meta).ok_or(PayError::NoAcceptableSuite)?;
        let (ss_kem, ct) = s.kem_encaps(pk, &rand::random()).ok_or(PayError::BadKey(s.id()))?;
        let ss = bind(s.id(), &digest(pk), &ct, &ss_kem);
        let tag = pointer_tag(&ss);
        let head = [&[s.id()][..], &ct].concat();
        let ad = [&head[..], &[tag]].concat();
        let sealed = aead_seal(&pointer_key(&ss), body, &ad);
        Ok((Self { suite: s.id(), kem_ct: ct, tag, sealed, published: published.map(|p| p.to_vec()) }, ss))
    }
    /// The receiver's scan of a pointer (Section 6): for each of its viewing keys under the
    /// pointer's suite, decapsulate, compare the view tag, then open the body under either
    /// reading of the bytes after the tag. A pointer that fails to open is skipped (`None`).
    pub fn open(&self, receiver: &Receiver) -> Option<Opened> {
        let s = by_id(self.suite)?;
        let ad = [&self.eph()[..], &[self.tag]].concat();
        // The bytes after the view tag, as announced.
        let rest = match &self.published {
            None => self.sealed.clone(),
            Some(_) => self.meta()[1..].to_vec(),
        };
        let mut readings: Vec<(&[u8], Option<&[u8]>)> = vec![(&rest, None)];
        if rest.len() >= 2 {
            let l = u16::from_be_bytes([rest[0], rest[1]]) as usize;
            if 2 + l <= rest.len() {
                readings.push((&rest[2..2 + l], Some(&rest[2 + l..])));
            }
        }
        receiver.keys.iter().filter(|k| k.id == self.suite).find_map(|k| {
            let ss = s.decaps_only(&k.sk, &self.kem_ct)?;
            if pointer_tag(&ss) != self.tag {
                return None;
            }
            readings.iter().find_map(|(sealed, published)| {
                let body = Body::decode(&aead_open(&pointer_key(&ss), sealed, &ad)?)?;
                let fits = match published {
                    None => body.placement == ON_SERVERS,
                    Some(cp) => body.placement == PUBLIC && cp.len() == body.cp_len as usize,
                };
                fits.then(|| Opened { body, published: published.map(|p| p.to_vec()) })
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scheme::HASHED;

    fn body(placement: u8) -> Body {
        Body { mode: HASHED, placement, t: 2, n: 3, cp_len: 40, epoch: 9, seed: [5; 32], hc: [6; 32], hashes: vec![[1; 32], [2; 32], [3; 32]] }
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
    fn seal_open_both_suites_both_placements() {
        let r = Receiver::from_seed(&[9; 32], &[0x01, 0x03]);
        let meta = r.meta_address();
        let mut w = Wallet::default();
        let cp = [7u8; 40];
        for (placement, published) in [(ON_SERVERS, None), (PUBLIC, Some(&cp[..]))] {
            let (p, _) = Pointer::seal(&w, &meta, &body(placement).encode(), published).unwrap();
            assert_eq!(p.suite, 0x01);
            let q = Pointer::from_announcement(&p.eph(), &p.meta()).unwrap();
            assert_eq!(q.open(&r), Some(Opened { body: body(placement), published: published.map(|x| x.to_vec()) }));
        }
        w.deny.insert(0x01);
        let (p, _) = Pointer::seal(&w, &meta, &body(ON_SERVERS).encode(), None).unwrap();
        assert_eq!(p.suite, 0x03);
        assert_eq!(p.open(&r).unwrap().body, body(ON_SERVERS));
        // Under another receiver, or tampered, it does not open.
        let other = Receiver::from_seed(&[8; 32], &[0x01, 0x03]);
        assert_eq!(p.open(&other), None);
        let mut q = p.clone();
        q.sealed[0] ^= 1;
        assert_eq!(q.open(&r), None);
        // A placement 1 body announced without C', or with a C' of the wrong length, does not open.
        let (p, _) = Pointer::seal(&w, &meta, &body(PUBLIC).encode(), Some(&cp[..39])).unwrap();
        assert_eq!(Pointer::from_announcement(&p.eph(), &p.meta()).unwrap().open(&r), None);
        let (p, _) = Pointer::seal(&w, &meta, &body(PUBLIC).encode(), None).unwrap();
        assert_eq!(p.open(&r), None);
    }
}
