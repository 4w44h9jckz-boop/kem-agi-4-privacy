//! The hidden-suite envelope of PLAN 10.3, built from the wallet crate's own pieces (its suites'
//! KEMs, the KDF binding, the derivations and the note AEAD) without changing the wallet.
//!
//! Today's envelope (erc/erc-agile-kem-suites.md, Section 6) is
//! `suite_id || ct || view_tag || sealed_note`. The hidden form drops `suite_id` and pads `ct`
//! to the longest ciphertext among the suites the wallet knows:
//!
//! ```text
//! field    = ct || pad          pad from the sender's seed, len(field) = longest ct (1,568 bytes)
//! envelope = field || view_tag || sealed_note
//! ss       = SHA3-256("pqsap/kdf/v1" || suite_id || SHA3-256(view_pk) || u32be(len(field)) || field || ss_kem)
//! ad       = suite_id || field || view_tag || bind
//! ```
//!
//! The suite id stays in `ss` and `ad`: both sides know it, though the envelope does not carry
//! it. The KDF binds the whole padded field, so a changed padding byte gives an unrelated `ss`,
//! as a changed ciphertext byte does today. With no padding (`field = ct`), `ss`, the view tag,
//! the stealth address and the sealed note are the wallet's own (tested below). The padded
//! length does not depend on the receiver's list, since a length that did would show the list.
//!
//! A scanner tries each viewing key it holds, in order: it decapsulates the prefix of the field
//! that is the key's suite's ciphertext, derives `ss` with that suite's id, compares the view
//! tag, then the stealth address, and opens the note.

use k256::{ProjectivePoint, Scalar};
use pqsap_wallet::kem::{bind, digest, expand, sub_seed};
use pqsap_wallet::sap::{Aead, Derive};
use pqsap_wallet::spend::{address_of, note_key, one_time_address, Address, Kdf, NoteAead};
use pqsap_wallet::suite::{spend_pub, DynSuite, Note};
use pqsap_wallet::suites::by_id;
use pqsap_wallet::wallet::Receiver;

/// The label under which the padding is expanded from the sender's seed.
pub const PAD_LABEL: &[u8] = b"hidden/pad";

/// The length every field is padded to: the longest ciphertext among `suites`.
pub fn pad_len(suites: &[&dyn DynSuite]) -> usize {
    suites.iter().map(|s| s.ct_len()).max().unwrap_or(0)
}

/// A hidden-form envelope. In an ERC-5564 announcement `field` is the `ephemeralPubKey` and
/// `view_tag || sealed` the `metadata`.
#[derive(Clone, Debug, PartialEq)]
pub struct Hidden {
    pub field: Vec<u8>,
    pub tag: u8,
    pub sealed: Vec<u8>,
}

impl Hidden {
    pub fn metadata(&self) -> Vec<u8> {
        let mut v = vec![self.tag];
        v.extend_from_slice(&self.sealed);
        v
    }
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = self.field.clone();
        v.extend(self.metadata());
        v
    }
}

/// `suite_id || field || view_tag || bind`.
pub fn ad(suite: u8, field: &[u8], tag: u8, bind: &Address) -> Vec<u8> {
    let mut v = Vec::with_capacity(field.len() + 22);
    v.push(suite);
    v.extend_from_slice(field);
    v.push(tag);
    v.extend_from_slice(bind);
    v
}

/// The view tag derived from `ss` (`spend::Kdf`).
pub fn tag_of(ss: &[u8; 32]) -> u8 {
    <Kdf as Derive<[u8; 32], Option<Scalar>>>::tag(ss)
}

/// `H(ss)`, or `None` where it fails its range check (`spend::Kdf`).
pub fn tweak_of(ss: &[u8; 32]) -> Option<Scalar> {
    <Kdf as Derive<[u8; 32], Option<Scalar>>>::tweak(ss)
}

/// Sender: pays `spend` under spending scheme `0x01` through suite `s` and its viewing key
/// `view_pk`, the field padded to `pad_to` bytes. As the wallet's `send_under`, a failed tweak
/// draws fresh randomness. `None` if the key fails the suite's check or the suite's ciphertext
/// is longer than `pad_to`.
pub fn send(s: &dyn DynSuite, view_pk: &[u8], spend: &ProjectivePoint, note: &[u8], seed: &[u8; 32], pad_to: usize) -> Option<(Address, Hidden)> {
    let pk_digest = digest(view_pk);
    let mut seed = *seed;
    for _ in 0..8 {
        let (ss_kem, mut field) = s.kem_encaps(view_pk, &seed)?;
        if field.len() > pad_to {
            return None;
        }
        let mut pad = vec![0u8; pad_to - field.len()];
        expand(&seed, PAD_LABEL, &mut pad);
        field.extend_from_slice(&pad);
        let ss = bind(s.id(), &pk_digest, &field, &ss_kem);
        let Some(t) = tweak_of(&ss) else {
            seed = sub_seed(&seed, b"redraw");
            continue;
        };
        let tag = tag_of(&ss);
        let stealth = address_of(&(*spend + ProjectivePoint::GENERATOR * t));
        let sealed = NoteAead::enc(&note_key(&ss), &ad(s.id(), &field, tag, &stealth), &note.to_vec());
        return Some((stealth, Hidden { field, tag, sealed }));
    }
    None
}

/// One viewing key a scanner holds.
pub struct ViewKey {
    pub suite: &'static dyn DynSuite,
    pub sk: Vec<u8>,
    pub pk_digest: [u8; 32],
}

/// A payment a scanner found.
#[derive(Clone, Debug, PartialEq)]
pub struct Found {
    pub suite: u8,
    pub spend: u8,
    pub note: Note,
    pub stealth_sk: Scalar,
}

/// A receiver's scanner: every viewing key it holds, in order, and its spending keys.
pub struct Scanner {
    pub keys: Vec<ViewKey>,
    pub spends: Vec<(u8, Scalar)>,
    pub pad_to: usize,
}

impl Scanner {
    /// The scanner of the wallet's `Receiver`: its viewing keys in the order it holds them.
    pub fn of(r: &Receiver, pad_to: usize) -> Self {
        let keys = r
            .keys
            .iter()
            .map(|k| ViewKey { suite: by_id(k.id).expect("a suite the wallet knows"), sk: k.sk().to_vec(), pk_digest: digest(&k.pk) })
            .collect();
        Self { keys, spends: r.spends.clone(), pad_to }
    }

    /// Scans a hidden-form announcement (`ephemeralPubKey`, `metadata`, stealth address).
    pub fn scan(&self, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<Found> {
        self.scan_observed(stealth, eph, meta, false, |_, _| ())
    }

    /// `scan`, calling `observe(key index, ss)` for each key tried. With `all`, it goes on to
    /// the remaining keys after a match, for `observe` only; the result is the first match.
    pub fn scan_observed(&self, stealth: &Address, eph: &[u8], meta: &[u8], all: bool, mut observe: impl FnMut(usize, &[u8; 32])) -> Option<Found> {
        if eph.len() != self.pad_to {
            return None;
        }
        let (&tag, sealed) = meta.split_first()?;
        // As the wallet's scan: one address per spending scheme, each with its key.
        let spends: Vec<(u8, ProjectivePoint)> = self.spends.iter().map(|(id, sk)| (*id, spend_pub(sk))).collect();
        let mut found = None;
        for (i, k) in self.keys.iter().enumerate() {
            let Some(ss_kem) = k.suite.kem_decaps(&k.sk, &eph[..k.suite.ct_len()]) else { continue };
            let ss = bind(k.suite.id(), &k.pk_digest, eph, &ss_kem);
            observe(i, &ss);
            if found.is_none() {
                found = self.open(k.suite.id(), &spends, &ss, stealth, eph, tag, sealed);
                if found.is_some() && !all {
                    break;
                }
            }
        }
        found
    }

    /// Today's envelope (`suite_id || ct`, `view_tag || sealed`) through the same code: only
    /// the keys of the suite the id names are tried, and the KDF and `ad` take `ct` as carried.
    /// A control for timing, against the wallet's own `Wallet::scan`.
    pub fn scan_visible(&self, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<Found> {
        let (&id, ct) = eph.split_first()?;
        let (&tag, sealed) = meta.split_first()?;
        let spends: Vec<(u8, ProjectivePoint)> = self.spends.iter().map(|(id, sk)| (*id, spend_pub(sk))).collect();
        for k in self.keys.iter().filter(|k| k.suite.id() == id) {
            if ct.len() != k.suite.ct_len() {
                return None;
            }
            let Some(ss_kem) = k.suite.kem_decaps(&k.sk, ct) else { continue };
            let ss = bind(id, &k.pk_digest, ct, &ss_kem);
            if let Some(f) = self.open(id, &spends, &ss, stealth, ct, tag, sealed) {
                return Some(f);
            }
        }
        None
    }

    /// From `ss`: the view tag, then each spending scheme's one-time address, the recipient's
    /// check of its key, and the note, which is reported invalid if it does not open.
    #[allow(clippy::too_many_arguments)]
    fn open(&self, suite: u8, spends: &[(u8, ProjectivePoint)], ss: &[u8; 32], stealth: &Address, field: &[u8], tag: u8, sealed: &[u8]) -> Option<Found> {
        if tag_of(ss) != tag {
            return None;
        }
        let t = tweak_of(ss)?;
        let tg = ProjectivePoint::GENERATOR * t;
        let i = spends.iter().position(|(id, p)| one_time_address(*id, &(*p + tg)) == Some(*stealth))?;
        let (spend, spend_sk) = self.spends[i];
        let stealth_sk = spend_sk + t;
        if one_time_address(spend, &(ProjectivePoint::GENERATOR * stealth_sk)) != Some(*stealth) {
            return None;
        }
        let eoa = address_of(&(spends[i].1 + tg));
        let note = if sealed.is_empty() {
            Note::Absent
        } else {
            match NoteAead::dec(&note_key(ss), &ad(suite, field, tag, &eoa), &sealed.to_vec()) {
                Some(n) => Note::Opened(n),
                None => Note::Invalid,
            }
        };
        Some(Found { suite, spend, note, stealth_sk })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use pqsap_wallet::spend::SPEND_EOA;
    use pqsap_wallet::suite::random_seed;
    use pqsap_wallet::suites::SUITES;
    use pqsap_wallet::wallet::Wallet;

    fn pk(r: &Receiver, id: u8) -> &[u8] {
        &r.keys.iter().find(|k| k.id == id).unwrap().pk
    }

    /// With no padding, the stealth address, ciphertext, view tag and sealed note are the
    /// wallet's `send_under`'s, byte for byte, on the same seed.
    #[test]
    fn no_padding_gives_the_wallets_envelope() {
        for s in SUITES {
            for _ in 0..50 {
                let r = Receiver::from_seed(&random_seed(), &[s.id()]);
                let (seed, note) = (random_seed(), random_seed().to_vec());
                let (st, env) = s.send_under(pk(&r, s.id()), SPEND_EOA, &r.spend_pub(), &note, &seed).unwrap();
                let (st2, h) = send(*s, pk(&r, s.id()), &r.spend_pub(), &note, &seed, s.ct_len()).unwrap();
                assert_eq!((st, env.ct, env.tag, env.sealed), (st2, h.field, h.tag, h.sealed));
            }
        }
    }

    /// Receivers listing one suite or both, in either order: each payment is found by its
    /// receiver alone, under its suite, with its note; the visible-id path agrees with the
    /// wallet's scan on today's envelopes.
    #[test]
    fn found_under_its_suite_and_by_no_one_else() {
        let pad = pad_len(SUITES);
        let lists: [&[u8]; 4] = [&[0x01, 0x03], &[0x03, 0x01], &[0x01], &[0x03]];
        let rs: Vec<Receiver> = lists.iter().map(|l| Receiver::from_seed(&random_seed(), l)).collect();
        let scanners: Vec<Scanner> = rs.iter().map(|r| Scanner::of(r, pad)).collect();
        for i in 0..40 {
            let owner = i % rs.len();
            let id = lists[owner][(i / rs.len()) % lists[owner].len()];
            let s = by_id(id).unwrap();
            let note = random_seed().to_vec();
            let (st, h) = send(s, pk(&rs[owner], id), &rs[owner].spend_pub(), &note, &random_seed(), pad).unwrap();
            assert_eq!(h.field.len(), pad);
            let (st2, env) = s.send_under(pk(&rs[owner], id), SPEND_EOA, &rs[owner].spend_pub(), &note, &random_seed()).unwrap();
            for (j, sc) in scanners.iter().enumerate() {
                let got = sc.scan(&st, &h.field, &h.metadata());
                let w = Wallet { receiver: Some(rs[j].clone()), ..Default::default() };
                let today = w.scan(&st2, &env.ephemeral_pub_key(), &env.metadata());
                let visible = sc.scan_visible(&st2, &env.ephemeral_pub_key(), &env.metadata());
                if j == owner {
                    let f = got.unwrap();
                    assert_eq!((f.suite, f.note), (id, Note::Opened(note.clone())));
                    let (t, v) = (today.unwrap(), visible.unwrap());
                    assert_eq!((v.suite, v.spend, v.note, v.stealth_sk), (t.suite, t.spend, t.note, t.stealth_sk));
                } else {
                    assert!(got.is_none() && today.is_none() && visible.is_none());
                }
            }
        }
    }

    /// A changed padding byte, or a changed ciphertext byte, gives an unrelated `ss`, so the
    /// envelope no longer scans.
    #[test]
    fn padding_is_bound() {
        let pad = pad_len(SUITES);
        let r = Receiver::from_seed(&random_seed(), &[0x01, 0x03]);
        let sc = Scanner::of(&r, pad);
        let s = by_id(0x01).unwrap();
        for i in 0..20 {
            let (st, h) = send(s, pk(&r, 0x01), &r.spend_pub(), b"note", &random_seed(), pad).unwrap();
            assert!(sc.scan(&st, &h.field, &h.metadata()).is_some());
            let mut f = h.field.clone();
            let at = if i % 2 == 0 { s.ct_len() + i * 17 % (pad - s.ct_len()) } else { i * 53 % s.ct_len() };
            f[at] ^= 1;
            assert!(sc.scan(&st, &f, &h.metadata()).is_none(), "byte {at}");
        }
    }
}
