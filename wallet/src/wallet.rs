//! Wallet state over the suite registry, following erc/erc-agile-kem-suites.md: a
//! receiver's keys and its registry entry (a meta address listing suites in
//! preference order, section 4), the sender's choice and its cached entries
//! (section 5), scanning (section 7), and deny lists, canaries and flagged
//! implementations (sections 8 and 9). Nothing here names a suite.

use crate::spend::{address_of, scalar_from_seed, Address, EthPub};
use crate::suite::{spend_pub, DynSuite, Envelope, Note};
use crate::suites::{by_id, SUITES};
use k256::elliptic_curve::sec1::{FromEncodedPoint, ToEncodedPoint};
use k256::{AffinePoint, EncodedPoint, ProjectivePoint, Scalar};
use std::collections::{BTreeMap, BTreeSet};

/// The ERC-5564 / ERC-6538 scheme id this demonstration uses for agile
/// envelopes. Experimental and unassigned.
pub const SCHEME_ID: u64 = 0x5051_4147; // "PQAG"

/// The registry entry's format version.
pub const META_VERSION: u8 = 0x01;

/// Suite ids no meta-address may list (ERC section 2).
pub const RESERVED_SUITES: [u8; 2] = [0x00, 0xff];

/// A registry entry: the spend key and the viewing keys, in preference order.
#[derive(Clone, Debug, PartialEq)]
pub struct MetaAddress {
    pub spend: ProjectivePoint,
    pub suites: Vec<(u8, Vec<u8>)>,
}

/// Why a meta-address does not decode (ERC section 4, and the errors of section 7.1).
#[derive(Clone, Debug, PartialEq)]
pub enum MetaError {
    /// An empty entry: the receiver is not registered (or left the scheme).
    Empty,
    Version(u8),
    Truncated,
    SpendKey,
    NoEntries,
    Reserved(u8),
    Duplicate(u8),
    /// A suite this decoder knows, with a `view_pk` of another length.
    KeyLength { suite: u8, got: usize, want: usize },
    Trailing(usize),
}

/// A decoded meta-address and the suite ids it skipped because this decoder does
/// not know them.
#[derive(Clone, Debug, PartialEq)]
pub struct Decoded {
    pub meta: MetaAddress,
    pub skipped: Vec<u8>,
}

impl MetaAddress {
    /// `0x01 || spend (33, compressed) || n (1) || n x (id (1) || len (2) || pk)`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = vec![META_VERSION];
        v.extend_from_slice(self.spend.to_affine().to_encoded_point(true).as_bytes());
        v.push(self.suites.len() as u8);
        for (id, pk) in &self.suites {
            v.push(*id);
            v.extend_from_slice(&(pk.len() as u16).to_be_bytes());
            v.extend_from_slice(pk);
        }
        v
    }

    /// Decodes as ERC section 4 requires: the version, a valid compressed spending
    /// key, at least one entry, distinct and unreserved suite ids, the table's
    /// `view_pk` length for every known suite, no trailing bytes. An entry whose
    /// suite this decoder does not know is skipped, not an error.
    pub fn decode(b: &[u8]) -> Result<Decoded, MetaError> {
        let (&version, _) = b.split_first().ok_or(MetaError::Empty)?;
        if version != META_VERSION {
            return Err(MetaError::Version(version));
        }
        if b.len() < 35 {
            return Err(MetaError::Truncated);
        }
        if b[1] != 0x02 && b[1] != 0x03 {
            return Err(MetaError::SpendKey);
        }
        let ep = EncodedPoint::from_bytes(&b[1..34]).map_err(|_| MetaError::SpendKey)?;
        let spend: ProjectivePoint = Option::<AffinePoint>::from(AffinePoint::from_encoded_point(&ep)).ok_or(MetaError::SpendKey)?.into();
        let count = b[34] as usize;
        if count == 0 {
            return Err(MetaError::NoEntries);
        }
        let mut rest = &b[35..];
        let (mut suites, mut skipped, mut seen) = (Vec::new(), Vec::new(), BTreeSet::new());
        for _ in 0..count {
            if rest.len() < 3 {
                return Err(MetaError::Truncated);
            }
            let id = rest[0];
            let len = u16::from_be_bytes([rest[1], rest[2]]) as usize;
            rest = &rest[3..];
            if rest.len() < len {
                return Err(MetaError::Truncated);
            }
            if RESERVED_SUITES.contains(&id) {
                return Err(MetaError::Reserved(id));
            }
            if !seen.insert(id) {
                return Err(MetaError::Duplicate(id));
            }
            match by_id(id) {
                Some(s) if len != s.pk_len() => return Err(MetaError::KeyLength { suite: id, got: len, want: s.pk_len() }),
                Some(_) => suites.push((id, rest[..len].to_vec())),
                None => skipped.push(id),
            }
            rest = &rest[len..];
        }
        if !rest.is_empty() {
            return Err(MetaError::Trailing(rest.len()));
        }
        Ok(Decoded { meta: MetaAddress { spend, suites }, skipped })
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        Self::decode(b).ok().map(|d| d.meta)
    }

}

/// A viewing key pair for one suite.
#[derive(Clone)]
pub struct SuiteKeys {
    pub id: u8,
    pub pk: Vec<u8>,
    pub sk: Vec<u8>,
}

/// A receiver: the spending key, every viewing key it has held (kept for
/// scanning old payments; for a suite with several, the first is the newest and
/// the one advertised), and the suites it advertises, in order.
#[derive(Clone)]
pub struct Receiver {
    pub spend_sk: Scalar,
    pub keys: Vec<SuiteKeys>,
    pub advertised: Vec<u8>,
}

impl Receiver {
    /// Keys from a seed, one viewing key pair per listed suite, each from its own
    /// pseudorandom output, independent of the spending key (ERC section 4).
    pub fn from_seed(seed: &[u8; 32], suite_ids: &[u8]) -> Self {
        let spend_sk = scalar_from_seed(&crate::kem::sub_seed(seed, b"wallet/spend"));
        let keys = suite_ids
            .iter()
            .map(|&id| {
                let s = by_id(id).expect("known suite");
                let (pk, sk) = s.keygen(&crate::kem::sub_seed(seed, &[b"wallet/view/".as_slice(), &[id]].concat()));
                SuiteKeys { id, pk, sk }
            })
            .collect();
        Self { spend_sk, keys, advertised: suite_ids.to_vec() }
    }
    pub fn spend_pub(&self) -> ProjectivePoint {
        spend_pub(&self.spend_sk)
    }
    pub fn meta_address(&self) -> MetaAddress {
        let suites = self
            .advertised
            .iter()
            .map(|id| (*id, self.keys.iter().find(|k| k.id == *id).unwrap().pk.clone()))
            .collect();
        MetaAddress { spend: self.spend_pub(), suites }
    }
    /// Stops advertising a suite. Its secret key is kept, so old payments are
    /// still found.
    pub fn retire(&mut self, id: u8) {
        self.advertised.retain(|x| *x != id);
    }
}

/// Which account a stealth key receives at.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum StealthKind {
    /// The address of the stealth key itself (ERC-5564 scheme 1).
    Key,
    /// The EIP-8141 frame account whose initial signer is the stealth key.
    FrameAccount,
}

/// A payment the receiver found.
#[derive(Clone, Debug)]
pub struct Payment {
    pub suite: u8,
    pub kind: StealthKind,
    pub stealth: Address,
    /// The sealed note: opened, absent, or invalid (the payment is reported anyway).
    pub note: Note,
    pub stealth_sk: Scalar,
    /// Found under a suite on the deny list: its privacy is gone, treat it as public.
    pub exposed: bool,
}

#[derive(Debug, PartialEq)]
pub enum PayError {
    /// No suite in the receiver's list is known to this wallet, allowed, and has a
    /// key that passes its checks.
    NoAcceptableSuite,
    BadKey(u8),
}

/// What a sender did with a registry entry it read (ERC section 5).
#[derive(Debug, PartialEq)]
pub enum EntryUpdate {
    Accepted,
    /// The registry shows the entry the sender trusts.
    Unchanged,
    /// After a signature-break notice, the registry shows a change the sender cannot
    /// authenticate (a removal, a reordering or a new key alike): the sender keeps the
    /// entry it trusted and pauses payments to this receiver.
    Paused(&'static str),
}

/// A wallet's state as sender, receiver and watcher.
#[derive(Clone, Default)]
pub struct Wallet {
    /// Suites this wallet will not encapsulate to (section 8).
    pub deny: BTreeSet<u8>,
    pub receiver: Option<Receiver>,
    /// Per suite, the canary posters this wallet trusts not to have all kept their
    /// secrets; the suite is denied once every one of them has a claimed canary.
    pub canary_posters: BTreeMap<u8, BTreeSet<Address>>,
    /// Claimed canaries seen, by suite and poster.
    pub canary_claims: BTreeMap<u8, BTreeSet<Address>>,
    /// Suites whose implementation is in doubt (section 9): not decapsulated.
    pub flagged: BTreeSet<u8>,
    /// Announcements under flagged suites, kept for a fixed implementation.
    pub deferred: Vec<(Address, Vec<u8>, Vec<u8>)>,
    /// Registry entries as last trusted, by registrant (section 5).
    pub cached_entries: BTreeMap<Address, Vec<u8>>,
    /// Receivers whose payments are paused: the registry shows a change to their entry
    /// that the sender cannot authenticate (section 5).
    pub paused: BTreeSet<Address>,
    /// Set on a trusted notice that ECDSA, which authorizes ordinary entries, is broken.
    pub ecdsa_broken: bool,
    /// Registrants whose authorization the wallet knows survives that break.
    pub authorization_survives: BTreeSet<Address>,
}

impl Wallet {
    pub fn suites(&self) -> &'static [&'static dyn DynSuite] {
        SUITES
    }

    /// The suite a sender uses for `meta`: the first in the receiver's order that
    /// this wallet knows, has not denied, and whose key passes the suite's checks.
    pub fn choose<'m>(&self, meta: &'m MetaAddress) -> Option<(&'static dyn DynSuite, &'m [u8])> {
        meta.suites
            .iter()
            .filter(|(id, _)| !self.deny.contains(id))
            .find_map(|(id, pk)| by_id(*id).filter(|s| s.pk_valid(pk)).map(|s| (s, pk.as_slice())))
    }

    /// Pays `meta`: the stealth address and the envelope to announce.
    pub fn pay(&self, meta: &MetaAddress, note: &[u8]) -> Result<(Address, Envelope), PayError> {
        self.pay_to(meta, note, StealthKind::Key)
    }

    /// Pays `meta` at a stealth address of the given kind.
    pub fn pay_to(&self, meta: &MetaAddress, note: &[u8], kind: StealthKind) -> Result<(Address, Envelope), PayError> {
        let (s, pk) = self.choose(meta).ok_or(PayError::NoAcceptableSuite)?;
        let (addr, env) = s.send(pk, &meta.spend, note, &rand::random()).ok_or(PayError::BadKey(s.id()))?;
        Ok((if kind == StealthKind::FrameAccount { crate::spend::frame_account_address(&addr) } else { addr }, env))
    }

    /// Takes a registry entry read for `registrant`, under the rules of section 5,
    /// and returns what the wallet did with it. After a signature-break notice, any
    /// change the wallet cannot authenticate pauses payments to the receiver,
    /// removals included, since a forged removal can single one receiver out by the
    /// suite it forces; the trusted entry is kept.
    pub fn update_entry(&mut self, registrant: &Address, fresh: &[u8]) -> EntryUpdate {
        let trusted = self.cached_entries.get(registrant);
        if trusted.map(|c| c.as_slice()) == Some(fresh) {
            self.paused.remove(registrant);
            return EntryUpdate::Unchanged;
        }
        if self.ecdsa_broken && !self.authorization_survives.contains(registrant) {
            self.paused.insert(*registrant);
            return EntryUpdate::Paused(if trusted.is_none() {
                "no entry was trusted before the signature-break notice"
            } else {
                "the registry shows a change that cannot be authenticated after the signature-break notice"
            });
        }
        self.paused.remove(registrant);
        self.cached_entries.insert(*registrant, fresh.to_vec());
        EntryUpdate::Accepted
    }

    /// The entry the wallet pays `registrant` under: the trusted one, if it decodes
    /// and payments to this receiver are not paused.
    pub fn entry(&self, registrant: &Address) -> Option<MetaAddress> {
        if self.paused.contains(registrant) {
            return None;
        }
        self.cached_entries.get(registrant).and_then(|b| MetaAddress::from_bytes(b))
    }

    /// Scans one announcement (`ephemeralPubKey`, `metadata`, stealth address). A
    /// suite whose implementation is flagged is not decapsulated.
    pub fn scan(&self, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<Payment> {
        let r = self.receiver.as_ref()?;
        let env = Envelope::from_announcement(SUITES, eph, meta)?;
        if self.flagged.contains(&env.suite) {
            return None;
        }
        let s = by_id(env.suite)?;
        // Every key the receiver holds for this suite (newest first).
        let got = r.keys.iter().filter(|k| k.id == env.suite).find_map(|k| s.scan(&k.sk, &r.spend_pub(), stealth, &env))?;
        // The recipient's key, checked against the matched address (section 7).
        let stealth_sk = r.spend_sk + got.tweak;
        if EthPub::from_point(ProjectivePoint::GENERATOR * stealth_sk) != EthPub::from_address(*stealth) {
            return None;
        }
        let kind = if address_of(&(ProjectivePoint::GENERATOR * stealth_sk)) == *stealth { StealthKind::Key } else { StealthKind::FrameAccount };
        Some(Payment { suite: env.suite, kind, stealth: *stealth, note: got.note, stealth_sk, exposed: self.deny.contains(&env.suite) })
    }

    /// `scan`, keeping announcements under flagged suites for later instead of
    /// decapsulating them (section 9).
    pub fn scan_or_keep(&mut self, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<Payment> {
        if eph.first().is_some_and(|id| self.flagged.contains(id)) {
            self.deferred.push((*stealth, eph.to_vec(), meta.to_vec()));
            return None;
        }
        self.scan(stealth, eph, meta)
    }

    /// An implementation of `suite` is in doubt: deny the suite and stop
    /// decapsulating it (section 9).
    pub fn flag_implementation(&mut self, suite: u8) {
        self.flagged.insert(suite);
        self.deny.insert(suite);
    }

    /// A fixed implementation of `suite` ships: scan what was kept for it.
    pub fn implementation_fixed(&mut self, suite: u8) -> Vec<Payment> {
        self.flagged.remove(&suite);
        let (now, keep): (Vec<_>, Vec<_>) = std::mem::take(&mut self.deferred).into_iter().partition(|(_, eph, _)| eph.first() == Some(&suite));
        self.deferred = keep;
        now.iter().filter_map(|(st, eph, meta)| self.scan(st, eph, meta)).collect()
    }

    /// Records a claimed canary of `poster` for `suite`. The suite is denied once
    /// every poster the wallet trusts for it has a claimed canary (section 8). A
    /// claim changes nothing but the deny list. Returns whether this claim denied it.
    pub fn observe_canary_claim(&mut self, suite: u8, poster: &Address) -> bool {
        self.canary_claims.entry(suite).or_default().insert(*poster);
        let Some(trusted) = self.canary_posters.get(&suite).filter(|t| !t.is_empty()) else { return false };
        let all = trusted.is_subset(&self.canary_claims[&suite]);
        all && self.deny.insert(suite)
    }
}
