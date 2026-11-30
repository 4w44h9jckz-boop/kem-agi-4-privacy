//! Wallet state over the suite registry: a receiver's keys and its registry
//! entry (a meta address listing suites in preference order), a deny list, the
//! sender's fallback, and scanning. Nothing here names a suite.

use crate::spend::{scalar_from_seed, Address};
use crate::suite::{spend_pub, DynSuite, Envelope};
use crate::suites::{by_id, SUITES};
use k256::elliptic_curve::sec1::{FromEncodedPoint, ToEncodedPoint};
use k256::{AffinePoint, EncodedPoint, ProjectivePoint, Scalar};
use std::collections::BTreeSet;

/// The ERC-5564 / ERC-6538 scheme id this demonstration uses for agile
/// envelopes. Experimental and unassigned.
pub const SCHEME_ID: u64 = 0x5051_4147; // "PQAG"

/// The registry entry's format version.
pub const META_VERSION: u8 = 0x01;

/// A registry entry: the spend key and the viewing keys, in preference order.
#[derive(Clone, Debug, PartialEq)]
pub struct MetaAddress {
    pub spend: ProjectivePoint,
    pub suites: Vec<(u8, Vec<u8>)>,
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
    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() < 35 || b[0] != META_VERSION {
            return None;
        }
        let ep = EncodedPoint::from_bytes(&b[1..34]).ok()?;
        let spend: ProjectivePoint = Option::<AffinePoint>::from(AffinePoint::from_encoded_point(&ep))?.into();
        let n = b[34] as usize;
        let mut rest = &b[35..];
        let mut suites = Vec::with_capacity(n);
        for _ in 0..n {
            if rest.len() < 3 {
                return None;
            }
            let id = rest[0];
            let len = u16::from_be_bytes([rest[1], rest[2]]) as usize;
            rest = &rest[3..];
            if rest.len() < len {
                return None;
            }
            suites.push((id, rest[..len].to_vec()));
            rest = &rest[len..];
        }
        rest.is_empty().then_some(Self { spend, suites })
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
    /// Keys from a seed, one viewing key pair per listed suite.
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
    pub note: Vec<u8>,
    pub stealth_sk: Scalar,
    /// Found under a suite on the deny list: its privacy is gone, treat it as public.
    pub exposed: bool,
}

#[derive(Debug, PartialEq)]
pub enum PayError {
    /// No suite in the receiver's list is both known to this wallet and allowed.
    NoAcceptableSuite,
    BadKey(u8),
}

/// A wallet: a deny list, and optionally a receiver's keys.
#[derive(Clone, Default)]
pub struct Wallet {
    pub deny: BTreeSet<u8>,
    pub receiver: Option<Receiver>,
}

impl Wallet {
    pub fn suites(&self) -> &'static [&'static dyn DynSuite] {
        SUITES
    }
    /// The suite a sender uses for `meta`: the first in the receiver's order that
    /// this wallet knows and has not denied.
    pub fn choose<'m>(&self, meta: &'m MetaAddress) -> Option<(&'static dyn DynSuite, &'m [u8])> {
        meta.suites
            .iter()
            .filter(|(id, _)| !self.deny.contains(id))
            .find_map(|(id, pk)| by_id(*id).map(|s| (s, pk.as_slice())))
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
    /// Scans one announcement (`ephemeralPubKey`, `metadata`, stealth address).
    pub fn scan(&self, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<Payment> {
        let r = self.receiver.as_ref()?;
        let env = Envelope::from_announcement(SUITES, eph, meta)?;
        let s = by_id(env.suite)?;
        // Every key the receiver holds for this suite (newest first).
        let (keys, got) = r.keys.iter().filter(|k| k.id == env.suite).find_map(|k| s.scan(&k.sk, &r.spend_pub(), stealth, &env).map(|g| (k, g)))?;
        let stealth_sk = s.stealth_key(&keys.sk, &r.spend_sk, stealth, &env)?;
        let own = crate::spend::address_of(&(k256::ProjectivePoint::GENERATOR * stealth_sk));
        let kind = if own == *stealth { StealthKind::Key } else { StealthKind::FrameAccount };
        Some(Payment { suite: env.suite, kind, stealth: *stealth, note: got.note, stealth_sk, exposed: self.deny.contains(&env.suite) })
    }
    /// A canary for `suite` was claimed: deny it.
    pub fn on_canary_claimed(&mut self, suite: u8) {
        self.deny.insert(suite);
    }
}
