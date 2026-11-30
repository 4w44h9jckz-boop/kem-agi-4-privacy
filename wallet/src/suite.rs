//! Suites on bytes: an object-safe interface over the generic SAP, implemented once
//! for every bound KEM, and the envelope
//! `suite_id || kem_ciphertext || view_tag || sealed_note`.
//!
//! This is the byte-level counterpart of `Agile` / `Envelope` / `agileSend` in the
//! specification (section 5): a suite is an id, a KEM and the shared derivation;
//! `SuiteImpl` runs `sap::send` and `sap::scan` with that KEM, and nothing in this
//! file depends on which KEM it is.

use crate::kem::{correctness_failures, Bound, KemBytes};
use crate::sap::{self, Aead, Announcement, MetaAddress, SpendScheme};
use crate::spend::{note_key, Address, EthPub, Kdf, NoteAead, Secp256k1};
use k256::{ProjectivePoint, Scalar};

/// A KEM's display name.
pub trait Named {
    const NAME: &'static str;
}

/// A suite: a KEM bound to its id by the KDF.
pub trait SuiteDef: KemBytes<Ss = [u8; 32]> {
    const ID: u8;
    const NAME: &'static str;
    /// The specification's hypothesis on the suite's own KEM (before the KDF
    /// binding), on `n` random cases: the number of failures.
    fn kem_correctness_failures(n: usize) -> usize;
}

impl<K: KemBytes + Named, const ID: u8> SuiteDef for Bound<K, ID> {
    const ID: u8 = ID;
    const NAME: &'static str = K::NAME;
    fn kem_correctness_failures(n: usize) -> usize {
        random_failures::<K>(n)
    }
}

/// An envelope as it travels: in an ERC-5564 announcement, `suite || ct` is the
/// `ephemeralPubKey` and `tag || sealed` is the `metadata`, whose first byte is
/// the view tag as ERC-5564 specifies.
#[derive(Clone, Debug, PartialEq)]
pub struct Envelope {
    pub suite: u8,
    pub ct: Vec<u8>,
    pub tag: u8,
    pub sealed: Vec<u8>,
}

impl Envelope {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut v = self.ephemeral_pub_key();
        v.extend(self.metadata());
        v
    }
    pub fn ephemeral_pub_key(&self) -> Vec<u8> {
        let mut v = vec![self.suite];
        v.extend_from_slice(&self.ct);
        v
    }
    pub fn metadata(&self) -> Vec<u8> {
        let mut v = vec![self.tag];
        v.extend_from_slice(&self.sealed);
        v
    }
    /// Parses an announcement's two fields. The ciphertext must have the length
    /// of the suite its first byte names, among `suites`.
    pub fn from_announcement(suites: &[&dyn DynSuite], eph: &[u8], meta: &[u8]) -> Option<Self> {
        let (&suite, ct) = eph.split_first()?;
        let (&tag, sealed) = meta.split_first()?;
        let s = suites.iter().find(|s| s.id() == suite)?;
        if ct.len() != s.ct_len() {
            return None;
        }
        Some(Self { suite, ct: ct.to_vec(), tag, sealed: sealed.to_vec() })
    }
    /// The associated data the sealed note is bound to: the header and the
    /// stealth address.
    pub fn ad(&self, stealth: &Address) -> Vec<u8> {
        let mut v = self.ephemeral_pub_key();
        v.push(self.tag);
        v.extend_from_slice(stealth);
        v
    }
}

/// What a receiver learns from an envelope that is theirs.
#[derive(Clone, Debug)]
pub struct Received {
    pub tweak: Scalar,
    pub note: Vec<u8>,
}

/// A suite as the wallet sees it: bytes in, bytes out.
pub trait DynSuite: Sync {
    fn id(&self) -> u8;
    fn name(&self) -> &'static str;
    fn ct_len(&self) -> usize;
    /// A viewing key pair from a seed: (public key bytes, secret key bytes).
    fn keygen(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>);
    fn pk_valid(&self, pk: &[u8]) -> bool;
    /// `sap::send` to (`view_pk`, `spend`), sealing `note`: the stealth key's own
    /// address (`spend::frame_account_address` of it is the frame-account form)
    /// and the envelope.
    fn send(&self, view_pk: &[u8], spend: &ProjectivePoint, note: &[u8], seed: &[u8; 32]) -> Option<(Address, Envelope)>;
    /// `sap::scan` of an envelope announced with `stealth`, then the note opened.
    fn scan(&self, view_sk: &[u8], spend: &ProjectivePoint, stealth: &Address, env: &Envelope) -> Option<Received>;
    /// `sap::scan` alone (view tag and stealth address), without opening the note.
    fn scan_sap(&self, view_sk: &[u8], spend: &ProjectivePoint, stealth: &Address, env: &Envelope) -> bool;
    /// `sap::stealth_key`.
    fn stealth_key(&self, view_sk: &[u8], spend_sk: &Scalar, stealth: &Address, env: &Envelope) -> Option<Scalar>;
    /// The specification's one hypothesis, on the suite's KEM and `n` random
    /// cases: the number of cases where decapsulation did not return the
    /// encapsulated secret.
    fn correctness_failures(&self, n: usize) -> usize;
    /// Decapsulation alone, on bytes (for timing).
    fn decaps_only(&self, view_sk: &[u8], ct: &[u8]) -> Option<[u8; 32]>;
}

pub struct SuiteImpl<B>(core::marker::PhantomData<B>);

impl<B> SuiteImpl<B> {
    pub const NEW: Self = SuiteImpl(core::marker::PhantomData);
}

pub fn random_seed() -> [u8; 32] {
    rand::random()
}

/// `correctness_failures` with coins from random seeds.
pub fn random_failures<K: KemBytes>(n: usize) -> usize {
    correctness_failures::<K>(n, || K::coins_from_seed(&random_seed()))
}

impl<B: SuiteDef + Sync> DynSuite for SuiteImpl<B> {
    fn id(&self) -> u8 {
        B::ID
    }
    fn name(&self) -> &'static str {
        B::NAME
    }
    fn ct_len(&self) -> usize {
        B::CT_LEN
    }
    fn keygen(&self, seed: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let (pk, sk) = B::keygen(&B::coins_from_seed(seed));
        (B::pk_to_bytes(&pk), B::sk_to_bytes(&sk))
    }
    fn pk_valid(&self, pk: &[u8]) -> bool {
        B::pk_from_bytes(pk).is_some()
    }
    fn send(&self, view_pk: &[u8], spend: &ProjectivePoint, note: &[u8], seed: &[u8; 32]) -> Option<(Address, Envelope)> {
        let m: MetaAddress<B, Secp256k1> = MetaAddress { spend: EthPub::from_point(*spend), view: B::pk_from_bytes(view_pk)? };
        let (a, ss) = sap::send_with_secret::<B, Secp256k1, Kdf>(&m, &B::coins_from_seed(seed));
        let stealth = a.stealth.address;
        let mut env = Envelope { suite: B::ID, ct: B::ct_to_bytes(&a.ct), tag: a.tag, sealed: vec![] };
        env.sealed = NoteAead::enc(&note_key(&ss), &env.ad(&stealth), &note.to_vec());
        Some((stealth, env))
    }
    fn scan(&self, view_sk: &[u8], spend: &ProjectivePoint, stealth: &Address, env: &Envelope) -> Option<Received> {
        if env.suite != B::ID {
            return None;
        }
        let a: Announcement<B, Secp256k1> =
            Announcement { ct: B::ct_from_bytes(&env.ct)?, tag: env.tag, stealth: EthPub::from_address(*stealth) };
        let sk = B::sk_from_bytes(view_sk)?;
        let spend = EthPub::point_only(*spend);
        let ss = sap::scan_with_secret::<B, Secp256k1, Kdf>(&sk, &spend, &a)?;
        let tweak = <Kdf as sap::Derive<_, _>>::tweak(&ss);
        // The note is bound to the stealth key's own address, whichever of its
        // addresses was announced.
        let eoa = Secp256k1::tweak_pub(&spend, &tweak).address;
        let note = NoteAead::dec(&note_key(&ss), &env.ad(&eoa), &env.sealed)?;
        Some(Received { tweak, note })
    }
    fn scan_sap(&self, view_sk: &[u8], spend: &ProjectivePoint, stealth: &Address, env: &Envelope) -> bool {
        let (Some(ct), Some(sk)) = (B::ct_from_bytes(&env.ct), B::sk_from_bytes(view_sk)) else { return false };
        let a: Announcement<B, Secp256k1> = Announcement { ct, tag: env.tag, stealth: EthPub::from_address(*stealth) };
        sap::scan::<B, Secp256k1, Kdf>(&sk, &EthPub::point_only(*spend), &a)
    }
    fn stealth_key(&self, view_sk: &[u8], spend_sk: &Scalar, stealth: &Address, env: &Envelope) -> Option<Scalar> {
        let a: Announcement<B, Secp256k1> =
            Announcement { ct: B::ct_from_bytes(&env.ct)?, tag: env.tag, stealth: EthPub::from_address(*stealth) };
        let k = sap::stealth_key::<B, Secp256k1, Kdf>(&B::sk_from_bytes(view_sk)?, spend_sk, &a);
        // `spend_correct`: the key opens the stealth address (either kind).
        (EthPub::from_point(ProjectivePoint::GENERATOR * k) == EthPub::from_address(*stealth)).then_some(k)
    }
    fn correctness_failures(&self, n: usize) -> usize {
        B::kem_correctness_failures(n)
    }
    fn decaps_only(&self, view_sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
        Some(B::decaps(&B::sk_from_bytes(view_sk)?, &B::ct_from_bytes(ct)?))
    }
}

/// The spend public key of a spending secret key.
pub fn spend_pub(sk: &Scalar) -> ProjectivePoint {
    Secp256k1::public(sk).point.unwrap()
}
