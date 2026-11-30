//! The real instances of the SAP's spend scheme and derivation.
//!
//! * `Secp256k1`: ERC-5564 scheme 1's spending keys, `P_stealth = P_spend + t*G`,
//!   `p_stealth = p_spend + t`. ERC-5564 announces the stealth *address*, not the
//!   point, so a public key here is compared by its Ethereum address.
//! * `Kdf`: the tweak, the view tag and the note key, each derived apart from the
//!   bound shared secret, so the view tag says nothing about the tweak.

use crate::sap::{Aead, Derive, SpendScheme};
use chacha20poly1305::aead::{Aead as _, KeyInit, Payload};
use chacha20poly1305::ChaCha20Poly1305;
use k256::elliptic_curve::ops::Reduce;
use k256::elliptic_curve::sec1::ToEncodedPoint;
use k256::{ProjectivePoint, Scalar, U256};
use sha3::{Digest, Keccak256, Sha3_256};

pub type Address = [u8; 20];

/// The Ethereum address of a secp256k1 point.
pub fn address_of(p: &ProjectivePoint) -> Address {
    let enc = p.to_affine().to_encoded_point(false);
    let h = Keccak256::digest(&enc.as_bytes()[1..]);
    h[12..].try_into().unwrap()
}

/// A spend public key: a point, or only its address (as an announcement carries
/// it). Two keys are equal when their addresses are.
#[derive(Clone, Debug)]
pub struct EthPub {
    pub point: Option<ProjectivePoint>,
    pub address: Address,
}

impl EthPub {
    pub fn from_point(p: ProjectivePoint) -> Self {
        Self { address: address_of(&p), point: Some(p) }
    }
    pub fn from_address(a: Address) -> Self {
        Self { point: None, address: a }
    }
}

impl PartialEq for EthPub {
    fn eq(&self, o: &Self) -> bool {
        self.address == o.address
    }
}

pub struct Secp256k1;

impl SpendScheme for Secp256k1 {
    type Pub = EthPub;
    type Priv = Scalar;
    type Tweak = Scalar;
    fn public(k: &Scalar) -> EthPub {
        EthPub::from_point(ProjectivePoint::GENERATOR * k)
    }
    fn tweak_pub(p: &EthPub, t: &Scalar) -> EthPub {
        let point = p.point.expect("a spending key is a point; only stealth keys arrive as addresses");
        EthPub::from_point(point + ProjectivePoint::GENERATOR * t)
    }
    fn tweak_priv(k: &Scalar, t: &Scalar) -> Scalar {
        k + t
    }
}

pub const TWEAK_LABEL: &[u8] = b"pqsap/tweak/v1";
pub const TAG_LABEL: &[u8] = b"pqsap/tag/v1";
pub const NOTE_LABEL: &[u8] = b"pqsap/note/v1";

fn h(label: &[u8], ss: &[u8; 32]) -> [u8; 32] {
    let mut d = Sha3_256::new();
    d.update(label);
    d.update(ss);
    d.finalize().into()
}

/// The derivation from a bound shared secret.
pub struct Kdf;

impl Derive<[u8; 32], Scalar> for Kdf {
    fn tweak(ss: &[u8; 32]) -> Scalar {
        <Scalar as Reduce<U256>>::reduce_bytes(&h(TWEAK_LABEL, ss).into())
    }
    fn tag(ss: &[u8; 32]) -> u8 {
        h(TAG_LABEL, ss)[0]
    }
}

/// The key a note is sealed under.
pub fn note_key(ss: &[u8; 32]) -> [u8; 32] {
    h(NOTE_LABEL, ss)
}

/// ChaCha20-Poly1305 under a key used once (so a fixed nonce), with associated data.
pub struct NoteAead;

impl Aead<[u8; 32]> for NoteAead {
    type Pt = Vec<u8>;
    type Ct = Vec<u8>;
    fn enc(k: &[u8; 32], ad: &[u8], m: &Vec<u8>) -> Vec<u8> {
        let c = ChaCha20Poly1305::new(k.into());
        c.encrypt(&[0u8; 12].into(), Payload { msg: m, aad: ad }).expect("encryption")
    }
    fn dec(k: &[u8; 32], ad: &[u8], c: &Vec<u8>) -> Option<Vec<u8>> {
        let a = ChaCha20Poly1305::new(k.into());
        a.decrypt(&[0u8; 12].into(), Payload { msg: c, aad: ad }).ok()
    }
}

/// A uniformly random nonzero scalar from 32 random bytes (rejecting zero).
pub fn scalar_from_seed(seed: &[u8; 32]) -> Scalar {
    let s = <Scalar as Reduce<U256>>::reduce_bytes(&(*seed).into());
    assert!(s != Scalar::ZERO);
    s
}
