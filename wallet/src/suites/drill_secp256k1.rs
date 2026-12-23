//! Suite 0xf3, for the KEM swap drill only (feature `drill`): a Diffie-Hellman KEM
//! over secp256k1, chosen because it is breakable in a way that leaves the ERC's
//! suites standing (a quantum computer breaks it; X-Wing's ML-KEM half is there for
//! exactly that). The suites draft keeps 0xf0-0xfe for experiments that MUST NOT
//! appear on public networks; this one runs on a local devnode.
//!
//! keygen: sk from the coins, pk = sk·G. encaps: e from the coins, ct = e·G,
//! ss_kem = SHA3-256(label || e·pk), all points SEC1-compressed (33 bytes). The suite
//! binding (`Bound`) adds the suite id, the key's digest and the ciphertext.

use crate::kem::{sub_seed, Bound, Kem, KemBytes};
use crate::spend::scalar_from_seed;
use crate::suite::Named;
use k256::elliptic_curve::sec1::ToEncodedPoint;
use k256::elliptic_curve::PrimeField;
use k256::{ProjectivePoint, PublicKey, Scalar};
use sha3::{Digest, Sha3_256};

/// The suite id: unused in the experimental range (0xf1 and 0xf2 are Railgun's).
pub const DRILL_SUITE: u8 = 0xf3;

const LEN: usize = 33;
const LABEL: &[u8] = b"pqsap/drill/secp256k1-dhkem";

pub struct Secp256k1DhKem;

fn enc(p: &ProjectivePoint) -> Vec<u8> {
    p.to_affine().to_encoded_point(true).as_bytes().to_vec()
}

fn point(b: &[u8]) -> Option<ProjectivePoint> {
    // Compressed only; `PublicKey` rejects the identity and points off the curve.
    (b.len() == LEN).then(|| PublicKey::from_sec1_bytes(b).ok().map(|p| p.to_projective())).flatten()
}

fn shared(p: &ProjectivePoint) -> [u8; 32] {
    let mut h = Sha3_256::new();
    h.update(LABEL);
    h.update(enc(p));
    h.finalize().into()
}

impl Kem for Secp256k1DhKem {
    type Pk = ProjectivePoint;
    type Sk = Scalar;
    type Ct = ProjectivePoint;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (ProjectivePoint, Scalar) {
        let sk = scalar_from_seed(&sub_seed(c, b"drill-secp256k1/keygen"));
        (ProjectivePoint::GENERATOR * sk, sk)
    }
    fn encaps(pk: &ProjectivePoint, c: &[u8; 32]) -> ([u8; 32], ProjectivePoint) {
        let e = scalar_from_seed(&sub_seed(c, b"drill-secp256k1/encaps"));
        (shared(&(*pk * e)), ProjectivePoint::GENERATOR * e)
    }
    fn decaps(sk: &Scalar, ct: &ProjectivePoint) -> [u8; 32] {
        shared(&(*ct * sk))
    }
}

impl KemBytes for Secp256k1DhKem {
    const CT_LEN: usize = LEN;
    const PK_LEN: usize = LEN;
    fn pk_to_bytes(pk: &ProjectivePoint) -> Vec<u8> {
        enc(pk)
    }
    fn pk_from_bytes(b: &[u8]) -> Option<ProjectivePoint> {
        point(b)
    }
    fn sk_to_bytes(sk: &Scalar) -> Vec<u8> {
        sk.to_bytes().to_vec()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Scalar> {
        let b: [u8; 32] = b.try_into().ok()?;
        let s: Option<Scalar> = Scalar::from_repr(b.into()).into();
        s.filter(|s| *s != Scalar::ZERO)
    }
    fn ct_to_bytes(ct: &ProjectivePoint) -> Vec<u8> {
        enc(ct)
    }
    fn ct_from_bytes(b: &[u8]) -> Option<ProjectivePoint> {
        point(b)
    }
    fn ss_to_bytes(ss: &[u8; 32]) -> Vec<u8> {
        ss.to_vec()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

impl Named for Secp256k1DhKem {
    const NAME: &'static str = "secp256k1 DH-KEM (drill, local chains only)";
}

/// No prepared form here: the receiver decapsulates with `decaps`.
impl crate::kem::Prepare for Secp256k1DhKem {
    type Prepared = core::convert::Infallible;
    fn prepare(_: &<Self as Kem>::Sk) -> Option<Self::Prepared> {
        None
    }
    fn decaps_prepared(key: &Self::Prepared, _: &<Self as Kem>::Ct) -> [u8; 32] {
        match *key {}
    }
}

pub type DrillSuite = Bound<Secp256k1DhKem, DRILL_SUITE>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<Secp256k1DhKem>(10_000), 0);
    }

    #[test]
    fn keys_and_ciphertexts_are_compressed_points() {
        let (pk, _) = Secp256k1DhKem::keygen(&[7; 32]);
        let b = Secp256k1DhKem::pk_to_bytes(&pk);
        assert_eq!(b.len(), LEN);
        assert!(Secp256k1DhKem::pk_from_bytes(&b).is_some());
        assert!(Secp256k1DhKem::pk_from_bytes(&b[..32]).is_none());
        assert!(Secp256k1DhKem::pk_from_bytes(&[0u8; LEN]).is_none());
        let uncompressed = pk.to_affine().to_encoded_point(false);
        assert!(Secp256k1DhKem::pk_from_bytes(uncompressed.as_bytes()).is_none());
    }
}
