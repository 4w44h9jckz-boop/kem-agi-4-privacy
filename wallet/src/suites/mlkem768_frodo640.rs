//! Suite 0x02: ML-KEM-768 (libcrux, formally verified) with FrodoKEM-640-AES
//! (liboqs 0.16.0, the salted variant of draft-longa-cfrg-frodokem), combined over both secrets and
//! both ciphertexts by the specification's `hybrid`.

use crate::kem::{sub_seed, Bound, Combiner, Hybrid, Kem, KemBytes};
use crate::oqs;
use crate::suite::Named;
use libcrux_ml_kem::mlkem768 as m;
use sha3::{Digest, Sha3_256};

pub struct MlKem768;

impl Kem for MlKem768 {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let mut r = [0u8; 64];
        crate::kem::expand(c, b"mlkem768/keygen", &mut r);
        let kp = m::generate_key_pair(r);
        (kp.public_key().as_slice().to_vec(), kp.private_key().as_slice().to_vec())
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let pk = m::MlKem768PublicKey::from(<[u8; 1184]>::try_from(&pk[..]).unwrap());
        let (ct, ss) = m::encapsulate(&pk, sub_seed(c, b"mlkem768/encaps"));
        (ss, ct.as_slice().to_vec())
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        let sk = m::MlKem768PrivateKey::from(<[u8; 2400]>::try_from(&sk[..]).unwrap());
        let ct = m::MlKem768Ciphertext::from(<[u8; 1088]>::try_from(&ct[..]).unwrap());
        m::decapsulate(&sk, &ct)
    }
}

impl KemBytes for MlKem768 {
    const CT_LEN: usize = 1088;
    const PK_LEN: usize = 1184;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        let pk = m::MlKem768PublicKey::from(<[u8; 1184]>::try_from(b).ok()?);
        m::validate_public_key(&pk).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == 2400).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == 1088).then(|| b.to_vec())
    }
    fn ss_to_bytes(ss: &[u8; 32]) -> Vec<u8> {
        ss.to_vec()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

pub struct Frodo640;

impl Kem for Frodo640 {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = Vec<u8>;
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        oqs::with_coins(c, b"frodo640/keygen", || oqs::frodo640().keypair())
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        oqs::with_coins(c, b"frodo640/encaps", || oqs::frodo640().encaps(pk))
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> Vec<u8> {
        oqs::frodo640().decaps(sk, ct)
    }
}

impl KemBytes for Frodo640 {
    const CT_LEN: usize = oqs::FRODO640_CT;
    const PK_LEN: usize = oqs::FRODO640_PK;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == oqs::frodo640().pk_len()).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == oqs::frodo640().sk_len()).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == oqs::frodo640().ct_len()).then(|| b.to_vec())
    }
    fn ss_to_bytes(ss: &Vec<u8>) -> Vec<u8> {
        ss.clone()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

/// SHA3-256 over a label, both secrets and both ciphertexts.
pub struct Comb;

impl Combiner<MlKem768, Frodo640> for Comb {
    type Out = [u8; 32];
    fn combine(ss1: &[u8; 32], ss2: &Vec<u8>, ct1: &Vec<u8>, ct2: &Vec<u8>) -> [u8; 32] {
        let mut h = Sha3_256::new();
        h.update(b"pqsap/mlkem768+frodo640/v1");
        h.update(ss1);
        h.update(ss2);
        h.update(ct1);
        h.update(ct2);
        h.finalize().into()
    }
}

pub type MlKem768Frodo640Kem = Hybrid<MlKem768, Frodo640, Comb>;

impl Named for MlKem768Frodo640Kem {
    const NAME: &'static str = "ML-KEM-768 + FrodoKEM-640";
}

/// No prepared form here: the receiver decapsulates with `decaps`.
impl crate::kem::Prepare for MlKem768Frodo640Kem {
    type Prepared = core::convert::Infallible;
    fn prepare(_: &<Self as Kem>::Sk) -> Option<Self::Prepared> {
        None
    }
    fn decaps_prepared(key: &Self::Prepared, _: &<Self as Kem>::Ct) -> [u8; 32] {
        match *key {}
    }
}

pub type MlKem768Frodo640 = Bound<MlKem768Frodo640Kem, 0x02>;

#[cfg(test)]
mod tests {
    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<super::MlKem768Frodo640Kem>(10_000), 0);
    }
}
