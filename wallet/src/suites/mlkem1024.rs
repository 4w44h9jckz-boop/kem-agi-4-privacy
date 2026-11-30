//! Suite 0x03: ML-KEM-1024, from libcrux (formally verified).

use crate::kem::{expand, sub_seed, Bound, Kem, KemBytes};
use crate::suite::Named;
use libcrux_ml_kem::mlkem1024 as m;

pub struct MlKem1024;

impl Kem for MlKem1024 {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let mut r = [0u8; 64];
        expand(c, b"mlkem1024/keygen", &mut r);
        let kp = m::generate_key_pair(r);
        (kp.public_key().as_slice().to_vec(), kp.private_key().as_slice().to_vec())
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let pk = m::MlKem1024PublicKey::from(<[u8; 1568]>::try_from(&pk[..]).unwrap());
        let (ct, ss) = m::encapsulate(&pk, sub_seed(c, b"mlkem1024/encaps"));
        (ss, ct.as_slice().to_vec())
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        let sk = m::MlKem1024PrivateKey::from(<[u8; 3168]>::try_from(&sk[..]).unwrap());
        let ct = m::MlKem1024Ciphertext::from(<[u8; 1568]>::try_from(&ct[..]).unwrap());
        m::decapsulate(&sk, &ct)
    }
}

impl KemBytes for MlKem1024 {
    const CT_LEN: usize = 1568;
    const PK_LEN: usize = 1568;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        let pk = m::MlKem1024PublicKey::from(<[u8; 1568]>::try_from(b).ok()?);
        m::validate_public_key(&pk).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == 3168).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == 1568).then(|| b.to_vec())
    }
    fn ss_to_bytes(ss: &[u8; 32]) -> Vec<u8> {
        ss.to_vec()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

impl Named for MlKem1024 {
    const NAME: &'static str = "ML-KEM-1024";
}

pub type MlKem1024Suite = Bound<MlKem1024, 0x03>;

#[cfg(test)]
mod tests {
    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<super::MlKem1024>(10_000), 0);
    }
}
