//! Suite 0x01: X-Wing (X25519 and ML-KEM-768, draft-connolly-cfrg-xwing-kem-06),
//! from libcrux, whose ML-KEM is formally verified.

use crate::kem::{expand, sub_seed, Bound, Kem, KemBytes};
use crate::suite::Named;
use libcrux_traits::kem::arrayref::Kem as _;

const PK: usize = 1216;
const SK: usize = 2432; // expanded: ML-KEM-768 decapsulation key and X25519 secret
const CT: usize = 1120;

pub struct XWingKem;

impl Kem for XWingKem {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let (mut pk, mut sk) = ([0u8; PK], [0u8; SK]);
        libcrux_kem::XWing::keygen(&mut pk, &mut sk, &sub_seed(c, b"xwing/keygen")).expect("keygen");
        (pk.to_vec(), sk.to_vec())
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let mut rand = [0u8; 64];
        expand(c, b"xwing/encaps", &mut rand);
        let (mut ct, mut ss) = ([0u8; CT], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut ct, &mut ss, pk[..].try_into().unwrap(), &rand).expect("encaps");
        (ss, ct.to_vec())
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        let mut ss = [0u8; 32];
        // X25519 rejects a low-order point; the all-zero secret then fails the scan.
        let _ = libcrux_kem::XWing::decaps(&mut ss, ct[..].try_into().unwrap(), sk[..].try_into().unwrap());
        ss
    }
}

impl KemBytes for XWingKem {
    const CT_LEN: usize = CT;
    const PK_LEN: usize = PK;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        if b.len() != PK {
            return None;
        }
        let m = libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(<[u8; 1184]>::try_from(&b[..1184]).ok()?);
        libcrux_ml_kem::mlkem768::validate_public_key(&m).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == SK).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == CT).then(|| b.to_vec())
    }
    fn ss_to_bytes(ss: &[u8; 32]) -> Vec<u8> {
        ss.to_vec()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

impl Named for XWingKem {
    const NAME: &'static str = "X-Wing";
}

pub type XWing = Bound<XWingKem, 0x01>;

#[cfg(test)]
mod tests {
    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<super::XWingKem>(10_000), 0);
    }
}
