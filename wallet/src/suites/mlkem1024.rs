//! Suite 0x03: ML-KEM-1024, from SymCrypt's Rust code, which SymCrypt proves in Lean against
//! FIPS 203 (see symcrypt.rs).

use crate::kem::{expand, sub_seed, Bound, Kem, KemBytes};
use crate::suite::Named;
use crate::suites::symcrypt::{self as sc, Set};

const SET: Set = Set::MlKem1024;

pub struct MlKem1024;

impl Kem for MlKem1024 {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let mut d_z = [0u8; 64];
        expand(c, b"mlkem1024/keygen", &mut d_z);
        sc::keygen(SET, &d_z)
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let (ct, ss) = sc::encaps(SET, pk, &sub_seed(c, b"mlkem1024/encaps")).expect("a checked encapsulation key");
        (ss, ct)
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        sc::decaps(SET, sk, ct).expect("a checked decapsulation key and a ciphertext of the right length")
    }
}

impl KemBytes for MlKem1024 {
    const CT_LEN: usize = SET.ct_len();
    const PK_LEN: usize = SET.ek_len();
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        sc::ek_valid(SET, b).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        sc::dk_valid(SET, b).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == SET.ct_len()).then(|| b.to_vec())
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
    use super::*;

    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<super::MlKem1024>(10_000), 0);
    }

    /// The same keys, ciphertexts and secrets as libcrux's ML-KEM-1024, which the suite used
    /// before, on 200 seeds.
    #[test]
    fn agrees_with_libcrux() {
        use libcrux_ml_kem::mlkem1024 as m;
        for i in 0..200u32 {
            let mut seed = [0u8; 32];
            seed[..4].copy_from_slice(&i.to_le_bytes());
            let mut d_z = [0u8; 64];
            expand(&seed, b"mlkem1024/keygen", &mut d_z);
            let kp = m::generate_key_pair(d_z);
            let (pk, sk) = MlKem1024::keygen(&seed);
            assert_eq!(pk, kp.public_key().as_slice());
            assert_eq!(sk, kp.private_key().as_slice());
            let (ss, ct) = MlKem1024::encaps(&pk, &seed);
            let (lct, lss) = m::encapsulate(kp.public_key(), sub_seed(&seed, b"mlkem1024/encaps"));
            assert_eq!(ct, lct.as_slice());
            assert_eq!(ss, lss);
            let mut bad = ct.clone();
            bad[i as usize % 1568] ^= 1;
            let lbad = m::MlKem1024Ciphertext::from(<[u8; 1568]>::try_from(&bad[..]).unwrap());
            assert_eq!(MlKem1024::decaps(&sk, &bad), m::decapsulate(kp.private_key(), &lbad));
        }
    }
}
