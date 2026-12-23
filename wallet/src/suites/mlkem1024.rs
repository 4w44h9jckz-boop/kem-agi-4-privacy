//! Suite 0x03: ML-KEM-1024 from `kem-ct` (spec/kem/rust), the Rust printing of the
//! constant-time programs of spec/kem. Lean proves those programs' traces independent of the
//! secret inputs, and of the receiver's encapsulation key in encapsulation up to a bit set with
//! probability below 2^-257 (spec/kem/KemImpl/RecipientKey.lean); that the printed Rust computes
//! ML-KEM-1024 is tested, not proved. The tests below check that it gives the same keys,
//! ciphertexts and secrets as SymCrypt's Rust ML-KEM (symcrypt.rs), which SymCrypt proves in Lean
//! against FIPS 203 and which the suite ran before, and as libcrux's.
//!
//! The wallet's receiver prepares its decapsulation key once (`kem_ct::mlkem1024::prepare`,
//! through [`Prepare`]): FIPS 203's hash check and the matrix Â, which its scan then reads on every
//! announcement instead of sampling it from ρ. A receiver may instead prepare it with note 000003's
//! library, which then decapsulates while it scans (src/suites/fastpq.rs).

use crate::kem::{expand, sub_seed, Bound, Kem, KemBytes, Prepare};
use crate::suite::Named;
use kem_ct::mlkem1024 as k;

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
        let (d, z) = d_z.split_at(32);
        let (ek, dk) = k::keygen_derand(d.try_into().unwrap(), z.try_into().unwrap());
        (ek.to_vec(), dk.to_vec())
    }
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let (ct, ss) = k::encaps_derand(pk, &sub_seed(c, b"mlkem1024/encaps")).expect("a checked encapsulation key");
        (ss, ct.to_vec())
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        k::decaps(sk, ct).expect("a checked decapsulation key and a ciphertext of the right length")
    }
}

impl KemBytes for MlKem1024 {
    const CT_LEN: usize = k::CT_LEN;
    const PK_LEN: usize = k::EK_LEN;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        k::check_encapsulation_key(b).is_ok().then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        k::check_decapsulation_key(b).is_ok().then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == k::CT_LEN).then(|| b.to_vec())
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

/// The decapsulation key checked and Â sampled once (`kem_ct::mlkem1024::prepare`).
impl Prepare for MlKem1024 {
    type Prepared = k::PreparedKey;
    fn prepare(sk: &Vec<u8>) -> Option<k::PreparedKey> {
        k::prepare(sk).ok()
    }
    fn decaps_prepared(key: &k::PreparedKey, ct: &Vec<u8>) -> [u8; 32] {
        k::decaps_prepared(key, ct).expect("a ciphertext of the right length")
    }
}

pub type MlKem1024Suite = Bound<MlKem1024, 0x03>;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<super::MlKem1024>(10_000), 0);
    }

    /// The same keys, ciphertexts and secrets as SymCrypt's ML-KEM-1024, which the suite ran
    /// before, on 200 seeds, and the same key checks.
    #[test]
    fn agrees_with_symcrypt() {
        use crate::suites::symcrypt as sc;
        for i in 0..200u32 {
            let mut seed = [0u8; 32];
            seed[..4].copy_from_slice(&i.to_le_bytes());
            let mut d_z = [0u8; 64];
            expand(&seed, b"mlkem1024/keygen", &mut d_z);
            let (sek, sdk) = sc::keygen(&d_z).unwrap();
            let (pk, sk) = MlKem1024::keygen(&seed);
            assert_eq!(pk, sek);
            assert_eq!(sk, sdk);
            let (ss, ct) = MlKem1024::encaps(&pk, &seed);
            let (sss, sct) = sc::encaps(&sek, &sub_seed(&seed, b"mlkem1024/encaps")).unwrap();
            assert_eq!((ss, &ct[..]), (sss, &sct[..]));
            let mut bad = ct.clone();
            bad[i as usize % 1568] ^= 1;
            assert_eq!(MlKem1024::decaps(&sk, &bad), sc::decaps(&sdk, bad[..].try_into().unwrap()).unwrap());
            // a key with one coefficient at q or above, and a changed hash in a secret key
            let mut ek2 = pk.clone();
            let j = 3 * (i as usize % 512);
            ek2[j] = 0xff;
            ek2[j + 1] |= 0x0f;
            assert_eq!(MlKem1024::pk_from_bytes(&ek2).is_some(), sc::ek_valid(&ek2));
            assert!(MlKem1024::pk_from_bytes(&ek2).is_none());
            let mut dk2 = sk.clone();
            dk2[768 * 4 + 32 + i as usize % 32] ^= 1;
            assert_eq!(MlKem1024::sk_from_bytes(&dk2).is_some(), sc::dk_valid(&dk2));
            assert!(MlKem1024::sk_from_bytes(&dk2).is_none());
        }
    }

    /// The same keys, ciphertexts and secrets as libcrux's ML-KEM-1024 on 200 seeds, with its
    /// packed and its unpacked decapsulation key (portable code, and AVX2 where the CPU has it).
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
            // libcrux's unpacked key, which holds the matrix Â as kem-ct's prepared key does.
            let mut up = m::portable::unpacked::init_key_pair();
            m::portable::unpacked::key_pair_from_private_mut(kp.private_key(), &mut up);
            assert_eq!(m::portable::unpacked::decapsulate(&up, &lct), ss);
            assert_eq!(MlKem1024::decaps(&sk, &bad), m::portable::unpacked::decapsulate(&up, &lbad));
            // and its AVX2 code, which `decapsulate` runs where the CPU has AVX2 (the `measure` binary
            // times that one)
            #[cfg(target_arch = "x86_64")]
            if std::arch::is_x86_feature_detected!("avx2") {
                let mut ua = m::avx2::unpacked::init_key_pair();
                m::avx2::unpacked::key_pair_from_private_mut(kp.private_key(), &mut ua);
                assert_eq!(m::avx2::unpacked::decapsulate(&ua, &lct), ss);
                assert_eq!(MlKem1024::decaps(&sk, &bad), m::avx2::unpacked::decapsulate(&ua, &lbad));
            }
        }
    }
}
