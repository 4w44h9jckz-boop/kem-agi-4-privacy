//! The crate against libcrux (libcrux-ml-kem 0.0.12, libcrux-kem 0.0.11's X-Wing draft-06) on
//! random inputs: key generation, encapsulation, decapsulation of the ciphertext and of random
//! ciphertexts (implicit rejection), and the encapsulation-key check on keys with a coefficient
//! of `q` or more. Each round also prepares the decapsulation key (`prepare`) and decapsulates the
//! same ciphertexts with it (`decaps_prepared`), and a ciphertext of the wrong length, which both
//! decapsulations refuse. It prepares the encapsulation key (`prepare_ek`), encapsulates with it
//! the randomness of the round and a second one (`encaps_prepared_derand`), and checks that
//! `prepare_ek` refuses the keys the key check refuses. `KEM_DIFF_N` sets the number of rounds
//! (default 200); the seed is printed.

use kem_ct::{mlkem1024, mlkem512, mlkem768, xwing, Error};
use libcrux_traits::kem::arrayref::Kem as _;
use rand::{rngs::StdRng, Rng, RngCore, SeedableRng};

fn rounds() -> usize {
    std::env::var("KEM_DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(200)
}

fn rng() -> StdRng {
    let seed: u64 = std::env::var("KEM_DIFF_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or_else(|| rand::thread_rng().gen());
    println!("KEM_DIFF_SEED={seed}");
    StdRng::seed_from_u64(seed)
}

fn bytes<const N: usize>(r: &mut StdRng) -> [u8; N] {
    let mut b = [0u8; N];
    r.fill_bytes(&mut b);
    b
}

/// Sets 12 bits of coefficient `i` of the encoded vector to `v`.
fn set_coeff(ek: &mut [u8], i: usize, v: u16) {
    let (byte, odd) = (3 * (i / 2), i % 2 == 1);
    if odd {
        ek[byte + 1] = (ek[byte + 1] & 0x0f) | ((v as u8 & 0x0f) << 4);
        ek[byte + 2] = (v >> 4) as u8;
    } else {
        ek[byte] = v as u8;
        ek[byte + 1] = (ek[byte + 1] & 0xf0) | (v >> 8) as u8;
    }
}

macro_rules! mlkem_diff {
    ($test:ident, $ours:ident, $lib:ident, $pk:ident, $sk:ident, $ct:ident, $k:literal) => {
        #[test]
        fn $test() {
            use libcrux_ml_kem::$lib as l;
            let mut r = rng();
            let n = rounds();
            for _ in 0..n {
                let (d, z): ([u8; 32], [u8; 32]) = (bytes(&mut r), bytes(&mut r));
                let mut dz = [0u8; 64];
                dz[..32].copy_from_slice(&d);
                dz[32..].copy_from_slice(&z);
                let kp = l::generate_key_pair(dz);
                let (ek, dk) = $ours::keygen_derand(&d, &z);
                assert_eq!(&ek[..], kp.public_key().as_slice());
                assert_eq!(&dk[..], kp.private_key().as_slice());

                let m: [u8; 32] = bytes(&mut r);
                let (ct, ss) = $ours::encaps_derand(&ek, &m).unwrap();
                let (lct, lss) = l::encapsulate(kp.public_key(), m);
                assert_eq!(&ct[..], lct.as_slice());
                assert_eq!(ss, lss);
                assert_eq!($ours::decaps(&dk, &ct).unwrap(), ss);
                let pk = $ours::prepare(&dk).unwrap();
                assert_eq!($ours::decaps_prepared(&pk, &ct).unwrap(), ss);

                // the sender's prepared key, for this payment and a second one
                let pe = $ours::prepare_ek(&ek).unwrap();
                assert_eq!($ours::encaps_prepared_derand(&pe, &m), (ct, ss));
                let m2: [u8; 32] = bytes(&mut r);
                let (ct2, ss2) = $ours::encaps_prepared_derand(&pe, &m2);
                let (lct2, lss2) = l::encapsulate(kp.public_key(), m2);
                assert_eq!(&ct2[..], lct2.as_slice());
                assert_eq!(ss2, lss2);
                assert_eq!($ours::encaps_derand(&ek, &m2).unwrap(), (ct2, ss2));
                assert_eq!($ours::prepare_ek(&ek[..$ours::EK_LEN - 1]).err(), Some(Error::Length));

                // a random ciphertext, and the real one with one byte changed
                let mut bad: [u8; $ours::CT_LEN] = bytes(&mut r);
                for c in [bad, {
                    bad = ct;
                    bad[r.gen_range(0..bad.len())] ^= 1 << r.gen_range(0..8);
                    bad
                }] {
                    let lc = l::$ct::from(c);
                    let k = l::decapsulate(kp.private_key(), &lc);
                    assert_eq!($ours::decaps(&dk, &c).unwrap(), k);
                    assert_eq!($ours::decaps_prepared(&pk, &c).unwrap(), k);
                }
                // a ciphertext one byte short or long
                let long = [&ct[..], &[0u8]].concat();
                for c in [&ct[..$ours::CT_LEN - 1], &long[..]] {
                    assert_eq!($ours::decaps(&dk, c).unwrap_err(), Error::Length);
                    assert_eq!($ours::decaps_prepared(&pk, c).unwrap_err(), Error::Length);
                }

                // an encapsulation key with one coefficient set to a value in [q, 4096)
                let mut ek2 = ek;
                let i = r.gen_range(0..256 * $k);
                set_coeff(&mut ek2, i, r.gen_range(3329..4096));
                assert!($ours::check_encapsulation_key(&ek2).is_err());
                assert_eq!($ours::prepare_ek(&ek2).err(), Some(Error::EncapsulationKey));
                assert!(!l::validate_public_key(&l::$pk::from(ek2)));
                // and to a value below q, which both accept
                let mut ek3 = ek;
                set_coeff(&mut ek3, i, r.gen_range(0..3329));
                assert!($ours::check_encapsulation_key(&ek3).is_ok());
                assert!($ours::prepare_ek(&ek3).is_ok());
                assert!(l::validate_public_key(&l::$pk::from(ek3)));
            }
            println!("PASS {} against libcrux-ml-kem: {n} rounds", stringify!($ours));
            println!("PASS {} decaps_prepared against decaps and libcrux-ml-kem: {n} rounds", stringify!($ours));
            println!("PASS {} encaps_prepared_derand against encaps_derand and libcrux-ml-kem: {n} rounds", stringify!($ours));
        }
    };
}

mlkem_diff!(mlkem512_libcrux, mlkem512, mlkem512, MlKem512PublicKey, MlKem512PrivateKey, MlKem512Ciphertext, 2);
mlkem_diff!(mlkem768_libcrux, mlkem768, mlkem768, MlKem768PublicKey, MlKem768PrivateKey, MlKem768Ciphertext, 3);
mlkem_diff!(mlkem1024_libcrux, mlkem1024, mlkem1024, MlKem1024PublicKey, MlKem1024PrivateKey, MlKem1024Ciphertext, 4);

#[test]
fn xwing_libcrux() {
    use libcrux_kem::{Algorithm, Ct, PrivateKey};
    let mut r = rng();
    let n = rounds();
    let mut refused = 0;
    for _ in 0..n {
        let sk: [u8; 32] = bytes(&mut r);
        let (mut lpk, mut ldk) = ([0u8; xwing::PK_LEN], [0u8; 2432]);
        libcrux_kem::XWing::keygen(&mut lpk, &mut ldk, &sk).unwrap();
        let pk = xwing::public_key(&sk);
        assert_eq!(pk, lpk);

        let eseed: [u8; 64] = bytes(&mut r);
        let (ct, ss) = xwing::encaps_derand(&pk, &eseed).unwrap();
        let (mut lct, mut lss) = ([0u8; xwing::CT_LEN], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut lct, &mut lss, &pk, &eseed).unwrap();
        assert_eq!((ct, ss), (lct, lss));
        assert_eq!(xwing::decaps(&sk, &ct).unwrap(), ss);
        let psk = xwing::prepare(&sk);
        assert_eq!(xwing::decaps_prepared(&psk, &ct).unwrap(), ss);

        // the sender's prepared key, for this payment and a second one
        let pe = xwing::prepare_ek(&pk).unwrap();
        assert_eq!(xwing::encaps_prepared_derand(&pe, &eseed), (ct, ss));
        let eseed2: [u8; 64] = bytes(&mut r);
        let (ct2, ss2) = xwing::encaps_prepared_derand(&pe, &eseed2);
        let (mut lct2, mut lss2) = ([0u8; xwing::CT_LEN], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut lct2, &mut lss2, &pk, &eseed2).unwrap();
        assert_eq!((ct2, ss2), (lct2, lss2));
        assert_eq!(xwing::encaps_derand(&pk, &eseed2).unwrap(), (ct2, ss2));
        let mut pk2 = pk;
        set_coeff(&mut pk2, r.gen_range(0..768), r.gen_range(3329..4096));
        assert_eq!(xwing::prepare_ek(&pk2).err(), Some(Error::EncapsulationKey));
        assert_eq!(xwing::prepare_ek(&pk[..xwing::PK_LEN - 1]).err(), Some(Error::Length));

        let lsk = PrivateKey::decode(Algorithm::XWingKemDraft06, &sk).unwrap();
        let mut bad = ct;
        bad[r.gen_range(0..bad.len())] ^= 1 << r.gen_range(0..8);
        let ours = xwing::decaps(&sk, &bad).unwrap();
        assert_eq!(xwing::decaps_prepared(&psk, &bad).unwrap(), ours);
        // a random ciphertext, which libcrux is not asked about, and the wrong lengths
        let rand_ct: [u8; xwing::CT_LEN] = bytes(&mut r);
        assert_eq!(xwing::decaps_prepared(&psk, &rand_ct).unwrap(), xwing::decaps(&sk, &rand_ct).unwrap());
        let long = [&ct[..], &[0u8]].concat();
        for c in [&ct[..xwing::CT_LEN - 1], &long[..]] {
            assert_eq!(xwing::decaps(&sk, c).unwrap_err(), Error::Length);
            assert_eq!(xwing::decaps_prepared(&psk, c).unwrap_err(), Error::Length);
        }
        // libcrux refuses a low-order X25519 ciphertext, which draft-06 does not
        match Ct::decode(Algorithm::XWingKemDraft06, &bad).and_then(|c| c.decapsulate(&lsk)) {
            Ok(k) => assert_eq!(&ours[..], &k.encode()[..]),
            Err(_) => refused += 1,
        }
        // combine_prepared with ML-KEM-768's secret from libcrux-ml-kem, on the decapsulation key
        // the prepared key holds, which is libcrux-kem's expanded key without the X25519 secret
        let dk = psk.with_mlkem768_dk(|dk| *dk);
        assert_eq!(&dk[..], &ldk[..mlkem768::DK_LEN]);
        let lk = libcrux_ml_kem::mlkem768::MlKem768PrivateKey::from(dk);
        for c in [&ct, &bad, &rand_ct] {
            let lc = libcrux_ml_kem::mlkem768::MlKem768Ciphertext::from(<[u8; mlkem768::CT_LEN]>::try_from(&c[..mlkem768::CT_LEN]).unwrap());
            let ss_m = libcrux_ml_kem::mlkem768::decapsulate(&lk, &lc);
            assert_eq!(ss_m, mlkem768::decaps(&dk, &c[..mlkem768::CT_LEN]).unwrap());
            assert_eq!(xwing::combine_prepared(&psk, c, &ss_m).unwrap(), xwing::decaps_prepared(&psk, c).unwrap());
        }
        for c in [&ct[..xwing::CT_LEN - 1], &long[..]] {
            assert_eq!(xwing::combine_prepared(&psk, c, &[0; 32]).unwrap_err(), Error::Length);
        }
    }
    println!("PASS xwing against libcrux-kem: {n} rounds ({refused} changed ciphertexts refused by libcrux)");
    println!("PASS xwing decaps_prepared against decaps: {n} rounds");
    println!("PASS xwing combine_prepared, with libcrux-ml-kem's ML-KEM-768 secret, against decaps_prepared: {n} rounds");
    println!("PASS xwing encaps_prepared_derand against encaps_derand and libcrux-kem: {n} rounds");
}
