#![cfg(feature = "plain")]
//! The build without value barriers (`kem_ct::plain`, feature `plain`) gives the same bytes as
//! the default build: keys, ciphertexts (from the key and from the prepared encapsulation key),
//! shared secrets, the secrets of changed ciphertexts (from the key and from the prepared key),
//! and both key checks, on `KEM_DIFF_N` random rounds per KEM (default 200) from `KEM_DIFF_SEED`.
//! `cargo test --release --features plain --test plain -- --nocapture`.

use kem_ct::{mlkem1024, mlkem512, mlkem768, plain, xwing};
use rand::{rngs::StdRng, Rng, SeedableRng};

fn rounds() -> (usize, u64) {
    let n = std::env::var("KEM_DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(200);
    let seed = std::env::var("KEM_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    (n, seed)
}

fn bytes<const N: usize>(r: &mut StdRng) -> [u8; N] {
    core::array::from_fn(|_| r.gen())
}

/// Sets coefficient `i` of the first polynomial of an encoded key to `v` (12 bits each).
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

macro_rules! mlkem {
    ($name:ident, $m:ident) => {
        #[test]
        fn $name() {
            let (n, seed) = rounds();
            let mut r = StdRng::seed_from_u64(seed);
            for _ in 0..n {
                let (d, z, m) = (bytes::<32>(&mut r), bytes::<32>(&mut r), bytes::<32>(&mut r));
                let (ek, dk) = $m::keygen_derand(&d, &z);
                assert!(plain::$m::keygen_derand(&d, &z) == (ek, dk));
                let (ct, ss) = $m::encaps_derand(&ek, &m).unwrap();
                assert_eq!(plain::$m::encaps_derand(&ek, &m).unwrap(), (ct, ss));
                assert_eq!(plain::$m::decaps(&dk, &ct).unwrap(), ss);
                let mut bad = ct;
                bad[r.gen_range(0..bad.len())] ^= 1 << r.gen_range(0..8);
                assert_eq!(plain::$m::decaps(&dk, &bad).unwrap(), $m::decaps(&dk, &bad).unwrap());
                let (pk, ppk) = ($m::prepare(&dk).unwrap(), plain::$m::prepare(&dk).unwrap());
                assert_eq!(plain::$m::decaps_prepared(&ppk, &ct).unwrap(), ss);
                assert_eq!(plain::$m::decaps_prepared(&ppk, &bad).unwrap(), $m::decaps_prepared(&pk, &bad).unwrap());
                let (pe, ppe) = ($m::prepare_ek(&ek).unwrap(), plain::$m::prepare_ek(&ek).unwrap());
                assert_eq!($m::encaps_prepared_derand(&pe, &m), (ct, ss));
                assert_eq!(plain::$m::encaps_prepared_derand(&ppe, &m), (ct, ss));
                let mut ek2 = ek;
                set_coeff(&mut ek2, r.gen_range(0..256), r.gen_range(3329..4096));
                assert!($m::check_encapsulation_key(&ek2).is_err());
                assert!(plain::$m::check_encapsulation_key(&ek2).is_err());
                assert!($m::prepare_ek(&ek2).is_err() && plain::$m::prepare_ek(&ek2).is_err());
                let mut dk2 = dk;
                let h = dk2.len() - 64 + r.gen_range(0..32);
                dk2[h] ^= 1;
                assert!($m::check_decapsulation_key(&dk2).is_err());
                assert!(plain::$m::check_decapsulation_key(&dk2).is_err());
                assert!($m::prepare(&dk2).is_err() && plain::$m::prepare(&dk2).is_err());
            }
            println!("PASS {} without barriers equals the default build: {n} rounds", stringify!($m));
        }
    };
}

mlkem!(mlkem512_plain, mlkem512);
mlkem!(mlkem768_plain, mlkem768);
mlkem!(mlkem1024_plain, mlkem1024);

#[test]
fn xwing_plain() {
    let (n, seed) = rounds();
    let mut r = StdRng::seed_from_u64(seed);
    for _ in 0..n {
        let (sk, eseed) = (bytes::<32>(&mut r), bytes::<64>(&mut r));
        let pk = xwing::public_key(&sk);
        assert_eq!(plain::xwing::public_key(&sk), pk);
        let (ct, ss) = xwing::encaps_derand(&pk, &eseed).unwrap();
        assert_eq!(plain::xwing::encaps_derand(&pk, &eseed).unwrap(), (ct, ss));
        assert_eq!(plain::xwing::decaps(&sk, &ct).unwrap(), ss);
        let mut bad = ct;
        bad[r.gen_range(0..bad.len())] ^= 1 << r.gen_range(0..8);
        assert_eq!(plain::xwing::decaps(&sk, &bad).unwrap(), xwing::decaps(&sk, &bad).unwrap());
        let (psk, ppsk) = (xwing::prepare(&sk), plain::xwing::prepare(&sk));
        assert_eq!(plain::xwing::decaps_prepared(&ppsk, &ct).unwrap(), ss);
        assert_eq!(plain::xwing::decaps_prepared(&ppsk, &bad).unwrap(), xwing::decaps_prepared(&psk, &bad).unwrap());
        let ss_m = psk.with_mlkem768_dk(|dk| mlkem768::decaps(dk, &bad[..mlkem768::CT_LEN]).unwrap());
        assert_eq!(ppsk.with_mlkem768_dk(|dk| *dk), psk.with_mlkem768_dk(|dk| *dk));
        assert_eq!(plain::xwing::combine_prepared(&ppsk, &bad, &ss_m).unwrap(), xwing::combine_prepared(&psk, &bad, &ss_m).unwrap());
        let (pe, ppe) = (xwing::prepare_ek(&pk).unwrap(), plain::xwing::prepare_ek(&pk).unwrap());
        assert_eq!(xwing::encaps_prepared_derand(&pe, &eseed), (ct, ss));
        assert_eq!(plain::xwing::encaps_prepared_derand(&ppe, &eseed), (ct, ss));
        let mut pk2 = pk;
        set_coeff(&mut pk2, r.gen_range(0..256), r.gen_range(3329..4096));
        assert!(plain::xwing::check_encapsulation_key(&pk2).is_err());
        assert!(xwing::prepare_ek(&pk2).is_err() && plain::xwing::prepare_ek(&pk2).is_err());
    }
    println!("PASS xwing without barriers equals the default build: {n} rounds");
}
