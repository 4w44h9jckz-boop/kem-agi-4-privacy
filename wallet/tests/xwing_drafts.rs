//! The crate's X-Wing against the test vectors of draft-06 and draft-11 (Appendix C of each,
//! extracted by scripts/xwing_draft_vectors.py from the IETF texts): the suite's (Jazzline's
//! where it can run, src/suites/xwing.rs), libcrux-kem 0.0.11's, and Jazzline's own calls.

use pqsap_wallet::suites::jazzline;
use pqsap_wallet::suites::xwing::{self, by_libcrux};

fn check(file: &str) -> usize {
    let j: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let h = |v: &serde_json::Value| hex::decode(v.as_str().unwrap()).unwrap();
    let mut n = 0;
    for v in j["vectors"].as_array().unwrap() {
        let seed: [u8; 32] = h(&v["seed"]).try_into().unwrap();
        let eseed: [u8; 64] = h(&v["eseed"]).try_into().unwrap();
        let (pk, ct, ss) = (h(&v["pk"]), h(&v["ct"]), h(&v["ss"]));
        // The draft's secret key is the 32-byte seed, as the crate's is.
        assert_eq!(seed.to_vec(), h(&v["sk"]), "{file}: sk");
        // The suite's X-Wing.
        assert_eq!(xwing::keypair(&seed).to_vec(), pk, "{file}: pk");
        let (c, s) = xwing::encaps_derand(&pk, &eseed).unwrap();
        assert_eq!((c.to_vec(), s.to_vec()), (ct.clone(), ss.clone()), "{file}: ct, ss");
        assert_eq!(xwing::decaps_checked(&seed, &ct).unwrap().to_vec(), ss, "{file}: decaps");
        // libcrux-kem's, wherever the suite runs Jazzline's.
        assert_eq!(by_libcrux::keypair(&seed).to_vec(), pk, "{file}: libcrux pk");
        let (c, s) = by_libcrux::enc(pk[..].try_into().unwrap(), &eseed).unwrap();
        assert_eq!((c.to_vec(), s.to_vec()), (ct.clone(), ss.clone()), "{file}: libcrux ct, ss");
        assert_eq!(by_libcrux::dec(&seed, ct[..].try_into().unwrap()).unwrap().to_vec(), ss, "{file}: libcrux decaps");
        // Jazzline's own calls, where they can run.
        if jazzline::available() {
            let (p, k) = jazzline::keypair_derand(&seed).unwrap();
            assert_eq!((p.to_vec(), k), (pk.clone(), seed), "{file}: Jazzline keypair");
            let (c, s) = jazzline::enc_derand(&p, &eseed).unwrap();
            assert_eq!((c.to_vec(), s.to_vec()), (ct.clone(), ss.clone()), "{file}: Jazzline ct, ss");
            assert_eq!(jazzline::dec(&seed, &c).unwrap().to_vec(), ss, "{file}: Jazzline dec");
        } else {
            eprintln!("Jazzline's X-Wing is not available here");
        }
        n += 1;
    }
    n
}

#[test]
fn draft_06_vectors() {
    assert_eq!(check(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/xwing-draft-06.json")), 3);
}

#[test]
fn draft_11_vectors() {
    assert_eq!(check(concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/xwing-draft-11.json")), 3);
}
