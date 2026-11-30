//! The crate's X-Wing (libcrux-kem 0.0.11, draft-connolly-cfrg-xwing-kem-06)
//! against the test vectors of draft-06 and draft-11 (Appendix C of each,
//! extracted by scripts/xwing_draft_vectors.py from the IETF texts).

use libcrux_traits::kem::arrayref::Kem as _;
use pqsap_wallet::kem::Kem;
use pqsap_wallet::suites::xwing::XWingKem;

fn check(file: &str) -> usize {
    let j: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let h = |v: &serde_json::Value| hex::decode(v.as_str().unwrap()).unwrap();
    let mut n = 0;
    for v in j["vectors"].as_array().unwrap() {
        let (seed, eseed) = (h(&v["seed"]), h(&v["eseed"]));
        let (mut pk, mut sk) = ([0u8; 1216], [0u8; 2432]);
        libcrux_kem::XWing::keygen(&mut pk, &mut sk, seed[..].try_into().unwrap()).unwrap();
        assert_eq!(pk.to_vec(), h(&v["pk"]), "{file}: pk");
        let (mut ct, mut ss) = ([0u8; 1120], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut ct, &mut ss, &pk, eseed[..].try_into().unwrap()).unwrap();
        assert_eq!(ct.to_vec(), h(&v["ct"]), "{file}: ct");
        assert_eq!(ss.to_vec(), h(&v["ss"]), "{file}: ss");
        // The crate's own decapsulation (the Kem the suite uses).
        assert_eq!(XWingKem::decaps(&sk.to_vec(), &ct.to_vec()).to_vec(), h(&v["ss"]), "{file}: decaps");
        // The draft's sk is the 32-byte seed, as libcrux's seed-form key encodes it.
        let (dk, _) = libcrux_kem::key_gen_derand(libcrux_kem::Algorithm::XWingKemDraft06, &seed).unwrap();
        assert_eq!(dk.encode(), h(&v["sk"]), "{file}: sk");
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
