//! Each registered suite through the byte-level envelope, and the properties the
//! SAP's instances must have.

use k256::{ProjectivePoint, Scalar};
use pqsap_wallet::sap::SpendScheme;
use pqsap_wallet::spend::{scalar_from_seed, Secp256k1};
use pqsap_wallet::suite::{random_seed, spend_pub, Envelope};
use pqsap_wallet::suites::SUITES;

#[test]
fn spend_scheme_is_homomorphic() {
    for _ in 0..1000 {
        let k = scalar_from_seed(&random_seed());
        let t = scalar_from_seed(&random_seed());
        let t = Some(t);
        assert!(Secp256k1::public(&Secp256k1::tweak_priv(&k, &t)) == Secp256k1::tweak_pub(&Secp256k1::public(&k), &t));
    }
    // A failed tweak gives a key with no address: it equals nothing, not even itself.
    let p = Secp256k1::public(&scalar_from_seed(&random_seed()));
    assert!(Secp256k1::tweak_pub(&p, &None) != Secp256k1::tweak_pub(&p, &None));
}

#[test]
fn tweak_range_check_fails_instead_of_reducing() {
    use pqsap_wallet::spend::tweak_from_base;
    let n = hex::decode("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141").unwrap();
    let be = |v: &[u8]| -> [u8; 32] { v.try_into().unwrap() };
    let mut n_minus_1 = be(&n);
    n_minus_1[31] -= 1;
    let mut n_plus_1 = be(&n);
    n_plus_1[31] += 1;
    let mut one = [0u8; 32];
    one[31] = 1;
    assert!(tweak_from_base(&[0u8; 32]).is_none());
    assert!(tweak_from_base(&one).is_some());
    assert!(tweak_from_base(&n_minus_1).is_some());
    assert!(tweak_from_base(&be(&n)).is_none());
    assert!(tweak_from_base(&n_plus_1).is_none());
    assert!(tweak_from_base(&[0xff; 32]).is_none());
}

#[test]
fn a_matched_payment_is_reported_even_if_its_note_does_not_open() {
    use pqsap_wallet::suite::Note;
    for s in SUITES {
        let (pk, sk) = s.keygen(&random_seed());
        let ssk = scalar_from_seed(&random_seed());
        let spend = spend_pub(&ssk);
        let (stealth, env) = s.send(&pk, &spend, b"note", &random_seed()).unwrap();
        let mut bad = env.clone();
        *bad.sealed.last_mut().unwrap() ^= 1;
        assert_eq!(s.scan(&sk, &spend, &stealth, &bad).unwrap().note, Note::Invalid);
        let absent = Envelope { sealed: vec![], ..env.clone() };
        assert_eq!(s.scan(&sk, &spend, &stealth, &absent).unwrap().note, Note::Absent);
        assert_eq!(s.scan(&sk, &spend, &stealth, &env).unwrap().note, Note::Opened(b"note".to_vec()));
    }
}

#[test]
fn every_suite_round_trips_and_spends() {
    for s in SUITES {
        for _ in 0..50 {
            let (pk, sk) = s.keygen(&random_seed());
            assert!(s.pk_valid(&pk));
            let ssk: Scalar = scalar_from_seed(&random_seed());
            let spend: ProjectivePoint = spend_pub(&ssk);
            let note = b"note: 1 ether".to_vec();
            let (stealth, env) = s.send(&pk, &spend, &note, &random_seed()).unwrap();
            assert_eq!(env.ct.len(), s.ct_len());
            // Through the wire format and back.
            let back = Envelope::from_announcement(SUITES, &env.ephemeral_pub_key(), &env.metadata()).unwrap();
            assert_eq!(back, env);
            let got = s.scan(&sk, &spend, &stealth, &back).expect("scan finds its own payment");
            assert_eq!(got.note, pqsap_wallet::suite::Note::Opened(note.clone()));
            let k = s.stealth_key(&sk, &ssk, &stealth, &back).expect("stealth key opens the address");
            assert_eq!(k, ssk + got.tweak);
            // Another receiver does not find it.
            let (_, sk2) = s.keygen(&random_seed());
            assert!(s.scan(&sk2, &spend, &stealth, &back).is_none());
        }
    }
}

#[test]
fn every_registered_suite_is_correct_on_random_cases() {
    // The registry-wide check (10^4 per suite runs in each suite's own test).
    for s in SUITES {
        assert_eq!(s.correctness_failures(1_000), 0, "{}", s.name());
    }
}

#[test]
fn xwing_matches_libcrux_seed_api() {
    // libcrux's two X-Wing code paths (expanded key, and 32-byte seed key) agree.
    use libcrux_kem::{key_gen_derand, Algorithm};
    use libcrux_traits::kem::arrayref::Kem as _;
    for _ in 0..100 {
        let seed = random_seed();
        let (sk_seed, pk_enum) = key_gen_derand(Algorithm::XWingKemDraft06, &seed).unwrap();
        let (mut pk, mut sk) = ([0u8; 1216], [0u8; 2432]);
        libcrux_kem::XWing::keygen(&mut pk, &mut sk, &seed).unwrap();
        assert_eq!(pk_enum.encode(), pk.to_vec());
        let ers: [u8; 64] = [random_seed(), random_seed()].concat().try_into().unwrap();
        let (ss_enum, ct_enum) = pk_enum.encapsulate_derand(&ers).unwrap();
        let (mut ct, mut ss) = ([0u8; 1120], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut ct, &mut ss, &pk, &ers).unwrap();
        assert_eq!(ct_enum.encode(), ct.to_vec());
        assert_eq!(ss_enum.encode(), ss.to_vec());
        assert_eq!(ct_enum.decapsulate(&sk_seed).unwrap().encode(), ss.to_vec());
    }
}
