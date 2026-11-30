//! The wallet's state machine, off chain: registry entries, fallback, deny lists,
//! retiring a suite.

use pqsap_wallet::kem::Kem;
use pqsap_wallet::suite::random_seed;
use pqsap_wallet::suites::mlkem768_frodo640::Frodo640;
use pqsap_wallet::wallet::{MetaAddress, PayError, Receiver, Wallet};

const XWING: u8 = 0x01;
const MLKEM_FRODO: u8 = 0x02;

fn receiver() -> Wallet {
    Wallet { deny: Default::default(), receiver: Some(Receiver::from_seed(&random_seed(), &[XWING, MLKEM_FRODO])) }
}

#[test]
fn frodo_is_a_function_of_its_coins() {
    let c = random_seed();
    let (pk1, sk1) = Frodo640::keygen(&c);
    let (pk2, sk2) = Frodo640::keygen(&c);
    assert_eq!((pk1.clone(), sk1), (pk2, sk2));
    let e = random_seed();
    assert_eq!(Frodo640::encaps(&pk1, &e), Frodo640::encaps(&pk1, &e));
    assert_ne!(Frodo640::encaps(&pk1, &e).1, Frodo640::encaps(&pk1, &random_seed()).1);
}

#[test]
fn registry_entry_round_trips() {
    let w = receiver();
    let m = w.receiver.as_ref().unwrap().meta_address();
    assert_eq!(MetaAddress::from_bytes(&m.to_bytes()), Some(m.clone()));
    assert_eq!(m.suites.iter().map(|s| s.0).collect::<Vec<_>>(), vec![XWING, MLKEM_FRODO]);
}

#[test]
fn deny_falls_back_with_the_same_registry_entry() {
    let recv = receiver();
    let entry = recv.receiver.as_ref().unwrap().meta_address().to_bytes();
    let meta = MetaAddress::from_bytes(&entry).unwrap();
    let mut sender = Wallet::default();

    let (st1, e1) = sender.pay(&meta, b"before").unwrap();
    assert_eq!(e1.suite, XWING);
    sender.on_canary_claimed(XWING);
    let (st2, e2) = sender.pay(&meta, b"after").unwrap();
    assert_eq!(e2.suite, MLKEM_FRODO);

    // The receiver did nothing: same entry, and both payments are found.
    assert_eq!(recv.receiver.as_ref().unwrap().meta_address().to_bytes(), entry);
    let p1 = recv.scan(&st1, &e1.ephemeral_pub_key(), &e1.metadata()).unwrap();
    let p2 = recv.scan(&st2, &e2.ephemeral_pub_key(), &e2.metadata()).unwrap();
    assert_eq!((p1.note.as_slice(), p2.note.as_slice()), (b"before".as_slice(), b"after".as_slice()));

    sender.on_canary_claimed(MLKEM_FRODO);
    assert_eq!(sender.pay(&meta, b"x").unwrap_err(), PayError::NoAcceptableSuite);
}

#[test]
fn retired_suite_payments_are_still_found_as_public() {
    let mut recv = receiver();
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let (st, e) = Wallet::default().pay(&meta, b"old").unwrap();
    assert_eq!(e.suite, XWING);
    recv.on_canary_claimed(XWING);
    recv.receiver.as_mut().unwrap().retire(XWING);
    let after = recv.receiver.as_ref().unwrap().meta_address();
    assert_eq!(after.suites.iter().map(|s| s.0).collect::<Vec<_>>(), vec![MLKEM_FRODO]);
    let p = recv.scan(&st, &e.ephemeral_pub_key(), &e.metadata()).unwrap();
    assert!(p.exposed);
    assert_eq!(p.note, b"old");
}
