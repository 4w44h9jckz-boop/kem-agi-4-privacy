//! The wallet's state machine, off chain: registry entries, fallback, deny lists,
//! retiring a suite.

use pqsap_wallet::kem::Kem;
use pqsap_wallet::suite::random_seed;
use pqsap_wallet::suites::mlkem768_frodo640::Frodo640;
use pqsap_wallet::spend::{address_of, frame_account_address, scalar_from_seed, SPEND_ACCOUNT, SPEND_EOA};
use pqsap_wallet::wallet::{MetaAddress, PayError, Receiver, Wallet};
use k256::elliptic_curve::sec1::ToEncodedPoint;
use k256::ProjectivePoint;

fn compressed(p: &ProjectivePoint) -> Vec<u8> {
    p.to_affine().to_encoded_point(true).as_bytes().to_vec()
}

const XWING: u8 = 0x01;
/// The second suite: ML-KEM-1024. (`0x02` is the ERC's candidate, outside its suite set.)
const SECOND: u8 = 0x03;

fn receiver() -> Wallet {
    Wallet { receiver: Some(Receiver::from_seed(&random_seed(), &[XWING, SECOND])), ..Default::default() }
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
    assert_eq!(m.suites.iter().map(|s| s.0).collect::<Vec<_>>(), vec![XWING, SECOND]);
}

#[test]
fn deny_falls_back_with_the_same_registry_entry() {
    let recv = receiver();
    let entry = recv.receiver.as_ref().unwrap().meta_address().to_bytes();
    let meta = MetaAddress::from_bytes(&entry).unwrap();
    let mut sender = Wallet::default();

    let (st1, e1) = sender.pay(&meta, b"before").unwrap();
    assert_eq!(e1.suite, XWING);
    sender.deny.insert(XWING);
    let (st2, e2) = sender.pay(&meta, b"after").unwrap();
    assert_eq!(e2.suite, SECOND);

    // The receiver did nothing: same entry, and both payments are found.
    assert_eq!(recv.receiver.as_ref().unwrap().meta_address().to_bytes(), entry);
    let p1 = recv.scan(&st1, &e1.ephemeral_pub_key(), &e1.metadata()).unwrap();
    let p2 = recv.scan(&st2, &e2.ephemeral_pub_key(), &e2.metadata()).unwrap();
    assert_eq!((p1.note.bytes(), p2.note.bytes()), (b"before".as_slice(), b"after".as_slice()));

    sender.deny.insert(SECOND);
    assert_eq!(sender.pay(&meta, b"x").unwrap_err(), PayError::NoAcceptableSuite);
}

#[test]
fn retired_suite_payments_are_still_found_as_public() {
    let mut recv = receiver();
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let (st, e) = Wallet::default().pay(&meta, b"old").unwrap();
    assert_eq!(e.suite, XWING);
    recv.deny.insert(XWING);
    recv.receiver.as_mut().unwrap().retire(XWING);
    let after = recv.receiver.as_ref().unwrap().meta_address();
    assert_eq!(after.suites.iter().map(|s| s.0).collect::<Vec<_>>(), vec![SECOND]);
    let p = recv.scan(&st, &e.ephemeral_pub_key(), &e.metadata()).unwrap();
    assert!(p.exposed);
    assert_eq!(p.note.bytes(), b"old");
}

// ---- ERC sections 4, 5, 8, 9 and 10.5, off chain.

use pqsap_wallet::suites::by_id;
use pqsap_wallet::wallet::{EntryUpdate, MetaError};

fn entry(id: u8, pk: &[u8]) -> Vec<u8> {
    [vec![id], (pk.len() as u16).to_be_bytes().to_vec(), pk.to_vec()].concat()
}

fn meta_bytes(spend: &[u8], entries: &[Vec<u8>]) -> Vec<u8> {
    [vec![0x01], spend.to_vec(), vec![entries.len() as u8], entries.concat()].concat()
}

#[test]
fn meta_address_decoding_follows_section_4() {
    let r = Receiver::from_seed(&random_seed(), &[XWING]);
    let good = r.meta_address().to_bytes();
    let spend = &good[1..34];
    let xw = &r.keys[0].pk;
    let unknown = entry(0x7e, b"a key this wallet does not know");
    let d = MetaAddress::decode(&meta_bytes(spend, &[unknown.clone(), entry(XWING, xw)])).unwrap();
    assert_eq!((d.skipped, d.meta.suites.len()), (vec![0x7e], 1), "an unknown suite is skipped, not an error");
    let mut bad_version = good.clone();
    bad_version[0] = 0x04;
    assert_eq!(MetaAddress::decode(&bad_version).unwrap_err(), MetaError::Version(0x04));
    bad_version[0] = 0x03;
    assert_eq!(MetaAddress::decode(&bad_version).unwrap_err(), MetaError::IsCommitment, "a meta that is itself version 3");
    assert_eq!(MetaAddress::decode(&[good.clone(), vec![0]].concat()).unwrap_err(), MetaError::Trailing(1));
    let mut bad_spend = good.clone();
    bad_spend[1] = 0x04;
    assert_eq!(MetaAddress::decode(&bad_spend).unwrap_err(), MetaError::SpendKey);
    let mut off_curve = good.clone();
    off_curve[2..34].copy_from_slice(&[0xff; 32]);
    assert_eq!(MetaAddress::decode(&off_curve).unwrap_err(), MetaError::SpendKey);
    assert_eq!(MetaAddress::decode(&meta_bytes(spend, &[])).unwrap_err(), MetaError::NoEntries);
    assert_eq!(MetaAddress::decode(&meta_bytes(spend, &[entry(XWING, xw), entry(XWING, xw)])).unwrap_err(), MetaError::Duplicate(XWING));
    assert_eq!(MetaAddress::decode(&meta_bytes(spend, &[entry(0x00, b"k")])).unwrap_err(), MetaError::Reserved(0x00));
    assert_eq!(MetaAddress::decode(&meta_bytes(spend, &[entry(0xff, b"k")])).unwrap_err(), MetaError::Reserved(0xff));
    assert_eq!(MetaAddress::decode(&meta_bytes(spend, &[entry(XWING, &xw[..1215])])).unwrap_err(), MetaError::KeyLength { suite: XWING, got: 1215, want: 1216 });
    assert_eq!(MetaAddress::decode(&good[..40]).unwrap_err(), MetaError::Truncated);
    assert_eq!(MetaAddress::decode(&[]).unwrap_err(), MetaError::Empty);
}

#[test]
fn sender_skips_a_listed_key_that_fails_its_check() {
    let r = Receiver::from_seed(&random_seed(), &[XWING, SECOND]);
    let mut m = r.meta_address();
    // An ML-KEM encapsulation key with a coefficient >= q fails FIPS 203's check.
    m.suites[0].1[0] = 0xff;
    m.suites[0].1[1] |= 0x0f;
    assert!(!by_id(XWING).unwrap().pk_valid(&m.suites[0].1));
    let (_, env) = Wallet::default().pay(&m, b"x").unwrap();
    assert_eq!(env.suite, SECOND);
}

#[test]
fn canary_rule_needs_every_trusted_poster() {
    let posters: Vec<[u8; 20]> = (1..=3u8).map(|i| [i; 20]).collect();
    let mut w = Wallet::default();
    w.canary_posters.insert(XWING, posters.iter().copied().collect());
    let before = (w.flagged.clone(), w.cached_entries.clone(), w.receiver.is_some());
    assert!(!w.observe_canary_claim(XWING, &posters[0]), "one of three is not enough");
    assert!(!w.observe_canary_claim(XWING, &[9u8; 20]), "an untrusted poster counts for nothing");
    assert!(!w.observe_canary_claim(XWING, &posters[1]));
    assert!(w.deny.is_empty());
    assert!(w.observe_canary_claim(XWING, &posters[2]), "all three claimed");
    assert_eq!(w.deny, [XWING].into_iter().collect());
    assert_eq!(before, (w.flagged.clone(), w.cached_entries.clone(), w.receiver.is_some()), "only the deny list changed");
}

#[test]
fn after_an_ecdsa_break_notice_any_unauthenticated_change_pauses_payments() {
    let reg = [7u8; 20];
    let r = Receiver::from_seed(&random_seed(), &[XWING, SECOND]);
    let original = r.meta_address().to_bytes();
    let mut w = Wallet::default();
    assert_eq!(w.update_entry(&reg, &original), EntryUpdate::Accepted);
    w.ecdsa_broken = true;
    let forged = Receiver::from_seed(&random_seed(), &[XWING]).meta_address().to_bytes();
    assert!(matches!(w.update_entry(&reg, &forged), EntryUpdate::Paused(_)));
    assert!(w.entry(&reg).is_none(), "payments paused");
    assert_eq!(w.cached_entries[&reg], original, "the trusted entry is kept");
    let mut removal = r.meta_address();
    removal.suites.remove(0);
    assert!(matches!(w.update_entry(&reg, &removal.to_bytes()), EntryUpdate::Paused(_)), "a removal pauses too");
    let mut reorder = r.meta_address();
    reorder.suites.reverse();
    assert!(matches!(w.update_entry(&reg, &reorder.to_bytes()), EntryUpdate::Paused(_)), "so does a reordering");
    assert!(matches!(w.update_entry(&reg, &[]), EntryUpdate::Paused(_)), "and clearing");
    assert_eq!(w.update_entry(&reg, &original), EntryUpdate::Unchanged, "the registry shows the trusted entry again");
    assert_eq!(w.entry(&reg).unwrap().to_bytes(), original, "payments resume under it");
    w.authorization_survives.insert(reg);
    assert_eq!(w.update_entry(&reg, &removal.to_bytes()), EntryUpdate::Accepted, "an authenticated change is taken");
    assert!(matches!(w.update_entry(&[8u8; 20], &original), EntryUpdate::Paused(_)), "no entry trusted before the notice");
}

#[test]
fn a_flagged_implementation_is_not_decapsulated_until_fixed() {
    let mut recv = receiver();
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let (st, env) = Wallet::default().pay(&meta, b"real").unwrap();
    assert_eq!(env.suite, XWING);
    recv.flag_implementation(XWING);
    let crafted: Vec<u8> = [vec![XWING], vec![0x5a; by_id(XWING).unwrap().ct_len()]].concat();
    let before = pqsap_wallet::suite::decapsulations();
    assert!(recv.scan_or_keep(&[3; 20], &crafted, &[0]).is_none());
    assert!(recv.scan_or_keep(&st, &env.ephemeral_pub_key(), &env.metadata()).is_none());
    assert_eq!(pqsap_wallet::suite::decapsulations(), before, "nothing decapsulated");
    assert_eq!(recv.deferred.len(), 2, "both kept");
    let found = recv.implementation_fixed(XWING);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0].note.bytes(), b"real");
    assert!(recv.deferred.is_empty());
}

fn meta_v2(spends: &[Vec<u8>], entries: &[Vec<u8>]) -> Vec<u8> {
    [vec![0x02, spends.len() as u8], spends.concat(), vec![entries.len() as u8], entries.concat()].concat()
}

#[test]
fn version_2_meta_address_follows_section_4() {
    let r = Receiver::from_seed(&random_seed(), &[XWING]).listing_spends(&[SPEND_ACCOUNT, SPEND_EOA]);
    let good = r.meta_address().to_bytes();
    assert_eq!(good[0], 0x02, "listing 0x02 makes a version 2 entry");
    let d = MetaAddress::decode(&good).unwrap();
    assert_eq!(d.meta, r.meta_address());
    assert_eq!(d.meta.spends.iter().map(|x| x.0).collect::<Vec<_>>(), vec![SPEND_ACCOUNT, SPEND_EOA]);
    // 0x01 alone is encoded as version 1, which means the same.
    let v1 = Receiver::from_seed(&random_seed(), &[XWING]);
    assert_eq!(v1.meta_address().to_bytes()[0], 0x01);
    let spend = compressed(&r.spend_pub());
    let xw = entry(XWING, &r.keys[0].pk);
    let unknown = entry(0x7e, b"a spending scheme this wallet does not know");
    let d = MetaAddress::decode(&meta_v2(&[unknown.clone(), entry(SPEND_ACCOUNT, &spend)], &[xw.clone()])).unwrap();
    assert_eq!((d.skipped_spends, d.meta.spends.len()), (vec![0x7e], 1), "an unknown spending scheme is skipped");
    let d = MetaAddress::decode(&meta_v2(&[unknown.clone()], &[xw.clone()])).unwrap();
    assert!(d.meta.spends.is_empty());
    assert_eq!(Wallet::default().pay(&d.meta, b"x").unwrap_err(), PayError::NoAcceptableSpendingScheme, "no known spending scheme: no payment");
    let err = |spends: &[Vec<u8>]| MetaAddress::decode(&meta_v2(spends, &[xw.clone()])).unwrap_err();
    assert_eq!(err(&[]), MetaError::NoSpendEntries);
    assert_eq!(err(&[entry(SPEND_EOA, &spend), entry(SPEND_EOA, &spend)]), MetaError::DuplicateSpend(SPEND_EOA));
    assert_eq!(err(&[entry(0x00, &spend)]), MetaError::ReservedSpend(0x00));
    assert_eq!(err(&[entry(0xff, &spend)]), MetaError::ReservedSpend(0xff));
    assert_eq!(err(&[entry(SPEND_ACCOUNT, &spend[..32])]), MetaError::SpendKeyLength { spend: SPEND_ACCOUNT, got: 32, want: 33 });
    let mut off = spend.clone();
    off[1..].copy_from_slice(&[0xff; 32]);
    assert_eq!(err(&[entry(SPEND_ACCOUNT, &off)]), MetaError::SpendKey);
    assert_eq!(MetaAddress::decode(&[good.clone(), vec![0]].concat()).unwrap_err(), MetaError::Trailing(1));
    assert_eq!(MetaAddress::decode(&good[..30]).unwrap_err(), MetaError::Truncated);
}

#[test]
fn sender_and_scanner_follow_the_spending_schemes() {
    let r = Receiver::from_seed(&random_seed(), &[XWING]).listing_spends(&[SPEND_ACCOUNT, SPEND_EOA]);
    let meta = r.meta_address();
    let recv = Wallet { receiver: Some(r.clone()), ..Default::default() };
    // The sender pays the first listed scheme: the account address.
    let (st, e) = Wallet::default().pay(&meta, b"to the account").unwrap();
    let p = recv.scan(&st, &e.ephemeral_pub_key(), &e.metadata()).unwrap();
    assert_eq!((p.spend, p.note.bytes()), (SPEND_ACCOUNT, b"to the account".as_slice()));
    assert_eq!(frame_account_address(&address_of(&(ProjectivePoint::GENERATOR * p.stealth_sk))), st);
    // A receiver listing 0x01 only does not report the account address.
    let only_eoa = Wallet { receiver: Some(Receiver { spends: vec![r.spends[0]], spend_advertised: vec![SPEND_EOA], ..r.clone() }), ..Default::default() };
    assert!(only_eoa.scan(&st, &e.ephemeral_pub_key(), &e.metadata()).is_none());
    // A sender that denies 0x02 pays the next listed scheme.
    let deny = Wallet { deny_spend: [SPEND_ACCOUNT].into_iter().collect(), ..Default::default() };
    let (st2, e2) = deny.pay(&meta, b"to the key").unwrap();
    let p2 = recv.scan(&st2, &e2.ephemeral_pub_key(), &e2.metadata()).unwrap();
    assert_eq!((p2.spend, address_of(&(ProjectivePoint::GENERATOR * p2.stealth_sk))), (SPEND_EOA, st2));
    // A sender that denies both does not pay.
    let both = Wallet { deny_spend: [SPEND_ACCOUNT, SPEND_EOA].into_iter().collect(), ..Default::default() };
    assert_eq!(both.pay(&meta, b"x").unwrap_err(), PayError::NoAcceptableSpendingScheme);
    // A key of its own for 0x02: the payment is found under that key only.
    let mut r3 = r.clone();
    let i = r3.spends.iter().position(|x| x.0 == SPEND_ACCOUNT).unwrap();
    r3.spends[i].1 = scalar_from_seed(&random_seed());
    let recv3 = Wallet { receiver: Some(r3.clone()), ..Default::default() };
    let m3 = MetaAddress::decode(&r3.meta_address().to_bytes()).unwrap().meta;
    assert_ne!(m3.spends[0].1, m3.spends[1].1);
    let (st3, e3) = Wallet::default().pay(&m3, b"own key").unwrap();
    let p3 = recv3.scan(&st3, &e3.ephemeral_pub_key(), &e3.metadata()).unwrap();
    assert_eq!((p3.spend, p3.note.bytes()), (SPEND_ACCOUNT, b"own key".as_slice()));
    assert_eq!(frame_account_address(&address_of(&(ProjectivePoint::GENERATOR * p3.stealth_sk))), st3);
    assert!(recv.scan(&st3, &e3.ephemeral_pub_key(), &e3.metadata()).is_none(), "the other 0x02 key does not match");
}

/// The candidate's id is held, not assigned (ERC section 2 at `0bccfa2`): without the
/// `candidate` feature, the registry holds no candidate and the decoder skips an entry
/// listing `0x02` as an unknown suite, whatever its key's length. The sender then pays
/// under the next suite. The id must still be distinct, like every suite id.
#[cfg(not(feature = "candidate"))]
#[test]
fn the_candidate_id_is_skipped_as_unknown() {
    use pqsap_wallet::wallet::{reserved_suite, CANDIDATE_SUITE};
    assert!(by_id(CANDIDATE_SUITE).is_none());
    assert!(!reserved_suite(CANDIDATE_SUITE));
    let r = Receiver::from_seed(&random_seed(), &[XWING]);
    let spend = &r.meta_address().to_bytes()[1..34];
    for candidate_pk in [vec![0u8; 10_804], b"any length".to_vec()] {
        let listing = meta_bytes(spend, &[entry(CANDIDATE_SUITE, &candidate_pk), entry(XWING, &r.keys[0].pk)]);
        let d = MetaAddress::decode(&listing).unwrap();
        assert_eq!(d.skipped, vec![CANDIDATE_SUITE]);
        assert_eq!(d.meta.suites.iter().map(|s| s.0).collect::<Vec<_>>(), vec![XWING]);
        let (s, _) = Wallet::default().choose(&d.meta).expect("the sender pays under the next suite");
        assert_eq!(s.id(), XWING);
    }
    let twice = meta_bytes(spend, &[entry(CANDIDATE_SUITE, b"k"), entry(CANDIDATE_SUITE, b"k"), entry(XWING, &r.keys[0].pk)]);
    assert_eq!(MetaAddress::decode(&twice).unwrap_err(), MetaError::Duplicate(CANDIDATE_SUITE));
    let only = meta_bytes(spend, &[entry(CANDIDATE_SUITE, b"k")]);
    let d = MetaAddress::decode(&only).unwrap();
    assert!(d.meta.suites.is_empty());
    assert!(Wallet::default().choose(&d.meta).is_none(), "an entry listing only 0x02 gets no payment");
}

/// Version 3 (ERC sections 4.1 and 10.5): a 31-byte commitment registered in place of the
/// meta-address, which the receiver delivers off chain. The sender uses a delivered
/// `meta` only while its commitment equals the trusted entry, and the pause rule of
/// section 5 applies to the commitment unchanged.
#[test]
fn version_3_commitment_follows_section_4_1() {
    use pqsap_wallet::spend::Address;
    use pqsap_wallet::wallet::{commitment, parse_st, to_st, DeliveryError, EntryUpdate, Entry, COMMITMENT_LEN};
    let r = Receiver::from_seed(&random_seed(), &[XWING, SECOND]);
    let m = r.meta_address().to_bytes();
    let c = r.commitment();
    assert_eq!((c.len(), c[0]), (COMMITMENT_LEN, 0x03));
    assert_eq!(c, commitment(&m));
    assert_eq!(Entry::decode(&c).unwrap(), Entry::Commitment(c));
    assert_eq!(Entry::decode(&c[..30]).unwrap_err(), MetaError::CommitmentLength(30), "a version 3 value of another length");
    assert_eq!(Entry::decode(&[c.to_vec(), vec![0]].concat()).unwrap_err(), MetaError::CommitmentLength(32));
    assert_eq!(MetaAddress::decode(&c).unwrap_err(), MetaError::IsCommitment);
    assert!(matches!(Entry::decode(&m).unwrap(), Entry::Meta(_)));
    assert_eq!(parse_st(&to_st("eth", &m)).unwrap(), m);
    assert!(parse_st("st:eth:1234").is_none() && parse_st("eth:0x12").is_none());

    let who: Address = [7u8; 20];
    let mut sender = Wallet::default();
    assert_eq!(sender.update_entry(&who, &c), EntryUpdate::Accepted);
    assert!(sender.entry(&who).is_none(), "a version 3 entry and no meta that matches it: not used");
    let other = Receiver::from_seed(&random_seed(), &[XWING, SECOND]).meta_address().to_bytes();
    assert_eq!(sender.deliver(&who, &other), Err(DeliveryError::Mismatch));
    assert_eq!(sender.deliver(&who, &c), Err(DeliveryError::Mismatch), "a meta that is itself version 3 never matches");
    assert!(sender.entry(&who).is_none());
    sender.deliver(&who, &parse_st(&to_st("eth", &m)).unwrap()).unwrap();
    let got = sender.entry(&who).unwrap();
    assert_eq!(got, r.meta_address());
    let (stealth, env) = sender.pay(&got, b"off chain").unwrap();
    let w = Wallet { receiver: Some(r.clone()), ..Default::default() };
    let p = w.scan(&stealth, &env.ephemeral_pub_key(), &env.metadata()).expect("the receiver finds it");
    assert_eq!(p.suite, XWING);

    // A new commitment: the old meta no longer counts, even though it is still held.
    let r2 = r.clone().listing_spends(&[SPEND_ACCOUNT, SPEND_EOA]);
    let (m2, c2) = (r2.meta_address().to_bytes(), r2.commitment());
    assert_ne!(c2, c);
    assert_eq!(sender.update_entry(&who, &c2), EntryUpdate::Accepted);
    assert!(sender.entry(&who).is_none(), "a meta matching the superseded commitment is not used");
    assert_eq!(sender.deliver(&who, &m), Err(DeliveryError::Mismatch));
    sender.deliver(&who, &m2).unwrap();
    assert_eq!(sender.entry(&who).unwrap(), r2.meta_address());

    // A trusted entry that is a meta-address takes no delivery.
    let mut plain = Wallet::default();
    plain.update_entry(&who, &m);
    assert_eq!(plain.deliver(&who, &m), Err(DeliveryError::NotACommitment));

    // The pause rule over commitment changes.
    sender.ecdsa_broken = true;
    let forged = Receiver::from_seed(&random_seed(), &[XWING]);
    assert!(matches!(sender.update_entry(&who, &forged.commitment()), EntryUpdate::Paused(_)));
    assert!(sender.entry(&who).is_none());
    assert_eq!(sender.deliver(&who, &forged.meta_address().to_bytes()), Err(DeliveryError::NoTrustedEntry));
    assert_eq!(sender.update_entry(&who, &c2), EntryUpdate::Unchanged);
    assert_eq!(sender.entry(&who).unwrap(), r2.meta_address(), "payments resume under the trusted commitment");
}
