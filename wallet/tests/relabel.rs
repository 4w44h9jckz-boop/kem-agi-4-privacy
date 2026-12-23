//! Scenario 4 off chain, where it can be made sharp: an envelope relabelled with
//! another suite's id. Two suites with the same ciphertext format and the *same*
//! key pair (X-Wing under ids 0x01 and 0x7e) isolate the KDF binding: decapsulation
//! succeeds under either id, so only the suite id in the KDF can refuse the
//! relabel. A control suite that labels itself 0x7e but binds 0x01 reports it as a
//! payment, which shows the test can fail.

use pqsap_wallet::kem::{Bound, Kem, KemBytes, Prepare};
use pqsap_wallet::spend::scalar_from_seed;
use pqsap_wallet::suite::{random_seed, spend_pub, DynSuite, Envelope, SuiteDef, SuiteImpl};
use pqsap_wallet::suites::xwing::{XWing, XWingKem};
use pqsap_wallet::suites::SUITES;

type XWing7e = Bound<XWingKem, 0x7e>;

/// Labelled 0x7e, but its KDF binds 0x01: what a wallet without the binding does.
struct Unbound;
impl Kem for Unbound {
    type Pk = <XWing as Kem>::Pk;
    type Sk = <XWing as Kem>::Sk;
    type Ct = <XWing as Kem>::Ct;
    type Ss = <XWing as Kem>::Ss;
    type Coins = <XWing as Kem>::Coins;
    fn keygen(c: &Self::Coins) -> (Self::Pk, Self::Sk) {
        XWing::keygen(c)
    }
    fn encaps(pk: &Self::Pk, c: &Self::Coins) -> (Self::Ss, Self::Ct) {
        XWing::encaps(pk, c)
    }
    fn decaps(sk: &Self::Sk, ct: &Self::Ct) -> Self::Ss {
        XWing::decaps(sk, ct)
    }
}
impl KemBytes for Unbound {
    const CT_LEN: usize = XWing::CT_LEN;
    const PK_LEN: usize = XWing::PK_LEN;
    fn pk_to_bytes(pk: &Self::Pk) -> Vec<u8> { XWing::pk_to_bytes(pk) }
    fn pk_from_bytes(b: &[u8]) -> Option<Self::Pk> { XWing::pk_from_bytes(b) }
    fn sk_to_bytes(sk: &Self::Sk) -> Vec<u8> { XWing::sk_to_bytes(sk) }
    fn sk_from_bytes(b: &[u8]) -> Option<Self::Sk> { XWing::sk_from_bytes(b) }
    fn ct_to_bytes(ct: &Self::Ct) -> Vec<u8> { XWing::ct_to_bytes(ct) }
    fn ct_from_bytes(b: &[u8]) -> Option<Self::Ct> { XWing::ct_from_bytes(b) }
    fn ss_to_bytes(ss: &Self::Ss) -> Vec<u8> { XWing::ss_to_bytes(ss) }
    fn coins_from_seed(s: &[u8; 32]) -> Self::Coins { XWing::coins_from_seed(s) }
}
impl Prepare for Unbound {
    type Prepared = <XWing as Prepare>::Prepared;
    fn prepare(sk: &Self::Sk) -> Option<Self::Prepared> { XWing::prepare(sk) }
    fn decaps_prepared(k: &Self::Prepared, ct: &Self::Ct) -> Self::Ss { XWing::decaps_prepared(k, ct) }
}
impl SuiteDef for Unbound {
    const ID: u8 = 0x7e;
    const NAME: &'static str = "X-Wing labelled 0x7e, bound to 0x01";
    fn kem_correctness_failures(n: usize) -> usize { XWing::kem_correctness_failures(n) }
    fn raw_encaps(pk: &[u8], seed: &[u8; 32]) -> Option<(Vec<u8>, Vec<u8>)> { XWing::raw_encaps(pk, seed) }
    fn raw_decaps(sk: &[u8], ct: &[u8]) -> Option<Vec<u8>> { XWing::raw_decaps(sk, ct) }
}

/// Relabels `n` X-Wing envelopes to `to` and scans them with `receiver` holding
/// the same key pair: (accepted by the SAP's view tag and stealth address check,
/// reported as a payment, reported with its note opened). The scan on the receiver's
/// prepared key reports the same.
fn relabelled(to: u8, n: usize, receiver: &dyn DynSuite) -> (usize, usize, usize) {
    let original: &dyn DynSuite = &SuiteImpl::<XWing>::NEW;
    let (mut sap_accepted, mut reported, mut opened) = (0, 0, 0);
    for _ in 0..n {
        let key_seed = random_seed(); // the same viewing key pair under both ids
        let (pk, _) = original.keygen(&key_seed);
        let (_, sk) = receiver.keygen(&key_seed);
        let ssk = scalar_from_seed(&random_seed());
        let (stealth, env) = original.send(&pk, &spend_pub(&ssk), b"note", &random_seed()).unwrap();
        let forged = Envelope { suite: to, ..env };
        sap_accepted += receiver.scan_sap(&sk, &spend_pub(&ssk), &stealth, &forged) as usize;
        let got = receiver.scan(&sk, &spend_pub(&ssk), &stealth, &forged);
        let prepared = receiver.prepare(&sk).expect("X-Wing has a prepared form");
        let got_prepared = receiver.scan_prepared(&prepared, &spend_pub(&ssk), &stealth, &forged);
        assert_eq!(got.as_ref().map(|g| (g.tweak, g.note.clone())), got_prepared.map(|g| (g.tweak, g.note)));
        if let Some(got) = got {
            reported += 1;
            opened += matches!(got.note, pqsap_wallet::suite::Note::Opened(_)) as usize;
        }
    }
    (sap_accepted, reported, opened)
}

#[test]
fn relabel_to_a_suite_with_the_same_key_and_format_is_refused_by_the_kdf() {
    // The KDF binding alone refuses it: the SAP's own check fails, nothing is reported.
    assert_eq!(relabelled(0x7e, 1000, &SuiteImpl::<XWing7e>::NEW), (0, 0, 0));
}

#[test]
fn control_without_the_kdf_binding_reports_the_relabelled_envelope_as_a_payment() {
    // Without the binding the SAP accepts the relabelled envelope, and since a
    // matched address is a payment whatever the note says (ERC section 7), the
    // receiver reports it as paid under 0x7e, with its note marked invalid (the
    // note's associated data covers the suite id). The binding is what prevents it.
    assert_eq!(relabelled(0x7e, 100, &SuiteImpl::<Unbound>::NEW), (100, 100, 0));
}

#[test]
fn relabel_between_registered_suites_is_refused_at_parsing() {
    let s = SUITES[0];
    let (pk, _) = s.keygen(&random_seed());
    let (_, env) = s.send(&pk, &spend_pub(&scalar_from_seed(&random_seed())), b"n", &random_seed()).unwrap();
    for other in SUITES.iter().filter(|o| o.id() != s.id()) {
        let forged = Envelope { suite: other.id(), ..env.clone() };
        assert!(Envelope::from_announcement(SUITES, &forged.ephemeral_pub_key(), &forged.metadata()).is_none());
    }
}
