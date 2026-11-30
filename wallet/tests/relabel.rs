//! Scenario 4 off chain, where it can be made sharp: an envelope relabelled with
//! another suite's id. Two suites with the same ciphertext format and the *same*
//! key pair (X-Wing under ids 0x01 and 0x7e) isolate the KDF binding: decapsulation
//! succeeds under either id, so only the suite id in the KDF can refuse the
//! relabel. A control suite that labels itself 0x7e but binds 0x01 accepts it,
//! which shows the test can fail.

use pqsap_wallet::kem::{Bound, Kem, KemBytes};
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
    fn pk_to_bytes(pk: &Self::Pk) -> Vec<u8> { XWing::pk_to_bytes(pk) }
    fn pk_from_bytes(b: &[u8]) -> Option<Self::Pk> { XWing::pk_from_bytes(b) }
    fn sk_to_bytes(sk: &Self::Sk) -> Vec<u8> { XWing::sk_to_bytes(sk) }
    fn sk_from_bytes(b: &[u8]) -> Option<Self::Sk> { XWing::sk_from_bytes(b) }
    fn ct_to_bytes(ct: &Self::Ct) -> Vec<u8> { XWing::ct_to_bytes(ct) }
    fn ct_from_bytes(b: &[u8]) -> Option<Self::Ct> { XWing::ct_from_bytes(b) }
    fn ss_to_bytes(ss: &Self::Ss) -> Vec<u8> { XWing::ss_to_bytes(ss) }
    fn coins_from_seed(s: &[u8; 32]) -> Self::Coins { XWing::coins_from_seed(s) }
}
impl SuiteDef for Unbound {
    const ID: u8 = 0x7e;
    const NAME: &'static str = "X-Wing labelled 0x7e, bound to 0x01";
    fn kem_correctness_failures(n: usize) -> usize { XWing::kem_correctness_failures(n) }
}

/// Relabels `n` X-Wing envelopes to `to` and scans them with `receiver` holding
/// the same key pair: (accepted by the SAP's view tag and stealth address check,
/// accepted with the note opened).
fn relabelled(to: u8, n: usize, receiver: &dyn DynSuite) -> (usize, usize) {
    let original: &dyn DynSuite = &SuiteImpl::<XWing>::NEW;
    let (mut sap_accepted, mut accepted) = (0, 0);
    for _ in 0..n {
        let key_seed = random_seed(); // the same viewing key pair under both ids
        let (pk, _) = original.keygen(&key_seed);
        let (_, sk) = receiver.keygen(&key_seed);
        let ssk = scalar_from_seed(&random_seed());
        let (stealth, env) = original.send(&pk, &spend_pub(&ssk), b"note", &random_seed()).unwrap();
        let forged = Envelope { suite: to, ..env };
        sap_accepted += receiver.scan_sap(&sk, &spend_pub(&ssk), &stealth, &forged) as usize;
        accepted += receiver.scan(&sk, &spend_pub(&ssk), &stealth, &forged).is_some() as usize;
    }
    (sap_accepted, accepted)
}

#[test]
fn relabel_to_a_suite_with_the_same_key_and_format_is_refused_by_the_kdf() {
    // The KDF binding alone refuses it: the SAP's own check fails.
    assert_eq!(relabelled(0x7e, 1000, &SuiteImpl::<XWing7e>::NEW), (0, 0));
}

#[test]
fn control_without_the_kdf_binding_passes_the_sap_check_and_only_the_note_refuses_it() {
    // Without the binding the SAP accepts the relabelled envelope (the receiver
    // would take the stealth address as paid under 0x7e); the sealed note's
    // associated data, which covers the suite id, is then the only refusal.
    assert_eq!(relabelled(0x7e, 100, &SuiteImpl::<Unbound>::NEW), (100, 0));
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
