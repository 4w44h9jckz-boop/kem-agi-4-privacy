//! The scan on prepared viewing keys (`kem::Prepare`, `DynSuite::prepare`, `SuiteKeys`) against
//! the scan on the encoded keys, which decapsulates with the suite's `decaps` each time: the same
//! shared secrets, the same scan results and the same payments, on random announcements to the
//! receiver, to another receiver, and with changed or random ciphertexts. Each test runs on both
//! backends of suites 0x01 and 0x03, `kem-ct` and, in a build that has it, note 000003's library
//! (`suite::Backend::FastPq`, src/suites/fastpq.rs). In a test binary of its own, since
//! `tests/wallet.rs` counts decapsulations across the process.

use k256::Scalar;
use pqsap_wallet::kem::{correct_at, KemBytes, Own, PreparedDecaps, PreparedKem};
use pqsap_wallet::spend::{scalar_from_seed, Address, SPEND_ACCOUNT, SPEND_EOA};
use pqsap_wallet::suite::{random_seed, spend_pub, Backend, Envelope, Note};
use pqsap_wallet::suites::fastpq::{self, FastPq};
use pqsap_wallet::suites::mlkem1024::MlKem1024;
use pqsap_wallet::suites::xwing::XWingKem;
use pqsap_wallet::suites::{by_id, SUITES};
use pqsap_wallet::wallet::{Payment, Receiver, Wallet};

const XWING: u8 = 0x01;
const SECOND: u8 = 0x03;

fn random_bytes(n: usize) -> Vec<u8> {
    (0..n).map(|_| rand::random()).collect()
}

/// The backends whose keys the tests prepare: `kem-ct`, and the library where this build has it.
fn backends() -> Vec<Backend> {
    if fastpq::available() {
        vec![Backend::KemCt, Backend::FastPq]
    } else {
        eprintln!("this build has no fastpq library: the tests run on kem-ct's prepared keys only");
        vec![Backend::KemCt]
    }
}

/// `B::decaps_prepared(B::prepare(sk), ct) == decaps(sk, ct)` on `n` random keys of `K`, each with
/// the honest ciphertext, the same with one bit flipped, another receiver's ciphertext and random
/// bytes, and, given the offset of X-Wing's X25519 part, a ciphertext whose X25519 part is the
/// all-zero point. `PreparedKem<K, B>` is correct on `n` other random cases.
fn kem_agrees<K: KemBytes<Coins = [u8; 32], Ct = Vec<u8>, Ss = [u8; 32]>, B: PreparedDecaps<K>>(n: usize, x25519_at: Option<usize>) {
    for i in 0..n {
        let (pk, sk) = K::keygen(&random_seed());
        let key = B::prepare(&sk).expect("a prepared form");
        let (ss, ct) = K::encaps(&pk, &random_seed());
        assert_eq!(B::decaps_prepared(&key, &ct), ss);
        let mut flipped = ct.clone();
        flipped[(i * 97) % K::CT_LEN] ^= 1 << (i % 8);
        let other = K::encaps(&K::keygen(&random_seed()).0, &random_seed()).1;
        let mut cts = vec![ct, flipped, other, random_bytes(K::CT_LEN)];
        if let Some(at) = x25519_at {
            let mut low = cts[0].clone();
            low[at..].fill(0);
            assert_eq!(K::decaps(&sk, &low), [0u8; 32], "the suite's check on a low-order X25519 part");
            cts.push(low);
        }
        for c in &cts {
            assert_eq!(B::decaps_prepared(&key, c), K::decaps(&sk, c), "case {i}");
        }
        assert!(correct_at::<PreparedKem<K, B>>(&random_seed(), &random_seed()));
    }
}

#[test]
fn prepared_decapsulation_returns_what_decaps_returns() {
    kem_agrees::<XWingKem, Own>(300, Some(1088));
    kem_agrees::<MlKem1024, Own>(300, None);
    if backends().contains(&Backend::FastPq) {
        kem_agrees::<XWingKem, FastPq>(300, Some(1088));
        kem_agrees::<MlKem1024, FastPq>(300, None);
    }
}

/// The suites on `kem-ct` prepare their own keys and no other, on each backend: a key that does
/// not parse is not prepared, a key another suite prepared does not decapsulate under this one,
/// and the backends' keys give the same secrets. Without the library no suite prepares a key on
/// `Backend::FastPq`.
#[test]
fn each_suite_prepares_its_own_keys() {
    for (s, backend) in SUITES.iter().flat_map(|s| [(s, Backend::KemCt), (s, Backend::FastPq)]) {
        let (pk, sk) = s.keygen(&random_seed());
        let Some(key) = s.prepare_on(&sk, backend) else {
            assert!(![XWING, SECOND].contains(&s.id()) || (backend == Backend::FastPq && !fastpq::available()), "{} prepares keys on {backend:?}", s.name());
            continue;
        };
        assert_eq!(key.backend(), backend);
        let spend = spend_pub(&scalar_from_seed(&random_seed()));
        let (_, env) = s.send(&pk, &spend, b"note", &random_seed()).unwrap();
        assert!(s.decaps_prepared_only(&key, &env.ct).is_some());
        assert_eq!(s.decaps_prepared_only(&key, &env.ct), s.decaps_only(&sk, &env.ct));
        assert!(s.decaps_prepared_only(&key, &env.ct[1..]).is_none(), "a ciphertext of the wrong length");
        assert!(s.prepare_on(&sk[1..], backend).is_none() && s.prepare_on(&[sk.clone(), vec![0]].concat(), backend).is_none());
        if s.id() == SECOND {
            // The suite's key is the public key's digest (32 bytes), then FIPS 203's dk, whose
            // H(ek) starts at 768k + 32: changed, the hash check refuses it.
            let mut bad = sk.clone();
            bad[32 + 768 * 4 + 32 + 5] ^= 1;
            assert!(s.prepare_on(&bad, backend).is_none() && s.decaps_only(&bad, &env.ct).is_none());
        }
        for (o, ob) in SUITES.iter().filter(|o| o.id() != s.id()).flat_map(|o| [(o, Backend::KemCt), (o, Backend::FastPq)]) {
            let (_, osk) = o.keygen(&random_seed());
            if let Some(okey) = o.prepare_on(&osk, ob) {
                assert!(s.decaps_prepared_only(&okey, &env.ct).is_none());
            }
        }
    }
}

/// What a payment the wallet reports consists of.
fn view(p: &Option<Payment>) -> Option<(u8, u8, Address, Note, Scalar, bool)> {
    p.as_ref().map(|p| (p.suite, p.spend, p.stealth, p.note.clone(), p.stealth_sk, p.exposed))
}

/// The announcements of [`prepared_scan_finds_the_same_payments`], by kind.
const KINDS: [&str; 9] = [
    "to the receiver under spending scheme 0x01",
    "to the receiver under spending scheme 0x02, with its own spending key",
    "to the receiver's older viewing key, kept after a rotation",
    "to the receiver, with no note",
    "to the receiver, with the note changed",
    "to another receiver",
    "to the receiver, with one bit of the KEM ciphertext flipped",
    "random bytes as the KEM ciphertext",
    "X-Wing: the X25519 part of the ciphertext set to the all-zero point; ML-KEM-1024: the view tag changed",
];

/// The receiver's scan on its prepared viewing keys (`Wallet::scan`) finds what the scan on the
/// encoded keys finds (`Receiver::without_prepared_keys`), with the same spending scheme, note
/// and stealth key, on 450 random announcements per suite and backend, 50 of each kind in
/// `KINDS`. The first five kinds are payments to the receiver and both scans report all of them;
/// neither reports any of the other four.
#[test]
fn prepared_scan_finds_the_same_payments() {
    for backend in backends() {
        scan_on(backend);
    }
}

fn scan_on(backend: Backend) {
    let mut r = Receiver::from_seed(&random_seed(), &[XWING, SECOND]).listing_spends(&[SPEND_EOA, SPEND_ACCOUNT]);
    let j = r.spends.iter().position(|x| x.0 == SPEND_ACCOUNT).unwrap();
    r.spends[j].1 = scalar_from_seed(&random_seed());
    let old = Receiver::from_seed(&random_seed(), &[XWING, SECOND]);
    r.keys.extend(old.keys.iter().cloned());
    assert!(r.keys.iter().all(|k| k.backend() == Some(Backend::KemCt)), "suites 0x01 and 0x03 run on kem-ct, which prepares keys");
    let r = r.with_backend(backend);
    assert!(r.keys.iter().all(|k| k.backend() == Some(backend)));
    let prepared = Wallet { receiver: Some(r.clone()), ..Default::default() };
    let plain_receiver = r.clone().without_prepared_keys();
    assert!(plain_receiver.keys.iter().all(|k| !k.is_prepared()));
    let plain = Wallet { receiver: Some(plain_receiver), ..Default::default() };
    let other = Receiver::from_seed(&random_seed(), &[XWING, SECOND]);
    let spend = |id: u8| spend_pub(&r.spends.iter().find(|x| x.0 == id).unwrap().1);
    let view_pk = |rc: &Receiver, id: u8| rc.keys.iter().find(|k| k.id == id).unwrap().pk.clone();
    for id in [XWING, SECOND] {
        let s = by_id(id).unwrap();
        let mut found = [0usize; KINDS.len()];
        for i in 0..50 * KINDS.len() {
            let kind = i % KINDS.len();
            let note = format!("payment {i}").into_bytes();
            let (stealth, mut env): (Address, Envelope) = match kind {
                1 => s.send_under(&view_pk(&r, id), SPEND_ACCOUNT, &spend(SPEND_ACCOUNT), &note, &random_seed()),
                2 => s.send_under(&view_pk(&old, id), SPEND_EOA, &spend(SPEND_EOA), &note, &random_seed()),
                5 => s.send_under(&view_pk(&other, id), SPEND_EOA, &other.spend_pub(), &note, &random_seed()),
                _ => s.send_under(&view_pk(&r, id), SPEND_EOA, &spend(SPEND_EOA), &note, &random_seed()),
            }
            .unwrap();
            match kind {
                3 => env.sealed.clear(),
                4 => *env.sealed.last_mut().unwrap() ^= 1,
                6 => env.ct[(i * 97) % s.ct_len()] ^= 1 << (i % 8),
                7 => env.ct = random_bytes(s.ct_len()),
                8 if id == XWING => env.ct[1088..].fill(0),
                8 => env.tag ^= 1,
                _ => {}
            }
            let (eph, meta) = (env.ephemeral_pub_key(), env.metadata());
            let got = prepared.scan(&stealth, &eph, &meta);
            assert_eq!(view(&got), view(&plain.scan(&stealth, &eph, &meta)), "suite {id:#04x} on {backend:?}, {}", KINDS[kind]);
            if let Some(p) = &got {
                let want = match kind {
                    3 => Note::Absent,
                    4 => Note::Invalid,
                    _ => Note::Opened(note),
                };
                assert_eq!((p.spend, &p.note), (if kind == 1 { SPEND_ACCOUNT } else { SPEND_EOA }, &want), "{}", KINDS[kind]);
            }
            found[kind] += got.is_some() as usize;
        }
        assert_eq!(found, [50, 50, 50, 50, 50, 0, 0, 0, 0], "suite {id:#04x} on {backend:?}");
    }
}
