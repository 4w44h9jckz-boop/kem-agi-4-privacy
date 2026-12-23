//! A scan on several cores with each backend of the wallet's prepared keys (PLAN 16.15): `kem-ct`'s
//! prepared decapsulation and note 000003's library (src/suites/fastpq.rs), on the same inputs and
//! with the same harness as spec/kem/rust/examples/scan.rs, so that one run gives both on one
//! machine. Usage:
//!
//!     cargo run --release --example scan_backends -- BATCH ROUNDS MAX_THREADS
//!
//! Rows, each for T from 1 to MAX_THREADS: ML-KEM-768 and ML-KEM-1024 on a prepared key
//! (`kem_ct::<kem>::decaps_prepared`, `fastpq::<kem>_decaps`), X-Wing as suite 0x01 decapsulates
//! on a prepared key (`xwing::decaps_prepared_checked`, `fastpq::xwing_decaps`, both with the
//! suite's low-order check), and the scan of suites 0x01 and 0x03 on a prepared viewing key
//! (`DynSuite::scan_under_prepared`) of announcements to another receiver, which decapsulates,
//! binds the secret and compares the view tag, and for one in 256 the address. Keys are prepared
//! before the scans and their preparation is not timed. Every result is checked: the shared
//! secret against encapsulation's, and no announcement found. Without the library only the
//! `kem-ct` rows are printed. The first line gives `fastpq_cpu()`. Prints one JSON line per row.

use kem_ct::{mlkem1024, mlkem768, xwing};
use pqsap_wallet::spend::SPEND_EOA;
use pqsap_wallet::suite::{Backend, Envelope};
use pqsap_wallet::suites::{by_id, fastpq};
use pqsap_wallet::wallet::Receiver;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

/// The harness of spec/kem/rust/examples/scan.rs: T threads take the next input from a shared
/// counter; one warm-up scan, then the median of ROUNDS timed scans.
fn scan<C: Sync, S: PartialEq + Sync + Send + Copy>(name: &str, cts: &[(C, S)], rounds: usize, max_threads: usize, decaps: impl Fn(&C) -> S + Sync) {
    for threads in 1..=max_threads {
        let run = || {
            let next = AtomicUsize::new(0);
            std::thread::scope(|sc| {
                let hs: Vec<_> = (0..threads)
                    .map(|_| {
                        sc.spawn(|| loop {
                            let i = next.fetch_add(1, Ordering::Relaxed);
                            let Some((c, s)) = cts.get(i) else { break true };
                            if decaps(c) != *s {
                                break false;
                            }
                        })
                    })
                    .collect();
                assert!(hs.into_iter().all(|h| h.join().unwrap()), "{name}: a result differs");
            })
        };
        run();
        let mut t: Vec<f64> = (0..rounds)
            .map(|_| {
                let s = Instant::now();
                run();
                s.elapsed().as_secs_f64()
            })
            .collect();
        t.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let m = t[rounds / 2];
        println!(
            "{}",
            serde_json::json!({"kem": name, "threads": threads, "batch": cts.len(), "rounds": rounds,
                "median_scan_s": m, "decaps_per_s": cts.len() as f64 / m})
        );
    }
}

fn main() {
    let args: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("number")).collect();
    let (batch, rounds, max_threads) = match args[..] {
        [b, r, t] => (b, r, t),
        _ => {
            eprintln!("usage: scan_backends BATCH ROUNDS MAX_THREADS");
            std::process::exit(2);
        }
    };
    let cpu = fastpq::cpu();
    println!(
        "{}",
        serde_json::json!({"fastpq": {"available": fastpq::available(), "commit": fastpq::COMMIT,
            "cpu": cpu, "target": cpu.map(fastpq::target_name)}})
    );
    // The inputs of spec/kem/rust/examples/scan.rs.
    let seed = |i: usize, tag: u8| -> [u8; 64] {
        let mut s = [tag; 64];
        s[..8].copy_from_slice(&(i as u64).to_le_bytes());
        s
    };
    macro_rules! mlkem {
        ($m:ident, $prepare:path, $decaps:path) => {{
            let (ek, dk) = $m::keygen_derand(&[1u8; 32], &[2u8; 32]);
            let cts: Vec<_> = (0..batch)
                .map(|i| {
                    let m: [u8; 32] = seed(i, 3)[..32].try_into().unwrap();
                    $m::encaps_derand(&ek, &m).unwrap()
                })
                .collect();
            let key = $m::prepare(&dk).unwrap();
            scan(concat!(stringify!($m), " kem-ct prepared"), &cts, rounds, max_threads, |c| $m::decaps_prepared(&key, c).unwrap());
            if let Some(key) = $prepare(&dk) {
                scan(concat!(stringify!($m), " fastpq"), &cts, rounds, max_threads, |c| $decaps(&key, c).unwrap());
            }
        }};
    }
    mlkem!(mlkem768, fastpq::mlkem768_prepare, fastpq::mlkem768_decaps);
    mlkem!(mlkem1024, fastpq::mlkem1024_prepare, fastpq::mlkem1024_decaps);
    let sk = [4u8; 32];
    let pk = xwing::public_key(&sk);
    let cts: Vec<_> = (0..batch).map(|i| xwing::encaps_derand(&pk, &seed(i, 5)).unwrap()).collect();
    let key = xwing::prepare(&sk);
    scan("xwing kem-ct prepared", &cts, rounds, max_threads, |c| pqsap_wallet::suites::xwing::decaps_prepared_checked(&key, c).unwrap());
    if let Some(key) = fastpq::xwing_prepare(&sk) {
        scan("xwing fastpq", &cts, rounds, max_threads, |c| fastpq::xwing_decaps(&key, c).unwrap());
    }

    // The suites' scan: a receiver with fixed keys, and announcements to another receiver.
    let r = Receiver::from_seed(&[6u8; 32], &[0x01, 0x03]);
    let other = Receiver::from_seed(&[7u8; 32], &[0x01, 0x03]);
    let spends = [(SPEND_EOA, r.spend_pub())];
    for id in [0x01u8, 0x03] {
        let s = by_id(id).unwrap();
        let view_pk = &other.keys.iter().find(|k| k.id == id).unwrap().pk;
        let view_sk = r.keys.iter().find(|k| k.id == id).unwrap().sk();
        let envs: Vec<((pqsap_wallet::spend::Address, Envelope), bool)> = (0..batch)
            .map(|i| {
                let e: [u8; 32] = seed(i, 8)[..32].try_into().unwrap();
                (s.send(view_pk, &other.spend_pub(), b"", &e).unwrap(), false)
            })
            .collect();
        for (backend, label) in [(Backend::KemCt, "kem-ct prepared"), (Backend::FastPq, "fastpq")] {
            let Some(key) = s.prepare_on(view_sk, backend) else { continue };
            let name = format!("suite {id:#04x} scan, {label}");
            scan(&name, &envs, rounds, max_threads, |(stealth, env)| s.scan_under_prepared(&key, &spends, stealth, env).is_some());
        }
    }
}
