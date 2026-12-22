//! A scan on several cores (PLAN 16.9): decapsulate a batch of ciphertexts with one receiver's
//! key on T threads (`std::thread::scope`), for T from 1 to the number given, and report the
//! throughput. Each thread takes the next ciphertext from a shared counter, so a slower core
//! takes fewer. Each announcement decapsulates on its own, so the threads share nothing but the
//! counter and the read-only key and ciphertexts. Each KEM runs twice: with `decaps` on the
//! decapsulation key, and with `decaps_prepared` on a key prepared once before the scans
//! (PLAN 16.1), whose preparation is not timed. Usage:
//!
//!     cargo run --release --example scan -- BATCH ROUNDS MAX_THREADS
//!
//! For each KEM and each T: ROUNDS timed scans of the whole batch after one warm-up scan; the
//! median scan time gives decapsulations per second. Every result is checked against the key that
//! encapsulation returned. Prints one JSON line per KEM and thread count.

use kem_ct::{mlkem1024, mlkem768, xwing};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

fn scan<C: Sync, S: PartialEq + Sync + Send + Copy>(
    name: &str,
    cts: &[(C, S)],
    rounds: usize,
    max_threads: usize,
    decaps: impl Fn(&C) -> S + Sync,
) {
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
                assert!(hs.into_iter().all(|h| h.join().unwrap()), "{name}: a decapsulation differs");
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
            eprintln!("usage: scan BATCH ROUNDS MAX_THREADS");
            std::process::exit(2);
        }
    };
    // Fixed inputs: one receiver, and BATCH ciphertexts from distinct encapsulation randomness.
    let seed = |i: usize, tag: u8| -> [u8; 64] {
        let mut s = [tag; 64];
        s[..8].copy_from_slice(&(i as u64).to_le_bytes());
        s
    };
    macro_rules! mlkem {
        ($m:ident) => {{
            let (ek, dk) = $m::keygen_derand(&[1u8; 32], &[2u8; 32]);
            let cts: Vec<_> = (0..batch)
                .map(|i| {
                    let m: [u8; 32] = seed(i, 3)[..32].try_into().unwrap();
                    $m::encaps_derand(&ek, &m).unwrap()
                })
                .collect();
            scan(stringify!($m), &cts, rounds, max_threads, |c| $m::decaps(&dk, c).unwrap());
            let key = $m::prepare(&dk).unwrap();
            let name = concat!(stringify!($m), " prepared");
            scan(name, &cts, rounds, max_threads, |c| $m::decaps_prepared(&key, c).unwrap());
        }};
    }
    mlkem!(mlkem768);
    mlkem!(mlkem1024);
    let sk = [4u8; 32];
    let pk = xwing::public_key(&sk);
    let cts: Vec<_> = (0..batch).map(|i| xwing::encaps_derand(&pk, &seed(i, 5)).unwrap()).collect();
    scan("xwing", &cts, rounds, max_threads, |c| xwing::decaps(&sk, c).unwrap());
    let key = xwing::prepare(&sk);
    scan("xwing prepared", &cts, rounds, max_threads, |c| xwing::decaps_prepared(&key, c).unwrap());
}
