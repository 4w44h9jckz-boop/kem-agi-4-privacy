//! Time one printed program on words, as `ctc/time.py` times the C that `emit-c` prints for it
//! (PLAN 16.8). Usage:
//!
//!     cargo run --release --features printed[,plain] --example printed_time -- PROG INPUTS N [--plain]
//!
//! INPUTS is a JSON file `{"arrays": [[w, ...], ...]}`: every array of the program, inputs and
//! outputs, in the order of its signature, as `emit-c`'s `.in` file gives them. Before each call
//! every array is restored from those words, outside the timed region; each call is timed alone
//! with `Instant` (CLOCK_MONOTONIC on Linux). After WARMUP calls, N calls are timed. Prints one JSON
//! line: the median and minimum in microseconds, and the arrays after the last call.

use std::time::Instant;

const WARMUP: usize = 50;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 4 {
        eprintln!("usage: printed_time PROG INPUTS N [--plain]");
        std::process::exit(2);
    }
    let (prog, inputs, n) = (&args[1], &args[2], args[3].parse::<usize>().expect("N"));
    let plain = args.iter().any(|a| a == "--plain");
    let f = kem_ct::printed(plain, prog).unwrap_or_else(|| {
        eprintln!("no printed program {prog} (plain: {plain})");
        std::process::exit(2);
    });
    let v: serde_json::Value = serde_json::from_str(&std::fs::read_to_string(inputs).expect("read")).expect("json");
    let saved: Vec<Vec<u64>> = v["arrays"]
        .as_array()
        .expect("arrays")
        .iter()
        .map(|a| a.as_array().expect("array").iter().map(|w| w.as_u64().expect("word")).collect())
        .collect();
    let mut arrays = saved.clone();
    let mut t = Vec::with_capacity(n);
    for i in 0..WARMUP + n {
        for (a, s) in arrays.iter_mut().zip(&saved) {
            a.copy_from_slice(s);
        }
        let s = Instant::now();
        f(std::hint::black_box(&mut arrays));
        let us = s.elapsed().as_secs_f64() * 1e6;
        if i >= WARMUP {
            t.push(us);
        }
    }
    t.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let out = serde_json::json!({
        "prog": prog,
        "build": if plain { "rust, no barriers" } else { "rust" },
        "calls": n,
        "median_us": t[n / 2],
        "min_us": t[0],
        "arrays": arrays,
    });
    println!("{out}");
}
