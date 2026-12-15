//! Runs one operation of this crate `n` times on fixed inputs, for `scripts/optimize.py` to count
//! instructions under callgrind: `score <kem> <op> <n>`, with kem `mlkem768`, `mlkem1024` or
//! `xwing` and op `keygen`, `encaps` or `decaps`. The inputs are those of `profile.rs` and
//! `speed.rs`, so the counts are its `barriers` counts. It needs no feature, so it builds the
//! default crate only. Everything before the loop is the same for every `n`.
//!
//! `cargo build --release --example score`

use kem_ct::{mlkem1024, mlkem768, xwing};
use std::hint::black_box;

macro_rules! mlkem {
    ($m:ident, $op:expr, $n:expr) => {{
        let (d, z, m) = ([1u8; 32], [2u8; 32], [3u8; 32]);
        let (ek, dk) = $m::keygen_derand(&d, &z);
        let (ct, _) = $m::encaps_derand(&ek, &m).unwrap();
        for _ in 0..$n {
            match $op {
                "keygen" => { black_box($m::keygen_derand(black_box(&d), &z)); }
                "encaps" => { black_box($m::encaps_derand(black_box(&ek), &m).unwrap()); }
                "decaps" => { black_box($m::decaps(black_box(&dk), &ct).unwrap()); }
                _ => panic!("unknown operation"),
            }
        }
    }};
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 4 {
        eprintln!("usage: score <mlkem768|mlkem1024|xwing> <keygen|encaps|decaps> <n>");
        std::process::exit(2);
    }
    let (kem, op) = (a[1].as_str(), a[2].as_str());
    let n: usize = a[3].parse().expect("n");
    match kem {
        "mlkem768" => mlkem!(mlkem768, op, n),
        "mlkem1024" => mlkem!(mlkem1024, op, n),
        "xwing" => {
            let (sk, eseed) = ([4u8; 32], [5u8; 64]);
            let pk = xwing::public_key(&sk);
            let (ct, _) = xwing::encaps_derand(&pk, &eseed).unwrap();
            for _ in 0..n {
                match op {
                    "keygen" => { black_box(xwing::public_key(black_box(&sk))); }
                    "encaps" => { black_box(xwing::encaps_derand(black_box(&pk), &eseed).unwrap()); }
                    "decaps" => { black_box(xwing::decaps(black_box(&sk), &ct).unwrap()); }
                    _ => panic!("unknown operation"),
                }
            }
        }
        _ => panic!("unknown KEM"),
    }
}
