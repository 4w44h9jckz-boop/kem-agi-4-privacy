//! Runs one operation `n` times on fixed inputs, for `scripts/profile.py` to count instructions
//! under callgrind: `profile <build> <kem> <op> <n>`, with build `barriers` (this crate),
//! `plain` (the same programs without value barriers) or `libcrux` (libcrux-ml-kem 0.0.12 and
//! libcrux-kem 0.0.11, the versions the wallet uses), kem `mlkem512`, `mlkem768`, `mlkem1024` or
//! `xwing`, and op `keygen`, `encaps`, `decaps`, or, for `barriers` and `plain` only, `prepare`,
//! `decaps_prepared` (decapsulation with a key prepared before the loop), `prepare_ek` and
//! `encaps_prepared` (encapsulation with a key prepared before the loop). The inputs are those of
//! `speed.rs`, with the same seeds for ML-KEM-512. Everything before the loop is the same for every
//! `n`, so the difference between two values of `n` is the loop alone.
//!
//! `cargo build --release --features plain --example profile`

use kem_ct::{mlkem1024, mlkem512, mlkem768, xwing};
use libcrux_traits::kem::arrayref::Kem as _;
use std::hint::black_box;

macro_rules! mlkem {
    ($m:ident, $ct:ident, $build:expr, $op:expr, $n:expr) => {{
        use libcrux_ml_kem::$m as l;
        let (d, z, m) = ([1u8; 32], [2u8; 32], [3u8; 32]);
        let mut dz = [0u8; 64];
        dz[..32].copy_from_slice(&d);
        dz[32..].copy_from_slice(&z);
        let (ek, dk) = $m::keygen_derand(&d, &z);
        let (ct, _) = $m::encaps_derand(&ek, &m).unwrap();
        let kp = l::generate_key_pair(dz);
        let lct = l::$ct::from(ct);
        let pk = $m::prepare(&dk).unwrap();
        let ppk = kem_ct::plain::$m::prepare(&dk).unwrap();
        let pe = $m::prepare_ek(&ek).unwrap();
        let ppe = kem_ct::plain::$m::prepare_ek(&ek).unwrap();
        for _ in 0..$n {
            match ($build, $op) {
                ("barriers", "keygen") => { black_box($m::keygen_derand(black_box(&d), &z)); }
                ("barriers", "encaps") => { black_box($m::encaps_derand(black_box(&ek), &m).unwrap()); }
                ("barriers", "decaps") => { black_box($m::decaps(black_box(&dk), &ct).unwrap()); }
                ("barriers", "prepare") => { black_box($m::prepare(black_box(&dk)).unwrap()); }
                ("barriers", "decaps_prepared") => { black_box($m::decaps_prepared(black_box(&pk), &ct).unwrap()); }
                ("barriers", "prepare_ek") => { black_box($m::prepare_ek(black_box(&ek)).unwrap()); }
                ("barriers", "encaps_prepared") => { black_box($m::encaps_prepared_derand(black_box(&pe), &m)); }
                ("plain", "keygen") => { black_box(kem_ct::plain::$m::keygen_derand(black_box(&d), &z)); }
                ("plain", "encaps") => { black_box(kem_ct::plain::$m::encaps_derand(black_box(&ek), &m).unwrap()); }
                ("plain", "decaps") => { black_box(kem_ct::plain::$m::decaps(black_box(&dk), &ct).unwrap()); }
                ("plain", "prepare") => { black_box(kem_ct::plain::$m::prepare(black_box(&dk)).unwrap()); }
                ("plain", "decaps_prepared") => { black_box(kem_ct::plain::$m::decaps_prepared(black_box(&ppk), &ct).unwrap()); }
                ("plain", "prepare_ek") => { black_box(kem_ct::plain::$m::prepare_ek(black_box(&ek)).unwrap()); }
                ("plain", "encaps_prepared") => { black_box(kem_ct::plain::$m::encaps_prepared_derand(black_box(&ppe), &m)); }
                ("libcrux", "keygen") => { black_box(l::generate_key_pair(black_box(dz))); }
                ("libcrux", "encaps") => { black_box(l::encapsulate(black_box(kp.public_key()), m)); }
                ("libcrux", "decaps") => { black_box(l::decapsulate(black_box(kp.private_key()), &lct)); }
                _ => panic!("unknown build or operation"),
            }
        }
    }};
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    if a.len() != 5 {
        eprintln!("usage: profile <barriers|plain|libcrux> <mlkem512|mlkem768|mlkem1024|xwing> <keygen|encaps|decaps|prepare|decaps_prepared|prepare_ek|encaps_prepared> <n>");
        std::process::exit(2);
    }
    let (build, kem, op) = (a[1].as_str(), a[2].as_str(), a[3].as_str());
    let n: usize = a[4].parse().expect("n");
    match kem {
        "mlkem512" => mlkem!(mlkem512, MlKem512Ciphertext, build, op, n),
        "mlkem768" => mlkem!(mlkem768, MlKem768Ciphertext, build, op, n),
        "mlkem1024" => mlkem!(mlkem1024, MlKem1024Ciphertext, build, op, n),
        "xwing" => {
            use libcrux_kem::{Algorithm, Ct, PrivateKey};
            let (sk, eseed) = ([4u8; 32], [5u8; 64]);
            let pk = xwing::public_key(&sk);
            let (ct, _) = xwing::encaps_derand(&pk, &eseed).unwrap();
            let lsk = PrivateKey::decode(Algorithm::XWingKemDraft06, &sk).unwrap();
            let lct = Ct::decode(Algorithm::XWingKemDraft06, &ct).unwrap();
            let psk = xwing::prepare(&sk);
            let ppsk = kem_ct::plain::xwing::prepare(&sk);
            let pe = xwing::prepare_ek(&pk).unwrap();
            let ppe = kem_ct::plain::xwing::prepare_ek(&pk).unwrap();
            for _ in 0..n {
                match (build, op) {
                    ("barriers", "keygen") => { black_box(xwing::public_key(black_box(&sk))); }
                    ("barriers", "encaps") => { black_box(xwing::encaps_derand(black_box(&pk), &eseed).unwrap()); }
                    ("barriers", "decaps") => { black_box(xwing::decaps(black_box(&sk), &ct).unwrap()); }
                    ("barriers", "prepare") => { black_box(xwing::prepare(black_box(&sk))); }
                    ("barriers", "decaps_prepared") => { black_box(xwing::decaps_prepared(black_box(&psk), &ct).unwrap()); }
                    ("barriers", "prepare_ek") => { black_box(xwing::prepare_ek(black_box(&pk)).unwrap()); }
                    ("barriers", "encaps_prepared") => { black_box(xwing::encaps_prepared_derand(black_box(&pe), &eseed)); }
                    ("plain", "keygen") => { black_box(kem_ct::plain::xwing::public_key(black_box(&sk))); }
                    ("plain", "encaps") => { black_box(kem_ct::plain::xwing::encaps_derand(black_box(&pk), &eseed).unwrap()); }
                    ("plain", "decaps") => { black_box(kem_ct::plain::xwing::decaps(black_box(&sk), &ct).unwrap()); }
                    ("plain", "prepare") => { black_box(kem_ct::plain::xwing::prepare(black_box(&sk))); }
                    ("plain", "decaps_prepared") => { black_box(kem_ct::plain::xwing::decaps_prepared(black_box(&ppsk), &ct).unwrap()); }
                    ("plain", "prepare_ek") => { black_box(kem_ct::plain::xwing::prepare_ek(black_box(&pk)).unwrap()); }
                    ("plain", "encaps_prepared") => { black_box(kem_ct::plain::xwing::encaps_prepared_derand(black_box(&ppe), &eseed)); }
                    ("libcrux", "keygen") => {
                        let (mut p, mut d) = ([0u8; xwing::PK_LEN], [0u8; 2432]);
                        libcrux_kem::XWing::keygen(&mut p, &mut d, black_box(&sk)).unwrap();
                        black_box(p);
                    }
                    ("libcrux", "encaps") => {
                        let (mut c, mut s) = ([0u8; xwing::CT_LEN], [0u8; 32]);
                        libcrux_kem::XWing::encaps(&mut c, &mut s, black_box(&pk), &eseed).unwrap();
                        black_box((c, s));
                    }
                    ("libcrux", "decaps") => { black_box(lct.decapsulate(black_box(&lsk)).unwrap()); }
                    _ => panic!("unknown build or operation"),
                }
            }
        }
        _ => panic!("unknown KEM"),
    }
}
