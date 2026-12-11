//! Time per operation, this crate against libcrux-ml-kem 0.0.12 and libcrux-kem 0.0.11 (the
//! versions the wallet uses), on fixed inputs: the median of `ROUNDS` runs of `BATCH` calls.
//! `cargo run --release --example speed`; with `--features plain`, also the same programs
//! without value barriers (`kem_ct::plain`).

use kem_ct::{mlkem1024, mlkem768, xwing};
use libcrux_traits::kem::arrayref::Kem as _;
use std::hint::black_box;
use std::time::Instant;

const ROUNDS: usize = 21;
const BATCH: usize = 50;

fn time(name: &str, mut f: impl FnMut()) -> f64 {
    let mut t: Vec<f64> = (0..ROUNDS)
        .map(|_| {
            let s = Instant::now();
            for _ in 0..BATCH {
                f();
            }
            s.elapsed().as_secs_f64() * 1e6 / BATCH as f64
        })
        .collect();
    t.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let m = t[ROUNDS / 2];
    println!("{name:<40} {m:>10.1} us");
    m
}

macro_rules! mlkem {
    ($m:ident, $l:ident, $ct:ident) => {{
        use libcrux_ml_kem::$l as l;
        let (d, z, m) = ([1u8; 32], [2u8; 32], [3u8; 32]);
        let mut dz = [0u8; 64];
        dz[..32].copy_from_slice(&d);
        dz[32..].copy_from_slice(&z);
        let (ek, dk) = $m::keygen_derand(&d, &z);
        let (ct, _) = $m::encaps_derand(&ek, &m).unwrap();
        let kp = l::generate_key_pair(dz);
        let lct = l::$ct::from(ct);
        let n = stringify!($m);
        time(&format!("{n} keygen, this crate"), || { black_box($m::keygen_derand(black_box(&d), &z)); });
        #[cfg(feature = "plain")]
        time(&format!("{n} keygen, no barriers"), || { black_box(kem_ct::plain::$m::keygen_derand(black_box(&d), &z)); });
        time(&format!("{n} keygen, libcrux"), || { black_box(l::generate_key_pair(black_box(dz))); });
        time(&format!("{n} encaps, this crate"), || { black_box($m::encaps_derand(black_box(&ek), &m).unwrap()); });
        #[cfg(feature = "plain")]
        time(&format!("{n} encaps, no barriers"), || { black_box(kem_ct::plain::$m::encaps_derand(black_box(&ek), &m).unwrap()); });
        time(&format!("{n} encaps, libcrux"), || { black_box(l::encapsulate(black_box(kp.public_key()), m)); });
        time(&format!("{n} decaps, this crate"), || { black_box($m::decaps(black_box(&dk), &ct).unwrap()); });
        #[cfg(feature = "plain")]
        time(&format!("{n} decaps, no barriers"), || { black_box(kem_ct::plain::$m::decaps(black_box(&dk), &ct).unwrap()); });
        time(&format!("{n} decaps, libcrux"), || { black_box(l::decapsulate(black_box(kp.private_key()), &lct)); });
    }};
}

fn main() {
    println!("ROUNDS={ROUNDS} BATCH={BATCH}; median microseconds per call");
    mlkem!(mlkem768, mlkem768, MlKem768Ciphertext);
    mlkem!(mlkem1024, mlkem1024, MlKem1024Ciphertext);

    use libcrux_kem::{Algorithm, Ct, PrivateKey};
    let (sk, eseed) = ([4u8; 32], [5u8; 64]);
    let pk = xwing::public_key(&sk);
    let (ct, _) = xwing::encaps_derand(&pk, &eseed).unwrap();
    time("xwing keygen, this crate", || { black_box(xwing::public_key(black_box(&sk))); });
    #[cfg(feature = "plain")]
    time("xwing keygen, no barriers", || { black_box(kem_ct::plain::xwing::public_key(black_box(&sk))); });
    time("xwing keygen, libcrux", || {
        let (mut p, mut d) = ([0u8; xwing::PK_LEN], [0u8; 2432]);
        libcrux_kem::XWing::keygen(&mut p, &mut d, black_box(&sk)).unwrap();
        black_box(p);
    });
    time("xwing encaps, this crate", || { black_box(xwing::encaps_derand(black_box(&pk), &eseed).unwrap()); });
    #[cfg(feature = "plain")]
    time("xwing encaps, no barriers", || { black_box(kem_ct::plain::xwing::encaps_derand(black_box(&pk), &eseed).unwrap()); });
    time("xwing encaps, libcrux", || {
        let (mut c, mut s) = ([0u8; xwing::CT_LEN], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut c, &mut s, black_box(&pk), &eseed).unwrap();
        black_box((c, s));
    });
    time("xwing decaps, this crate", || { black_box(xwing::decaps(black_box(&sk), &ct).unwrap()); });
    #[cfg(feature = "plain")]
    time("xwing decaps, no barriers", || { black_box(kem_ct::plain::xwing::decaps(black_box(&sk), &ct).unwrap()); });
    let lsk = PrivateKey::decode(Algorithm::XWingKemDraft06, &sk).unwrap();
    let lct = Ct::decode(Algorithm::XWingKemDraft06, &ct).unwrap();
    time("xwing decaps, libcrux", || { black_box(lct.decapsulate(black_box(&lsk)).unwrap()); });
}
