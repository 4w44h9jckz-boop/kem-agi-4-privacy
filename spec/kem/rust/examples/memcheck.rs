//! Runs each function under valgrind's memcheck with its secret inputs marked undefined, and
//! the receiver's public key too, so that memcheck reports any branch or memory address computed
//! from them. It does not report a conditional move (`cmov`) whose condition is computed from
//! them: it marks the result undefined, and reports a later branch or address that uses it. Each
//! function runs first on defined inputs; the outputs of the second run are then marked defined
//! and must be equal. `prepare` runs on an undefined decapsulation key, and `decaps_prepared` on a
//! prepared key with every byte marked undefined. `prepare_ek` runs on an undefined encapsulation
//! key, and `encaps_prepared_derand` on a prepared encapsulation key with every byte marked
//! undefined and undefined randomness.
//!
//! `cargo build --release --features memcheck --example memcheck`, then
//! `valgrind --error-exitcode=1 target/release/examples/memcheck [all|control-branch|control-index]`.
//! `all` must give no report; the two controls, a branch and a table index on a secret byte,
//! must each be reported. Built with `--features memcheck,plain`, `plain` runs the same on the
//! build without value barriers (`kem_ct::plain`), where reports are listed, not expected.

use kem_ct::memcheck::{make_defined, make_undefined};

fn undef<T: ?Sized>(x: &T) {
    make_undefined(x as *const T as *const u8, core::mem::size_of_val(x));
}

fn def<T: ?Sized>(x: &T) {
    make_defined(x as *const T as *const u8, core::mem::size_of_val(x));
}

fn bytes<const N: usize>(seed: u8) -> [u8; N] {
    core::array::from_fn(|i| (i as u8).wrapping_mul(131).wrapping_add(seed.wrapping_mul(29)))
}

macro_rules! mlkem {
    ($r:ident, $m:ident, $done:literal) => {{
        use $r::$m;
        let (d, z, m) = (bytes::<32>(1), bytes::<32>(2), bytes::<32>(3));
        let (ek, dk) = $m::keygen_derand(&d, &z);
        let (ct, ss) = $m::encaps_derand(&ek, &m).unwrap();
        let mut bad = ct;
        bad[7] ^= 4;
        let ss_bad = $m::decaps(&dk, &bad).unwrap();

        // key generation: d and z secret
        let (d2, z2) = (d, z);
        undef(&d2);
        undef(&z2);
        let (ek2, dk2) = $m::keygen_derand(&d2, &z2);
        def(&ek2);
        def(&dk2);
        assert!(ek2 == ek && dk2 == dk);

        // encapsulation: m secret, and the receiver's key ek
        let (ek3, m3) = (ek, m);
        undef(&ek3);
        undef(&m3);
        let (ct3, ss3) = $m::encaps_derand(&ek3, &m3).unwrap();
        def(&ct3);
        def(&ss3);
        assert!(ct3 == ct && ss3 == ss);

        // decapsulation: dk secret, of the valid and the changed ciphertext
        for (c, want) in [(ct, ss), (bad, ss_bad)] {
            let dk4 = dk;
            undef(&dk4);
            let k = $m::decaps(&dk4, &c).unwrap();
            def(&k);
            assert!(k == want);
        }

        // prepare: dk secret; then decapsulation with the prepared key, all of it secret
        let dk5 = dk;
        undef(&dk5);
        let p5 = $m::prepare(&dk5).unwrap();
        p5.make_undefined();
        for (c, want) in [(ct, ss), (bad, ss_bad)] {
            let k = $m::decaps_prepared(&p5, &c).unwrap();
            def(&k);
            assert!(k == want);
        }

        // prepare_ek: the receiver's key ek secret; then encapsulation with the prepared key, all
        // of it secret, and m secret
        let ek6 = ek;
        undef(&ek6);
        let p6 = $m::prepare_ek(&ek6).unwrap();
        p6.make_undefined();
        let m6 = m;
        undef(&m6);
        let (ct6, ss6) = $m::encaps_prepared_derand(&p6, &m6);
        def(&ct6);
        def(&ss6);
        assert!(ct6 == ct && ss6 == ss);
        println!("{}{}", stringify!($m), $done);
    }};
}

macro_rules! all {
    ($r:ident, $done:literal) => {{
        mlkem!($r, mlkem512, $done);
        mlkem!($r, mlkem768, $done);
        mlkem!($r, mlkem1024, $done);

        use $r::xwing;
        let (sk, eseed) = (bytes::<32>(4), bytes::<64>(5));
        let pk = xwing::public_key(&sk);
        let (ct, ss) = xwing::encaps_derand(&pk, &eseed).unwrap();
        let mut bad = ct;
        bad[1100] ^= 1;
        let ss_bad = xwing::decaps(&sk, &bad).unwrap();

        let sk2 = sk;
        undef(&sk2);
        let pk2 = xwing::public_key(&sk2);
        def(&pk2);
        assert!(pk2 == pk);

        let (pk3, e3) = (pk, eseed);
        undef(&pk3);
        undef(&e3);
        let (ct3, ss3) = xwing::encaps_derand(&pk3, &e3).unwrap();
        def(&ct3);
        def(&ss3);
        assert!(ct3 == ct && ss3 == ss);

        for (c, want) in [(ct, ss), (bad, ss_bad)] {
            let sk4 = sk;
            undef(&sk4);
            let k = xwing::decaps(&sk4, &c).unwrap();
            def(&k);
            assert!(k == want);
        }

        let sk5 = sk;
        undef(&sk5);
        let p5 = xwing::prepare(&sk5);
        p5.make_undefined();
        for (c, want) in [(ct, ss), (bad, ss_bad)] {
            let k = xwing::decaps_prepared(&p5, &c).unwrap();
            def(&k);
            assert!(k == want);
        }
        // combine_prepared on the undefined prepared key, with ML-KEM-768's secret undefined
        for (c, want) in [(ct, ss), (bad, ss_bad)] {
            let ss_m = xwing::prepare(&sk).with_mlkem768_dk(|dk| $r::mlkem768::decaps(dk, &c[..1088]).unwrap());
            undef(&ss_m);
            let k = xwing::combine_prepared(&p5, &c, &ss_m).unwrap();
            def(&k);
            assert!(k == want);
        }

        let pk6 = pk;
        undef(&pk6);
        let p6 = xwing::prepare_ek(&pk6).unwrap();
        p6.make_undefined();
        let e6 = eseed;
        undef(&e6);
        let (ct6, ss6) = xwing::encaps_prepared_derand(&p6, &e6);
        def(&ct6);
        def(&ss6);
        assert!(ct6 == ct && ss6 == ss);
        println!("xwing{}", $done);
    }};
}

#[inline(never)]
fn odd() {
    println!("control-branch: a report expected (odd)");
}

#[inline(never)]
fn even() {
    eprintln!("control-branch: a report expected (even)");
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_else(|| "all".into());
    match mode.as_str() {
        "all" => {
            use kem_ct as c;
            all!(c, ": no report expected")
        }
        #[cfg(feature = "plain")]
        "plain" => {
            use kem_ct::plain as p;
            all!(p, " without barriers: reports listed")
        }
        "control-branch" => {
            let s = bytes::<32>(6);
            undef(&s);
            // a different function on each side, so that the compiler keeps the branch
            if std::hint::black_box(s[0]) & 1 == 1 {
                odd()
            } else {
                even()
            }
        }
        "control-index" => {
            let s = bytes::<32>(7);
            let t = bytes::<256>(8);
            undef(&s);
            let x = std::hint::black_box(&t)[std::hint::black_box(s[0]) as usize];
            def(&x);
            println!("control-index: a report expected ({x})");
        }
        m => panic!("unknown mode {m}"),
    }
}
