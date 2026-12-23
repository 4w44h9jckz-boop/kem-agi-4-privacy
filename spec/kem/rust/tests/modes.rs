//! Every function of the API returns with the caller's processor modes as they were before the
//! call: MXCSR on x86-64 and PSTATE.DIT on AArch64 (`ct::Modes`, `README.md`, "Processor
//! modes"). For each function, on its accepting path and on the paths that refuse an input, the
//! test sets each of several values before the call and reads the register after it. On x86-64
//! the values are the default, the crate's own 0x1fbf, two with an exception flag set, rounding
//! toward zero, and flush-to-zero with denormals-are-zero; every exception stays masked, and the
//! calls in between use no floating point. On AArch64 they are DIT clear and DIT set, where the
//! standard library reports FEAT_DIT; where it does not, each function runs once, which shows
//! that the guard does not touch the missing register. On other targets the functions run once.

use kem_ct::{mlkem1024, mlkem512, mlkem768, xwing};

#[cfg(target_arch = "x86_64")]
mod mode {
    pub const NAME: &str = "MXCSR";

    pub fn values() -> Vec<u64> {
        vec![0x1f80, 0x1fbf, 0x1f81, 0x1fa0, 0x7f80, 0x9fc0]
    }

    pub fn get() -> u64 {
        let mut x: u32 = 0;
        // SAFETY: stores MXCSR to a valid u32.
        unsafe { core::arch::asm!("stmxcsr dword ptr [{0}]", in(reg) &mut x, options(nostack, preserves_flags)) };
        x as u64
    }

    pub fn set(v: u64) {
        let x = v as u32;
        // SAFETY: loads MXCSR from a valid u32; every value used masks every exception.
        unsafe { core::arch::asm!("ldmxcsr dword ptr [{0}]", in(reg) &x, options(nostack, preserves_flags)) };
    }
}

#[cfg(target_arch = "aarch64")]
mod mode {
    pub const NAME: &str = "PSTATE.DIT";
    const DIT: u64 = 1 << 24;

    pub fn values() -> Vec<u64> {
        if std::arch::is_aarch64_feature_detected!("dit") {
            vec![0, DIT]
        } else {
            vec![]
        }
    }

    pub fn get() -> u64 {
        let x: u64;
        // SAFETY: called only where FEAT_DIT is reported; reads the DIT register.
        unsafe { core::arch::asm!("mrs {0}, s3_3_c4_c2_5", out(reg) x, options(nomem, nostack, preserves_flags)) };
        x
    }

    pub fn set(v: u64) {
        // SAFETY: called only where FEAT_DIT is reported; writes PSTATE.DIT.
        unsafe { core::arch::asm!("msr s3_3_c4_c2_5, {0}", in(reg) v, options(nostack, preserves_flags)) };
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
mod mode {
    pub const NAME: &str = "no mode";

    pub fn values() -> Vec<u64> {
        vec![]
    }

    pub fn get() -> u64 {
        0
    }

    pub fn set(_: u64) {}
}

/// Runs `f` under each of the mode's values and checks the value is the same after the call.
/// Returns how many values it checked.
fn keeps(name: &str, f: &mut dyn FnMut()) -> usize {
    let values = mode::values();
    if values.is_empty() {
        f();
        return 0;
    }
    let orig = mode::get();
    for &v in &values {
        mode::set(v);
        f();
        let after = mode::get();
        mode::set(orig);
        assert_eq!(after, v, "{name}: {} was {v:#x} before the call and {after:#x} after", mode::NAME);
    }
    values.len()
}

/// Sets coefficient 0 of an encoded vector to `q`, so that the modulus check fails.
fn bad_coeff(ek: &[u8]) -> Vec<u8> {
    let mut e = ek.to_vec();
    e[0] = (3329 & 0xff) as u8;
    e[1] = (e[1] & 0xf0) | (3329 >> 8) as u8;
    e
}

macro_rules! mlkem {
    ($name:ident, $m:ident) => {
        #[test]
        fn $name() {
            use $m as m;
            let (ek, dk) = m::keygen_derand(&[1; 32], &[2; 32]);
            let (ct, ss) = m::encaps_derand(&ek, &[3; 32]).unwrap();
            let ek_bad = bad_coeff(&ek);
            let mut dk_bad = dk;
            dk_bad[m::DK_LEN - 40] ^= 1; // a byte of H(ek)
            let key = m::prepare(&dk).unwrap();
            let pek = m::prepare_ek(&ek).unwrap();
            let mut n = 0;
            let mut calls = 0;
            let mut run = |name: &str, f: &mut dyn FnMut()| {
                n += keeps(&format!("{} {name}", stringify!($m)), f);
                calls += 1;
            };
            run("keygen_derand", &mut || assert_eq!(m::keygen_derand(&[1; 32], &[2; 32]).0, ek));
            run("check_encapsulation_key", &mut || m::check_encapsulation_key(&ek).unwrap());
            run("check_encapsulation_key, a key with q", &mut || assert!(m::check_encapsulation_key(&ek_bad).is_err()));
            run("check_encapsulation_key, a short key", &mut || assert!(m::check_encapsulation_key(&ek[1..]).is_err()));
            run("check_decapsulation_key", &mut || m::check_decapsulation_key(&dk).unwrap());
            run("check_decapsulation_key, a wrong hash", &mut || assert!(m::check_decapsulation_key(&dk_bad).is_err()));
            run("encaps_derand", &mut || assert_eq!(m::encaps_derand(&ek, &[3; 32]).unwrap(), (ct, ss)));
            run("encaps_derand, a key with q", &mut || assert!(m::encaps_derand(&ek_bad, &[3; 32]).is_err()));
            run("decaps", &mut || assert_eq!(m::decaps(&dk, &ct).unwrap(), ss));
            run("decaps, a wrong hash", &mut || assert!(m::decaps(&dk_bad, &ct).is_err()));
            run("decaps, a short ciphertext", &mut || assert!(m::decaps(&dk, &ct[1..]).is_err()));
            run("prepare", &mut || drop(m::prepare(&dk).unwrap()));
            run("prepare, a wrong hash", &mut || assert!(m::prepare(&dk_bad).is_err()));
            run("decaps_prepared", &mut || assert_eq!(m::decaps_prepared(&key, &ct).unwrap(), ss));
            run("decaps_prepared, a short ciphertext", &mut || assert!(m::decaps_prepared(&key, &ct[1..]).is_err()));
            run("prepare_ek", &mut || drop(m::prepare_ek(&ek).unwrap()));
            run("prepare_ek, a key with q", &mut || assert!(m::prepare_ek(&ek_bad).is_err()));
            run("encaps_prepared_derand", &mut || assert_eq!(m::encaps_prepared_derand(&pek, &[3; 32]), (ct, ss)));
            drop(run);
            println!("PASS modes: {} keeps {}: {calls} calls, {n} checks", stringify!($m), mode::NAME);
        }
    };
}

mlkem!(mlkem512_keeps_modes, mlkem512);
mlkem!(mlkem768_keeps_modes, mlkem768);
mlkem!(mlkem1024_keeps_modes, mlkem1024);

#[test]
fn xwing_keeps_modes() {
    use xwing as x;
    let sk = [4u8; 32];
    let pk = x::public_key(&sk);
    let (ct, ss) = x::encaps_derand(&pk, &[5; 64]).unwrap();
    let key = x::prepare(&sk);
    let pek = x::prepare_ek(&pk).unwrap();
    let mut n = 0;
    let mut calls = 0;
    let mut run = |name: &str, f: &mut dyn FnMut()| {
        n += keeps(&format!("xwing {name}"), f);
        calls += 1;
    };
    run("public_key", &mut || assert_eq!(x::public_key(&sk), pk));
    run("check_encapsulation_key", &mut || x::check_encapsulation_key(&pk).unwrap());
    run("check_encapsulation_key, a key with q", &mut || assert!(x::check_encapsulation_key(&bad_coeff(&pk)).is_err()));
    run("check_encapsulation_key, a short key", &mut || assert!(x::check_encapsulation_key(&pk[1..]).is_err()));
    run("encaps_derand", &mut || assert_eq!(x::encaps_derand(&pk, &[5; 64]).unwrap(), (ct, ss)));
    run("encaps_derand, a short key", &mut || assert!(x::encaps_derand(&pk[1..], &[5; 64]).is_err()));
    run("decaps", &mut || assert_eq!(x::decaps(&sk, &ct).unwrap(), ss));
    run("decaps, a short ciphertext", &mut || assert!(x::decaps(&sk, &ct[1..]).is_err()));
    run("prepare", &mut || drop(x::prepare(&sk)));
    run("decaps_prepared", &mut || assert_eq!(x::decaps_prepared(&key, &ct).unwrap(), ss));
    run("decaps_prepared, a short ciphertext", &mut || assert!(x::decaps_prepared(&key, &ct[1..]).is_err()));
    let ss_m = key.with_mlkem768_dk(|dk| mlkem768::decaps(dk, &ct[..mlkem768::CT_LEN]).unwrap());
    run("with_mlkem768_dk", &mut || assert_eq!(key.with_mlkem768_dk(|dk| dk.len()), mlkem768::DK_LEN));
    run("combine_prepared", &mut || assert_eq!(x::combine_prepared(&key, &ct, &ss_m).unwrap(), ss));
    run("combine_prepared, a short ciphertext", &mut || assert!(x::combine_prepared(&key, &ct[1..], &ss_m).is_err()));
    run("prepare_ek", &mut || drop(x::prepare_ek(&pk).unwrap()));
    run("prepare_ek, a key with q", &mut || assert!(x::prepare_ek(&bad_coeff(&pk)).is_err()));
    run("prepare_ek, a short key", &mut || assert!(x::prepare_ek(&pk[1..]).is_err()));
    run("encaps_prepared_derand", &mut || assert_eq!(x::encaps_prepared_derand(&pek, &[5; 64]), (ct, ss)));
    drop(run);
    println!("PASS modes: xwing keeps {}: {calls} calls, {n} checks", mode::NAME);
}
