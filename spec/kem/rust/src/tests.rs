//! The printed functions against the Lean interpreter: `tests/data/interpreter.txt` holds the
//! inputs `lake exe emit-rust` gave each program and the outputs the interpreter computed.

use crate::gen;

struct Case {
    scheme: String,
    func: String,
    ins: Vec<(String, Vec<u64>)>,
    outs: Vec<(String, Vec<u64>)>,
    ret: Option<u64>,
}

fn hex_words(s: &str, width: usize) -> Vec<u64> {
    assert_eq!(s.len() % width, 0);
    (0..s.len() / width)
        .map(|i| u64::from_str_radix(&s[i * width..(i + 1) * width], 16).unwrap())
        .collect()
}

fn field(f: &str) -> (String, Vec<u64>) {
    let (name, hex) = f.split_once('=').unwrap();
    match name.strip_suffix(":w") {
        Some(n) => (n.to_string(), hex_words(hex, 4)),
        None => (name.to_string(), hex_words(hex, 2)),
    }
}

fn cases() -> Vec<Case> {
    let data = include_str!("../tests/data/interpreter.txt");
    let mut out = Vec::new();
    for line in data.lines().filter(|l| !l.starts_with('#') && !l.is_empty()) {
        let (lhs, rhs) = line.split_once(" -> ").unwrap();
        let mut it = lhs.split(' ');
        let scheme = it.next().unwrap().to_string();
        let func = it.next().unwrap().to_string();
        let ins = it.map(field).collect();
        let mut outs = Vec::new();
        let mut ret = None;
        for f in rhs.split(' ').filter(|f| !f.is_empty()) {
            if let Some(r) = f.strip_prefix("ret=") {
                ret = Some(r.parse().unwrap());
            } else {
                outs.push(field(f));
            }
        }
        out.push(Case { scheme, func, ins, outs, ret });
    }
    out
}

/// Runs one case: inputs in the order the line gives them, then the outputs, as the printed
/// function's parameters are ordered.
fn run(c: &Case) -> (Vec<Vec<u64>>, Option<u64>) {
    let mut a: Vec<Vec<u64>> = c.ins.iter().map(|(_, w)| w.clone()).collect();
    a.extend(c.outs.iter().map(|(_, w)| vec![0u64; w.len()]));
    let ni = c.ins.len();
    let mut ret = None;
    macro_rules! call {
        ($f:path, 1) => {{
            let [x0] = &mut a[..] else { panic!() };
            ret = Some($f(x0));
        }};
        ($f:path, 2) => {{
            let [x0, x1] = &mut a[..] else { panic!() };
            $f(x0, x1);
        }};
        ($f:path, 3) => {{
            let [x0, x1, x2] = &mut a[..] else { panic!() };
            $f(x0, x1, x2);
        }};
        ($f:path, 4) => {{
            let [x0, x1, x2, x3] = &mut a[..] else { panic!() };
            $f(x0, x1, x2, x3);
        }};
        ($f:path, 5) => {{
            let [x0, x1, x2, x3, x4] = &mut a[..] else { panic!() };
            $f(x0, x1, x2, x3, x4);
        }};
        ($f:path, 6) => {{
            let [x0, x1, x2, x3, x4, x5] = &mut a[..] else { panic!() };
            $f(x0, x1, x2, x3, x4, x5);
        }};
        ($f:path, 7) => {{
            let [x0, x1, x2, x3, x4, x5, x6] = &mut a[..] else { panic!() };
            $f(x0, x1, x2, x3, x4, x5, x6);
        }};
    }
    match (c.scheme.as_str(), c.func.as_str()) {
        ("ML-KEM-512", "keygen") => call!(gen::mlkem512::keygen, 4),
        ("ML-KEM-512", "encaps") => call!(gen::mlkem512::encaps, 4),
        ("ML-KEM-512", "decaps") => call!(gen::mlkem512::decaps, 4),
        ("ML-KEM-512", "ek_check") => call!(gen::mlkem512::ek_check, 1),
        ("ML-KEM-512", "dk_check") => call!(gen::mlkem512::dk_check, 1),
        ("ML-KEM-512", "prepare") => call!(gen::mlkem512::prepare, 2),
        ("ML-KEM-512", "decaps_prepared") => call!(gen::mlkem512::decaps_prepared, 5),
        ("ML-KEM-512", "encaps_prepared") => call!(gen::mlkem512::encaps_prepared, 5),
        ("ML-KEM-768", "keygen") => call!(gen::mlkem768::keygen, 4),
        ("ML-KEM-768", "encaps") => call!(gen::mlkem768::encaps, 4),
        ("ML-KEM-768", "decaps") => call!(gen::mlkem768::decaps, 4),
        ("ML-KEM-768", "ek_check") => call!(gen::mlkem768::ek_check, 1),
        ("ML-KEM-768", "dk_check") => call!(gen::mlkem768::dk_check, 1),
        ("ML-KEM-768", "prepare") => call!(gen::mlkem768::prepare, 2),
        ("ML-KEM-768", "decaps_prepared") => call!(gen::mlkem768::decaps_prepared, 5),
        ("ML-KEM-768", "encaps_prepared") => call!(gen::mlkem768::encaps_prepared, 5),
        ("ML-KEM-1024", "keygen") => call!(gen::mlkem1024::keygen, 4),
        ("ML-KEM-1024", "encaps") => call!(gen::mlkem1024::encaps, 4),
        ("ML-KEM-1024", "decaps") => call!(gen::mlkem1024::decaps, 4),
        ("ML-KEM-1024", "ek_check") => call!(gen::mlkem1024::ek_check, 1),
        ("ML-KEM-1024", "dk_check") => call!(gen::mlkem1024::dk_check, 1),
        ("ML-KEM-1024", "prepare") => call!(gen::mlkem1024::prepare, 2),
        ("ML-KEM-1024", "decaps_prepared") => call!(gen::mlkem1024::decaps_prepared, 5),
        ("ML-KEM-1024", "encaps_prepared") => call!(gen::mlkem1024::encaps_prepared, 5),
        ("X-Wing", "keygen") => call!(gen::xwing::keygen, 2),
        ("X-Wing", "encaps") => call!(gen::xwing::encaps, 4),
        ("X-Wing", "decaps") => call!(gen::xwing::decaps, 3),
        ("X-Wing", "prepare") => call!(gen::xwing::prepare, 6),
        ("X-Wing", "decaps_prepared") => call!(gen::xwing::decaps_prepared, 7),
        ("X-Wing", "combine") => call!(gen::xwing::combine, 5),
        ("X-Wing", "prepare_ek") => call!(gen::xwing::prepare_ek, 2),
        ("X-Wing", "encaps_prepared") => call!(gen::xwing::encaps_prepared, 5),
        ("SampleNTT", "gen_matrix_5") => call!(gen::sample::gen_matrix_5, 2),
        ("SampleNTT", "gen_matrix_1") => call!(gen::sample::gen_matrix_1, 2),
        (s, f) => panic!("no function for {s} {f}"),
    }
    (a.split_off(ni), ret)
}

#[test]
fn interpreter_agreement() {
    let cs = cases();
    assert_eq!(cs.len(), 49);
    for c in &cs {
        let (outs, ret) = run(c);
        for ((name, want), got) in c.outs.iter().zip(&outs) {
            assert_eq!(got, want, "{} {}: output {name}", c.scheme, c.func);
        }
        assert_eq!(ret, c.ret, "{} {}: return value", c.scheme, c.func);
        println!("PASS {} {}", c.scheme, c.func);
    }
}

/// With one block first, SampleNTT takes its rare branch on every entry; the matrix must be
/// the same as with five.
#[test]
fn sample_rare_branch() {
    for seed in 0u64..8 {
        let rho: Vec<u64> = (0..32).map(|i| (i * 37 + seed * 101 + 7) % 256).collect();
        let (mut a5, mut a1) = (vec![0u64; 2304], vec![0u64; 2304]);
        gen::sample::gen_matrix_5(&rho, &mut a5);
        gen::sample::gen_matrix_1(&rho, &mut a1);
        assert_eq!(a5, a1, "seed {seed}");
        assert!(a5.iter().all(|&x| x < 3329));
    }
}

/// MXCSR values a caller may hold: the default, the crate's, two with an exception flag set,
/// rounding toward zero, and flush-to-zero with denormals-are-zero. Every exception stays
/// masked. The calls in between use no floating point.
#[cfg(target_arch = "x86_64")]
const MXCSR_VALUES: [u32; 6] = [0x1f80, 0x1fbf, 0x1f81, 0x1fa0, 0x7f80, 0x9fc0];

/// The guard holds MXCSR at 0x1fbf while it lives, a guard taken under it changes nothing, and
/// dropping the outer guard puts the caller's value back.
#[cfg(target_arch = "x86_64")]
#[test]
fn modes_guard_mxcsr() {
    use crate::ct::{mxcsr, Modes, MXCSR_CT};
    let load = |v: u32| {
        // SAFETY: loads MXCSR from a valid u32 with every exception masked.
        unsafe { core::arch::asm!("ldmxcsr dword ptr [{0}]", in(reg) &v, options(nostack, preserves_flags)) }
    };
    let orig = mxcsr();
    for v in MXCSR_VALUES {
        load(v);
        let inside = {
            let _outer = Modes::set();
            let a = mxcsr();
            let b = {
                let _inner = Modes::set();
                mxcsr()
            };
            (a, b, mxcsr())
        };
        let after = mxcsr();
        load(orig);
        assert_eq!(inside, (MXCSR_CT, MXCSR_CT, MXCSR_CT), "caller's MXCSR {v:#x}");
        assert_eq!(after, v, "caller's MXCSR {v:#x}");
    }
    println!("PASS modes: the guard holds MXCSR at 0x1fbf and restores {} caller values", MXCSR_VALUES.len());
}

/// Where FEAT_DIT is present, the guard holds PSTATE.DIT set while it lives and puts the
/// caller's value back; where it is absent, the guard does nothing and does not trap.
#[cfg(target_arch = "aarch64")]
#[test]
fn modes_guard_dit() {
    use crate::ct::{dit, Modes, DIT_BIT};
    if !std::arch::is_aarch64_feature_detected!("dit") {
        drop(Modes::set());
        println!("PASS modes: no FEAT_DIT reported; the guard runs and leaves PSTATE alone");
        return;
    }
    let write = |v: u64| {
        // SAFETY: FEAT_DIT is present; writes PSTATE.DIT.
        unsafe { core::arch::asm!("msr s3_3_c4_c2_5, {0}", in(reg) v, options(nostack, preserves_flags)) }
    };
    let orig = dit();
    for v in [0, DIT_BIT] {
        write(v);
        let inside = {
            let _outer = Modes::set();
            let a = dit();
            let b = {
                let _inner = Modes::set();
                dit()
            };
            (a, b, dit())
        };
        let after = dit();
        write(orig);
        assert_eq!(inside, (DIT_BIT, DIT_BIT, DIT_BIT), "caller's DIT register {v:#x}");
        assert_eq!(after, v, "caller's DIT register {v:#x}");
    }
    println!("PASS modes: the guard holds PSTATE.DIT set and restores both caller values");
}

/// Each function of the API that runs a program takes the guard once per call, on the paths
/// that refuse an input too.
#[test]
fn entry_points_take_one_guard() {
    use crate::ct::TAKEN;
    let mut n = 0;
    let mut once = |name: &str, f: &mut dyn FnMut()| {
        let before = TAKEN.with(|t| t.get());
        f();
        assert_eq!(TAKEN.with(|t| t.get()) - before, 1, "{name}");
        n += 1;
    };
    macro_rules! mlkem {
        ($m:ident) => {{
            use crate::$m as m;
            let (mut ek, mut dk) = (vec![], vec![]);
            once("keygen_derand", &mut || {
                let (e, d) = m::keygen_derand(&[1; 32], &[2; 32]);
                (ek, dk) = (e.to_vec(), d.to_vec());
            });
            let mut ct = vec![];
            once("encaps_derand", &mut || ct = m::encaps_derand(&ek, &[3; 32]).unwrap().0.to_vec());
            once("encaps_derand, a short key", &mut || assert!(m::encaps_derand(&ek[1..], &[3; 32]).is_err()));
            once("check_encapsulation_key", &mut || m::check_encapsulation_key(&ek).unwrap());
            once("check_decapsulation_key", &mut || m::check_decapsulation_key(&dk).unwrap());
            once("decaps", &mut || { let _ = m::decaps(&dk, &ct).unwrap(); });
            once("decaps, a short ciphertext", &mut || assert!(m::decaps(&dk, &ct[1..]).is_err()));
            let mut key = None;
            once("prepare", &mut || key = Some(m::prepare(&dk).unwrap()));
            let key = key.unwrap();
            once("decaps_prepared", &mut || { let _ = m::decaps_prepared(&key, &ct).unwrap(); });
            once("decaps_prepared, a short ciphertext", &mut || assert!(m::decaps_prepared(&key, &ct[1..]).is_err()));
            let mut pek = None;
            once("prepare_ek", &mut || pek = Some(m::prepare_ek(&ek).unwrap()));
            once("prepare_ek, a short key", &mut || assert!(m::prepare_ek(&ek[1..]).is_err()));
            let pek = pek.unwrap();
            once("encaps_prepared_derand", &mut || { let _ = m::encaps_prepared_derand(&pek, &[3; 32]); });
        }};
    }
    mlkem!(mlkem512);
    mlkem!(mlkem768);
    mlkem!(mlkem1024);
    use crate::xwing as x;
    let mut pk = [0u8; x::PK_LEN];
    once("public_key", &mut || pk = x::public_key(&[4; 32]));
    let mut ct = vec![];
    once("encaps_derand", &mut || ct = x::encaps_derand(&pk, &[5; 64]).unwrap().0.to_vec());
    once("check_encapsulation_key", &mut || x::check_encapsulation_key(&pk).unwrap());
    once("decaps", &mut || { let _ = x::decaps(&[4; 32], &ct).unwrap(); });
    let mut key = None;
    once("prepare", &mut || key = Some(x::prepare(&[4; 32])));
    let key = key.unwrap();
    once("decaps_prepared", &mut || { let _ = x::decaps_prepared(&key, &ct).unwrap(); });
    let mut pek = None;
    once("prepare_ek", &mut || pek = Some(x::prepare_ek(&pk).unwrap()));
    once("prepare_ek, a short key", &mut || assert!(x::prepare_ek(&pk[1..]).is_err()));
    let pek = pek.unwrap();
    once("encaps_prepared_derand", &mut || { let _ = x::encaps_prepared_derand(&pek, &[5; 64]); });
    drop(once);
    println!("PASS modes: each of {n} calls to the API took one guard");
}
