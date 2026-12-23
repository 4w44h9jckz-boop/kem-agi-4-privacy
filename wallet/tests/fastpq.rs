//! The fastpq backend (src/suites/fastpq.rs: note 000003's library, decapsulating on its prepared
//! keys) against `kem-ct`, which suites 0x01 and 0x03 run: ML-KEM-768 and ML-KEM-1024 on the
//! library's prepared keys against `kem-ct`'s `decaps` and `decaps_prepared`, and X-Wing with its
//! ML-KEM-768 part on the library against the suite's decapsulation on `kem-ct`.
//!
//! - `random_rounds`: `KEM_DIFF_N` rounds (default 200; `KEM_DIFF_SEED` repeats a run, whose seed
//!   is printed). Each round makes a key pair and a ciphertext with `kem-ct`, and both backends
//!   decapsulate the ciphertext, the same with one bit flipped, random bytes and another
//!   receiver's ciphertext, which give the implicit-rejection secret, and the same ciphertexts
//!   under a key whose implicit-rejection seed `z` is changed. The library refuses ciphertexts of
//!   the wrong length and keys whose hash of `ek` is changed, as `kem-ct` does. For X-Wing the
//!   ciphertexts also include one changed in its X25519 part and one whose X25519 part is the
//!   all-zero point, which the suite refuses on both backends.
//! - `vectors`: with `KEM_VECTORS` set to the vector root that spec/kem/record.py takes, liboqs
//!   0.16.0's ML-KEM-768 and ML-KEM-1024 vectors (`out/`), NIST's ACVP-Server decapsulation and
//!   decapsulation-key-check tests (`acvp/`) and X-Wing draft-06's Appendix C
//!   (`xwing-draft06.json`), each decapsulation on a key the library prepared.
//! - `modes`: on x86-64, a call leaves MXCSR's control bits as they were and its six exception
//!   flags set, as the library's README says.
//! - `bound_at_load_time`: on Linux, this test program was linked with `-z now`, which the
//!   library requires of the programs that contain it.
//!
//! Each test returns with a message when the build lacks the library (`fastpq::available`).

use kem_ct::{mlkem1024, mlkem768, xwing};
use pqsap_wallet::suites::fastpq;
use pqsap_wallet::suites::xwing::{decaps_checked, decaps_prepared_checked};
use rand::{rngs::StdRng, Rng, RngCore, SeedableRng};
use serde_json::Value;

fn available() -> bool {
    if !fastpq::available() {
        eprintln!("this build has no fastpq library (wallet/scripts/fetch-fastpq.sh): nothing to compare");
    }
    fastpq::available()
}

fn rounds() -> usize {
    std::env::var("KEM_DIFF_N").ok().and_then(|s| s.parse().ok()).unwrap_or(200)
}

fn rng() -> StdRng {
    let seed: u64 = std::env::var("KEM_DIFF_SEED").ok().and_then(|s| s.parse().ok()).unwrap_or_else(|| rand::thread_rng().gen());
    println!("KEM_DIFF_SEED={seed}");
    StdRng::seed_from_u64(seed)
}

fn bytes<const N: usize>(r: &mut StdRng) -> [u8; N] {
    let mut b = [0u8; N];
    r.fill_bytes(&mut b);
    b
}

fn random_vec(r: &mut StdRng, n: usize) -> Vec<u8> {
    let mut v = vec![0u8; n];
    r.fill_bytes(&mut v);
    v
}

/// One ML-KEM parameter set on both backends.
struct Set {
    name: &'static str,
    ct_len: usize,
    keygen: fn(&[u8; 32], &[u8; 32]) -> (Vec<u8>, Vec<u8>),
    encaps: fn(&[u8], &[u8; 32]) -> (Vec<u8>, [u8; 32]),
    /// `kem-ct`'s `decaps`, and `decaps_prepared` on a key it prepared.
    decaps: fn(&[u8], &[u8]) -> Option<[u8; 32]>,
    decaps_prepared: fn(&[u8], &[&[u8]]) -> Option<Vec<Option<[u8; 32]>>>,
    /// The library: `prepare` once, then each ciphertext.
    fast: fn(&[u8], &[&[u8]]) -> Option<Vec<Option<[u8; 32]>>>,
}

macro_rules! set {
    ($m:ident, $name:literal, $prepare:path, $decaps:path) => {
        Set {
            name: $name,
            ct_len: $m::CT_LEN,
            keygen: |d, z| {
                let (ek, dk) = $m::keygen_derand(d, z);
                (ek.to_vec(), dk.to_vec())
            },
            encaps: |ek, m| {
                let (c, k) = $m::encaps_derand(ek, m).unwrap();
                (c.to_vec(), k)
            },
            decaps: |dk, c| $m::decaps(dk, c).ok(),
            decaps_prepared: |dk, cs| {
                let key = $m::prepare(dk).ok()?;
                Some(cs.iter().map(|c| $m::decaps_prepared(&key, c).ok()).collect())
            },
            fast: |dk, cs| {
                let key = $prepare(dk)?;
                Some(cs.iter().map(|c| $decaps(&key, c)).collect())
            },
        }
    };
}

fn sets() -> [Set; 2] {
    [
        set!(mlkem768, "ML-KEM-768", fastpq::mlkem768_prepare, fastpq::mlkem768_decaps),
        set!(mlkem1024, "ML-KEM-1024", fastpq::mlkem1024_prepare, fastpq::mlkem1024_decaps),
    ]
}

#[test]
fn random_rounds() {
    if !available() {
        return;
    }
    let cpu = fastpq::cpu().unwrap();
    println!("fastpq_cpu() = {cpu:#x}, target {}", fastpq::target_name(cpu));
    let (n, mut r) = (rounds(), rng());
    for s in sets() {
        for i in 0..n {
            let (ek, dk) = (s.keygen)(&bytes(&mut r), &bytes(&mut r));
            let (ct, ss) = (s.encaps)(&ek, &bytes(&mut r));
            let mut flipped = ct.clone();
            flipped[r.gen_range(0..s.ct_len)] ^= 1 << r.gen_range(0..8);
            let (oek, _) = (s.keygen)(&bytes(&mut r), &bytes(&mut r));
            let other = (s.encaps)(&oek, &bytes(&mut r)).0;
            let cts = [ct.clone(), flipped, random_vec(&mut r, s.ct_len), other, ct[1..].to_vec(), [&ct[..], &[0]].concat()];
            let cs: Vec<&[u8]> = cts.iter().map(|c| c.as_slice()).collect();
            let want: Vec<Option<[u8; 32]>> = cs.iter().map(|c| (s.decaps)(&dk, c)).collect();
            assert_eq!(want[0], Some(ss), "{} round {i}", s.name);
            assert!(want[1..4].iter().all(|w| w.is_some() && *w != Some(ss)) && want[4..].iter().all(|w| w.is_none()));
            assert_eq!((s.decaps_prepared)(&dk, &cs), Some(want.clone()), "{} round {i}: kem-ct prepared", s.name);
            assert_eq!((s.fast)(&dk, &cs), Some(want), "{} round {i}: fastpq", s.name);
            // a changed implicit-rejection seed z (the last 32 bytes of dk): the same secret for
            // the honest ciphertext, another for the others
            let mut dz = dk.clone();
            let at = dk.len() - 1 - r.gen_range(0..32);
            dz[at] ^= 1 << r.gen_range(0..8);
            let want_z: Vec<Option<[u8; 32]>> = cs[..4].iter().map(|c| (s.decaps)(&dz, c)).collect();
            assert_eq!(want_z[0], Some(ss));
            assert_eq!((s.fast)(&dz, &cs[..4]), Some(want_z), "{} round {i}: fastpq with z changed", s.name);
            // a changed H(ek), which FIPS 203's key check refuses, and wrong key lengths
            let mut dh = dk.clone();
            let k = (dk.len() - 96) / 768;
            dh[768 * k + 32 + r.gen_range(0..32)] ^= 1 << r.gen_range(0..8);
            assert!((s.decaps)(&dh, &ct).is_none() && (s.fast)(&dh, &[]).is_none(), "{} round {i}: H(ek) changed", s.name);
            assert!((s.fast)(&dk[1..], &[]).is_none() && (s.fast)(&[&dk[..], &[0]].concat(), &[]).is_none());
        }
        println!("PASS fastpq {} against kem-ct: {n} random rounds", s.name);
    }
    for i in 0..n {
        let seed: [u8; 32] = bytes(&mut r);
        let pk = xwing::public_key(&seed);
        let (ct, ss) = xwing::encaps_derand(&pk, &bytes(&mut r)).unwrap();
        let key = fastpq::xwing_prepare(&seed).expect("a key");
        let kc = xwing::prepare(&seed);
        let mut mlkem_part = ct;
        mlkem_part[r.gen_range(0..1088)] ^= 1 << r.gen_range(0..8);
        let mut x_part = ct;
        x_part[r.gen_range(1088..1120)] ^= 1 << r.gen_range(0..8);
        let other = xwing::encaps_derand(&xwing::public_key(&bytes(&mut r)), &bytes(&mut r)).unwrap().0;
        let mut low = ct;
        low[1088..].fill(0);
        let cts = [ct.to_vec(), mlkem_part.to_vec(), x_part.to_vec(), random_vec(&mut r, 1120), other.to_vec(), low.to_vec(), ct[1..].to_vec()];
        for (j, c) in cts.iter().enumerate() {
            let want = decaps_checked(&seed, c);
            assert_eq!(decaps_prepared_checked(&kc, c), want);
            assert_eq!(fastpq::xwing_decaps(&key, c), want, "X-Wing round {i}, ciphertext {j}");
            assert_eq!(want.is_none(), j >= 5, "X-Wing round {i}, ciphertext {j}");
        }
        assert_eq!(fastpq::xwing_decaps(&key, &ct), Some(ss));
    }
    println!("PASS fastpq X-Wing (its ML-KEM-768 part, kem-ct's X25519 and combiner) against kem-ct: {n} random rounds");
}

fn hex(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().unwrap()).unwrap()
}

fn json(root: &std::path::Path, rel: &str) -> Value {
    let p = root.join(rel);
    serde_json::from_str(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p:?}: {e}"))).unwrap()
}

#[test]
fn vectors() {
    if !available() {
        return;
    }
    let Some(root) = std::env::var_os("KEM_VECTORS").map(std::path::PathBuf::from) else {
        eprintln!("KEM_VECTORS is not set: the vector tests do not run");
        return;
    };
    let ed = json(&root, "acvp/encapDecap.internalProjection.json");
    for s in sets() {
        let j = json(&root, &format!("out/{}.json", s.name));
        let vs = j["vectors"].as_array().unwrap();
        for v in vs {
            let (dk, ct, bad) = (hex(&v["sk"]), hex(&v["ct"]), hex(&v["ct_bad"]));
            let want = vec![Some(hex(&v["ss"]).try_into().unwrap()), Some(hex(&v["ss_bad"]).try_into().unwrap())];
            assert_eq!((s.fast)(&dk, &[&ct, &bad]), Some(want), "{} liboqs", s.name);
        }
        println!("PASS fastpq {} liboqs 0.16.0: {} vectors", s.name, vs.len());
        let (mut nd, mut nk) = (0, 0);
        for g in ed["testGroups"].as_array().unwrap().iter().filter(|g| g["parameterSet"] == s.name) {
            let f = g["function"].as_str().unwrap();
            for t in g["tests"].as_array().unwrap() {
                let id = &t["tcId"];
                match f {
                    // `k` is the encapsulated key, or the implicit-rejection key for a modified
                    // ciphertext
                    "decapsulation" => {
                        let want = vec![Some(hex(&t["k"]).try_into().unwrap())];
                        assert_eq!((s.fast)(&hex(&t["dk"]), &[&hex(&t["c"])]), Some(want), "{} {f} {id}", s.name);
                        nd += 1;
                    }
                    "decapsulationKeyCheck" => {
                        let ok = (s.fast)(&hex(&t["dk"]), &[]).is_some();
                        assert_eq!(ok, t["testPassed"].as_bool().unwrap(), "{} {f} {id}", s.name);
                        nk += 1;
                    }
                    _ => {}
                }
            }
        }
        assert!(nd > 0 && nk > 0);
        println!("PASS fastpq {} ACVP: {nd} decapsulation and {nk} decapsulation-key-check tests", s.name);
    }
    let j = json(&root, "xwing-draft06.json");
    let vs = j["vectors"].as_array().unwrap();
    for v in vs {
        let key = fastpq::xwing_prepare(&hex(&v["sk"]).try_into().unwrap()).unwrap();
        assert_eq!(fastpq::xwing_decaps(&key, &hex(&v["ct"])).map(|s| s.to_vec()), Some(hex(&v["ss"])));
    }
    println!("PASS fastpq X-Wing draft-06 Appendix C: {} vectors", vs.len());
}

#[cfg(target_arch = "x86_64")]
fn mxcsr() -> u32 {
    let mut v = 0u32;
    // SAFETY: stmxcsr stores the register in `v`.
    unsafe { core::arch::asm!("stmxcsr [{}]", in(reg) &mut v, options(nostack, preserves_flags)) };
    v
}

#[cfg(target_arch = "x86_64")]
fn set_mxcsr(v: u32) {
    // SAFETY: ldmxcsr loads a valid value (no reserved bit set) from `v`.
    unsafe { core::arch::asm!("ldmxcsr [{}]", in(reg) &v, options(nostack, readonly, preserves_flags)) };
}

/// From the default mode, and from one with FTZ, DAZ and rounding toward zero, a decapsulation
/// on each backend's key leaves MXCSR's control bits as they were. The library sets the six
/// exception flags; `kem-ct` then finds 0x1fbf from the default mode and leaves it.
#[cfg(target_arch = "x86_64")]
#[test]
fn modes() {
    if !available() {
        return;
    }
    let saved = mxcsr();
    let (ek, dk) = mlkem1024::keygen_derand(&[1; 32], &[2; 32]);
    let (ct, ss) = mlkem1024::encaps_derand(&ek, &[3; 32]).unwrap();
    let key = fastpq::mlkem1024_prepare(&dk).unwrap();
    let xkey = fastpq::xwing_prepare(&[4; 32]).unwrap();
    let (xct, xss) = xwing::encaps_derand(&xwing::public_key(&[4; 32]), &[5; 64]).unwrap();
    for before in [0x1f80, 0x1f80 | 0x8000 | 0x0040 | 0x6000] {
        set_mxcsr(before);
        assert_eq!(fastpq::mlkem1024_decaps(&key, &ct), Some(ss));
        assert_eq!(mxcsr(), before | 0x3f, "after ML-KEM-1024 from {before:#x}");
        set_mxcsr(before);
        assert_eq!(fastpq::xwing_decaps(&xkey, &xct), Some(xss));
        assert_eq!(mxcsr(), before | 0x3f, "after X-Wing from {before:#x}");
        let _ = mlkem1024::decaps(&dk, &ct).unwrap();
        assert_eq!(mxcsr(), before | 0x3f, "kem-ct after the library");
    }
    set_mxcsr(saved);
}

/// Whether the ELF file at `path` asks the dynamic loader to bind every symbol at load time:
/// `DF_BIND_NOW` in `DT_FLAGS`, `DF_1_NOW` in `DT_FLAGS_1` or `DT_BIND_NOW`. A program with no
/// dynamic section is linked statically and binds nothing later.
#[cfg(target_os = "linux")]
fn binds_now(path: &str) -> bool {
    use std::io::{Read, Seek, SeekFrom};
    let mut f = std::fs::File::open(path).unwrap();
    let mut at = |off: u64, n: usize| {
        let mut b = vec![0u8; n];
        f.seek(SeekFrom::Start(off)).unwrap();
        f.read_exact(&mut b).unwrap();
        b
    };
    let h = at(0, 64);
    assert_eq!((&h[..4], h[4], h[5]), (&b"\x7fELF"[..], 2, 1), "a 64-bit little-endian ELF file");
    let u16_at = |b: &[u8], i: usize| u16::from_le_bytes(b[i..i + 2].try_into().unwrap()) as u64;
    let u64_at = |b: &[u8], i: usize| u64::from_le_bytes(b[i..i + 8].try_into().unwrap());
    let (phoff, phentsize, phnum) = (u64_at(&h, 0x20), u16_at(&h, 0x36), u16_at(&h, 0x38));
    for i in 0..phnum {
        let ph = at(phoff + i * phentsize, 56);
        if u32::from_le_bytes(ph[..4].try_into().unwrap()) != 2 {
            continue; // not PT_DYNAMIC
        }
        let dynamic = at(u64_at(&ph, 8), u64_at(&ph, 32) as usize);
        for e in dynamic.chunks_exact(16) {
            match (u64_at(e, 0), u64_at(e, 8)) {
                (0, _) => break,
                (24, _) => return true,
                (30, v) if v & 8 != 0 => return true,
                (0x6fff_fffb, v) if v & 1 != 0 => return true,
                _ => {}
            }
        }
        return false;
    }
    true
}

#[cfg(target_os = "linux")]
#[test]
fn bound_at_load_time() {
    if !available() {
        return;
    }
    assert!(binds_now("/proc/self/exe"), "this test program contains the library and must be linked with -z now");
}
