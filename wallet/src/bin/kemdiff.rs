//! Differential test of the wallet's KEMs against three other implementations: Go's
//! crypto/mlkem (ML-KEM-768 and ML-KEM-1024), BoringSSL (X-Wing, ML-KEM-768 and
//! ML-KEM-1024) and noble-post-quantum, in JavaScript (X-Wing, ML-KEM-768 and ML-KEM-1024).
//! The wallet's KEMs (the subjects) are suite 0x01's X-Wing (src/suites/xwing.rs: `kem-ct`,
//! spec/kem/rust, with the suite's input checks), libcrux's ML-KEM-768, and suite 0x03's
//! ML-KEM-1024 (src/suites/mlkem1024.rs: `kem-ct`).
//! In process, other implementations recompute every case and must give the same line:
//! `kem-ct`'s ML-KEM-768 for ML-KEM-768; SymCrypt's ML-KEM-1024 (src/suites/symcrypt.rs), which
//! suite 0x03 ran before, and libcrux's for ML-KEM-1024; libcrux-kem's X-Wing and, where the
//! CPU can run it, Jazzline's (src/suites/jazzline.rs), which suite 0x01 ran before, for X-Wing,
//! both with the suite's input checks. The wallet's scan decapsulates suites 0x01 and 0x03 on
//! prepared keys (`kem_ct`'s `prepare` and `decaps_prepared`, src/suites/xwing.rs and
//! mlkem1024.rs), so the prepared decapsulation recomputes every X-Wing and ML-KEM-1024 case as one
//! more in-process implementation, and decapsulates the other implementations' encapsulations too.
//! In a build that has note 000003's library (src/suites/fastpq.rs), its decapsulation on prepared
//! keys recomputes them too, with `kem-ct`'s key generation and encapsulation, since the backend
//! only decapsulates.
//!
//! The subject computes the cases. Each has keygen and encapsulation inputs in the KEM's own
//! format (FIPS 203's `d || z` and `m`, X-Wing's 32-byte seed and 64-byte `eseed`), the
//! public key, the ciphertext and the shared secret, two tampered ciphertexts with the
//! secrets the subject decapsulates them to, and a public key that fails FIPS 203's modulus
//! check. An X-Wing case also has a ciphertext whose X25519 part is the all-zero
//! (low-order) point. The inputs are the two receivers of
//! `erc/assets/vectors/derivations.json`, whose values the subject must reproduce, and `N`
//! cases per KEM from public labels, `SHAKE256("pqsap-wallet/kemdiff/v1/" || label)`.
//!
//! Each other implementation recomputes every value from the inputs, with the
//! deterministic encapsulation it offers for tests, and encapsulates `N` times per KEM
//! with its own randomness; the subject decapsulates those.
//!
//! Usage, from wallet/, after `scripts/fetch-boringssl.sh` (Go 1.26 or later comes
//! through GOTOOLCHAIN, default go1.26.11; noble-post-quantum is installed from
//! `diff/noble/package-lock.json` with `npm ci`):
//!
//!     cargo run --release --bin kemdiff -- run [N]
//!
//! It writes `bench/results/<date>-kem-differential.json` and exits non-zero on any
//! mismatch.

use pqsap_wallet::record;
use serde_json::{json, Value};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

const PREFIX: &[u8] = b"pqsap-wallet/kemdiff/v1/";

fn shake(label: &str, n: usize) -> Vec<u8> {
    let mut x = sha3::Shake256::default();
    x.update(PREFIX);
    x.update(label.as_bytes());
    let mut out = vec![0u8; n];
    x.finalize_xof().read(&mut out);
    out
}

fn sha3_hex(b: &[u8]) -> String {
    use sha3::Digest;
    hex::encode(sha3::Sha3_256::digest(b))
}

fn unhex(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().expect("hex string").trim_start_matches("0x")).expect("hex")
}

/// One KEM as an implementation runs it, on the KEM's own input formats.
struct Lib {
    name: &'static str,
    /// The implementation.
    imp: &'static str,
    seed_len: usize,
    eseed_len: usize,
    ct_len: usize,
    /// Byte range of the ML-KEM public key inside the public key.
    mlkem_pk: std::ops::Range<usize>,
    keygen: fn(&[u8]) -> (Vec<u8>, Vec<u8>),
    encaps: fn(&[u8], &[u8]) -> Option<(Vec<u8>, [u8; 32])>,
    /// `None` when the implementation returns an error.
    decaps: fn(&[u8], &[u8]) -> Option<[u8; 32]>,
    /// Whether the implementation accepts the public key for encapsulation.
    accepts_pk: fn(&[u8]) -> bool,
}

macro_rules! mlkem {
    ($m:ident, $pk:ident, $sk:ident, $ct:ident, $pkn:expr, $skn:expr, $ctn:expr) => {{
        use libcrux_ml_kem::$m as m;
        fn keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
            let kp = m::generate_key_pair(seed.try_into().unwrap());
            (kp.public_key().as_slice().to_vec(), kp.private_key().as_slice().to_vec())
        }
        fn encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
            let pk = m::$pk::from(<[u8; $pkn]>::try_from(pk).ok()?);
            let (ct, ss) = m::encapsulate(&pk, e.try_into().unwrap());
            Some((ct.as_slice().to_vec(), ss))
        }
        fn decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
            let sk = m::$sk::from(<[u8; $skn]>::try_from(sk).ok()?);
            let ct = m::$ct::from(<[u8; $ctn]>::try_from(ct).ok()?);
            Some(m::decapsulate(&sk, &ct))
        }
        fn accepts_pk(pk: &[u8]) -> bool {
            <[u8; $pkn]>::try_from(pk).map(|a| m::validate_public_key(&m::$pk::from(a))).unwrap_or(false)
        }
        (keygen as fn(&[u8]) -> (Vec<u8>, Vec<u8>), encaps as fn(&[u8], &[u8]) -> Option<(Vec<u8>, [u8; 32])>,
         decaps as fn(&[u8], &[u8]) -> Option<[u8; 32]>, accepts_pk as fn(&[u8]) -> bool)
    }};
}

use pqsap_wallet::suites::xwing as xw;
/// Suite 0x01's X-Wing, with its input checks (src/suites/xwing.rs).
fn xwing_imp() -> &'static str {
    assert_eq!(xw::implementation(), "kem-ct");
    "kem-ct (spec/kem/rust, printed from spec/kem's Lean programs), with suite 0x01's input checks"
}
fn xwing_keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let seed: [u8; 32] = seed.try_into().unwrap();
    (xw::keypair(&seed).to_vec(), seed.to_vec())
}
fn xwing_encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
    let (ct, ss) = xw::encaps_derand(pk, e.try_into().unwrap())?;
    Some((ct.to_vec(), ss))
}
fn xwing_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    xw::decaps_checked(sk, ct)
}
fn xwing_accepts_pk(pk: &[u8]) -> bool {
    xw::pk_ok(pk)
}
/// libcrux-kem's X-Wing on its own, which refuses a low-order X25519 key when it encapsulates,
/// with FIPS 203's modulus check before (as the suite checks).
fn lx_encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
    let (ct, ss) = xw::by_libcrux::enc(pk.try_into().ok()?, e.try_into().unwrap())?;
    Some((ct.to_vec(), ss))
}
fn lx_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    xw::by_libcrux::dec(sk.try_into().ok()?, ct.try_into().ok()?)
}
fn lx_accepts_pk(pk: &[u8]) -> bool {
    pk.len() == 1216
        && libcrux_ml_kem::mlkem768::validate_public_key(&libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(<[u8; 1184]>::try_from(&pk[..1184]).unwrap()))
}
fn lx_keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let seed: [u8; 32] = seed.try_into().unwrap();
    (xw::by_libcrux::keypair(&seed).to_vec(), seed.to_vec())
}
/// Jazzline's X-Wing with suite 0x01's input checks, as the suite ran it before: libcrux's
/// FIPS 203 modulus check and the low-order test before encapsulating, and the low-order test
/// before decapsulating (Jazzline's code has neither).
use pqsap_wallet::suites::jazzline as jz;
fn jz_accepts_pk(pk: &[u8]) -> bool {
    lx_accepts_pk(pk) && !xw::x25519_low_order(&pk[1184..])
}
fn jz_keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let (pk, sk) = jz::keypair_derand(seed.try_into().unwrap()).expect("Jazzline's keygen");
    (pk.to_vec(), sk.to_vec())
}
fn jz_encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
    if !jz_accepts_pk(pk) {
        return None;
    }
    let (ct, ss) = jz::enc_derand(pk.try_into().ok()?, e.try_into().unwrap())?;
    Some((ct.to_vec(), ss))
}
fn jz_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    let ct: &[u8; jz::CT_LEN] = ct.try_into().ok()?;
    if xw::x25519_low_order(&ct[1088..]) {
        return None;
    }
    jz::dec(sk.try_into().ok()?, ct)
}

/// Suite 0x01's X-Wing on a key prepared from the seed, with the suite's low-order check, as the
/// wallet's scan decapsulates (`xwing::decaps_prepared_checked`).
fn xwing_prepared_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    xw::decaps_prepared_checked(&kem_ct::xwing::prepare(sk.try_into().ok()?), ct)
}
const XWING_PREPARED: &str = "kem-ct (spec/kem/rust), decapsulating on a prepared key, with suite 0x01's input checks";
/// `kem-ct`'s ML-KEM-1024 on a prepared key, as the wallet's scan decapsulates for suite 0x03.
fn mlkem1024_prepared_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    kem_ct::mlkem1024::decaps_prepared(&kem_ct::mlkem1024::prepare(sk).ok()?, ct).ok()
}
const KEM_CT_PREPARED: &str = "kem-ct (spec/kem/rust), decapsulating on a prepared key";
use pqsap_wallet::suites::fastpq as fp;
/// Suite 0x03's ML-KEM-1024 on a key prepared by note 000003's library.
fn fastpq_mlkem1024_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    fp::mlkem1024_decaps(&fp::mlkem1024_prepare(sk)?, ct)
}
/// Suite 0x01's X-Wing with its ML-KEM-768 part on a key prepared by note 000003's library, and
/// the suite's low-order check.
fn fastpq_xwing_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    fp::xwing_decaps(&fp::xwing_prepare(sk.try_into().ok()?)?, ct)
}
const FASTPQ_MLKEM1024: &str = "note 000003's library (anthropics/crypto-notes a9d52cd), decapsulating on its prepared key";
const FASTPQ_XWING: &str = "note 000003's library (anthropics/crypto-notes a9d52cd) for the ML-KEM-768 part on its prepared key, kem-ct's X25519 and combiner, with suite 0x01's input checks";

/// The decapsulation on a prepared key, for the KEMs the wallet prepares.
fn prepared_decaps(kem: &str) -> Option<(&'static str, fn(&[u8], &[u8]) -> Option<[u8; 32]>)> {
    match kem {
        "xwing" => Some((XWING_PREPARED, xwing_prepared_decaps)),
        "mlkem1024" => Some((KEM_CT_PREPARED, mlkem1024_prepared_decaps)),
        _ => None,
    }
}

/// `kem-ct`'s ML-KEM (spec/kem/rust), on FIPS 203's `d || z` and `m`.
macro_rules! kemct {
    ($m:ident) => {{
        use kem_ct::$m as m;
        fn keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
            let (d, z) = seed.split_at(32);
            let (ek, dk) = m::keygen_derand(d.try_into().unwrap(), z.try_into().unwrap());
            (ek.to_vec(), dk.to_vec())
        }
        fn encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
            let (ct, ss) = m::encaps_derand(pk, e.try_into().unwrap()).ok()?;
            Some((ct.to_vec(), ss))
        }
        fn decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
            m::decaps(sk, ct).ok()
        }
        fn accepts_pk(pk: &[u8]) -> bool {
            m::check_encapsulation_key(pk).is_ok()
        }
        (keygen as fn(&[u8]) -> (Vec<u8>, Vec<u8>), encaps as fn(&[u8], &[u8]) -> Option<(Vec<u8>, [u8; 32])>,
         decaps as fn(&[u8], &[u8]) -> Option<[u8; 32]>, accepts_pk as fn(&[u8]) -> bool)
    }};
}
const KEM_CT: &str = "kem-ct (spec/kem/rust, printed from spec/kem's Lean programs)";

use pqsap_wallet::suites::symcrypt as sc;
const SYMCRYPT: &str = "SymCrypt c2e575a (symcrust, Rust)";
fn sc_keygen(seed: &[u8]) -> (Vec<u8>, Vec<u8>) {
    let (ek, dk) = sc::keygen(seed.try_into().unwrap()).unwrap();
    (ek.to_vec(), dk.to_vec())
}
fn sc_encaps(pk: &[u8], e: &[u8]) -> Option<(Vec<u8>, [u8; 32])> {
    let (ss, ct) = sc::encaps(pk.try_into().ok()?, e.try_into().unwrap())?;
    Some((ct.to_vec(), ss))
}
fn sc_decaps(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    sc::decaps(sk.try_into().ok()?, ct.try_into().ok()?)
}
fn sc_accepts_pk(pk: &[u8]) -> bool {
    sc::ek_valid(pk)
}

/// The subjects: the wallet's KEMs.
fn libs() -> Vec<Lib> {
    let (k7, e7, d7, a7) = mlkem!(mlkem768, MlKem768PublicKey, MlKem768PrivateKey, MlKem768Ciphertext, 1184, 2400, 1088);
    let (c10, f10, g10, b10) = kemct!(mlkem1024);
    vec![
        Lib { name: "mlkem768", imp: "libcrux-ml-kem", seed_len: 64, eseed_len: 32, ct_len: 1088, mlkem_pk: 0..1184, keygen: k7, encaps: e7, decaps: d7, accepts_pk: a7 },
        Lib { name: "mlkem1024", imp: KEM_CT, seed_len: 64, eseed_len: 32, ct_len: 1568, mlkem_pk: 0..1568, keygen: c10, encaps: f10, decaps: g10, accepts_pk: b10 },
        Lib { name: "xwing", imp: xwing_imp(), seed_len: 32, eseed_len: 64, ct_len: 1120, mlkem_pk: 0..1184, keygen: xwing_keygen, encaps: xwing_encaps, decaps: xwing_decaps, accepts_pk: xwing_accepts_pk },
    ]
}

/// The implementations that recompute the subjects' cases in process: `kem-ct`'s ML-KEM-768;
/// SymCrypt's ML-KEM-1024, which suite 0x03 ran before, and libcrux's, which it ran before
/// that; libcrux-kem's X-Wing, and Jazzline's where this build has it and the CPU can run it,
/// which suite 0x01 ran before; and the subjects of suites 0x01 and 0x03 decapsulating on
/// prepared keys, as the wallet's scan does, on `kem-ct` and, where this build has it, on note
/// 000003's library.
fn others() -> Vec<Lib> {
    let (c7, f7, g7, b7) = kemct!(mlkem768);
    let (k10, e10, d10, a10) = mlkem!(mlkem1024, MlKem1024PublicKey, MlKem1024PrivateKey, MlKem1024Ciphertext, 1568, 3168, 1568);
    let (c10, f10, _, b10) = kemct!(mlkem1024);
    let mut v = vec![
        Lib { name: "mlkem1024", imp: KEM_CT_PREPARED, seed_len: 64, eseed_len: 32, ct_len: 1568, mlkem_pk: 0..1568, keygen: c10, encaps: f10, decaps: mlkem1024_prepared_decaps, accepts_pk: b10 },
        Lib { name: "xwing", imp: XWING_PREPARED, seed_len: 32, eseed_len: 64, ct_len: 1120, mlkem_pk: 0..1184, keygen: xwing_keygen, encaps: xwing_encaps, decaps: xwing_prepared_decaps, accepts_pk: xwing_accepts_pk },
        Lib { name: "mlkem768", imp: KEM_CT, seed_len: 64, eseed_len: 32, ct_len: 1088, mlkem_pk: 0..1184, keygen: c7, encaps: f7, decaps: g7, accepts_pk: b7 },
        Lib { name: "mlkem1024", imp: SYMCRYPT, seed_len: 64, eseed_len: 32, ct_len: 1568, mlkem_pk: 0..1568, keygen: sc_keygen, encaps: sc_encaps, decaps: sc_decaps, accepts_pk: sc_accepts_pk },
        Lib { name: "mlkem1024", imp: "libcrux-ml-kem", seed_len: 64, eseed_len: 32, ct_len: 1568, mlkem_pk: 0..1568, keygen: k10, encaps: e10, decaps: d10, accepts_pk: a10 },
        Lib { name: "xwing", imp: "libcrux-kem", seed_len: 32, eseed_len: 64, ct_len: 1120, mlkem_pk: 0..1184, keygen: lx_keygen, encaps: lx_encaps, decaps: lx_decaps, accepts_pk: lx_accepts_pk },
    ];
    if jz::available() {
        v.push(Lib { name: "xwing", imp: JAZZLINE, seed_len: 32, eseed_len: 64, ct_len: 1120, mlkem_pk: 0..1184, keygen: jz_keygen, encaps: jz_encaps, decaps: jz_decaps, accepts_pk: jz_accepts_pk });
    }
    if fp::available() {
        v.push(Lib { name: "mlkem1024", imp: FASTPQ_MLKEM1024, seed_len: 64, eseed_len: 32, ct_len: 1568, mlkem_pk: 0..1568, keygen: c10, encaps: f10, decaps: fastpq_mlkem1024_decaps, accepts_pk: b10 });
        v.push(Lib { name: "xwing", imp: FASTPQ_XWING, seed_len: 32, eseed_len: 64, ct_len: 1120, mlkem_pk: 0..1184, keygen: xwing_keygen, encaps: xwing_encaps, decaps: fastpq_xwing_decaps, accepts_pk: xwing_accepts_pk });
    }
    v
}
const JAZZLINE: &str = "Jazzline's jkem.s (CCS 2025 artifact, Zenodo 10.5281/zenodo.16604164; SHA-256 in inputs.jazzline), with suite 0x01's input checks";

fn lib(name: &str) -> Lib {
    libs().into_iter().find(|l| l.name == name).expect("known KEM")
}

fn h(b: &[u8]) -> String {
    hex::encode(b)
}

fn opt(s: Option<[u8; 32]>) -> String {
    s.map(|s| h(&s)).unwrap_or_else(|| "err".into())
}

/// One case as a line: kem source seed pk eseed ct ss ct_t1 ss_t1 ct_t2 ss_t2 pk_bad
/// subject_on_pk_bad ct_low ss_low pk_low subject_on_pk_low (hex; `-` where a field does
/// not apply, `err` where the subject returns an error). `pk_low` is an X-Wing public key whose
/// X25519 part is the all-zero point.
fn case_line(l: &Lib, source: &str, i: usize, seed: &[u8], eseed: &[u8], expect: Option<(&[u8], &[u8], &[u8])>) -> (String, bool) {
    let (pk, sk) = (l.keygen)(seed);
    let (ct, ss) = (l.encaps)(&pk, eseed).expect("encaps");
    let mut ok = true;
    if let Some((epk, ect, ess)) = expect {
        ok = pk == epk && ct == ect && ss[..] == *ess;
    }
    let mlkem_ct = if l.name == "xwing" { 1088 } else { l.ct_len };
    let mut t1 = ct.clone();
    t1[(i * 97 + 5) % mlkem_ct] ^= 0x01;
    let mut t2 = ct.clone();
    let k = if l.name == "xwing" { 1088 + i % 32 } else { l.ct_len - 1 - i % 17 };
    t2[k] ^= 0x01;
    let mut bad = pk.clone();
    bad[l.mlkem_pk.start] = 0xff;
    bad[l.mlkem_pk.start + 1] |= 0x0f;
    let (low, low_ss, low_pk, low_pk_verdict) = if l.name == "xwing" {
        let mut c = ct.clone();
        c[1088..].fill(0);
        let s = (l.decaps)(&sk, &c);
        let mut p = pk.clone();
        p[1184..].fill(0);
        let v = if (l.accepts_pk)(&p) && (l.encaps)(&p, eseed).is_some() { "accept" } else { "reject" };
        (h(&c), opt(s), h(&p), v.to_string())
    } else {
        ("-".into(), "-".into(), "-".into(), "-".into())
    };
    let line = [
        l.name.to_string(), source.to_string(), h(seed), h(&pk), h(eseed), h(&ct), h(&ss),
        h(&t1), opt((l.decaps)(&sk, &t1)), h(&t2), opt((l.decaps)(&sk, &t2)),
        h(&bad), if (l.accepts_pk)(&bad) { "accept".into() } else { "reject".into() }, low, low_ss, low_pk, low_pk_verdict,
    ]
    .join(" ");
    (line, ok)
}

/// For each KEM and each in-process implementation, how many lines it computes identically
/// to the subject (same, of).
type Same = BTreeMap<&'static str, BTreeMap<&'static str, [usize; 2]>>;

/// The cases, the mismatches, and [`Same`].
fn cases(n: usize, root: &Path) -> (String, Vec<String>, Same) {
    let mut out = String::new();
    let mut bad = Vec::new();
    let others = others();
    let mut same: Same = BTreeMap::new();
    let mut cross = |l: &Lib, line: &str, source: &str, i: usize, seed: &[u8], eseed: &[u8], bad: &mut Vec<String>| {
        for other in others.iter().filter(|o| o.name == l.name) {
            let ok = case_line(other, source, i, seed, eseed, None).0 == line;
            let c = same.entry(other.name).or_default().entry(other.imp).or_default();
            c[0] += ok as usize;
            c[1] += 1;
            if !ok {
                bad.push(format!("{}: {} {source} differs from {}", other.imp, l.name, l.imp));
            }
        }
    };
    let vectors: Value = serde_json::from_str(&std::fs::read_to_string(root.join("erc/assets/vectors/derivations.json")).unwrap()).unwrap();
    for v in vectors["vectors"].as_array().unwrap() {
        let id = v["suite_id"].as_str().unwrap();
        let (l, seed, eseed) = match id {
            "0x01" => (lib("xwing"), unhex(&v["receiver"]["keygen_inputs"]["seed"]), unhex(&v["encapsulation"]["randomness"]["eseed"])),
            "0x03" => (lib("mlkem1024"), unhex(&v["receiver"]["keygen_inputs"]["d||z"]), unhex(&v["encapsulation"]["randomness"]["m"])),
            _ => continue,
        };
        let (epk, ect, ess) = (unhex(&v["receiver"]["view_pk"]), unhex(&v["encapsulation"]["ct"]), unhex(&v["encapsulation"]["ss_kem"]));
        let source = format!("derivations.json/{id}");
        let (line, ok) = case_line(&l, &source, 0, &seed, &eseed, Some((&epk, &ect, &ess)));
        if !ok {
            bad.push(format!("{} does not reproduce derivations.json/{id}", l.imp));
        }
        cross(&l, &line, &source, 0, &seed, &eseed, &mut bad);
        out += &line;
        out.push('\n');
    }
    for l in libs() {
        for i in 0..n {
            let seed = shake(&format!("{}/{i}/keygen", l.name), l.seed_len);
            let eseed = shake(&format!("{}/{i}/encaps", l.name), l.eseed_len);
            let source = format!("label/{i}");
            let line = case_line(&l, &source, i, &seed, &eseed, None).0;
            cross(&l, &line, &source, i, &seed, &eseed, &mut bad);
            out += &line;
            out.push('\n');
        }
    }
    (out, bad, same)
}

/// The subject decapsulates what another implementation encapsulated with its own randomness.
fn check_encaps(report: &Value) -> (BTreeMap<String, [usize; 2]>, Vec<String>) {
    let mut counts: BTreeMap<String, [usize; 2]> = BTreeMap::new();
    let mut bad = Vec::new();
    for e in report["encaps"].as_array().unwrap() {
        let kem = e["kem"].as_str().unwrap();
        let l = lib(kem);
        let (_, sk) = (l.keygen)(&unhex(&e["seed"]));
        let ok = (l.decaps)(&sk, &unhex(&e["ct"])).map(|s| s.to_vec()) == Some(unhex(&e["ss"]));
        let c = counts.entry(kem.to_string()).or_default();
        c[0] += ok as usize;
        c[1] += 1;
        if !ok {
            bad.push(format!("{kem}: {} does not decapsulate {}'s ciphertext for seed {}", l.imp, report["impl"], e["seed"]));
        }
        if let Some((imp, decaps)) = prepared_decaps(kem) {
            let ok = decaps(&sk, &unhex(&e["ct"])).map(|s| s.to_vec()) == Some(unhex(&e["ss"]));
            let c = counts.entry(format!("{kem}, prepared key")).or_default();
            c[0] += ok as usize;
            c[1] += 1;
            if !ok {
                bad.push(format!("{kem}: {imp} does not decapsulate {}'s ciphertext for seed {}", report["impl"], e["seed"]));
            }
        }
    }
    (counts, bad)
}

fn run(cmd: &mut Command) -> Result<String, String> {
    let o = cmd.output().map_err(|e| format!("{cmd:?}: {e}"))?;
    if !o.status.success() {
        return Err(format!("{cmd:?} failed:\n{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)));
    }
    Ok(String::from_utf8_lossy(&o.stdout).to_string())
}

fn lock_versions(root: &Path) -> Value {
    let lock = std::fs::read_to_string(root.join("wallet/Cargo.lock")).unwrap();
    let mut m = serde_json::Map::new();
    let lines: Vec<&str> = lock.lines().collect();
    for (i, line) in lines.iter().enumerate() {
        if let Some(name) = line.strip_prefix("name = \"libcrux") {
            let name = format!("libcrux{}", name.trim_end_matches('"'));
            let v = lines[i + 1].trim_start_matches("version = \"").trim_end_matches('"');
            m.insert(name, json!(v));
        }
    }
    Value::Object(m)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) != Some("run") {
        eprintln!("usage: kemdiff run [N]");
        std::process::exit(2);
    }
    let n: usize = args.get(2).map(|s| s.parse().expect("N")).unwrap_or(100);
    let root = record::repo_root();
    let wallet = root.join("wallet");
    let work = wallet.join("target/kemdiff");
    std::fs::create_dir_all(&work).unwrap();

    let (text, mut mismatches, same) = cases(n, &root);
    let case_path = work.join("cases.txt");
    std::fs::write(&case_path, &text).unwrap();

    // Go: crypto/mlkem and crypto/mlkem/mlkemtest.
    let toolchain = std::env::var("GOTOOLCHAIN").unwrap_or_else(|_| "go1.26.11".into());
    let go_version = run(Command::new("go").arg("version").env("GOTOOLCHAIN", &toolchain)).unwrap().trim().to_string();
    let go: Value = serde_json::from_str(
        &run(Command::new("go").args(["run", "."]).arg(&case_path).arg(n.to_string()).current_dir(wallet.join("diff/go")).env("GOTOOLCHAIN", &toolchain)).unwrap(),
    )
    .unwrap();

    // BoringSSL, built by scripts/fetch-boringssl.sh.
    let bssl_src = PathBuf::from(std::env::var("BORINGSSL_SRC").unwrap_or_else(|_| "/root/deps/boringssl-c22d9ea".into()));
    let bssl_commit = run(Command::new("git").arg("-C").arg(&bssl_src).args(["rev-parse", "HEAD"])).unwrap().trim().to_string();
    let exe = work.join("bssl_kemdiff");
    run(Command::new("c++")
        .args(["-O2", "-std=c++17", "-o"])
        .arg(&exe)
        .arg(wallet.join("diff/boringssl/kemdiff.cc"))
        .arg(format!("-I{}", bssl_src.join("include").display()))
        .arg(format!("-I{}", bssl_src.display()))
        .arg(bssl_src.join("build/libcrypto.a"))
        .arg("-lpthread"))
    .unwrap();
    let bssl: Value = serde_json::from_str(&run(Command::new(&exe).arg(&case_path).arg(n.to_string())).unwrap()).unwrap();

    // noble-post-quantum, pinned by diff/noble/package-lock.json.
    let noble_dir = wallet.join("diff/noble");
    if !noble_dir.join("node_modules/@noble/post-quantum").exists() {
        run(Command::new("npm").args(["ci", "--ignore-scripts", "--no-audit", "--no-fund"]).current_dir(&noble_dir)).unwrap();
    }
    let node_version = run(Command::new("node").arg("--version")).unwrap().trim().to_string();
    let noble_lock = std::fs::read(noble_dir.join("package-lock.json")).unwrap();
    let noble: Value =
        serde_json::from_str(&run(Command::new("node").arg("kemdiff.mjs").arg(&case_path).arg(n.to_string()).current_dir(&noble_dir)).unwrap()).unwrap();

    let mut by_impl = serde_json::Map::new();
    for report in [&go, &bssl, &noble] {
        let (counts, bad) = check_encaps(report);
        mismatches.extend(report["mismatches"].as_array().unwrap().iter().map(|m| m.as_str().unwrap().to_string()));
        mismatches.extend(bad);
        by_impl.insert(
            report["impl"].as_str().unwrap().to_string(),
            json!({ "checks": report["checks"], "observed": report["observed"],
                    "subject_decapsulates_their_encapsulations": counts }),
        );
    }

    let lines = text.lines().count();
    let path = record::write(
        "kem-differential",
        json!({
            "inputs": {
                "n_per_kem": n,
                "cases": { "file": "wallet/target/kemdiff/cases.txt", "lines": lines, "sha3_256": sha3_hex(text.as_bytes()),
                           "labels": "SHAKE256(\"pqsap-wallet/kemdiff/v1/\" || kem/i/keygen or kem/i/encaps), plus the two receivers of erc/assets/vectors/derivations.json" },
                "subjects": { "xwing": xwing_imp(), "mlkem768": "libcrux-ml-kem", "mlkem1024": KEM_CT },
                "prepared": { "xwing": XWING_PREPARED, "mlkem1024": KEM_CT_PREPARED },
                "kem_ct": { "source": "spec/kem/rust", "generated_from": "spec/kem's Lean programs by `lake exe emit-rust`; spec/kem/check.py checks the files are current" },
                "libcrux": lock_versions(&root),
                "symcrypt": { "commit": "c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be", "branch": "feature/verifiedcrypto",
                              "source": "https://github.com/microsoft/SymCrypt", "crate": "symcrust (SymCRust/), pinned in wallet/Cargo.toml" },
                "jazzline": { "jkem_s_sha256": pqsap_wallet::suites::jazzline::JKEM_S_SHA256, "ran": jz::available(),
                              "fetch": "wallet/scripts/fetch-jazzline.sh" },
                "fastpq": { "source": "https://github.com/anthropics/crypto-notes", "commit": fp::COMMIT, "path": fp::PATH,
                            "ran": fp::available(), "cpu": fp::cpu(), "fetch": "wallet/scripts/fetch-fastpq.sh" },
                "go": go_version,
                "boringssl": { "commit": bssl_commit, "source": "https://boringssl.googlesource.com/boringssl", "fetch": "wallet/scripts/fetch-boringssl.sh" },
                "noble_post_quantum": { "impl": noble["impl"], "node": node_version, "package_lock_sha3_256": sha3_hex(&noble_lock),
                                        "source": "https://github.com/paulmillr/noble-post-quantum, from npm" },
            },
            "checks": {
                "keygen": "the public key from the same keygen input",
                "decaps": "the shared secret of the subject's ciphertext",
                "rejection": "the shared secrets of two tampered ciphertexts (implicit rejection for ML-KEM; for X-Wing one byte flipped in each half)",
                "encaps_det": "ciphertext and shared secret from the same encapsulation input, through the implementation's entry point for fixed randomness (test-only in Go and BoringSSL; the optional argument of encapsulate in noble)",
                "bad_pk": "a public key whose first ML-KEM coefficient is 4095 (FIPS 203's modulus check) is refused, at import or at encapsulation, as the subject (with suite 0x01's checks for X-Wing) refuses it",
                "low_order_pk": "X-Wing with the X25519 public key set to the all-zero point: refused or accepted for encapsulation as the subject, with suite 0x01's checks, does",
                "low_order": "X-Wing with the X25519 ciphertext set to the all-zero point: the same outcome as the subject, with suite 0x01's checks (both fail, or the same secret)",
                "subject_decapsulates_their_encapsulations": "the subject decapsulates N ciphertexts per KEM that the other implementation made with its own randomness; for X-Wing and ML-KEM-1024 also on a prepared key, as the wallet's scan does (the entries named `<kem>, prepared key`)",
                "in_process_same_lines": "in process, kem-ct recomputes every field of every ML-KEM-768 case, SymCrypt and libcrux-ml-kem every field of every ML-KEM-1024 case, and libcrux-kem and (where it ran) Jazzline every field of every X-Wing case (with suite 0x01's input checks), and each gets the same line as the subject; so do the subjects for X-Wing and ML-KEM-1024 decapsulating on prepared keys, as the wallet's scan does",
            },
            "implementations": by_impl,
            "in_process_same_lines": same,
            "machine": record::machine(),
            "mismatches": mismatches,
            "pass": mismatches.is_empty(),
        }),
    );
    println!("{} ({} mismatches)", path.display(), mismatches.len());
    for m in &mismatches {
        println!("  {m}");
    }
    if !mismatches.is_empty() {
        std::process::exit(1);
    }
}
