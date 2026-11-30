//! FrodoKEM-640-AES from liboqs 0.16.0 (built by build.rs), as a function of
//! explicit coins.
//!
//! This is the salted FrodoKEM of draft-longa-cfrg-frodokem, with a 9,752-byte
//! ciphertext. ISO/IEC 18033-2 Amd 2:2026 standardizes FrodoKEM but not its 640
//! parameter set, which the Internet-Draft otherwise matches. The unsalted round-3
//! design is what liboqs now calls eFrodoKEM. The
//! wallet used liboqs 0.13.0's round-3 FrodoKEM (9,720 bytes) through `oqs-sys`
//! before; results from then are labelled as such.
//!
//! liboqs draws randomness through `OQS_randombytes`, and FrodoKEM has no
//! deterministic entry points (its seed lengths are 0). This module installs a
//! callback that reads from a per-thread SHAKE256 stream when one is set (so keygen
//! and encaps become functions of their coins, as in the specification), from a fixed
//! byte string when one is set (conformance vectors), and from the operating system
//! otherwise.

use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::cell::RefCell;
use std::ffi::{c_char, c_int};
use std::sync::{Once, OnceLock};

include!(concat!(env!("OUT_DIR"), "/oqs_lengths.rs"));

extern "C" {
    fn OQS_init();
    fn OQS_version() -> *const c_char;
    fn OQS_randombytes_custom_algorithm(f: Option<unsafe extern "C" fn(*mut u8, usize)>);
    fn OQS_KEM_frodokem_640_aes_keypair(pk: *mut u8, sk: *mut u8) -> c_int;
    fn OQS_KEM_frodokem_640_aes_encaps(ct: *mut u8, ss: *mut u8, pk: *const u8) -> c_int;
    fn OQS_KEM_frodokem_640_aes_decaps(ss: *mut u8, ct: *const u8, sk: *const u8) -> c_int;
}

const OQS_SUCCESS: c_int = 0;

thread_local! {
    static COINS: RefCell<Option<sha3::Shake256Reader>> = const { RefCell::new(None) };
    /// A fixed byte string to serve instead (conformance vectors), and how much was read.
    static FIXED: RefCell<Option<(Vec<u8>, usize)>> = const { RefCell::new(None) };
}

unsafe extern "C" fn randombytes(buf: *mut u8, n: usize) {
    let out = std::slice::from_raw_parts_mut(buf, n);
    let served = FIXED.with(|f| {
        let mut f = f.borrow_mut();
        let Some((bytes, at)) = f.as_mut() else { return false };
        let end = (*at + n).min(bytes.len());
        let got = end - *at;
        out[..got].copy_from_slice(&bytes[*at..end]);
        out[got..].fill(0);
        *at += n;
        true
    });
    if served {
        return;
    }
    COINS.with(|c| match c.borrow_mut().as_mut() {
        Some(r) => r.read(out),
        None => rand::RngCore::fill_bytes(&mut rand::rngs::OsRng, out),
    });
}

/// Runs `f` with liboqs randomness served from `bytes`, in order; returns how
/// many bytes liboqs asked for (so a caller can check it asked for exactly them).
pub fn with_fixed_bytes<T>(bytes: &[u8], f: impl FnOnce() -> T) -> (T, usize) {
    FIXED.with(|x| *x.borrow_mut() = Some((bytes.to_vec(), 0)));
    let out = f();
    let used = FIXED.with(|x| x.borrow_mut().take().map(|(_, at)| at).unwrap_or(0));
    (out, used)
}

static INIT: Once = Once::new();

fn init() {
    INIT.call_once(|| unsafe {
        OQS_init();
        OQS_randombytes_custom_algorithm(Some(randombytes));
    });
}

/// Runs `f` with liboqs randomness drawn from SHAKE256(label || seed).
pub fn with_coins<T>(seed: &[u8; 32], label: &[u8], f: impl FnOnce() -> T) -> T {
    let mut x = sha3::Shake256::default();
    x.update(&[label.len() as u8]);
    x.update(label);
    x.update(seed);
    COINS.with(|c| *c.borrow_mut() = Some(x.finalize_xof()));
    let out = f();
    COINS.with(|c| *c.borrow_mut() = None);
    out
}

/// FrodoKEM-640-AES (salted) through liboqs.
pub struct Frodo640Oqs;

impl Frodo640Oqs {
    pub fn name(&self) -> String {
        "FrodoKEM-640-AES".into()
    }
    pub fn pk_len(&self) -> usize {
        FRODO640_PK
    }
    pub fn sk_len(&self) -> usize {
        FRODO640_SK
    }
    pub fn ct_len(&self) -> usize {
        FRODO640_CT
    }
    pub fn ss_len(&self) -> usize {
        FRODO640_SS
    }
    pub fn keypair(&self) -> (Vec<u8>, Vec<u8>) {
        init();
        let mut pk = vec![0u8; FRODO640_PK];
        let mut sk = vec![0u8; FRODO640_SK];
        let r = unsafe { OQS_KEM_frodokem_640_aes_keypair(pk.as_mut_ptr(), sk.as_mut_ptr()) };
        assert_eq!(r, OQS_SUCCESS);
        (pk, sk)
    }
    pub fn encaps(&self, pk: &[u8]) -> (Vec<u8>, Vec<u8>) {
        init();
        assert_eq!(pk.len(), FRODO640_PK);
        let mut ct = vec![0u8; FRODO640_CT];
        let mut ss = vec![0u8; FRODO640_SS];
        let r = unsafe { OQS_KEM_frodokem_640_aes_encaps(ct.as_mut_ptr(), ss.as_mut_ptr(), pk.as_ptr()) };
        assert_eq!(r, OQS_SUCCESS);
        (ss, ct)
    }
    pub fn decaps(&self, sk: &[u8], ct: &[u8]) -> Vec<u8> {
        init();
        assert_eq!(sk.len(), FRODO640_SK);
        assert_eq!(ct.len(), FRODO640_CT);
        let mut ss = vec![0u8; FRODO640_SS];
        let r = unsafe { OQS_KEM_frodokem_640_aes_decaps(ss.as_mut_ptr(), ct.as_ptr(), sk.as_ptr()) };
        assert_eq!(r, OQS_SUCCESS);
        ss
    }
}

pub fn frodo640() -> &'static Frodo640Oqs {
    static K: OnceLock<Frodo640Oqs> = OnceLock::new();
    K.get_or_init(|| Frodo640Oqs)
}

/// liboqs's version string.
pub fn version() -> String {
    init();
    unsafe { std::ffi::CStr::from_ptr(OQS_version()) }.to_string_lossy().into_owned()
}
