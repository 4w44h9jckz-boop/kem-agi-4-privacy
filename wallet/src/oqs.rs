//! liboqs KEMs as functions of explicit coins.
//!
//! liboqs draws randomness through `OQS_randombytes`. This module installs a
//! callback that reads from a per-thread SHAKE256 stream when one is set (so
//! keygen and encaps become functions of their coins, as in the specification)
//! and from the operating system otherwise.

use oqs_sys::{common, kem, rand as orand};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use std::cell::RefCell;
use std::sync::{Once, OnceLock};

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
        common::OQS_init();
        orand::OQS_randombytes_custom_algorithm(Some(randombytes));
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

/// One liboqs KEM algorithm.
pub struct OqsKem {
    ptr: usize, // *const OQS_KEM, read-only after creation
}

impl OqsKem {
    fn new(name: &[u8]) -> Self {
        init();
        let ptr = unsafe { kem::OQS_KEM_new(name.as_ptr() as *const _) };
        assert!(!ptr.is_null(), "liboqs algorithm not enabled: {}", String::from_utf8_lossy(name));
        Self { ptr: ptr as usize }
    }
    fn k(&self) -> &kem::OQS_KEM {
        unsafe { &*(self.ptr as *const kem::OQS_KEM) }
    }
    pub fn name(&self) -> String {
        unsafe { std::ffi::CStr::from_ptr(self.k().method_name) }.to_string_lossy().into_owned()
    }
    pub fn pk_len(&self) -> usize {
        self.k().length_public_key
    }
    pub fn sk_len(&self) -> usize {
        self.k().length_secret_key
    }
    pub fn ct_len(&self) -> usize {
        self.k().length_ciphertext
    }
    pub fn ss_len(&self) -> usize {
        self.k().length_shared_secret
    }
    pub fn keypair(&self) -> (Vec<u8>, Vec<u8>) {
        let mut pk = vec![0u8; self.pk_len()];
        let mut sk = vec![0u8; self.sk_len()];
        let r = unsafe { (self.k().keypair.unwrap())(pk.as_mut_ptr(), sk.as_mut_ptr()) };
        assert!(r == common::OQS_STATUS::OQS_SUCCESS);
        (pk, sk)
    }
    pub fn encaps(&self, pk: &[u8]) -> (Vec<u8>, Vec<u8>) {
        assert_eq!(pk.len(), self.pk_len());
        let mut ct = vec![0u8; self.ct_len()];
        let mut ss = vec![0u8; self.ss_len()];
        let r = unsafe { (self.k().encaps.unwrap())(ct.as_mut_ptr(), ss.as_mut_ptr(), pk.as_ptr()) };
        assert!(r == common::OQS_STATUS::OQS_SUCCESS);
        (ss, ct)
    }
    pub fn decaps(&self, sk: &[u8], ct: &[u8]) -> Vec<u8> {
        assert_eq!(sk.len(), self.sk_len());
        assert_eq!(ct.len(), self.ct_len());
        let mut ss = vec![0u8; self.ss_len()];
        let r = unsafe { (self.k().decaps.unwrap())(ss.as_mut_ptr(), ct.as_ptr(), sk.as_ptr()) };
        assert!(r == common::OQS_STATUS::OQS_SUCCESS);
        ss
    }
}

/// FrodoKEM-640-AES, the variant the repository's benchmarks measured.
pub fn frodo640() -> &'static OqsKem {
    static K: OnceLock<OqsKem> = OnceLock::new();
    K.get_or_init(|| OqsKem::new(kem::OQS_KEM_alg_frodokem_640_aes))
}

/// liboqs's version string.
pub fn version() -> String {
    init();
    unsafe { std::ffi::CStr::from_ptr(common::OQS_version()) }.to_string_lossy().into_owned()
}
