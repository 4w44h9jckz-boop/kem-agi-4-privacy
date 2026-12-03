//! ML-KEM from SymCrypt's Rust code (the `symcrust` crate of microsoft/SymCrypt, branch
//! feature/verifiedcrypto, commit c2e575a), whose public functions SymCrypt proves in Lean
//! against FIPS 203 (wallet/scripts/symcrypt_proofs.py re-checks those proofs).
//!
//! The wallet calls only functions those theorems are about (the FIPS 203 column is SymCrypt's
//! own, from SymCRust/lean/Symcrust/Properties/MLKEM/VERIFIED.md):
//!
//! | here     | SymCrypt function                     | Lean theorem                | FIPS 203                         |
//! |----------|---------------------------------------|-----------------------------|----------------------------------|
//! | `keygen` | `key_set_value(d‖z, PrivateSeed)`     | `mlkem.key_set_value.spec`  | `K-PKE.KeyGen` (Alg. 13)         |
//! |          | `key_get_value(EncapsulationKey)`,    | `mlkem.key_get_value.spec`  | the encodings of ek and dk       |
//! |          | `key_get_value(DecapsulationKey)`     |                             |                                  |
//! | `encaps` | `key_set_value(ek, EncapsulationKey)` | `mlkem.key_set_value.spec`  | decoding ek                      |
//! |          | `encapsulate_ex(m)`                   | `mlkem.encapsulate_ex.spec` | `ML-KEM.Encaps_internal` (Alg. 17) |
//! | `decaps` | `key_set_value(dk, DecapsulationKey)` | `mlkem.key_set_value.spec`  | decoding dk                      |
//! |          | `decapsulate`                         | `mlkem.decapsulate.spec`    | `ML-KEM.Decaps` (Alg. 21)        |
//!
//! SymCrypt's Rust code is built to be linked into SymCrypt's C library, from which it imports a
//! few symbols. The wallet is linked without that library, so it defines them below, as one of
//! SymCrypt's C "environments" would. The crate's build script also asks for two static
//! libraries from `SYMCRYPT_LIB_PATH`; `.cargo/config.toml` at the root of this repository points
//! it at `wallet/symcrypt-env`, which holds two empty archives, since every symbol the Rust code
//! needs is defined here.
//!
//! Keys are imported with `FLAG_KEY_NO_FIPS` (0x100), which only skips SymCrypt's FIPS 140
//! self-test (`SymCryptMlKemSelftest`, run once before the first import); every input check is
//! the same with or without it. The theorems hold for every value of the flags argument.

use std::sync::atomic::{compiler_fence, AtomicU32, Ordering};
use symcrust::mlkem::{self, key};

/// `FLAG_KEY_NO_FIPS` of src/mlkem/mlkem.rs (private there).
const FLAG_KEY_NO_FIPS: u32 = 0x100;

/// The ML-KEM parameter sets the wallet uses from SymCrypt.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Set {
    MlKem768,
    MlKem1024,
}

impl Set {
    fn params(self) -> key::Params {
        match self {
            Set::MlKem768 => key::Params::MlKem768,
            Set::MlKem1024 => key::Params::MlKem1024,
        }
    }
    fn k(self) -> usize {
        match self {
            Set::MlKem768 => 3,
            Set::MlKem1024 => 4,
        }
    }
    /// FIPS 203 section 8: 384k + 32.
    pub const fn ek_len(self) -> usize {
        match self {
            Set::MlKem768 => 1184,
            Set::MlKem1024 => 1568,
        }
    }
    /// FIPS 203 section 8: 768k + 96.
    pub const fn dk_len(self) -> usize {
        match self {
            Set::MlKem768 => 2400,
            Set::MlKem1024 => 3168,
        }
    }
    pub const fn ct_len(self) -> usize {
        match self {
            Set::MlKem768 => 1088,
            Set::MlKem1024 => 1568,
        }
    }
}

/// SymCrypt's `SYMCRYPT_ERROR` is a C-like enum that symcrust does not export; `NoError` is 0.
macro_rules! ok {
    ($e:expr) => {
        ($e as u32) == 0
    };
}

fn import(set: Set, bytes: &[u8], format: key::Format) -> Option<Box<key::Key>> {
    let mut k = key::key_allocate(set.params()).ok()?;
    ok!(mlkem::key_set_value(bytes, format, FLAG_KEY_NO_FIPS, &mut k)).then_some(k)
}

/// `ML-KEM.KeyGen_internal(d, z)` from the 64 bytes `d || z`: the encapsulation key and the
/// decapsulation key, in FIPS 203's encodings.
pub fn keygen(set: Set, d_z: &[u8; 64]) -> (Vec<u8>, Vec<u8>) {
    let k = import(set, d_z, key::Format::PrivateSeed).expect("SymCrypt refused a 64-byte seed");
    debug_assert_eq!(set.k(), set.ek_len() / 384);
    let mut ek = vec![0u8; set.ek_len()];
    let mut dk = vec![0u8; set.dk_len()];
    assert!(ok!(mlkem::key_get_value(&k, &mut ek, key::Format::EncapsulationKey, 0)));
    assert!(ok!(mlkem::key_get_value(&k, &mut dk, key::Format::DecapsulationKey, 0)));
    (ek, dk)
}

/// Whether `ek` passes FIPS 203's encapsulation key check (length and modulus), as SymCrypt
/// imports it.
pub fn ek_valid(set: Set, ek: &[u8]) -> bool {
    import(set, ek, key::Format::EncapsulationKey).is_some()
}

/// Whether `dk` passes FIPS 203's decapsulation key checks (lengths and the hash of the
/// encapsulation key it holds), as SymCrypt imports it.
pub fn dk_valid(set: Set, dk: &[u8]) -> bool {
    import(set, dk, key::Format::DecapsulationKey).is_some()
}

/// `ML-KEM.Encaps_internal(ek, m)`: the ciphertext and the shared secret, or `None` when `ek`
/// fails the encapsulation key check.
pub fn encaps(set: Set, ek: &[u8], m: &[u8; 32]) -> Option<(Vec<u8>, [u8; 32])> {
    let k = import(set, ek, key::Format::EncapsulationKey)?;
    let mut ct = vec![0u8; set.ct_len()];
    let mut ss = [0u8; 32];
    ok!(mlkem::encapsulate_ex(&k, m, &mut ss, &mut ct)).then_some((ct, ss))
}

/// `ML-KEM.Decaps_internal(dk, c)`, or `None` when `dk` fails the decapsulation key check or
/// `c` has the wrong length.
pub fn decaps(set: Set, dk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    let k = import(set, dk, key::Format::DecapsulationKey)?;
    let mut ss = [0u8; 32];
    ok!(mlkem::decapsulate(&k, ct, &mut ss)).then_some(ss)
}

// The symbols symcrust imports from SymCrypt's C library (src/symcryptcommon.rs and the
// self-test hook in src/mlkem/mlkem.rs), with the meaning SymCrypt's C code gives them.

/// CPU features detected as absent. The only features ML-KEM asks about are SSE2 on x86-64 and
/// NEON on AArch64 (the vector NTT of src/mlkem/ntt.rs), which those architectures always have;
/// its AVX2 path is disabled at this commit. SymCrypt proves the vector and the scalar NTT alike.
#[no_mangle]
#[allow(non_upper_case_globals)]
pub static g_SymCryptCpuFeaturesNotPresent: u32 = 0;

/// The FIPS self-tests already run; never read, since keys are imported with FLAG_KEY_NO_FIPS.
#[no_mangle]
#[allow(non_upper_case_globals)]
pub static g_SymCryptFipsSelftestsPerformed: AtomicU32 = AtomicU32::new(0);

/// CPU features the build target can never have: none masked here.
#[no_mangle]
pub extern "C" fn SymCryptCpuFeaturesNeverPresent() -> u32 {
    0
}

/// Overwrites a buffer with zeros, by volatile writes the compiler cannot drop.
///
/// # Safety
/// `p` must be valid for `n` bytes of writes, as SymCrypt's callers guarantee.
#[no_mangle]
pub unsafe extern "C" fn SymCryptWipe(p: *mut u8, n: usize) {
    for i in 0..n {
        core::ptr::write_volatile(p.add(i), 0);
    }
    compiler_fence(Ordering::SeqCst);
}

/// SymCrypt's library initialisation: nothing to do without the C library.
#[no_mangle]
pub extern "C" fn SymCryptInit() {}

/// SymCrypt's randomness callback, for `key_generate` and `encapsulate`, which the wallet does
/// not call (its coins are explicit): fills the buffer from the operating system.
///
/// # Safety
/// `p` must be valid for `n` bytes of writes.
#[no_mangle]
pub unsafe extern "C" fn SymCryptCallbackRandom(p: *mut u8, n: usize) -> u32 {
    use rand::RngCore;
    rand::rngs::OsRng.fill_bytes(core::slice::from_raw_parts_mut(p, n));
    0
}

/// SymCrypt's FIPS 140 self-test of ML-KEM, which runs only for keys imported without
/// FLAG_KEY_NO_FIPS. The wallet never does that, so reaching this is a bug.
#[no_mangle]
pub extern "C" fn SymCryptMlKemSelftest() {
    eprintln!("SymCryptMlKemSelftest: the wallet imports ML-KEM keys with FLAG_KEY_NO_FIPS");
    std::process::abort();
}

#[cfg(test)]
mod tests {
    use super::*;

    /// FIPS 203's input checks, as SymCrypt applies them on import.
    #[test]
    fn input_checks() {
        for set in [Set::MlKem768, Set::MlKem1024] {
            let (ek, dk) = keygen(set, &[7u8; 64]);
            assert!(ek_valid(set, &ek) && dk_valid(set, &dk));
            let mut bad = ek.clone();
            bad[0] = 0xff;
            bad[1] |= 0x0f; // first coefficient 4095 >= q
            assert!(!ek_valid(set, &bad) && encaps(set, &bad, &[1u8; 32]).is_none());
            assert!(!ek_valid(set, &ek[1..]));
            let mut bad_dk = dk.clone();
            let h = 768 * set.k() + 32;
            bad_dk[h] ^= 1; // H(ek) inside dk
            assert!(!dk_valid(set, &bad_dk) && decaps(set, &bad_dk, &vec![0u8; set.ct_len()]).is_none());
            let (ct, ss) = encaps(set, &ek, &[1u8; 32]).unwrap();
            assert_eq!(decaps(set, &dk, &ct), Some(ss));
            assert!(decaps(set, &dk, &ct[1..]).is_none());
        }
    }
}
