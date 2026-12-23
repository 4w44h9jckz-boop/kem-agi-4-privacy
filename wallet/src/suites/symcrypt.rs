//! ML-KEM-1024 from SymCrypt's Rust code (the `symcrust` crate of microsoft/SymCrypt, branch
//! feature/verifiedcrypto, commit c2e575a). SymCrypt proves each public function of its ML-KEM in
//! Lean against its Lean transcription of FIPS 203, and proves three short workflows over them
//! at ML-KEM-768 (src/mlkem/workflow.rs: `alice_setup`, `bob_encapsulate`,
//! `alice_decapsulate`). `wallet/scripts/symcrypt_proofs.py` re-checks those proofs.
//!
//! `keygen`, `encaps` and `decaps` below are those three workflows at ML-KEM-1024, importing keys
//! with `FLAG_KEY_NO_FIPS`. `wallet/symcrypt/WalletMlKem1024.lean` writes them in Lean over
//! SymCrypt's translation of the functions they call, as Aeneas translates SymCrypt's
//! workflows, and states, with proofs adapted from SymCrypt's proofs of the workflows:
//! - `keygen(d || z)` returns `ML-KEM.KeyGen_internal(d, z)` (FIPS 203 Algorithm 16)
//! - `encaps(ek, m)` returns `ML-KEM.Encaps_internal(ek, m)` (Algorithm 17) for every `ek` it
//!   accepts, and every key it accepts passes the modulus check of section 7.2
//! - `decaps(dk, c)` returns `ML-KEM.Decaps(dk, c)` (Algorithm 21, with the hash check of 7.3)
//! The Lean is written by hand from the Rust, not translated by Charon and Aeneas.
//! `wallet/scripts/symcrypt_wallet_proof.py` checks it (`bench/results/2026-12-03-symcrypt-wallet-lean.json`:
//! no `sorry`), on top of SymCrypt's proofs and the assumptions that record lists, among them the
//! two symbols below that SymCrypt's opaque functions call (`SymCryptWipe` and the CPU features).
//!
//! SymCrypt's Rust code is built to be linked into SymCrypt's C library, from which it imports a
//! few symbols. The wallet is linked without that library, so it defines them below, as one of
//! SymCrypt's C "environments" would. The crate's build script also asks for two static
//! libraries from `SYMCRYPT_LIB_PATH`; `.cargo/config.toml` at the root of this repository points
//! it at `wallet/symcrypt-env`, which holds two empty archives, since every symbol the Rust code
//! needs is defined here.
//!
//! `FLAG_KEY_NO_FIPS` (0x100) only skips SymCrypt's FIPS 140 self-test (`SymCryptMlKemSelftest`,
//! run once before the first import); every input check is the same with or without it.

use std::sync::atomic::{compiler_fence, AtomicU32, Ordering};
use symcrust::mlkem::{self, key};

/// The SymCrypt commit the `symcrust` dependency is pinned to in Cargo.toml (checked by a test),
/// for records that name the code they ran.
pub const SYMCRYPT_COMMIT: &str = "c2e575ace0ea4b6b7a4184c1f19b81d1d5b2b5be";

/// `FLAG_KEY_NO_FIPS` of src/mlkem/mlkem.rs (private there).
const FLAG_KEY_NO_FIPS: u32 = 0x100;

/// FIPS 203 section 8, ML-KEM-1024: encapsulation key 384k + 32, decapsulation key 768k + 96,
/// ciphertext 32(d_u k + d_v), with k = 4.
pub const EK_LEN: usize = 1568;
pub const DK_LEN: usize = 3168;
pub const CT_LEN: usize = 1568;

/// SymCrypt's `ok_or` (src/mlkem/workflow.rs, private there): `Some(())` when the error is
/// `NoError`, which is 0 (`SYMCRYPT_ERROR` is a C-like enum that symcrust does not export).
macro_rules! ok_or {
    ($e:expr) => {
        if ($e as u32) == 0 { Some(()) } else { None }
    };
}

// The next three functions have the shape of `alice_setup`, `bob_encapsulate` and
// `alice_decapsulate` in SymCrypt's src/mlkem/workflow.rs, at ML-KEM-1024 instead of
// ML-KEM-768 and with FLAG_KEY_NO_FIPS on import, and return `None` where those return an
// error. wallet/symcrypt/WalletMlKem1024.lean writes them in Lean over SymCrypt's
// translation of the functions they call, line for line, and proves what each returns.

/// `ML-KEM.KeyGen_internal(d, z)` from the 64 bytes `d || z`: the encapsulation key and the
/// decapsulation key, in FIPS 203's encodings. `None` only if allocation fails.
pub fn keygen(seed: &[u8; 64]) -> Option<([u8; EK_LEN], [u8; DK_LEN])> {
    let mut key = key::key_allocate(key::Params::MlKem1024).ok()?;
    ok_or!(mlkem::key_set_value(seed, key::Format::PrivateSeed, FLAG_KEY_NO_FIPS, &mut key))?;

    let mut enc = [0u8; EK_LEN];
    ok_or!(mlkem::key_get_value(&key, &mut enc, key::Format::EncapsulationKey, 0))?;

    let mut dec = [0u8; DK_LEN];
    ok_or!(mlkem::key_get_value(&key, &mut dec, key::Format::DecapsulationKey, 0))?;

    Some((enc, dec))
}

/// `ML-KEM.Encaps_internal(ek, m)`: the shared secret and the ciphertext. `None` when SymCrypt
/// refuses `ek` (it fails FIPS 203's modulus check) or allocation fails.
pub fn encaps(ek: &[u8; EK_LEN], m: &[u8; 32]) -> Option<([u8; 32], [u8; CT_LEN])> {
    let mut key = key::key_allocate(key::Params::MlKem1024).ok()?;
    ok_or!(mlkem::key_set_value(ek, key::Format::EncapsulationKey, FLAG_KEY_NO_FIPS, &mut key))?;

    let mut secret = [0u8; 32];
    let mut ct = [0u8; CT_LEN];
    ok_or!(mlkem::encapsulate_ex(&key, m, &mut secret, &mut ct))?;

    Some((secret, ct))
}

/// `ML-KEM.Decaps(dk, c)`. `None` when SymCrypt refuses `dk` (FIPS 203's hash check) or
/// allocation fails.
pub fn decaps(dk: &[u8; DK_LEN], ct: &[u8; CT_LEN]) -> Option<[u8; 32]> {
    let mut key = key::key_allocate(key::Params::MlKem1024).ok()?;
    ok_or!(mlkem::key_set_value(dk, key::Format::DecapsulationKey, FLAG_KEY_NO_FIPS, &mut key))?;

    let mut secret = [0u8; 32];
    ok_or!(mlkem::decapsulate(&key, ct, &mut secret))?;

    Some(secret)
}

/// A decapsulation key imported once, for timing SymCrypt beside `kem-ct`'s prepared keys (the
/// `measure` binary): SymCrypt's key object holds the matrix Â (transposed), so
/// [`decaps_imported`] does not sample it. [`import_dk`] and [`decaps_imported`] are `decaps`
/// split in two; `WalletMlKem1024.lean` states `decaps` whole, not them.
pub struct ImportedDk(Box<key::Key>);

/// `dk` imported as `decaps` imports it, FIPS 203's hash check included. `None` when SymCrypt
/// refuses `dk` or allocation fails.
pub fn import_dk(dk: &[u8; DK_LEN]) -> Option<ImportedDk> {
    let mut key = key::key_allocate(key::Params::MlKem1024).ok()?;
    ok_or!(mlkem::key_set_value(dk, key::Format::DecapsulationKey, FLAG_KEY_NO_FIPS, &mut key))?;
    Some(ImportedDk(key))
}

/// `decaps` on a key imported by [`import_dk`].
pub fn decaps_imported(key: &ImportedDk, ct: &[u8; CT_LEN]) -> Option<[u8; 32]> {
    let mut secret = [0u8; 32];
    ok_or!(mlkem::decapsulate(&key.0, ct, &mut secret))?;
    Some(secret)
}

/// Whether SymCrypt accepts `ek` as an ML-KEM-1024 encapsulation key: of the right length and
/// passing FIPS 203's modulus check (an accepted key passes it, `encaps_keycheck_holds` in
/// SymCrypt's Encaps.lean).
pub fn ek_valid(ek: &[u8]) -> bool {
    let Ok(ek) = <&[u8; EK_LEN]>::try_from(ek) else { return false };
    let Ok(mut key) = key::key_allocate(key::Params::MlKem1024) else { return false };
    ok_or!(mlkem::key_set_value(ek, key::Format::EncapsulationKey, FLAG_KEY_NO_FIPS, &mut key)).is_some()
}

/// Whether SymCrypt accepts `dk` as an ML-KEM-1024 decapsulation key: of the right length and
/// passing FIPS 203's hash check.
pub fn dk_valid(dk: &[u8]) -> bool {
    let Ok(dk) = <&[u8; DK_LEN]>::try_from(dk) else { return false };
    let Ok(mut key) = key::key_allocate(key::Params::MlKem1024) else { return false };
    ok_or!(mlkem::key_set_value(dk, key::Format::DecapsulationKey, FLAG_KEY_NO_FIPS, &mut key)).is_some()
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
        let (ek, dk) = keygen(&[7u8; 64]).unwrap();
        assert!(ek_valid(&ek) && dk_valid(&dk));
        let mut bad = ek;
        bad[0] = 0xff;
        bad[1] |= 0x0f; // first coefficient 4095 >= q
        assert!(!ek_valid(&bad) && encaps(&bad, &[1u8; 32]).is_none());
        assert!(!ek_valid(&ek[1..]) && !dk_valid(&dk[1..]));
        let mut bad_dk = dk;
        bad_dk[768 * 4 + 32] ^= 1; // H(ek) inside dk
        assert!(!dk_valid(&bad_dk) && decaps(&bad_dk, &[0u8; CT_LEN]).is_none());
        let (ss, ct) = encaps(&ek, &[1u8; 32]).unwrap();
        assert_eq!(decaps(&dk, &ct), Some(ss));
    }

    /// A key imported once decapsulates as `decaps` does, honest and changed ciphertexts alike,
    /// on 50 random keys.
    #[test]
    fn imported_key_decapsulates_as_decaps() {
        for i in 0..50 {
            let seed: [u8; 64] = [rand::random::<[u8; 32]>(), rand::random()].concat().try_into().unwrap();
            let (ek, dk) = keygen(&seed).unwrap();
            let (ss, ct) = encaps(&ek, &rand::random()).unwrap();
            let key = import_dk(&dk).unwrap();
            assert_eq!(decaps_imported(&key, &ct), Some(ss));
            let mut bad = ct;
            bad[(i * 97) % CT_LEN] ^= 1;
            assert_eq!(decaps_imported(&key, &bad), decaps(&dk, &bad));
        }
    }

    /// `SYMCRYPT_COMMIT` is the commit Cargo.toml pins.
    #[test]
    fn commit_matches_cargo_toml() {
        let toml = include_str!("../../Cargo.toml");
        let line = toml.lines().find(|l| l.starts_with("symcrust")).unwrap();
        assert!(line.contains(&format!("rev = \"{SYMCRYPT_COMMIT}\"")), "{line}");
    }
}
