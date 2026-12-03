//! X-Wing from the Jazzline artifact (ACM CCS 2025,
//! "Jazzline: Composable CryptoLine functional correctness proofs for Jasmin programs", Zenodo
//! 10.5281/zenodo.16604164): the x86-64 AVX2 assembly `jkem.s` that the artifact's Jasmin
//! compiler makes of `xwing/src/crypto_kem/xwing/amd64/avx2/jkem.jazz`, and whose EasyCrypt
//! extraction the artifact proves equal to its X-Wing specification (`XWing_Spec.ec`).
//! `wallet/scripts/jazzline_proofs.py` re-checks that the assembly is what the compiler makes
//! of the Jasmin, and the artifact's proofs; `bench/results/2026-12-03-jazzline-xwing*.json`
//! record what those proofs leave unproved. The artifact's files name no X-Wing draft; its
//! code gives the same bytes as libcrux-kem's draft-06 X-Wing on draft-06's and
//! draft-11's test vectors (the same three in both) and on random inputs (src/suites/xwing.rs).
//!
//! The artifact gives no license for its X-Wing, ML-KEM and Keccak code, so nothing of it is in
//! this repository: `scripts/fetch-jazzline.sh` fetches it outside, and `build.rs` checks
//! `jkem.s` against its SHA-256 and assembles it, on x86-64 only (`cfg(jazzline)`).
//!
//! Two things this module does that the assembly does not:
//! - it runs the code only on a CPU with every extension the assembly uses: AVX2, BMI2
//!   (`mulx`), ADX (`adcx`, `adox`) and POPCNT. Elsewhere, and on other architectures,
//!   [`available`] is false and suite 0x01 uses libcrux-kem (src/suites/xwing.rs).
//! - it issues `emms` after each call. The assembly keeps pointers in MMX registers
//!   (`#spill_to_mmx`) and returns without `emms`, leaving the x87 unit in MMX state, where
//!   the next x87 instruction finds its register stack full. The x86-64 System V psABI
//!   ("Registers", under "Function Calling Sequence") asks that "The CPU shall be in x87 mode
//!   upon entry to a function", so that a function using the MMX registers must issue `emms`
//!   or `femms` "before returning or calling another function". Rust's floating point does not
//!   use the x87 unit on x86-64, but C code linked into the same process can (`long double`);
//!   `tests::x87_state_after_a_call` shows the state and that `emms` clears it.
//!
//! The functions return `None` when [`available`] is false. Each assembly function returns 0 in
//! `rax` (the Jasmin source sets it to 0 unconditionally); any other value is `None`.

/// SHA-256 of the assembly `build.rs` assembles (checked there; a test checks the two agree), for
/// records that name the code they ran.
pub const JKEM_S_SHA256: &str = "98562963a233c29bf8a824ebc193a534c85b0fba8c6c8c2f6a80ab4a3eeda558";

/// X-Wing's lengths (draft-06 section 5): public key, secret key (the seed), ciphertext.
pub const PK_LEN: usize = 1216;
pub const SK_LEN: usize = 32;
pub const CT_LEN: usize = 1120;

#[cfg(jazzline)]
mod ffi {
    extern "C" {
        pub fn jade_kem_xwing_xwing_amd64_avx2_keypair_derand(pk: *mut u8, sk: *mut u8, coins: *const u8) -> u64;
        pub fn jade_kem_xwing_xwing_amd64_avx2_enc_derand(ct: *mut u8, ss: *mut u8, pk: *const u8, coins: *const u8) -> u64;
        pub fn jade_kem_xwing_xwing_amd64_avx2_dec(ss: *mut u8, ct: *const u8, sk: *const u8) -> u64;
    }
}

/// Whether this build has Jazzline's X-Wing and this CPU has every extension it uses.
pub fn available() -> bool {
    #[cfg(jazzline)]
    {
        std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("bmi2")
            && std::is_x86_feature_detected!("adx")
            && std::is_x86_feature_detected!("popcnt")
    }
    #[cfg(not(jazzline))]
    {
        false
    }
}

/// Leaves MMX state: every call into the assembly is followed by this.
#[cfg(jazzline)]
fn emms() {
    // SAFETY: `emms` only marks the x87 registers empty; it touches no memory.
    unsafe { core::arch::asm!("emms", options(nomem, nostack, preserves_flags)) }
}

/// X-Wing's key generation from `seed`: the public key and the secret key, which is the seed.
pub fn keypair_derand(seed: &[u8; SK_LEN]) -> Option<([u8; PK_LEN], [u8; SK_LEN])> {
    if !available() {
        return None;
    }
    #[cfg(jazzline)]
    {
        let (mut pk, mut sk) = ([0u8; PK_LEN], [0u8; SK_LEN]);
        // SAFETY: the buffers have the lengths jkem.jazz declares (XWING_PUBLICKEYBYTES,
        // XWING_SECRETKEYBYTES, XWING_SEEDBYTES), and the CPU has every extension it uses.
        let r = unsafe { ffi::jade_kem_xwing_xwing_amd64_avx2_keypair_derand(pk.as_mut_ptr(), sk.as_mut_ptr(), seed.as_ptr()) };
        emms();
        return (r == 0).then_some((pk, sk));
    }
    #[allow(unreachable_code)]
    None
}

/// X-Wing's encapsulation to `pk` with randomness `eseed`: the ciphertext and the shared secret.
/// It does not check `pk`:
/// neither FIPS 203's modulus check nor a low-order X25519 key (src/suites/xwing.rs does both).
pub fn enc_derand(pk: &[u8; PK_LEN], eseed: &[u8; 64]) -> Option<([u8; CT_LEN], [u8; 32])> {
    if !available() {
        return None;
    }
    #[cfg(jazzline)]
    {
        let (mut ct, mut ss) = ([0u8; CT_LEN], [0u8; 32]);
        // SAFETY: as in `keypair_derand` (XWING_CIPHERTEXTBYTES, XWING_MSGBYTES,
        // XWING_PUBLICKEYBYTES, XWING_ENC_SEEDBYTES).
        let r = unsafe { ffi::jade_kem_xwing_xwing_amd64_avx2_enc_derand(ct.as_mut_ptr(), ss.as_mut_ptr(), pk.as_ptr(), eseed.as_ptr()) };
        emms();
        return (r == 0).then_some((ct, ss));
    }
    #[allow(unreachable_code)]
    None
}

/// X-Wing's decapsulation, with no check on the X25519 part of `ct` (draft-06's `Decapsulate`
/// has none either), so a low-order point gives the combiner an all-zero X25519 secret
/// (src/suites/xwing.rs refuses those ciphertexts first).
pub fn dec(sk: &[u8; SK_LEN], ct: &[u8; CT_LEN]) -> Option<[u8; 32]> {
    if !available() {
        return None;
    }
    #[cfg(jazzline)]
    {
        let mut ss = [0u8; 32];
        // SAFETY: as in `keypair_derand` (XWING_MSGBYTES, XWING_CIPHERTEXTBYTES,
        // XWING_SECRETKEYBYTES).
        let r = unsafe { ffi::jade_kem_xwing_xwing_amd64_avx2_dec(ss.as_mut_ptr(), ct.as_ptr(), sk.as_ptr()) };
        emms();
        return (r == 0).then_some(ss);
    }
    #[allow(unreachable_code)]
    None
}

#[cfg(test)]
mod tests {
    #[cfg(jazzline)]
    use super::*;

    /// `JKEM_S_SHA256` is the hash build.rs checks.
    #[test]
    fn hash_matches_build_rs() {
        let b = include_str!("../../build.rs");
        assert!(b.contains(&format!("const JKEM_S_SHA256: &str = \"{}\";", super::JKEM_S_SHA256)));
    }

    #[cfg(jazzline)]
    /// After a call, the x87 tag word marks every register in use (MMX state), so `fld1`
    /// overflows the register stack and loads the indefinite NaN; after `emms` it loads 1.0.
    #[test]
    fn x87_state_after_a_call() {
        if !available() {
            return;
        }
        let fld1 = |emms_first: bool| -> f64 {
            let mut pk = [0u8; PK_LEN];
            let mut sk = [0u8; SK_LEN];
            let mut out = 0f64;
            // SAFETY: as in `keypair_derand`; `fld1`/`fstp` write only `out`, and `fninit`
            // resets the x87 unit before and after.
            unsafe {
                core::arch::asm!("fninit");
                ffi::jade_kem_xwing_xwing_amd64_avx2_keypair_derand(pk.as_mut_ptr(), sk.as_mut_ptr(), [7u8; 32].as_ptr());
                if emms_first {
                    core::arch::asm!("emms");
                }
                core::arch::asm!("fld1", "fstp qword ptr [{0}]", "fninit", in(reg) &mut out);
            }
            out
        };
        assert!(fld1(false).is_nan(), "the assembly left the x87 unit in x87 state");
        assert_eq!(fld1(true), 1.0);
    }
}
