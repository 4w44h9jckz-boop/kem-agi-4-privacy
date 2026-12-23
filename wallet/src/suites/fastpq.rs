//! Note 000003's library as a backend that only decapsulates, on a prepared key, while the
//! receiver scans (`suite::Backend::FastPq`): ML-KEM-1024 for suite 0x03, and the ML-KEM-768 part
//! of suite 0x01's X-Wing, whose X25519 part and combiner run on `kem-ct`
//! (`kem_ct::xwing::combine_prepared`). The library is the C and assembly in
//! `notes/000003-fast-mlkem-mldsa/code` of anthropics/crypto-notes at commit a9d52cd (MIT or CC0,
//! that repository's README). `scripts/fetch-fastpq.sh` fetches it outside this repository, and
//! `build.rs` builds it with its own Makefile and sets `cfg(fastpq)`. In a build without it,
//! [`available`] is false and this backend prepares no key.
//!
//! The wallet never encapsulates with the library. This module declares none of its key
//! generation or encapsulation functions, and [`FastPq`] implements `kem::PreparedDecaps` and has
//! no `kem::Kem` impl, so `sap::send` and a suite's `send` cannot be instantiated with it: the first
//! example below does not compile, for want of `FastPq: Kem`. A scan on a key of this backend runs
//! the SAP with `kem::PreparedKem<K, FastPq>`, a `Kem` whose decapsulation is the library's and
//! whose encapsulation is `K`'s own, on `kem-ct` (the second example). The library's encapsulation
//! functions are in the linked objects, which they share with its decapsulation, and nothing in
//! the wallet declares or calls them. Its encapsulation may leak the recipient's key: its
//! SOUNDNESS.md lists "ek" as the leakage of "encapsulation, precomputation of ek", where
//! `kem-ct`'s encapsulation is proved independent of the recipient's key up to a bit set with
//! probability below 2^-257 (spec/kem/KemImpl/RecipientKey.lean).
//!
//! ```compile_fail
//! use pqsap_wallet::{sap, spend::{Kdf, Secp256k1}, suites::fastpq::FastPq};
//! let _ = sap::send::<FastPq, Secp256k1, Kdf>;
//! ```
//!
//! ```
//! use pqsap_wallet::{kem::PreparedKem, sap, spend::{Kdf, Secp256k1}};
//! use pqsap_wallet::suites::{fastpq::FastPq, mlkem1024::MlKem1024};
//! // encapsulates with MlKem1024::encaps, on kem-ct
//! let _ = sap::send::<PreparedKem<MlKem1024, FastPq>, Secp256k1, Kdf>;
//! ```
//!
//! What its SOUNDNESS.md states, not re-run here: "Lean's kernel and two independent kernels accept
//! all 57 claims from Lean's three standard axioms"; the theorems are about the assembly, as text
//! and as machine code under its models of x86-64 and AArch64, and about the C text; "The machine
//! code compiled from the C, including what it leaves on the stack, is tested but not proved, as
//! are the processor detection in `cpu.c` and the Rust crate." Its permitted leakage for
//! "decapsulation, precomputed key" is "the ciphertext", and for "decapsulation, precomputation of
//! dk" it is "the ciphertext; ek and its hash as stored in dk". `kem-ct`'s prepared decapsulation
//! takes `ek`, the ciphertext and `Â` as public (`mlkem1024_decaps_prepared_ct`). The claims about
//! machine code "do not apply where a linker drops unused sections (`--gc-sections`, the default
//! of rustc) or fills gaps with other bytes (gold, lld)", and the wallet's programs are linked
//! with rustc's defaults, which drop unused sections; those built for this change name LLD as
//! their linker in their `.comment` section. That this module returns what `kem-ct` returns is
//! tested here (`tests/fastpq.rs`, `tests/prepared.rs`), not proved.
//!
//! The caller's rules of the library (`include/fastpq.h`, and its README, "Requirements" and
//! "Responsibilities of the caller"), and how this module keeps them:
//! - lengths: each function checks the lengths of keys and ciphertexts before a call, and uses no
//!   output of a call that returns 0.
//! - prepared keys: each lies 64-byte aligned in a heap block of its own, with 64 unused bytes
//!   before it and after it, since glibc's allocator "may speculatively follow the first 32 and
//!   the last 8 bytes of a live block as links". The key is not `Clone`, has no encoding, and is
//!   overwritten (`zeroize`) when dropped. `kem-ct` overwrites the buffer in which it lends
//!   X-Wing's ML-KEM-768 decapsulation key (`kem_ct::xwing::PreparedKey::with_mlkem768_dk`), and
//!   [`xwing_decaps`] overwrites the ML-KEM-768 secret after the combiner.
//! - `fastpq_cpu` runs once and its value is kept, as fastpq.h asks.
//! - binding: on ELF the wallet links with `-Wl,-z,now` (`build.rs`), which rustc also passes by
//!   default, so that no call runs the dynamic loader. `tests/fastpq.rs` checks the test program's
//!   dynamic section.
//! - stack: fastpq.h asks to "Allow 40 KiB for ML-KEM". The threads that `std::thread` starts
//!   have 2 MiB by default (its documentation, "Stack size").
//! - processor modes: each call writes 0x1fbf to MXCSR on x86-64, or sets PSTATE.DIT on AArch64
//!   where `fastpq_cpu` reports it, and puts the caller's mode back at exit except that "The six
//!   flags of MXCSR stay set" (its README, "Processor modes"). After a call from the default mode
//!   MXCSR holds 0x1fbf, which `kem-ct`'s guard then finds and leaves. `tests/fastpq.rs` checks
//!   the control bits on x86-64.
//! - SSBD: the library "does not set SSBD" and its README advises applications on some cores to
//!   set it for the whole process. The wallet does not set it.

use crate::kem::{bind, Bound, BoundSk, KemBytes, PreparedDecaps};
use crate::suites::mlkem1024::MlKem1024;
use crate::suites::xwing::{x25519_low_order, XWingKem};
use kem_ct::{mlkem1024, mlkem768, xwing};
use zeroize::Zeroize;

/// The commit of anthropics/crypto-notes that `scripts/fetch-fastpq.sh` fetches and `build.rs`
/// builds (a test checks the three agree), and the library's directory in it.
pub const COMMIT: &str = "a9d52cd52f439085d5bcb306a8c318cd258878e9";
pub const PATH: &str = "notes/000003-fast-mlkem-mldsa/code";

/// The size of the library's prepared ML-KEM decapsulation key for rank `k`
/// (`fastpq_mlkem<N>_dk` in fastpq.h, whose formula `build.rs` checks).
pub const fn prepared_dk_len(k: usize) -> usize {
    576 * k * (k + 1) + 1024 * k + 128
}

const DK768: usize = prepared_dk_len(3);
const DK1024: usize = prepared_dk_len(4);

/// The backend: decapsulation on the library's prepared keys. It is not a `Kem`.
pub struct FastPq;

#[cfg(fastpq)]
mod ffi {
    use core::ffi::{c_int, c_uint};
    pub type Prepare = unsafe extern "C" fn(c_uint, *mut u8, *const u8) -> c_int;
    pub type Decaps = unsafe extern "C" fn(*mut u8, *const u8, *const u8) -> c_int;
    extern "C" {
        pub fn fastpq_cpu() -> c_uint;
        pub fn fastpq_mlkem768_prepare_dk(cpu: c_uint, p: *mut u8, dk: *const u8) -> c_int;
        pub fn fastpq_mlkem768_decaps_prepared(key: *mut u8, ct: *const u8, p: *const u8) -> c_int;
        pub fn fastpq_mlkem1024_prepare_dk(cpu: c_uint, p: *mut u8, dk: *const u8) -> c_int;
        pub fn fastpq_mlkem1024_decaps_prepared(key: *mut u8, ct: *const u8, p: *const u8) -> c_int;
    }
}

/// Whether this build has the library.
pub fn available() -> bool {
    cfg!(fastpq)
}

/// What `fastpq_cpu` returned, once per process: the target in the low byte and flags above
/// it (fastpq.h). `None` without the library.
pub fn cpu() -> Option<u32> {
    #[cfg(fastpq)]
    {
        static CPU: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
        // SAFETY: fastpq_cpu takes no argument and only reads the processor's features.
        Some(*CPU.get_or_init(|| unsafe { ffi::fastpq_cpu() }))
    }
    #[cfg(not(fastpq))]
    {
        None
    }
}

/// The library's name for the target in the low byte of [`cpu`] (its README, "Targets").
pub fn target_name(cpu: u32) -> &'static str {
    ["portable", "avx2", "avx512y", "avx512", "neon", "sha3", "apple", "zen", "v2"].get((cpu & 255) as usize).copied().unwrap_or("unknown")
}

/// A key of `N` bytes 64-byte aligned, with 64 unused bytes before and after, in a block of its
/// own on the heap.
#[repr(C, align(64))]
struct Padded<const N: usize> {
    head: [u8; 64],
    key: [u8; N],
    tail: [u8; 64],
}

/// A prepared ML-KEM decapsulation key of the library (`fastpq_mlkem<N>_dk`), overwritten when
/// dropped.
pub struct MlKemKey<const N: usize>(Box<Padded<N>>);

impl<const N: usize> Drop for MlKemKey<N> {
    fn drop(&mut self) {
        self.0.key.zeroize();
    }
}

/// The library's prepared ML-KEM-768 and ML-KEM-1024 decapsulation keys.
pub type MlKem768Key = MlKemKey<DK768>;
pub type MlKem1024Key = MlKemKey<DK1024>;

#[cfg(fastpq)]
fn prepare_with<const N: usize>(f: ffi::Prepare, dk: &[u8]) -> Option<MlKemKey<N>> {
    let cpu = cpu()?;
    let mut key = MlKemKey(Box::new(Padded { head: [0; 64], key: [0; N], tail: [0; 64] }));
    debug_assert_eq!(key.0.key.as_ptr() as usize % 64, 0);
    // SAFETY: `key.0.key` has the size of the prepared key (`prepared_dk_len`, checked against
    // fastpq.h by build.rs) and is 64-byte aligned; the caller checked `dk`'s length.
    let ok = unsafe { f(cpu as core::ffi::c_uint, key.0.key.as_mut_ptr(), dk.as_ptr()) } == 1;
    // On failure the key is all zero (fastpq.h) and is dropped.
    ok.then_some(key)
}

#[cfg(fastpq)]
fn decaps_with<const N: usize>(f: ffi::Decaps, key: &MlKemKey<N>, ct: &[u8]) -> Option<[u8; 32]> {
    let mut ss = [0u8; 32];
    // SAFETY: `ss` has 32 bytes, the caller checked `ct`'s length, and `key` holds what the
    // library's preparation wrote; no buffer overlaps another.
    let ok = unsafe { f(ss.as_mut_ptr(), ct.as_ptr(), key.0.key.as_ptr()) } == 1;
    ok.then_some(ss)
}

/// `fastpq_mlkem768_prepare_dk`: FIPS 203's hash check on `dk` and the library's precomputation.
/// `None` if `dk` has the wrong length or fails the check, or without the library.
pub fn mlkem768_prepare(dk: &[u8]) -> Option<MlKem768Key> {
    if dk.len() != mlkem768::DK_LEN {
        return None;
    }
    #[cfg(fastpq)]
    {
        prepare_with(ffi::fastpq_mlkem768_prepare_dk, dk)
    }
    #[cfg(not(fastpq))]
    {
        None
    }
}

/// `fastpq_mlkem768_decaps_prepared`: ML-KEM-768's shared secret of `ct`, the implicit-rejection
/// secret for a ciphertext that does not re-encrypt. `None` if `ct` has the wrong length.
pub fn mlkem768_decaps(key: &MlKem768Key, ct: &[u8]) -> Option<[u8; 32]> {
    if ct.len() != mlkem768::CT_LEN {
        return None;
    }
    #[cfg(fastpq)]
    {
        decaps_with(ffi::fastpq_mlkem768_decaps_prepared, key, ct)
    }
    #[cfg(not(fastpq))]
    {
        let _ = key;
        unreachable!("no key is prepared without the library")
    }
}

/// `fastpq_mlkem1024_prepare_dk`, as [`mlkem768_prepare`].
pub fn mlkem1024_prepare(dk: &[u8]) -> Option<MlKem1024Key> {
    if dk.len() != mlkem1024::DK_LEN {
        return None;
    }
    #[cfg(fastpq)]
    {
        prepare_with(ffi::fastpq_mlkem1024_prepare_dk, dk)
    }
    #[cfg(not(fastpq))]
    {
        None
    }
}

/// `fastpq_mlkem1024_decaps_prepared`, as [`mlkem768_decaps`].
pub fn mlkem1024_decaps(key: &MlKem1024Key, ct: &[u8]) -> Option<[u8; 32]> {
    if ct.len() != mlkem1024::CT_LEN {
        return None;
    }
    #[cfg(fastpq)]
    {
        decaps_with(ffi::fastpq_mlkem1024_decaps_prepared, key, ct)
    }
    #[cfg(not(fastpq))]
    {
        let _ = key;
        unreachable!("no key is prepared without the library")
    }
}

/// An X-Wing key prepared for this backend: `kem-ct`'s prepared key, for the X25519 keys and the
/// combiner, and the library's prepared ML-KEM-768 key made from the decapsulation key that
/// `kem-ct` expanded from the seed.
pub struct XWingKey {
    kem_ct: xwing::PreparedKey,
    mlkem768: MlKem768Key,
}

/// The seed expanded by `kem-ct`, and its ML-KEM-768 key prepared by the library. `None` without
/// the library.
pub fn xwing_prepare(seed: &[u8; xwing::SK_LEN]) -> Option<XWingKey> {
    if !available() {
        return None;
    }
    let kem_ct = xwing::prepare(seed);
    let mlkem768 = kem_ct.with_mlkem768_dk(|dk| mlkem768_prepare(dk))?;
    Some(XWingKey { kem_ct, mlkem768 })
}

/// X-Wing's decapsulation on a key of [`xwing_prepare`]: the library's ML-KEM-768 decapsulation
/// of the first 1,088 bytes, then `kem_ct::xwing::combine_prepared`. `None` if `ct` has the wrong
/// length or its X25519 part is a low-order point, as `xwing::decaps_prepared_checked`.
pub fn xwing_decaps(key: &XWingKey, ct: &[u8]) -> Option<[u8; 32]> {
    if ct.len() != xwing::CT_LEN || x25519_low_order(&ct[mlkem768::CT_LEN..]) {
        return None;
    }
    let mut ss_m = zeroize::Zeroizing::new(mlkem768_decaps(&key.mlkem768, &ct[..mlkem768::CT_LEN])?);
    let ss = xwing::combine_prepared(&key.kem_ct, ct, &ss_m).ok();
    ss_m.zeroize();
    ss
}

/// Suite 0x03's KEM on the library's prepared key. The key is checked by `kem-ct` when the suite
/// parses it and again by the library.
impl PreparedDecaps<MlKem1024> for FastPq {
    type Prepared = MlKem1024Key;
    fn prepare(sk: &Vec<u8>) -> Option<MlKem1024Key> {
        mlkem1024_prepare(sk)
    }
    fn decaps_prepared(key: &MlKem1024Key, ct: &Vec<u8>) -> [u8; 32] {
        mlkem1024_decaps(key, ct).expect("a ciphertext of the right length")
    }
}

/// Suite 0x01's KEM with its ML-KEM-768 part on the library. As `XWingKem`'s own, a low-order
/// X25519 ciphertext gives the all-zero secret, which then fails the scan.
impl PreparedDecaps<XWingKem> for FastPq {
    type Prepared = XWingKey;
    fn prepare(sk: &Vec<u8>) -> Option<XWingKey> {
        xwing_prepare(sk.as_slice().try_into().ok()?)
    }
    fn decaps_prepared(key: &XWingKey, ct: &Vec<u8>) -> [u8; 32] {
        xwing_decaps(key, ct).unwrap_or([0u8; 32])
    }
}

/// The KDF binding on a key of this backend, as `kem::Prepare` has it for `Bound`: the same
/// secret that `Bound::decaps` binds.
impl<K: KemBytes, const ID: u8> PreparedDecaps<Bound<K, ID>> for FastPq
where
    FastPq: PreparedDecaps<K>,
{
    type Prepared = BoundSk<<FastPq as PreparedDecaps<K>>::Prepared>;
    fn prepare(sk: &BoundSk<K::Sk>) -> Option<Self::Prepared> {
        Some(BoundSk { inner: <FastPq as PreparedDecaps<K>>::prepare(&sk.inner)?, pk_digest: sk.pk_digest })
    }
    fn decaps_prepared(key: &Self::Prepared, ct: &K::Ct) -> [u8; 32] {
        let ss = <FastPq as PreparedDecaps<K>>::decaps_prepared(&key.inner, ct);
        bind(ID, &key.pk_digest, &K::ct_to_bytes(ct), &K::ss_to_bytes(&ss))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The commit here is the one `build.rs` builds and `scripts/fetch-fastpq.sh` fetches.
    #[test]
    fn commit_matches_the_build_and_the_fetch() {
        let root = env!("CARGO_MANIFEST_DIR");
        let build = std::fs::read_to_string(format!("{root}/build.rs")).unwrap();
        let fetch = std::fs::read_to_string(format!("{root}/scripts/fetch-fastpq.sh")).unwrap();
        assert!(build.contains(&format!("const FASTPQ_COMMIT: &str = \"{COMMIT}\";")));
        assert!(build.contains(&format!("const FASTPQ_SUB: &str = \"{PATH}\";")));
        assert!(fetch.contains(&format!("COMMIT={COMMIT}\n")) && fetch.contains(&format!("SUB={PATH}\n")));
    }

    /// The sizes of fastpq.h's prepared keys, which are multiples of 64.
    #[test]
    fn prepared_key_sizes() {
        assert_eq!((DK768, DK1024), (10_112, 15_744));
        assert_eq!(core::mem::size_of::<Padded<DK1024>>(), 64 + DK1024 + 64);
        assert_eq!(core::mem::align_of::<Padded<DK768>>(), 64);
    }

    /// Without the library no key is prepared, and the suites' fastpq backend prepares nothing.
    #[test]
    fn without_the_library_nothing_is_prepared() {
        if available() {
            return;
        }
        let (_, dk) = mlkem1024::keygen_derand(&[1; 32], &[2; 32]);
        assert!(mlkem1024_prepare(&dk).is_none() && xwing_prepare(&[3; 32]).is_none() && cpu().is_none());
    }
}
