//! ML-KEM-512, ML-KEM-768, ML-KEM-1024 (FIPS 203) and X-Wing (draft-connolly-cfrg-xwing-kem-06),
//! printed as Rust from the constant-time programs in `spec/kem` (`lake exe emit-rust`, files in
//! `gen/`).
//!
//! What is proved and what is not:
//! - In Lean, each program passes the constant-time checker, so its trace (branches, memory
//!   indices, loop bounds, operands of division) depends only on its public inputs; the
//!   receiver-key theorems (`KemImpl/RecipientKey.lean`) show the same for encapsulation with the
//!   receiver's key secret, up to a bit set with probability below 2^-257.
//! - The printer (`CT/EmitRust.lean`) and the Rust compiler are not verified. The printed code
//!   is tested: against the Lean interpreter (`src/tests.rs`), against the standards' vectors
//!   and other implementations (`tests/`), and under valgrind's memcheck with the secret inputs
//!   marked undefined.
//! - In Lean, the programs return what FIPS 203's and X-Wing's specifications (`KemSpec`) return,
//!   on every input where each matrix entry samples within 1,029 SHAKE128 blocks (`mlkem_refines`
//!   and `xwing_refines`, `KemImpl/Correct/Main.lean`), and preparing a key then decapsulating
//!   returns the same (`mlkem_prepared_refines`, `xwing_prepared_refines`,
//!   `KemImpl/Correct/Prepared.lean`). That this Rust returns the same rests on the printer and
//!   the compiler, so it is tested.
//!
//! The functions take their randomness as arguments (`*_derand`); the caller draws it from a
//! cryptographic generator. Key and shared-secret outputs are plain arrays: the caller owns them
//! and should overwrite them when done. Internal buffers are overwritten before return.
//!
//! A receiver that decapsulates many ciphertexts with one key can call `prepare` once and then
//! `decaps_prepared`, which does not sample the matrix Â from ρ on each call, nor, for X-Wing,
//! expand the seed. Lean proves that the programs give the shared secrets of the specification
//! (`mlkem_prepared_refines`, `xwing_prepared_refines`), that the prepared decapsulation writes
//! none of the prepared key's arrays, and so that decapsulating several ciphertexts in turn with
//! one prepared key gives the same (`mlkem_scan_prepared_refines`, `xwing_scan_prepared_refines`,
//! `KemImpl/Correct/PreparedScan.lean`); the Rust is tested against `decaps`. `decaps_prepared`
//! reads the key's buffers in place, as shared slices. A `PreparedKey` has no encoding; its
//! buffers are overwritten when it is dropped.
//!
//! For an X-Wing receiver that decapsulates the ML-KEM-768 part with other code,
//! `xwing::PreparedKey::with_mlkem768_dk` lends that code the ML-KEM-768 decapsulation key, and
//! `xwing::combine_prepared` finishes with X25519 and the combiner. Lean proves the combine
//! program constant time (`xwing_combine_ct`); that it agrees with `decaps_prepared` is tested.
//!
//! A sender who encapsulates to one recipient more than once can call `prepare_ek` once and then
//! `encaps_prepared_derand`, which does not sample Â from ρ on each call. For X-Wing only the
//! ML-KEM-768 part is prepared; X25519 runs as in `encaps_derand`. `prepare_ek` runs the
//! encapsulation-key check once per key. Lean proves that the programs give the ciphertext and
//! shared secret of the specification (`mlkem_encaps_prepared_refines`,
//! `xwing_encaps_prepared_refines`), that the prepared encapsulation writes none of the prepared
//! key's arrays, and so that encapsulating several times in turn with one prepared key gives the
//! same (`mlkem_encaps_many_prepared_refines`, `xwing_encaps_many_prepared_refines`,
//! `KemImpl/Correct/EncapsPrepared.lean`). The trace of `prepare_ek` depends on the recipient's
//! key only through the bit per entry of Â that `encaps_derand` also publishes, and the trace of
//! `encaps_prepared_derand` does not depend on it (`KemImpl/RecipientKey.lean`). The Rust is
//! tested against `encaps_derand`. A `PreparedEk` has no encoding; its buffers are overwritten
//! when it is dropped.
//!
//! Each function below that runs a program takes a guard (`ct::Modes`) for the whole call: on
//! x86-64 MXCSR holds 0x1fbf, the value in Intel's guidance on MXCSR-dependent timing, and on
//! AArch64 PSTATE.DIT is set where the processor has FEAT_DIT. The caller's values are put back
//! before the function returns, on every path. Intel's DOITM is the operating system's to set.
//! `README.md` ("Processor modes") says what the modes cover and what they do not.

mod ct;
mod gen;
#[cfg(feature = "plain")]
mod plain_gen;

#[cfg(feature = "memcheck")]
pub use ct::memcheck;

#[cfg(test)]
mod tests;

/// Why an input was refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    /// An input has the wrong length.
    Length,
    /// The encapsulation key fails FIPS 203's modulus check (§7.2).
    EncapsulationKey,
    /// The decapsulation key fails FIPS 203's hash check (§7.3).
    DecapsulationKey,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Error::Length => "input of the wrong length",
            Error::EncapsulationKey => "encapsulation key fails the modulus check",
            Error::DecapsulationKey => "decapsulation key fails the hash check",
        })
    }
}

impl std::error::Error for Error {}

/// One word per byte, as the programs take their inputs.
fn words(b: &[u8]) -> Vec<u64> {
    b.iter().map(|&x| x as u64).collect()
}

/// The programs' outputs are bytes, one per word.
fn to_bytes<const N: usize>(w: &[u64]) -> [u8; N] {
    let mut out = [0u8; N];
    for (o, &x) in out.iter_mut().zip(w) {
        debug_assert!(x < 256);
        *o = x as u8;
    }
    out
}

/// A buffer of words holding secret bytes, overwritten when dropped.
struct Secret(Vec<u64>);

impl Secret {
    fn from_bytes(b: &[u8]) -> Self {
        Secret(words(b))
    }
    fn zeros(n: usize) -> Self {
        Secret(vec![0u64; n])
    }
    /// For memcheck: mark the words undefined.
    #[cfg(feature = "memcheck")]
    fn make_undefined(&self) {
        ct::memcheck::make_undefined(self.0.as_ptr() as *const u8, 8 * self.0.len());
    }
}

impl Drop for Secret {
    fn drop(&mut self) {
        ct::wipe(&mut self.0);
    }
}

/// The API on one set of programs: `gen` (with value barriers) or `plain_gen` (without).
macro_rules! mlkem {
    ($name:ident, $root:ident, $doc:literal, $k:literal, $du:literal, $dv:literal) => {
        #[doc = $doc]
        pub mod $name {
            use crate::{ct, $root::$name as g, to_bytes, words, Error, Secret};

            /// Length of an encapsulation key, `384k + 32`.
            pub const EK_LEN: usize = 384 * $k + 32;
            /// Length of a decapsulation key, `768k + 96`.
            pub const DK_LEN: usize = 768 * $k + 96;
            /// Length of a ciphertext, `32 (d_u k + d_v)`.
            pub const CT_LEN: usize = 32 * ($du * $k + $dv);
            /// Length of a shared secret.
            pub const SS_LEN: usize = 32;

            /// `ML-KEM.KeyGen_internal(d, z)` (Algorithm 16): `(ek, dk)`.
            pub fn keygen_derand(d: &[u8; 32], z: &[u8; 32]) -> ([u8; EK_LEN], [u8; DK_LEN]) {
                let _modes = ct::Modes::set();
                let d = Secret::from_bytes(d);
                let z = Secret::from_bytes(z);
                let mut ek = vec![0u64; EK_LEN];
                let mut dk = Secret::zeros(DK_LEN);
                g::keygen(&d.0, &z.0, &mut ek, &mut dk.0);
                (to_bytes(&ek), to_bytes(&dk.0))
            }

            /// FIPS 203's input checks on an encapsulation key (§7.2): the length, and that
            /// every coefficient is below `q`. Only the result depends on the key; it is
            /// published on purpose (marked so for memcheck), so the check can run on a key
            /// that is not public, such as a stealth-address receiver's.
            pub fn check_encapsulation_key(ek: &[u8]) -> Result<(), Error> {
                let _modes = ct::Modes::set();
                ek_ok(ek)
            }

            /// `check_encapsulation_key` without the guard, for the functions that hold one.
            pub(crate) fn ek_ok(ek: &[u8]) -> Result<(), Error> {
                if ek.len() != EK_LEN {
                    return Err(Error::Length);
                }
                let w = words(ek);
                let ok = g::ek_check(&w);
                ct::declassified(&ok);
                if ok == 1 {
                    Ok(())
                } else {
                    Err(Error::EncapsulationKey)
                }
            }

            /// FIPS 203's input checks on a decapsulation key (§7.3): the length, and that it
            /// holds the hash of its encapsulation key. The result depends on the secret key;
            /// it is published on purpose, as a key that fails the check is not used.
            pub fn check_decapsulation_key(dk: &[u8]) -> Result<(), Error> {
                let _modes = ct::Modes::set();
                dk_ok(dk)
            }

            /// `check_decapsulation_key` without the guard.
            fn dk_ok(dk: &[u8]) -> Result<(), Error> {
                if dk.len() != DK_LEN {
                    return Err(Error::Length);
                }
                let w = Secret::from_bytes(dk);
                let ok = g::dk_check(&w.0);
                ct::declassified(&ok);
                if ok == 1 {
                    Ok(())
                } else {
                    Err(Error::DecapsulationKey)
                }
            }

            /// `ML-KEM.Encaps_internal(ek, m)` (Algorithm 17) after the input checks:
            /// `(ct, K)`.
            pub fn encaps_derand(
                ek: &[u8],
                m: &[u8; 32],
            ) -> Result<([u8; CT_LEN], [u8; SS_LEN]), Error> {
                let _modes = ct::Modes::set();
                ek_ok(ek)?;
                let ekw = words(ek);
                let m = Secret::from_bytes(m);
                let mut ct = vec![0u64; CT_LEN];
                let mut ss = Secret::zeros(SS_LEN);
                g::encaps(&ekw, &m.0, &mut ct, &mut ss.0);
                Ok((to_bytes(&ct), to_bytes(&ss.0)))
            }

            /// `ML-KEM.Decaps_internal(dk, c)` (Algorithm 18) after the input checks. A
            /// ciphertext of the right length that does not decrypt to itself gives the
            /// implicit-rejection key.
            pub fn decaps(dk: &[u8], ct: &[u8]) -> Result<[u8; SS_LEN], Error> {
                let _modes = ct::Modes::set();
                if ct.len() != CT_LEN {
                    return Err(Error::Length);
                }
                dk_ok(dk)?;
                let dkw = Secret::from_bytes(dk);
                // the program reads the encapsulation key held in dk as a separate input
                let ekw = Secret::from_bytes(&dk[384 * $k..768 * $k + 32]);
                let ctw = words(ct);
                let mut ss = Secret::zeros(SS_LEN);
                g::decaps(&dkw.0, &ekw.0, &ctw, &mut ss.0);
                Ok(to_bytes(&ss.0))
            }

            /// A decapsulation key prepared by `prepare` for `decaps_prepared`: the key, the
            /// encapsulation key it holds, and the matrix Â in NTT form, which `decaps` samples
            /// from ρ on every call. It has no encoding and is not `Clone`; its buffers are
            /// overwritten when it is dropped.
            pub struct PreparedKey {
                dk: Secret,
                ek: Secret,
                a: Secret,
            }

            impl PreparedKey {
                /// For memcheck: mark every byte of the prepared key undefined.
                #[cfg(feature = "memcheck")]
                pub fn make_undefined(&self) {
                    self.dk.make_undefined();
                    self.ek.make_undefined();
                    self.a.make_undefined();
                }
            }

            /// Checks `dk` as `check_decapsulation_key` does (the length, and FIPS 203's hash
            /// check, §7.3), then samples Â from the ρ of the encapsulation key that `dk` holds.
            /// The hash check runs here, once per key; `decaps_prepared` skips it. FIPS 203
            /// §7.3 says "checking of the decapsulation key need not be performed by the
            /// decapsulating party, nor with every execution of ML-KEM.Decaps", while
            /// "Ciphertext checking shall be performed with every execution of ML-KEM.Decaps".
            pub fn prepare(dk: &[u8]) -> Result<PreparedKey, Error> {
                let _modes = ct::Modes::set();
                dk_ok(dk)?;
                let dkw = Secret::from_bytes(dk);
                let ekw = Secret::from_bytes(&dk[384 * $k..768 * $k + 32]);
                let mut a = Secret::zeros(256 * $k * $k);
                g::prepare(&ekw.0, &mut a.0);
                Ok(PreparedKey { dk: dkw, ek: ekw, a })
            }

            /// `decaps` on a prepared key: the same shared secret for every ciphertext, with Â
            /// read from the key. It checks the ciphertext's length on every call; the key was
            /// checked by `prepare`.
            pub fn decaps_prepared(key: &PreparedKey, ct: &[u8]) -> Result<[u8; SS_LEN], Error> {
                let _modes = ct::Modes::set();
                if ct.len() != CT_LEN {
                    return Err(Error::Length);
                }
                // the printed function takes the key's arrays as shared slices: its program
                // writes none of them (`decapsPrepared_keeps`, KemImpl/Correct/PreparedScan.lean)
                let ctw = words(ct);
                let mut ss = Secret::zeros(SS_LEN);
                g::decaps_prepared(&key.dk.0, &key.ek.0, &key.a.0, &ctw, &mut ss.0);
                Ok(to_bytes(&ss.0))
            }

            /// An encapsulation key prepared by `prepare_ek` for `encaps_prepared_derand`: the
            /// key and the matrix Â in NTT form, which `encaps_derand` samples from ρ on every
            /// call. It has no encoding and is not `Clone`; its buffers are overwritten when it
            /// is dropped, since they say whom the sender pays.
            pub struct PreparedEk {
                ek: Secret,
                a: Secret,
            }

            impl PreparedEk {
                /// For memcheck: mark every byte of the prepared key undefined.
                #[cfg(feature = "memcheck")]
                pub fn make_undefined(&self) {
                    self.ek.make_undefined();
                    self.a.make_undefined();
                }
            }

            /// Checks `ek` as `check_encapsulation_key` does (the length, and FIPS 203's
            /// modulus check, §7.2), then samples Â from its ρ. The check runs here, once per
            /// key; `encaps_prepared_derand` skips it. FIPS 203 §7.2 says "checking of the
            /// encapsulation key need not be performed by the encapsulating party, nor with
            /// every execution of ML-KEM.Encaps".
            pub fn prepare_ek(ek: &[u8]) -> Result<PreparedEk, Error> {
                let _modes = ct::Modes::set();
                ek_ok(ek)?;
                let ekw = Secret::from_bytes(ek);
                let mut a = Secret::zeros(256 * $k * $k);
                // the sender's preparation is the receiver's (`prepareEkProg_eq`,
                // KemImpl/MLKEMEncapsPrepared.lean)
                g::prepare(&ekw.0, &mut a.0);
                Ok(PreparedEk { ek: ekw, a })
            }

            /// `encaps_derand` on a prepared key: `(ct, K)`, with Â read from the key. The key
            /// was checked by `prepare_ek`.
            pub fn encaps_prepared_derand(key: &PreparedEk, m: &[u8; 32]) -> ([u8; CT_LEN], [u8; SS_LEN]) {
                let _modes = ct::Modes::set();
                // the printed function takes the key's arrays as shared slices: its program
                // writes none of them (`encapsPrepared_keeps`, KemImpl/Correct/EncapsPrepared.lean)
                let m = Secret::from_bytes(m);
                let mut ct = vec![0u64; CT_LEN];
                let mut ss = Secret::zeros(SS_LEN);
                g::encaps_prepared(&key.ek.0, &key.a.0, &m.0, &mut ct, &mut ss.0);
                (to_bytes(&ct), to_bytes(&ss.0))
            }
        }
    };
}

macro_rules! xwing {
    ($root:ident) => {
        /// X-Wing (draft-connolly-cfrg-xwing-kem-06): ML-KEM-768 and X25519 with a SHA3-256
        /// combiner.
        pub mod xwing {
            use super::mlkem768;
            use crate::{ct, $root::xwing as g, to_bytes, words, Error, Secret};

            /// Length of a decapsulation key: the 32-byte seed.
            pub const SK_LEN: usize = 32;
            /// Length of an encapsulation key: the ML-KEM-768 key and the X25519 key.
            pub const PK_LEN: usize = 1216;
            /// Length of a ciphertext.
            pub const CT_LEN: usize = 1120;
            /// Length of a shared secret.
            pub const SS_LEN: usize = 32;

            /// The encapsulation key of the decapsulation key `sk` (`GenerateKeyPairDerand`).
            pub fn public_key(sk: &[u8; SK_LEN]) -> [u8; PK_LEN] {
                let _modes = ct::Modes::set();
                let skw = Secret::from_bytes(sk);
                let mut pk = vec![0u64; PK_LEN];
                g::keygen(&skw.0, &mut pk);
                to_bytes(&pk)
            }

            /// FIPS 203's modulus check on the ML-KEM-768 part, and the length. Draft-06 §4 requires
            /// the check in ML-KEM-768's encapsulation; it states nothing about the X25519 part.
            pub fn check_encapsulation_key(pk: &[u8]) -> Result<(), Error> {
                let _modes = ct::Modes::set();
                pk_ok(pk)
            }

            /// `check_encapsulation_key` without the guard.
            fn pk_ok(pk: &[u8]) -> Result<(), Error> {
                if pk.len() != PK_LEN {
                    return Err(Error::Length);
                }
                mlkem768::ek_ok(&pk[..mlkem768::EK_LEN])
            }

            /// `EncapsulateDerand(pk, eseed)` after `check_encapsulation_key`: `(ct, ss)`. `eseed` is
            /// the ML-KEM randomness followed by the X25519 ephemeral key.
            pub fn encaps_derand(
                pk: &[u8],
                eseed: &[u8; 64],
            ) -> Result<([u8; CT_LEN], [u8; SS_LEN]), Error> {
                let _modes = ct::Modes::set();
                pk_ok(pk)?;
                let pkw = words(pk);
                let e = Secret::from_bytes(eseed);
                let mut ct = vec![0u64; CT_LEN];
                let mut ss = Secret::zeros(SS_LEN);
                g::encaps(&pkw, &e.0, &mut ct, &mut ss.0);
                Ok((to_bytes(&ct), to_bytes(&ss.0)))
            }

            /// `Decapsulate(sk, ct)`. It re-derives the encapsulation key from the seed, so it needs
            /// no key check.
            pub fn decaps(sk: &[u8; SK_LEN], ct: &[u8]) -> Result<[u8; SS_LEN], Error> {
                let _modes = ct::Modes::set();
                if ct.len() != CT_LEN {
                    return Err(Error::Length);
                }
                let skw = Secret::from_bytes(sk);
                let ctw = words(ct);
                let mut ss = Secret::zeros(SS_LEN);
                g::decaps(&skw.0, &ctw, &mut ss.0);
                Ok(to_bytes(&ss.0))
            }

            /// A decapsulation key prepared by `prepare` for `decaps_prepared`: what `decaps`
            /// derives from the seed on every call (the ML-KEM-768 encapsulation and
            /// decapsulation keys, the X25519 secret and public keys) and ML-KEM-768's matrix Â
            /// in NTT form. It has no encoding and is not `Clone`; its buffers are overwritten
            /// when it is dropped.
            pub struct PreparedKey {
                ek_m: Secret,
                dk_m: Secret,
                sk_x: Secret,
                pk_x: Secret,
                a: Secret,
            }

            impl PreparedKey {
                /// For memcheck: mark every byte of the prepared key undefined.
                #[cfg(feature = "memcheck")]
                pub fn make_undefined(&self) {
                    for s in [&self.ek_m, &self.dk_m, &self.sk_x, &self.pk_x, &self.a] {
                        s.make_undefined();
                    }
                }

                /// Calls `f` with the ML-KEM-768 decapsulation key the prepared key holds, in
                /// FIPS 203's encoding, for a caller that decapsulates the ML-KEM-768 part of
                /// the ciphertexts with other code and finishes with `combine_prepared`. The
                /// bytes are in a buffer that is overwritten when `f` returns; a copy `f` makes
                /// is the caller's to overwrite. The copy into the buffer runs under the crate's
                /// processor modes, and `f` under the caller's.
                pub fn with_mlkem768_dk<R>(&self, f: impl FnOnce(&[u8; mlkem768::DK_LEN]) -> R) -> R {
                    let mut dk = [0u8; mlkem768::DK_LEN];
                    {
                        let _modes = ct::Modes::set();
                        for (o, &w) in dk.iter_mut().zip(&self.dk_m.0) {
                            *o = w as u8;
                        }
                    }
                    let r = f(&dk);
                    ct::wipe_bytes(&mut dk);
                    r
                }
            }

            /// Expands the seed `sk` as `decaps` does, and samples ML-KEM-768's Â.
            pub fn prepare(sk: &[u8; SK_LEN]) -> PreparedKey {
                let _modes = ct::Modes::set();
                let skw = Secret::from_bytes(sk);
                let mut k = PreparedKey {
                    ek_m: Secret::zeros(mlkem768::EK_LEN),
                    dk_m: Secret::zeros(mlkem768::DK_LEN),
                    sk_x: Secret::zeros(32),
                    pk_x: Secret::zeros(32),
                    a: Secret::zeros(256 * 9),
                };
                g::prepare(&skw.0, &mut k.ek_m.0, &mut k.dk_m.0, &mut k.sk_x.0, &mut k.pk_x.0, &mut k.a.0);
                k
            }

            /// `decaps` on a prepared key: the same shared secret for every ciphertext.
            pub fn decaps_prepared(key: &PreparedKey, ct: &[u8]) -> Result<[u8; SS_LEN], Error> {
                let _modes = ct::Modes::set();
                if ct.len() != CT_LEN {
                    return Err(Error::Length);
                }
                // the printed function takes the key's arrays as shared slices: its program
                // writes none of them (`xwing_decaps_prepared_keeps`,
                // KemImpl/Correct/PreparedScan.lean)
                let ctw = words(ct);
                let mut ss = Secret::zeros(SS_LEN);
                g::decaps_prepared(&key.ek_m.0, &key.dk_m.0, &key.sk_x.0, &key.pk_x.0, &key.a.0, &ctw, &mut ss.0);
                Ok(to_bytes(&ss.0))
            }

            /// `decaps_prepared` for a caller that decapsulates the ML-KEM-768 part of `ct`, its
            /// first 1,088 bytes, with other code: `ss_m` is that part's ML-KEM-768 shared secret
            /// under the key's ML-KEM-768 decapsulation key (`PreparedKey::with_mlkem768_dk`), and
            /// this function computes the rest, X25519 of the key's X25519 secret and the
            /// ciphertext's X25519 part, then the combiner. With that `ss_m` it returns what
            /// `decaps_prepared` returns. Lean proves the program (`KemImpl.XWing.combineProg`)
            /// constant time with `ss_m` and the key secret; that it returns `decaps_prepared`'s
            /// secret is tested, not proved.
            pub fn combine_prepared(key: &PreparedKey, ct: &[u8], ss_m: &[u8; SS_LEN]) -> Result<[u8; SS_LEN], Error> {
                let _modes = ct::Modes::set();
                if ct.len() != CT_LEN {
                    return Err(Error::Length);
                }
                let ctw = words(ct);
                let ssm = Secret::from_bytes(ss_m);
                let mut ss = Secret::zeros(SS_LEN);
                g::combine(&key.sk_x.0, &key.pk_x.0, &ssm.0, &ctw, &mut ss.0);
                Ok(to_bytes(&ss.0))
            }

            /// An encapsulation key prepared by `prepare_ek` for `encaps_prepared_derand`: the
            /// key and ML-KEM-768's matrix Â in NTT form, which `encaps_derand` samples from ρ on
            /// every call. It has no encoding and is not `Clone`; its buffers are overwritten
            /// when it is dropped, since they say whom the sender pays.
            pub struct PreparedEk {
                pk: Secret,
                a: Secret,
            }

            impl PreparedEk {
                /// For memcheck: mark every byte of the prepared key undefined.
                #[cfg(feature = "memcheck")]
                pub fn make_undefined(&self) {
                    self.pk.make_undefined();
                    self.a.make_undefined();
                }
            }

            /// Checks `pk` as `check_encapsulation_key` does, then samples ML-KEM-768's Â from
            /// the ρ of its ML-KEM-768 part. The check runs here, once per key;
            /// `encaps_prepared_derand` skips it, as FIPS 203 §7.2 allows (see
            /// `mlkem768::prepare_ek`).
            pub fn prepare_ek(pk: &[u8]) -> Result<PreparedEk, Error> {
                let _modes = ct::Modes::set();
                pk_ok(pk)?;
                let pkw = Secret::from_bytes(pk);
                let mut a = Secret::zeros(256 * 9);
                g::prepare_ek(&pkw.0, &mut a.0);
                Ok(PreparedEk { pk: pkw, a })
            }

            /// `encaps_derand` on a prepared key: `(ct, ss)`, with ML-KEM-768's Â read from the
            /// key. X25519 runs as in `encaps_derand`. The key was checked by `prepare_ek`.
            pub fn encaps_prepared_derand(key: &PreparedEk, eseed: &[u8; 64]) -> ([u8; CT_LEN], [u8; SS_LEN]) {
                let _modes = ct::Modes::set();
                // the printed function takes the key's arrays as shared slices: its program
                // writes none of them (`xwing_encaps_prepared_keeps`,
                // KemImpl/Correct/EncapsPrepared.lean)
                let e = Secret::from_bytes(eseed);
                let mut ct = vec![0u64; CT_LEN];
                let mut ss = Secret::zeros(SS_LEN);
                g::encaps_prepared(&key.pk.0, &key.a.0, &e.0, &mut ct, &mut ss.0);
                (to_bytes(&ct), to_bytes(&ss.0))
            }
        }
    };
}

mlkem!(mlkem512, gen, "ML-KEM-512 (FIPS 203, k = 2).", 2, 10, 4);
mlkem!(mlkem768, gen, "ML-KEM-768 (FIPS 203, k = 3).", 3, 10, 4);
mlkem!(mlkem1024, gen, "ML-KEM-1024 (FIPS 203, k = 4).", 4, 11, 5);
xwing!(gen);

/// The six printed programs that `emit-c` also prints as C (ML-KEM-768 and X-Wing), called on
/// words with no input checks, for `ctc/time.py` (PLAN 16.8), which times them beside the C.
/// Not an API: `plain` picks the build without value barriers, which needs the feature `plain`.
/// The functions it returns take no `ct::Modes` guard, as the C they are timed beside sets no
/// mode.
#[cfg(feature = "printed")]
#[doc(hidden)]
pub fn printed(plain: bool, prog: &str) -> Option<fn(&mut [Vec<u64>])> {
    macro_rules! table {
        ($root:ident) => {{
            use crate::$root::{mlkem768 as m, xwing as x};
            let f: fn(&mut [Vec<u64>]) = match prog {
                "mlkem768_keygen" => |a| { let [d, z, ek, dk] = a else { panic!("arity") }; m::keygen(d, z, ek, dk) },
                "mlkem768_encaps" => |a| { let [ek, mm, ct, ss] = a else { panic!("arity") }; m::encaps(ek, mm, ct, ss) },
                "mlkem768_decaps" => |a| { let [dk, ek, ct, ss] = a else { panic!("arity") }; m::decaps(dk, ek, ct, ss) },
                "xwing_keygen" => |a| { let [sk, pk] = a else { panic!("arity") }; x::keygen(sk, pk) },
                "xwing_encaps" => |a| { let [pk, e, ct, ss] = a else { panic!("arity") }; x::encaps(pk, e, ct, ss) },
                "xwing_decaps" => |a| { let [sk, ct, ss] = a else { panic!("arity") }; x::decaps(sk, ct, ss) },
                _ => return None,
            };
            Some(f)
        }};
    }
    if plain {
        #[cfg(feature = "plain")]
        return table!(plain_gen);
        #[cfg(not(feature = "plain"))]
        return None;
    }
    table!(gen)
}

/// The same API on the same programs compiled without value barriers (feature `plain`), to
/// measure what the barriers cost and to see what the compiler does without them. Not for keys:
/// without the barriers the compiler may turn a mask into a branch or a secret-dependent load,
/// as clang does in the plain C printing (`spec/kem/README.md`, "C and memcheck").
/// `rust/record.py` lists what memcheck reports on it. Its functions take the same
/// `ct::Modes` guard as the default build's, so that the two differ only in the barriers.
#[cfg(feature = "plain")]
pub mod plain {
    mlkem!(mlkem512, plain_gen, "ML-KEM-512 without value barriers.", 2, 10, 4);
    mlkem!(mlkem768, plain_gen, "ML-KEM-768 without value barriers.", 3, 10, 4);
    mlkem!(mlkem1024, plain_gen, "ML-KEM-1024 without value barriers.", 4, 11, 5);
    xwing!(plain_gen);
}
