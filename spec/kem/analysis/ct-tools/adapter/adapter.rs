//! An adapter for the leak tests of anthropics/crypto-notes (`tools/ct`, PLAN 16.16), which
//! `spec/kem/analysis/ct-tools/ct.sh` fetches at a pinned commit. It is a static library that
//! exports `ct_open`, as `tools/ct/ct.h` (ABI 2) describes, and the tools link it into a shared
//! library. It calls only kem-ct's public API, and kem-ct compiles with its own release profile,
//! so the machine code under test is that of the crate as built with the same features. It is a
//! crate of its own, under `spec/kem/analysis`, so that none of the files that `spec/kem/check.py`
//! counts for a record changes for it.
//!
//! `ct_open("")` gives the default build (`kem-ct`); built with `--features plain`,
//! `ct_open("plain")` gives `kem_ct::plain`, the programs without value barriers (`kem-ct-plain`).
//! Each lists six operations for each of mlkem512, mlkem768, mlkem1024 and xwing:
//!
//! - `encaps`: the receiver's encapsulation key and the randomness are secret. The key is built
//!   from its parts: `T`, the coefficients of t̂ as 16-bit words (each reduced mod q and encoded
//!   in 12 bits), and `Rho`; for X-Wing also `X`, the X25519 public key. `M` (X-Wing: `E`) is the
//!   randomness.
//! - `decaps`: the decapsulation key is secret, every byte of it. ML-KEM's key comes from
//!   `keygen_derand(D, Z)`; in case `refused` its ŝ is replaced by `S`, so that the ciphertext,
//!   encapsulated to the real key with the public randomness `m`, is refused. The other cases are
//!   that ciphertext (`valid`), with its first or last byte changed, or random bytes. X-Wing's key
//!   is the seed `Sk`, and its cases start from a valid ciphertext.
//! - `prepare`: the key as for `decaps`, then `prepare` and one `decaps_prepared`, whose shared
//!   secret is the output. The call is timed as a whole.
//! - `decaps_prepared`: the same calls, timed from the end of `prepare` (`ct_mark`). The prepared
//!   key is secret because the decapsulation key it comes from is.
//! - `prepare_ek`: the inputs of `encaps`, then the sender's `prepare_ek` and one
//!   `encaps_prepared_derand`, whose ciphertext and shared secret are the output. The call is
//!   timed as a whole.
//! - `encaps_prepared`: the same calls, timed from the end of `prepare_ek`. The prepared key is
//!   secret because the receiver's key it comes from is.
//!
//! The public part of each input (the ciphertext) is given to the operation and is not marked
//! secret. An input whose name starts with an upper-case letter is secret (`ct.h`).

use core::ffi::{c_char, c_int, c_uint, c_void, CStr};

/// `struct ct_op` of `ct.h`.
#[repr(C)]
pub struct Op {
    set: *const c_char,
    name: *const c_char,
    inputs: *const c_char,
    out_len: usize,
    flags: c_uint,
    work_len: usize,
    prepare: Option<unsafe extern "C" fn(&Op, *mut u8, *mut u8, *const u8)>,
    run: unsafe extern "C" fn(&Op, *mut u8, *const u8) -> c_int,
    arg: *const c_void,
    len: usize,
}

/// `struct ct_lib` of `ct.h`.
#[repr(C)]
pub struct Lib {
    abi: c_uint,
    name: *const c_char,
    n_ops: usize,
    ops: *const Op,
}

// SAFETY: the pointers lead to constants.
unsafe impl Sync for Op {}
unsafe impl Sync for Lib {}

extern "C" {
    /// Provided by the tools: the timed interval begins here.
    fn ct_mark();
}

/// A C string from a literal that ends in a zero byte.
const fn c(s: &'static str) -> *const c_char {
    s.as_ptr() as *const c_char
}

const fn op(
    set: &'static str,
    name: &'static str,
    inputs: &'static str,
    out_len: usize,
    work_len: usize,
    prepare: unsafe extern "C" fn(&Op, *mut u8, *mut u8, *const u8),
    run: unsafe extern "C" fn(&Op, *mut u8, *const u8) -> c_int,
) -> Op {
    Op {
        set: c(set),
        name: c(name),
        inputs: c(inputs),
        out_len,
        flags: 0,
        work_len,
        prepare: Some(prepare),
        run,
        arg: core::ptr::null(),
        len: 0,
    }
}

unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] {
    unsafe { core::slice::from_raw_parts(p, n) }
}

unsafe fn bytes_mut<'a>(p: *mut u8, n: usize) -> &'a mut [u8] {
    unsafe { core::slice::from_raw_parts_mut(p, n) }
}

/// FIPS 203's ByteEncode_12 of coefficients given as 16-bit little-endian words, each reduced
/// mod q, so that any input gives a key that passes the modulus check.
fn encode12(words: &[u8], out: &mut [u8]) {
    for (w, o) in words.chunks_exact(4).zip(out.chunks_exact_mut(3)) {
        let a = u16::from_le_bytes([w[0], w[1]]) % 3329;
        let b = u16::from_le_bytes([w[2], w[3]]) % 3329;
        o[0] = a as u8;
        o[1] = (a >> 8) as u8 | (b << 4) as u8;
        o[2] = (b >> 4) as u8;
    }
}

/// Bytes that look random, from a seed (splitmix64): a ciphertext of random bytes.
fn stream(seed: &[u8], out: &mut [u8]) {
    let mut x = seed.iter().fold(0x9e37_79b9_7f4a_7c15u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    for o in out.chunks_mut(8) {
        x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = x;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        o.copy_from_slice(&z.to_le_bytes()[..o.len()]);
    }
}

/// Changes a valid ciphertext as its case says: 0 none, 1 the first byte, 2 the last byte,
/// 3 random bytes.
fn alter(case: u8, ct: &mut [u8], seed: &[u8]) {
    match case {
        1 => ct[0] ^= 1,
        2 => *ct.last_mut().unwrap() ^= 0x80,
        3 => stream(seed, ct),
        _ => {}
    }
}

unsafe fn copy_out(out: *mut u8, parts: &[&[u8]]) {
    let mut at = 0;
    for p in parts {
        unsafe { bytes_mut(out.add(at), p.len()) }.copy_from_slice(p);
        at += p.len();
    }
}

macro_rules! mlkem {
    ($module:ident, $($path:ident)::+, $k:literal, $enc_inputs:literal, $dec_inputs:literal, $set:literal) => {
        mod $module {
            use super::*;
            use $($path)::+ as m;
            const K: usize = $k;
            const EK: usize = m::EK_LEN;
            const DK: usize = m::DK_LEN;
            const CT: usize = m::CT_LEN;

            /// T (512k), Rho (32), M (32) -> the encapsulation key and m, all secret.
            pub unsafe extern "C" fn encaps_input(_: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
                let i = unsafe { bytes(inputs, 512 * K + 64) };
                let w = unsafe { bytes_mut(work, EK + 32) };
                encode12(&i[..512 * K], &mut w[..384 * K]);
                w[384 * K..].copy_from_slice(&i[512 * K..]);
                unsafe { bytes_mut(secret, EK + 32) }.fill(1);
            }

            pub unsafe extern "C" fn encaps(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                let w = unsafe { bytes(work, EK + 32) };
                let msg = unsafe { &*(w[EK..].as_ptr() as *const [u8; 32]) };
                match m::encaps_derand(&w[..EK], msg) {
                    Ok((ct, ss)) => unsafe { copy_out(out, &[&ct, &ss]); 0 },
                    Err(_) => 1,
                }
            }

            /// Case (1), S (512k), D (32), Z (32), m (32) -> the ciphertext, then the
            /// decapsulation key, which alone is secret.
            pub unsafe extern "C" fn decaps_input(_: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
                let i = unsafe { bytes(inputs, 1 + 512 * K + 96) };
                let (case, s) = (i[0], &i[1..1 + 512 * K]);
                let (d, rest) = i[1 + 512 * K..].split_at(32);
                let (z, msg) = rest.split_at(32);
                let (ek, mut dk) = m::keygen_derand(d.try_into().unwrap(), z.try_into().unwrap());
                if case == 0 {
                    encode12(s, &mut dk[..384 * K]);
                }
                let (mut ct, _) = m::encaps_derand(&ek, msg.try_into().unwrap()).unwrap();
                alter(case.saturating_sub(1), &mut ct, msg);
                let w = unsafe { bytes_mut(work, CT + DK) };
                w[..CT].copy_from_slice(&ct);
                w[CT..].copy_from_slice(&dk);
                unsafe { bytes_mut(secret.add(CT), DK) }.fill(1);
            }

            pub unsafe extern "C" fn decaps(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                let w = unsafe { bytes(work, CT + DK) };
                match m::decaps(&w[CT..], &w[..CT]) {
                    Ok(ss) => unsafe { copy_out(out, &[&ss]); 0 },
                    Err(_) => 1,
                }
            }

            unsafe fn prepared(out: *mut u8, work: *const u8, mark: bool) -> c_int {
                let w = unsafe { bytes(work, CT + DK) };
                let Ok(key) = m::prepare(&w[CT..]) else { return 1 };
                if mark {
                    unsafe { ct_mark() };
                }
                match m::decaps_prepared(&key, &w[..CT]) {
                    Ok(ss) => unsafe { copy_out(out, &[&ss]); 0 },
                    Err(_) => 1,
                }
            }

            pub unsafe extern "C" fn prepare(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { prepared(out, work, false) }
            }

            pub unsafe extern "C" fn decaps_prepared(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { prepared(out, work, true) }
            }

            unsafe fn sender(out: *mut u8, work: *const u8, mark: bool) -> c_int {
                let w = unsafe { bytes(work, EK + 32) };
                let Ok(key) = m::prepare_ek(&w[..EK]) else { return 1 };
                if mark {
                    unsafe { ct_mark() };
                }
                let msg = unsafe { &*(w[EK..].as_ptr() as *const [u8; 32]) };
                let (ct, ss) = m::encaps_prepared_derand(&key, msg);
                unsafe { copy_out(out, &[&ct, &ss]) };
                0
            }

            pub unsafe extern "C" fn prepare_ek(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { sender(out, work, false) }
            }

            pub unsafe extern "C" fn encaps_prepared(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { sender(out, work, true) }
            }

            pub const OPS: [Op; 6] = [
                op(concat!($set, "\0"), "encaps\0", concat!($enc_inputs, "\0"), CT + 32, EK + 32, encaps_input, encaps),
                op(concat!($set, "\0"), "decaps\0", concat!($dec_inputs, "\0"), 32, CT + DK, decaps_input, decaps),
                op(concat!($set, "\0"), "prepare\0", concat!($dec_inputs, "\0"), 32, CT + DK, decaps_input, prepare),
                op(concat!($set, "\0"), "decaps_prepared\0", concat!($dec_inputs, "\0"), 32, CT + DK, decaps_input, decaps_prepared),
                op(concat!($set, "\0"), "prepare_ek\0", concat!($enc_inputs, "\0"), CT + 32, EK + 32, encaps_input, prepare_ek),
                op(concat!($set, "\0"), "encaps_prepared\0", concat!($enc_inputs, "\0"), CT + 32, EK + 32, encaps_input, encaps_prepared),
            ];
        }
    };
}

macro_rules! xwing {
    ($module:ident, $($path:ident)::+) => {
        mod $module {
            use super::*;
            use $($path)::+ as x;
            const PK: usize = x::PK_LEN;
            const CT: usize = x::CT_LEN;
            const T: usize = 512 * 3;

            /// T (1536), Rho (32), X (32), E (64) -> the encapsulation key and eseed, all secret.
            pub unsafe extern "C" fn encaps_input(_: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
                let i = unsafe { bytes(inputs, T + 128) };
                let w = unsafe { bytes_mut(work, PK + 64) };
                encode12(&i[..T], &mut w[..1152]);
                w[1152..].copy_from_slice(&i[T..]);
                unsafe { bytes_mut(secret, PK + 64) }.fill(1);
            }

            pub unsafe extern "C" fn encaps(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                let w = unsafe { bytes(work, PK + 64) };
                let e = unsafe { &*(w[PK..].as_ptr() as *const [u8; 64]) };
                match x::encaps_derand(&w[..PK], e) {
                    Ok((ct, ss)) => unsafe { copy_out(out, &[&ct, &ss]); 0 },
                    Err(_) => 1,
                }
            }

            /// Case (1), Sk (32), e (64) -> the ciphertext, then the seed, which alone is secret.
            pub unsafe extern "C" fn decaps_input(_: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
                let i = unsafe { bytes(inputs, 97) };
                let (case, sk, e) = (i[0], &i[1..33], &i[33..]);
                let pk = x::public_key(sk.try_into().unwrap());
                let (mut ct, _) = x::encaps_derand(&pk, e.try_into().unwrap()).unwrap();
                alter(case, &mut ct, e);
                let w = unsafe { bytes_mut(work, CT + 32) };
                w[..CT].copy_from_slice(&ct);
                w[CT..].copy_from_slice(sk);
                unsafe { bytes_mut(secret.add(CT), 32) }.fill(1);
            }

            unsafe fn seed<'a>(work: *const u8) -> (&'a [u8], &'a [u8; 32]) {
                let w = unsafe { bytes(work, CT + 32) };
                (&w[..CT], unsafe { &*(w[CT..].as_ptr() as *const [u8; 32]) })
            }

            pub unsafe extern "C" fn decaps(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                let (ct, sk) = unsafe { seed(work) };
                match x::decaps(sk, ct) {
                    Ok(ss) => unsafe { copy_out(out, &[&ss]); 0 },
                    Err(_) => 1,
                }
            }

            unsafe fn prepared(out: *mut u8, work: *const u8, mark: bool) -> c_int {
                let (ct, sk) = unsafe { seed(work) };
                let key = x::prepare(sk);
                if mark {
                    unsafe { ct_mark() };
                }
                match x::decaps_prepared(&key, ct) {
                    Ok(ss) => unsafe { copy_out(out, &[&ss]); 0 },
                    Err(_) => 1,
                }
            }

            pub unsafe extern "C" fn prepare(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { prepared(out, work, false) }
            }

            pub unsafe extern "C" fn decaps_prepared(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { prepared(out, work, true) }
            }

            unsafe fn sender(out: *mut u8, work: *const u8, mark: bool) -> c_int {
                let w = unsafe { bytes(work, PK + 64) };
                let Ok(key) = x::prepare_ek(&w[..PK]) else { return 1 };
                if mark {
                    unsafe { ct_mark() };
                }
                let e = unsafe { &*(w[PK..].as_ptr() as *const [u8; 64]) };
                let (ct, ss) = x::encaps_prepared_derand(&key, e);
                unsafe { copy_out(out, &[&ct, &ss]) };
                0
            }

            pub unsafe extern "C" fn prepare_ek(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { sender(out, work, false) }
            }

            pub unsafe extern "C" fn encaps_prepared(_: &Op, out: *mut u8, work: *const u8) -> c_int {
                unsafe { sender(out, work, true) }
            }

            const ENC: &str = "T:1536,Rho:32,X:32,E:64\0";
            const DEC: &str = "Case:valid|first-byte|last-byte|random-bytes,Sk:32,e:64\0";
            pub const OPS: [Op; 6] = [
                op("xwing\0", "encaps\0", ENC, CT + 32, PK + 64, encaps_input, encaps),
                op("xwing\0", "decaps\0", DEC, 32, CT + 32, decaps_input, decaps),
                op("xwing\0", "prepare\0", DEC, 32, CT + 32, decaps_input, prepare),
                op("xwing\0", "decaps_prepared\0", DEC, 32, CT + 32, decaps_input, decaps_prepared),
                op("xwing\0", "prepare_ek\0", ENC, CT + 32, PK + 64, encaps_input, prepare_ek),
                op("xwing\0", "encaps_prepared\0", ENC, CT + 32, PK + 64, encaps_input, encaps_prepared),
            ];
        }
    };
}

macro_rules! build {
    ($ops:ident, $lib:ident, $name:literal, $m512:ident, $m768:ident, $m1024:ident, $xw:ident, $($root:ident)::+) => {
        mlkem!($m512, $($root)::+::mlkem512, 2, "T:1024,Rho:32,M:32",
            "Case:refused|valid|first-byte|last-byte|random-bytes,S:1024,D:32,Z:32,m:32", "mlkem512");
        mlkem!($m768, $($root)::+::mlkem768, 3, "T:1536,Rho:32,M:32",
            "Case:refused|valid|first-byte|last-byte|random-bytes,S:1536,D:32,Z:32,m:32", "mlkem768");
        mlkem!($m1024, $($root)::+::mlkem1024, 4, "T:2048,Rho:32,M:32",
            "Case:refused|valid|first-byte|last-byte|random-bytes,S:2048,D:32,Z:32,m:32", "mlkem1024");
        xwing!($xw, $($root)::+::xwing);
        static $ops: [Op; 24] = {
            let (a, b, c, d) = ($m512::OPS, $m768::OPS, $m1024::OPS, $xw::OPS);
            let [a0, a1, a2, a3, a4, a5] = a;
            let [b0, b1, b2, b3, b4, b5] = b;
            let [c0, c1, c2, c3, c4, c5] = c;
            let [d0, d1, d2, d3, d4, d5] = d;
            [a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4, c5, d0, d1, d2, d3, d4, d5]
        };
        static $lib: Lib = Lib { abi: 2, name: c(concat!($name, "\0")), n_ops: 24, ops: &raw const $ops as *const Op };
    };
}

build!(OPS, LIB, "kem-ct", m512, m768, m1024, xw, kem_ct);
#[cfg(feature = "plain")]
build!(PLAIN_OPS, PLAIN_LIB, "kem-ct-plain", p512, p768, p1024, pxw, kem_ct::plain);

/// `ct_open` of `ct.h`: "" for the default build, "plain" for `kem_ct::plain` (with the feature).
///
/// # Safety
/// `arg` is null or a C string.
#[no_mangle]
pub unsafe extern "C" fn ct_open(arg: *const c_char) -> *const Lib {
    let arg = if arg.is_null() { &b""[..] } else { unsafe { CStr::from_ptr(arg) }.to_bytes() };
    match arg {
        b"" => &LIB,
        #[cfg(feature = "plain")]
        b"plain" => &PLAIN_LIB,
        _ => core::ptr::null(),
    }
}
