//! The caller's rules of `README.md` ("The caller's rules"), tested on the crate's own API.
//!
//! Stored keys. Someone who can change a stored decapsulation key, and who sees only whether the
//! receiver still gets the same shared secret from a ciphertext they made (or, for ML-KEM,
//! whether `prepare` accepts the key), plays the attacker of note 000004 of
//! anthropics/crypto-notes on FrodoKEM's stored keys:
//! - FIPS 203's hash check reads `ek` and `H(ek)` alone: flipping any bit of `ŝ` or `z` leaves
//!   `check_decapsulation_key` and `prepare` accepting, and flipping any bit of `ek` or `H(ek)`
//!   makes them refuse. Whether a key loads says nothing about `ŝ`.
//! - Overwriting: clearing one bit of the stored key changes the shared secret of a valid
//!   ciphertext if and only if the bit was set, so one decapsulation per bit recovers the whole
//!   `ŝ` of ML-KEM and the whole seed of X-Wing.
//! - Flipping bits (an unauthenticated stream cipher): a coefficient `v` of `ŝ` is read modulo
//!   `q` (ByteDecode_12), so a mask `m` on its 12 bits keeps the shared secret if and only if
//!   `v ^ m == v + q`. With `m = q` that holds for some coefficients and not others, so the
//!   answers depend on `ŝ`. No single-bit flip of X-Wing's seed keeps the shared secret.
//! - Re-deriving: every single-bit change of X-Wing's seed changes its public key, and so does
//!   every single-bit change of ML-KEM's `d`; a change of `z` does not change `ek`.
//!
//! Degenerate public keys. An ML-KEM key whose `t̂` is zero passes FIPS 203's modulus check, and
//! anyone who reads a ciphertext to it reads the message `m` off its second part and
//! re-encapsulates to get the shared secret. An X-Wing key with such an ML-KEM part and the
//! X25519 key 0 passes `xwing::check_encapsulation_key`, and anyone computes its shared secret
//! from the ciphertext and the public key.

use kem_ct::{mlkem1024, mlkem512, mlkem768, xwing, Error};

const Q: u16 = 3329;

/// Coefficient `i` of a vector encoded 12 bits per coefficient.
fn coeff(b: &[u8], i: usize) -> u16 {
    let (byte, odd) = (3 * (i / 2), i % 2 == 1);
    if odd {
        (b[byte + 1] >> 4) as u16 | (b[byte + 2] as u16) << 4
    } else {
        b[byte] as u16 | ((b[byte + 1] & 0x0f) as u16) << 8
    }
}

/// XORs the 12-bit mask `m` into coefficient `i`.
fn xor_coeff(b: &mut [u8], i: usize, m: u16) {
    let (byte, odd) = (3 * (i / 2), i % 2 == 1);
    if odd {
        b[byte + 1] ^= ((m & 0x0f) as u8) << 4;
        b[byte + 2] ^= (m >> 4) as u8;
    } else {
        b[byte] ^= m as u8;
        b[byte + 1] ^= (m >> 8) as u8;
    }
}

fn bit(b: &[u8], i: usize) -> bool {
    b[i / 8] >> (i % 8) & 1 == 1
}

/// The message under an encapsulation key whose `t̂` is zero: `v = e₂ + Decompress_1(m)`, so
/// `m` is `Compress_1(Decompress_dv(c₂))` (FIPS 203, Algorithms 14 and 15 with `s = 0`).
fn message_in_the_clear(c2: &[u8], dv: usize) -> [u8; 32] {
    let q = Q as u32;
    let mut m = [0u8; 32];
    for i in 0..256 {
        let y = (0..dv).fold(0u32, |y, j| y | (bit(c2, i * dv + j) as u32) << j);
        let x = (q * y + (1 << (dv - 1))) >> dv; // Decompress_dv
        let b = (4 * x + q) / (2 * q) % 2; // Compress_1: round(2x / q) mod 2
        m[i / 8] |= (b as u8) << (i % 8);
    }
    m
}

macro_rules! mlkem {
    ($check:ident, $overwrite:ident, $flip:ident, $degenerate:ident, $m:ident, $k:literal, $dv:literal) => {
        #[test]
        fn $check() {
            use $m as m;
            let (_, dk) = m::keygen_derand(&[11; 32], &[12; 32]);
            let (s_end, h_end) = (384 * $k, 768 * $k + 64);
            let (mut kept, mut refused, mut prepared) = (0, 0, 0);
            for i in 0..8 * m::DK_LEN {
                let mut d = dk;
                d[i / 8] ^= 1 << (i % 8);
                let ok = m::check_decapsulation_key(&d);
                if i < 8 * s_end || i >= 8 * h_end {
                    assert_eq!(ok, Ok(()), "bit {i} of ŝ or z");
                    kept += 1;
                } else {
                    assert_eq!(ok, Err(Error::DecapsulationKey), "bit {i} of ek or H(ek)");
                    refused += 1;
                }
                if i % 97 == 0 {
                    assert_eq!(m::prepare(&d).is_ok(), ok.is_ok(), "prepare, bit {i}");
                    prepared += 1;
                }
            }
            println!(
                "PASS stored keys: {} hash check accepts all {kept} single-bit changes of ŝ and z and refuses all {refused} of ek and H(ek) ({prepared} also through prepare)",
                stringify!($m)
            );
        }

        #[test]
        fn $overwrite() {
            use $m as m;
            let (ek, dk) = m::keygen_derand(&[21; 32], &[22; 32]);
            let (ct, ss) = m::encaps_derand(&ek, &[23; 32]).unwrap();
            let same = |d: &[u8]| m::decaps(d, &ct) == Ok(ss);
            let s_len = 384 * $k;
            let mut found = vec![0u8; s_len];
            for i in 0..8 * s_len {
                let mut d = dk;
                d[i / 8] &= !(1 << (i % 8));
                if !same(&d) {
                    found[i / 8] |= 1 << (i % 8);
                }
                if i < 64 {
                    let p = m::prepare(&d).unwrap();
                    assert_eq!(m::decaps_prepared(&p, &ct) == Ok(ss), same(&d), "prepared, bit {i}");
                }
            }
            assert_eq!(found, dk[..s_len], "ŝ recovered");
            // the seed form (d, z): every single-bit change of d changes ek, none of z does
            for i in 0..256 {
                let mut d = [21u8; 32];
                d[i / 8] ^= 1 << (i % 8);
                assert_ne!(m::keygen_derand(&d, &[22; 32]).0, ek, "bit {i} of d");
                let mut z = [22u8; 32];
                z[i / 8] ^= 1 << (i % 8);
                assert_eq!(m::keygen_derand(&[21; 32], &z).0, ek, "bit {i} of z");
            }
            println!(
                "PASS stored keys: {} ŝ recovered by clearing each of its {} bits and comparing shared secrets; every single-bit change of d changes ek, and none of z does",
                stringify!($m),
                8 * s_len
            );
        }

        #[test]
        fn $flip() {
            use $m as m;
            let (ek, dk) = m::keygen_derand(&[31; 32], &[32; 32]);
            let (ct, ss) = m::encaps_derand(&ek, &[33; 32]).unwrap();
            let same = |d: &[u8]| m::check_decapsulation_key(d).is_ok() && m::decaps(d, &ct) == Ok(ss);
            let (mut kept, mut changed, mut aliases) = (0, 0, 0);
            for i in 0..256 * $k {
                let v = coeff(&dk, i);
                assert!(v < Q);
                let mut d = dk;
                xor_coeff(&mut d, i, Q);
                let want = (v ^ Q) == v + Q;
                assert_eq!(same(&d), want, "coefficient {i} = {v}, mask q");
                if want { kept += 1 } else { changed += 1 }
                if v + Q <= 0xfff {
                    let mut d = dk;
                    xor_coeff(&mut d, i, v ^ (v + Q));
                    assert!(same(&d), "coefficient {i} = {v}, mask v ^ (v + q)");
                    aliases += 1;
                }
            }
            assert!(kept > 0 && changed > 0);
            println!(
                "PASS stored keys: {} XOR of q into one coefficient of ŝ keeps the shared secret for {kept} coefficients and changes it for {changed}, as v ^ q == v + q predicts; {aliases} coefficients below 4096 - q keep it under the mask v ^ (v + q)",
                stringify!($m)
            );
        }

        #[test]
        fn $degenerate() {
            use $m as m;
            let mut ek = [0u8; m::EK_LEN];
            ek[384 * $k..].copy_from_slice(&[41; 32]); // t̂ = 0, any ρ
            m::check_encapsulation_key(&ek).unwrap();
            let msg = [42u8; 32];
            let (ct, ss) = m::encaps_derand(&ek, &msg).unwrap();
            let read = message_in_the_clear(&ct[m::CT_LEN - 32 * $dv..], $dv);
            assert_eq!(read, msg);
            let (ct2, ss2) = m::encaps_derand(&ek, &read).unwrap();
            assert_eq!((ct2, ss2), (ct, ss));
            println!(
                "PASS degenerate keys: {} with t̂ = 0 passes the modulus check, and the ciphertext gives m and the shared secret to anyone",
                stringify!($m)
            );
        }
    };
}

mlkem!(mlkem512_hash_check, mlkem512_overwrite, mlkem512_flip, mlkem512_degenerate, mlkem512, 2, 4);
mlkem!(mlkem768_hash_check, mlkem768_overwrite, mlkem768_flip, mlkem768_degenerate, mlkem768, 3, 4);
mlkem!(mlkem1024_hash_check, mlkem1024_overwrite, mlkem1024_flip, mlkem1024_degenerate, mlkem1024, 4, 5);

#[test]
fn xwing_stored_seed() {
    let seed = [51u8; 32];
    let pk = xwing::public_key(&seed);
    let (ct, ss) = xwing::encaps_derand(&pk, &[52; 64]).unwrap();
    let same = |s: &[u8; 32]| xwing::decaps(s, &ct) == Ok(ss);
    let mut found = [0u8; 32];
    for i in 0..256 {
        let mut s = seed;
        s[i / 8] &= !(1 << (i % 8));
        if !same(&s) {
            found[i / 8] |= 1 << (i % 8);
        }
        let mut s = seed;
        s[i / 8] ^= 1 << (i % 8);
        assert!(!same(&s), "flipping bit {i} of the seed keeps the shared secret");
        assert_ne!(xwing::public_key(&s), pk, "flipping bit {i} of the seed keeps the public key");
    }
    assert_eq!(found, seed, "seed recovered");
    println!("PASS stored keys: xwing seed recovered by clearing each of its 256 bits; no single-bit flip keeps the shared secret or the public key");
}

#[test]
fn xwing_degenerate() {
    // ML-KEM-768 part with t̂ = 0, and the X25519 key 0, a point of low order
    let mut pk = [0u8; xwing::PK_LEN];
    pk[1152..1184].copy_from_slice(&[61; 32]);
    xwing::check_encapsulation_key(&pk).unwrap();
    let (ct, ss) = xwing::encaps_derand(&pk, &[62; 64]).unwrap();
    let (ek_m, pk_x) = pk.split_at(mlkem768::EK_LEN);
    let (ct_m, ct_x) = ct.split_at(mlkem768::CT_LEN);
    let msg = message_in_the_clear(&ct_m[mlkem768::CT_LEN - 128..], 4);
    let (ct_m2, ss_m) = mlkem768::encaps_derand(ek_m, &msg).unwrap();
    assert_eq!(ct_m2[..], ct_m[..]);
    let ss_x = [0u8; 32]; // X25519 of any scalar with the point 0
    let label = [0x5c, 0x2e, 0x2f, 0x2f, 0x5e, 0x5c];
    let anyone = libcrux_sha3::sha256(&[&ss_m[..], &ss_x, ct_x, pk_x, &label].concat());
    assert_eq!(anyone, ss);
    println!("PASS degenerate keys: xwing with t̂ = 0 and the X25519 key 0 passes check_encapsulation_key, and anyone computes the shared secret");
}
