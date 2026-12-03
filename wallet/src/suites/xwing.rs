//! Suite 0x01: X-Wing (X25519 and ML-KEM-768, draft-connolly-cfrg-xwing-kem-06).
//!
//! On an x86-64 CPU with AVX2, BMI2, ADX and POPCNT, the KEM is Jazzline's Jasmin X-Wing
//! (src/suites/jazzline.rs), whose EasyCrypt extraction the Jazzline artifact proves equal to its
//! X-Wing specification. Elsewhere it is libcrux-kem 0.0.11 ([`by_libcrux`]). The tests below
//! check that the two give the same bytes, and `kemdiff` checks the one that runs against
//! BoringSSL and noble-post-quantum. [`implementation`] names the one that runs.
//!
//! The secret key is X-Wing's 32-byte seed (draft-06 section 5.2), expanded at each
//! decapsulation, as both implementations do.
//!
//! Around either, the suite checks its inputs, so that both behave alike:
//! - a public key must pass FIPS 203's modulus check on its ML-KEM part (libcrux-ml-kem's
//!   `validate_public_key`), and its X25519 part must not be a low-order point
//!   ([`x25519_low_order`]). The sender skips a suite whose key fails. Jazzline's code checks
//!   neither; libcrux encapsulates to a key that fails the first and returns an error on the
//!   second.
//! - a ciphertext whose X25519 part is a low-order point decapsulates to the all-zero secret,
//!   which then fails the scan. libcrux returns an error there (its X25519 refuses an all-zero
//!   result); Jazzline's code follows draft-06's `Decapsulate`, which has no such check, and
//!   would return the combiner's output on an all-zero X25519 secret.

use crate::kem::{expand, sub_seed, Kem, KemBytes};
use crate::suite::Named;
use crate::suites::jazzline;

const PK: usize = jazzline::PK_LEN;
const SK: usize = jazzline::SK_LEN;
const CT: usize = jazzline::CT_LEN;
/// The ML-KEM-768 part of a public key and of a ciphertext comes first.
const MLKEM_PK: usize = 1184;
const MLKEM_CT: usize = 1088;

/// The X25519 u-coordinates whose shared secret is all-zero for every clamped scalar: those of
/// the points of order dividing 8 on the curve and on its twist (0, 1, p-1 and the two points
/// of order 8) and the non-canonical encodings of 0 and 1 (p and p+1), little-endian.
/// [`x25519_low_order`] compares with bit 255 cleared, as RFC 7748 decodes u.
const LOW_ORDER: [[u8; 32]; 7] = [
    hex32("0000000000000000000000000000000000000000000000000000000000000000"),
    hex32("0100000000000000000000000000000000000000000000000000000000000000"),
    hex32("e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800"),
    hex32("5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157"),
    hex32("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"),
    hex32("edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"),
    hex32("eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"),
];

const fn hex32(s: &str) -> [u8; 32] {
    const fn d(c: u8) -> u8 {
        if c <= b'9' { c - b'0' } else { c - b'a' + 10 }
    }
    let s = s.as_bytes();
    let mut out = [0u8; 32];
    let mut i = 0;
    while i < 32 {
        out[i] = d(s[2 * i]) << 4 | d(s[2 * i + 1]);
        i += 1;
    }
    out
}

/// Whether `u` (32 bytes) encodes a low-order X25519 point, so that X25519 with any secret key
/// gives the all-zero secret. Keys and ciphertexts are public, so this need not be constant time.
pub fn x25519_low_order(u: &[u8]) -> bool {
    let Ok(mut u) = <[u8; 32]>::try_from(u) else { return false };
    u[31] &= 0x7f;
    LOW_ORDER.contains(&u)
}

/// The implementation that runs on this machine: "Jazzline" or "libcrux-kem".
pub fn implementation() -> &'static str {
    if jazzline::available() { "Jazzline" } else { "libcrux-kem" }
}

/// X-Wing from libcrux-kem 0.0.11, as draft-06 states it: what suite 0x01 runs where Jazzline's
/// code cannot, and what the tests compare Jazzline's with.
pub mod by_libcrux {
    use super::{CT, PK, SK};
    use libcrux_kem::{Algorithm, Ct, PrivateKey};
    use libcrux_traits::kem::arrayref::Kem as _;

    pub fn keypair(seed: &[u8; SK]) -> [u8; PK] {
        let (mut pk, mut dk) = ([0u8; PK], [0u8; 2432]);
        libcrux_kem::XWing::keygen(&mut pk, &mut dk, seed).expect("libcrux's X-Wing keygen does not fail");
        pk
    }
    /// `None` where libcrux returns an error: a low-order X25519 key.
    pub fn enc(pk: &[u8; PK], eseed: &[u8; 64]) -> Option<([u8; CT], [u8; 32])> {
        let (mut ct, mut ss) = ([0u8; CT], [0u8; 32]);
        libcrux_kem::XWing::encaps(&mut ct, &mut ss, pk, eseed).ok()?;
        Some((ct, ss))
    }
    /// `None` where libcrux returns an error: a low-order X25519 ciphertext.
    pub fn dec(sk: &[u8; SK], ct: &[u8; CT]) -> Option<[u8; 32]> {
        let sk = PrivateKey::decode(Algorithm::XWingKemDraft06, sk).ok()?;
        let ct = Ct::decode(Algorithm::XWingKemDraft06, ct).ok()?;
        ct.decapsulate(&sk).ok()?.encode().try_into().ok()
    }
}

/// `GenerateKeyPairDerand(seed)`'s public key; the secret key is `seed`.
pub fn keypair(seed: &[u8; SK]) -> [u8; PK] {
    if jazzline::available() {
        jazzline::keypair_derand(seed).expect("Jazzline's keypair_derand returns 0").0
    } else {
        by_libcrux::keypair(seed)
    }
}

/// Whether the suite accepts `pk`: 1,216 bytes, passing FIPS 203's modulus check, and with an
/// X25519 part that is not a low-order point.
pub fn pk_ok(pk: &[u8]) -> bool {
    let Ok(m) = <[u8; MLKEM_PK]>::try_from(pk.get(..MLKEM_PK).unwrap_or_default()) else { return false };
    pk.len() == PK
        && !x25519_low_order(&pk[MLKEM_PK..])
        && libcrux_ml_kem::mlkem768::validate_public_key(&libcrux_ml_kem::mlkem768::MlKem768PublicKey::from(m))
}

/// `EncapsulateDerand(pk, eseed)`: the ciphertext and the shared secret, or `None` if the suite
/// does not accept `pk` ([`pk_ok`]).
pub fn encaps_derand(pk: &[u8], eseed: &[u8; 64]) -> Option<([u8; CT], [u8; 32])> {
    if !pk_ok(pk) {
        return None;
    }
    let pk: &[u8; PK] = pk.try_into().ok()?;
    if jazzline::available() {
        Some(jazzline::enc_derand(pk, eseed).expect("Jazzline's enc_derand returns 0"))
    } else {
        by_libcrux::enc(pk, eseed)
    }
}

/// `Decapsulate(sk, ct)`, or `None` if a length is wrong or the X25519 part of `ct` is a
/// low-order point.
pub fn decaps_checked(sk: &[u8], ct: &[u8]) -> Option<[u8; 32]> {
    let (sk, ct): (&[u8; SK], &[u8; CT]) = (sk.try_into().ok()?, ct.try_into().ok()?);
    if x25519_low_order(&ct[MLKEM_CT..]) {
        return None;
    }
    if jazzline::available() {
        Some(jazzline::dec(sk, ct).expect("Jazzline's dec returns 0"))
    } else {
        by_libcrux::dec(sk, ct)
    }
}

pub struct XWingKem;

impl Kem for XWingKem {
    type Pk = Vec<u8>;
    type Sk = Vec<u8>;
    type Ct = Vec<u8>;
    type Ss = [u8; 32];
    type Coins = [u8; 32];
    fn keygen(c: &[u8; 32]) -> (Vec<u8>, Vec<u8>) {
        let seed = sub_seed(c, b"xwing/keygen");
        (keypair(&seed).to_vec(), seed.to_vec())
    }
    /// Encapsulates to a key that `pk_from_bytes` accepted; panics on any other.
    fn encaps(pk: &Vec<u8>, c: &[u8; 32]) -> ([u8; 32], Vec<u8>) {
        let mut eseed = [0u8; 64];
        expand(c, b"xwing/encaps", &mut eseed);
        let (ct, ss) = encaps_derand(pk, &eseed).expect("pk_from_bytes accepted this key");
        (ss, ct.to_vec())
    }
    fn decaps(sk: &Vec<u8>, ct: &Vec<u8>) -> [u8; 32] {
        // The all-zero secret on a low-order X25519 ciphertext then fails the scan.
        decaps_checked(sk, ct).unwrap_or([0u8; 32])
    }
}

impl KemBytes for XWingKem {
    const CT_LEN: usize = CT;
    const PK_LEN: usize = PK;
    fn pk_to_bytes(pk: &Vec<u8>) -> Vec<u8> {
        pk.clone()
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        pk_ok(b).then(|| b.to_vec())
    }
    fn sk_to_bytes(sk: &Vec<u8>) -> Vec<u8> {
        sk.clone()
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == SK).then(|| b.to_vec())
    }
    fn ct_to_bytes(ct: &Vec<u8>) -> Vec<u8> {
        ct.clone()
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Vec<u8>> {
        (b.len() == CT).then(|| b.to_vec())
    }
    fn ss_to_bytes(ss: &[u8; 32]) -> Vec<u8> {
        ss.to_vec()
    }
    fn coins_from_seed(seed: &[u8; 32]) -> [u8; 32] {
        *seed
    }
}

impl Named for XWingKem {
    const NAME: &'static str = "X-Wing";
}

pub type XWing = crate::kem::Bound<XWingKem, 0x01>;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::suite::random_seed;

    #[test]
    fn decaps_returns_the_encapsulated_secret() {
        assert_eq!(crate::suite::random_failures::<XWingKem>(10_000), 0);
    }

    /// Jazzline's X-Wing and libcrux's give the same public key, ciphertext and secret, and
    /// decapsulate each other's ciphertexts and tampered ones alike, on 2,000 random cases.
    /// Jazzline's secret key is the seed.
    #[test]
    fn jazzline_agrees_with_libcrux() {
        if !jazzline::available() {
            eprintln!("Jazzline's X-Wing is not available here: nothing to compare");
            return;
        }
        for i in 0..2_000 {
            let seed = random_seed();
            let eseed: [u8; 64] = [random_seed(), random_seed()].concat().try_into().unwrap();
            let (pk, sk) = jazzline::keypair_derand(&seed).unwrap();
            assert_eq!(sk, seed);
            assert_eq!(pk, by_libcrux::keypair(&seed));
            let (ct, ss) = jazzline::enc_derand(&pk, &eseed).unwrap();
            assert_eq!(Some((ct, ss)), by_libcrux::enc(&pk, &eseed));
            assert_eq!(jazzline::dec(&sk, &ct), Some(ss));
            let mut t = ct;
            t[(i * 97) % CT] ^= 1 << (i % 8);
            if !x25519_low_order(&t[MLKEM_CT..]) {
                assert_eq!(jazzline::dec(&sk, &t), by_libcrux::dec(&sk, &t), "tampered at {}", (i * 97) % CT);
            }
        }
    }

    /// libcrux refuses exactly the listed points, with bit 255 set or cleared: it fails to
    /// encapsulate to such a key and to decapsulate such a ciphertext, and succeeds on 1,000
    /// random u-coordinates. Jazzline's code computes a secret in both cases; the suite refuses.
    #[test]
    fn low_order_points_are_libcrux_failures() {
        let seed = random_seed();
        let pk = by_libcrux::keypair(&seed);
        let eseed: [u8; 64] = [random_seed(), random_seed()].concat().try_into().unwrap();
        let (ct, _) = by_libcrux::enc(&pk, &eseed).unwrap();
        let try_u = |u: &[u8; 32]| {
            let (mut p, mut c) = (pk, ct);
            p[MLKEM_PK..].copy_from_slice(u);
            c[MLKEM_CT..].copy_from_slice(u);
            (by_libcrux::enc(&p, &eseed).is_some(), by_libcrux::dec(&seed, &c).is_some(), p, c)
        };
        for l in LOW_ORDER {
            for high in [0u8, 0x80] {
                let mut u = l;
                u[31] |= high;
                let (enc_ok, dec_ok, p, c) = try_u(&u);
                assert!(!enc_ok && !dec_ok && x25519_low_order(&u), "{}", hex::encode(u));
                assert!(!pk_ok(&p) && encaps_derand(&p, &eseed).is_none());
                assert_eq!(decaps_checked(&seed, &c), None);
                if jazzline::available() {
                    assert!(jazzline::enc_derand(&p, &eseed).is_some() && jazzline::dec(&seed, &c).is_some());
                }
            }
        }
        for _ in 0..1_000 {
            let u = random_seed();
            let (enc_ok, dec_ok, _, _) = try_u(&u);
            assert!(enc_ok && dec_ok && !x25519_low_order(&u), "{}", hex::encode(u));
        }
    }

    /// The suite refuses an ML-KEM part that fails FIPS 203's modulus check; neither
    /// implementation does when it encapsulates.
    #[test]
    fn modulus_check() {
        let mut pk = keypair(&random_seed());
        assert!(pk_ok(&pk));
        pk[0] = 0xff;
        pk[1] |= 0x0f; // first coefficient 4095 >= q
        assert!(!pk_ok(&pk) && XWingKem::pk_from_bytes(&pk).is_none());
        assert!(by_libcrux::enc(&pk, &[1u8; 64]).is_some());
        assert!(!pk_ok(&pk[1..]));
    }
}
