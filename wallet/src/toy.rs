//! The specification's toy instances (spec/lean/PQSAP.lean, sections 6 and 7),
//! ported as they are, insecure by design. They run through the same generic SAP
//! and pool code as the real suites, and `trace` prints what Lean's
//! spec/lean/Trace.lean prints, so a difference between the two is a difference
//! between the crate and the specification.

use crate::kem::{Combiner, Hybrid, Kem};
use crate::sap::{self, Aead, Derive, SpendScheme};

/// `toySpend`: Nat, tweak by addition. Lean's `Nat` is unbounded; the trace's
/// inputs stay far below `u128::MAX`.
pub struct ToySpend;
impl SpendScheme for ToySpend {
    type Pub = u128;
    type Priv = u128;
    type Tweak = u128;
    fn public(k: &u128) -> u128 {
        *k
    }
    fn tweak_pub(p: &u128, t: &u128) -> u128 {
        p + t
    }
    fn tweak_priv(k: &u128, t: &u128) -> u128 {
        k + t
    }
}

/// `toyA`: Nat, pk = sk = coins, ct = e + pk, decaps by truncated subtraction.
pub struct ToyA;
impl Kem for ToyA {
    type Pk = u128;
    type Sk = u128;
    type Ct = u128;
    type Ss = u128;
    type Coins = u128;
    fn keygen(c: &u128) -> (u128, u128) {
        (*c, *c)
    }
    fn encaps(pk: &u128, e: &u128) -> (u128, u128) {
        (*e, e + pk)
    }
    fn decaps(sk: &u128, ct: &u128) -> u128 {
        ct.saturating_sub(*sk) // Lean's Nat subtraction truncates at 0
    }
}

/// `toyB`: Int, ct = e - pk, decaps by addition.
pub struct ToyB;
impl Kem for ToyB {
    type Pk = i128;
    type Sk = i128;
    type Ct = i128;
    type Ss = i128;
    type Coins = i128;
    fn keygen(c: &i128) -> (i128, i128) {
        (*c, *c)
    }
    fn encaps(pk: &i128, e: &i128) -> (i128, i128) {
        (*e, e - pk)
    }
    fn decaps(sk: &i128, ct: &i128) -> i128 {
        ct + sk
    }
}

/// The toy combiner `fun a b _ _ => a + b.natAbs`.
pub struct ToyComb;
impl Combiner<ToyA, ToyB> for ToyComb {
    type Out = u128;
    fn combine(a: &u128, b: &i128, _: &u128, _: &i128) -> u128 {
        a + b.unsigned_abs()
    }
}

/// `toyAB := hybrid toyA toyB Nat (fun a b _ _ => a + b.natAbs)`.
pub type ToyAB = Hybrid<ToyA, ToyB, ToyComb>;

/// `suites.derive .a` and `.ab`: tweak = ss, tag = ss.toUInt8 (mod 256).
pub struct DeriveNat;
impl Derive<u128, u128> for DeriveNat {
    fn tweak(ss: &u128) -> u128 {
        *ss
    }
    fn tag(ss: &u128) -> u8 {
        (*ss % 256) as u8
    }
}

/// `suites.derive .b`: tweak = ss.natAbs, tag = ss.natAbs.toUInt8.
pub struct DeriveInt;
impl Derive<i128, u128> for DeriveInt {
    fn tweak(ss: &i128) -> u128 {
        ss.unsigned_abs()
    }
    fn tag(ss: &i128) -> u8 {
        (ss.unsigned_abs() % 256) as u8
    }
}

/// `toyAeadNat`: enc k m = m + k; dec k c = if k <= c then some (c - k) else none.
pub struct ToyAeadNat;
impl Aead<u128> for ToyAeadNat {
    type Pt = u128;
    type Ct = u128;
    fn enc(k: &u128, _ad: &[u8], m: &u128) -> u128 {
        m + k
    }
    fn dec(k: &u128, _ad: &[u8], c: &u128) -> Option<u128> {
        if k <= c {
            Some(c - k)
        } else {
            None
        }
    }
}

/// `toyAeadInt`: enc k m = m + k; dec k c = some (c - k).
pub struct ToyAeadInt;
impl Aead<i128> for ToyAeadInt {
    type Pt = i128;
    type Ct = i128;
    fn enc(k: &i128, _ad: &[u8], m: &i128) -> i128 {
        m + k
    }
    fn dec(k: &i128, _ad: &[u8], c: &i128) -> Option<i128> {
        Some(c - k)
    }
}

/// The fixed inputs of the differential trace; spec/lean/Trace.lean lists the same.
pub const NAT_KCS: &[u128] = &[0, 1, 5, 200, 255, 256, 1000];
pub const NAT_ECS: &[u128] = &[0, 7, 250, 300];
pub const INT_KCS: &[i128] = &[-1000, -3, 0, 4, 255];
pub const INT_ECS: &[i128] = &[-300, -1, 0, 9, 256];
pub const SSKS: &[u128] = &[0, 11, 1000];
pub const AB_NAT: &[u128] = &[0, 5, 300];
pub const AB_INT: &[i128] = &[-3, 0, 77];
pub const OPENINGS: &[u128] = &[0, 42];

fn opt<T: std::fmt::Display>(o: Option<T>) -> String {
    match o {
        Some(v) => format!("some {v}"),
        None => "none".into(),
    }
}

fn sap_line<K, D>(name: &str, kc: K::Coins, wrong_kc: K::Coins, ec: K::Coins, ssk: u128, show: impl Fn(&K::Coins) -> String, show_ct: impl Fn(&K::Ct) -> String) -> String
where
    K: Kem,
    D: Derive<K::Ss, u128>,
{
    let m = sap::meta_of::<K, ToySpend>(&kc, &ssk);
    let a = sap::send::<K, ToySpend, D>(&m, &ec);
    let vsk = K::keygen(&kc).1;
    let wrong = K::keygen(&wrong_kc).1;
    format!(
        "sap {name} kc={} ec={} ssk={ssk} ct={} tag={} stealth={} scan={} key={} wrong={}",
        show(&kc),
        show(&ec),
        show_ct(&a.ct),
        a.tag,
        a.stealth,
        sap::scan::<K, ToySpend, D>(&vsk, &ToySpend::public(&ssk), &a),
        sap::stealth_key::<K, ToySpend, D>(&vsk, &ssk, &a),
        sap::scan::<K, ToySpend, D>(&wrong, &ToySpend::public(&ssk), &a),
    )
}

fn pool_line<K, A>(name: &str, kc: K::Coins, wrong_kc: K::Coins, ec: K::Coins, o: A::Pt, show: impl Fn(&K::Coins) -> String, show_ct: impl Fn(&K::Ct) -> String) -> String
where
    K: Kem,
    A: Aead<K::Ss>,
    A::Pt: std::fmt::Display,
    A::Ct: std::fmt::Display,
{
    let pk = K::keygen(&kc).0;
    let n = sap::pool_send::<K, A>(&pk, &ec, &o);
    let recv = sap::pool_receive::<K, A>(&K::keygen(&kc).1, &n);
    let wrong = sap::pool_receive::<K, A>(&K::keygen(&wrong_kc).1, &n);
    format!(
        "pool {name} kc={} ec={} o={o} kemct={} sealed={} recv={} wrong={}",
        show(&kc),
        show(&ec),
        show_ct(&n.kem_ct),
        n.sealed,
        opt(recv),
        opt(wrong)
    )
}

/// The differential trace: one line per input, in Lean's print format.
pub fn trace() -> Vec<String> {
    let mut out = Vec::new();
    let nat = |x: &u128| x.to_string();
    let int = |x: &i128| x.to_string();
    let pair = |x: &(u128, i128)| format!("({}, {})", x.0, x.1);
    for &kc in NAT_KCS {
        for &ec in NAT_ECS {
            for &ssk in SSKS {
                out.push(sap_line::<ToyA, DeriveNat>("a", kc, kc + 1, ec, ssk, nat, nat));
            }
        }
    }
    for &kc in INT_KCS {
        for &ec in INT_ECS {
            for &ssk in SSKS {
                out.push(sap_line::<ToyB, DeriveInt>("b", kc, kc + 1, ec, ssk, int, int));
            }
        }
    }
    for &ka in AB_NAT {
        for &kb in AB_INT {
            for &ea in AB_NAT {
                for &eb in AB_INT {
                    out.push(sap_line::<ToyAB, DeriveNat>("ab", (ka, kb), (ka + 1, kb + 1), (ea, eb), 11, pair, pair));
                }
            }
        }
    }
    for &kc in NAT_KCS {
        for &ec in NAT_ECS {
            for &o in OPENINGS {
                out.push(pool_line::<ToyA, ToyAeadNat>("a", kc, kc + 1, ec, o, nat, nat));
            }
        }
    }
    for &kc in INT_KCS {
        for &ec in INT_ECS {
            for &o in OPENINGS {
                out.push(pool_line::<ToyB, ToyAeadInt>("b", kc, kc + 1, ec, o as i128, int, int));
            }
        }
    }
    for &ka in AB_NAT {
        for &kb in AB_INT {
            for &o in OPENINGS {
                out.push(pool_line::<ToyAB, ToyAeadNat>("ab", (ka, kb), (ka + 1, kb + 1), (7, 9), o, pair, pair));
            }
        }
    }
    out
}
