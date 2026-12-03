//! Conformance vectors for erc/erc-agile-kem-suites.md, from this crate (its
//! reference implementation): the derivations of section 3 for every suite, with the
//! one-time address of each spending scheme of section 2.3, the range check, the
//! meta-address encoding of section 4 (versions 1 and 2), the sender's choice of
//! suite and spending scheme of section 5, the wire mapping of section 6, and every
//! row of section 7.1.
//!
//! Section numbers here, in comments and in the vectors' headers, are the draft's before
//! `362d162`. Since then: section 2.3 is 10.2, the tweak of section 3 is 10.4, the
//! meta-address of section 4 is 10.5, the wire mapping of section 6 is 10.6, and section
//! 7.1's address rows are in 10.7. The vectors themselves are unchanged.
//! Writes erc/assets/vectors/*.json.
//!
//! Usage (from wallet/): cargo run --release --bin vectors
//!
//! Every input comes from a public label, SHAKE256("erc-agile-kem-suites/vectors/v1/"
//! || label): the keys here are test values only. Keys and randomness are given in
//! each KEM's own format (the X-Wing draft's 32-byte seed and 64-byte eseed, FIPS 203's
//! d || z and m), so other implementations can check them.
//!
//! The suites are the ERC's (at `0bccfa2`): `0x01` X-Wing and `0x03` ML-KEM-1024. The
//! candidate's id `0x02` is held, not assigned: it appears only as an unknown suite that
//! a decoder skips, and an announcement under it is skipped.

use chacha20poly1305::aead::{Aead as _, KeyInit, Payload};
use chacha20poly1305::ChaCha20Poly1305;
use k256::elliptic_curve::sec1::ToEncodedPoint;
use k256::elliptic_curve::PrimeField;
use k256::{ProjectivePoint, Scalar};
use libcrux_ml_kem::mlkem1024;
use libcrux_traits::kem::arrayref::Kem as _;
use pqsap_wallet::kem::{bind, digest};
use pqsap_wallet::sap::Derive;
use pqsap_wallet::spend::{address_of, frame_account_address, frame_account_initcode, note_key, tweak_base, tweak_from_base, Kdf, FRAME_FACTORY, SPEND_ACCOUNT, SPEND_EOA};
use pqsap_wallet::suite::Note;
use pqsap_wallet::suites::by_id;
use pqsap_wallet::wallet::{commitment, to_st, Entry, MetaAddress, Receiver, SuiteKeys, Wallet, SCHEME_ID};
use pqsap_wallet::record;
use serde_json::{json, Value};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::{Digest, Sha3_256};

const PREFIX: &[u8] = b"erc-agile-kem-suites/vectors/v1/";

fn bytes_of(label: &str, n: usize) -> Vec<u8> {
    let mut x = sha3::Shake256::default();
    x.update(PREFIX);
    x.update(label.as_bytes());
    let mut out = vec![0u8; n];
    x.finalize_xof().read(&mut out);
    out
}

fn b32(label: &str) -> [u8; 32] {
    bytes_of(label, 32).try_into().unwrap()
}

fn hx(b: &[u8]) -> String {
    hex::encode(b)
}

fn compressed(p: &ProjectivePoint) -> Vec<u8> {
    p.to_affine().to_encoded_point(true).as_bytes().to_vec()
}

/// A valid scalar from a label (0 < k < n, no reduction).
fn scalar(label: &str) -> Scalar {
    Option::<Scalar>::from(Scalar::from_repr(b32(label).into())).filter(|s| *s != Scalar::ZERO).expect("label gives a valid scalar")
}

/// A suite's viewing keys: the public key in the ERC's `view_pk` format, the secret
/// key in the KEM's own format, the crate's secret key bytes, and the keygen inputs.
struct Keys {
    id: u8,
    view_pk: Vec<u8>,
    view_sk: Value,
    keygen: Value,
    crate_sk: Vec<u8>,
}

fn keys(id: u8, tag: &str) -> Keys {
    let crate_sk = |pk: &[u8], inner: Vec<u8>| [digest(pk).to_vec(), inner].concat();
    match id {
        0x01 => {
            let seed = b32(&format!("{tag}/view/01/seed"));
            let (mut pk, mut dk) = ([0u8; 1216], [0u8; 2432]);
            libcrux_kem::XWing::keygen(&mut pk, &mut dk, &seed).unwrap();
            Keys { id, view_pk: pk.to_vec(), view_sk: json!({ "seed": hx(&seed) }), keygen: json!({ "seed": hx(&seed) }), crate_sk: crate_sk(&pk, dk.to_vec()) }
        }
        0x03 => {
            let dz: [u8; 64] = bytes_of(&format!("{tag}/view/03/d||z"), 64).try_into().unwrap();
            let kp = mlkem1024::generate_key_pair(dz);
            let (ek, dk) = (kp.public_key().as_slice().to_vec(), kp.private_key().as_slice().to_vec());
            Keys { id, view_sk: json!({ "mlkem1024_dk": hx(&dk) }), keygen: json!({ "d||z": hx(&dz) }), crate_sk: crate_sk(&ek, dk), view_pk: ek }
        }
        _ => unreachable!(),
    }
}

/// An encapsulation to `k`: (ct, ss_kem, the randomness used).
fn encaps(k: &Keys, label: &str) -> (Vec<u8>, Vec<u8>, Value) {
    match k.id {
        0x01 => {
            let eseed: [u8; 64] = bytes_of(&format!("{label}/eseed"), 64).try_into().unwrap();
            let (mut ct, mut ss) = ([0u8; 1120], [0u8; 32]);
            libcrux_kem::XWing::encaps(&mut ct, &mut ss, k.view_pk[..].try_into().unwrap(), &eseed).unwrap();
            (ct.to_vec(), ss.to_vec(), json!({ "eseed": hx(&eseed) }))
        }
        0x03 => {
            let ek = mlkem1024::MlKem1024PublicKey::from(<[u8; 1568]>::try_from(&k.view_pk[..]).unwrap());
            let m = b32(&format!("{label}/m"));
            let (ct, ss) = mlkem1024::encapsulate(&ek, m);
            (ct.as_slice().to_vec(), ss.to_vec(), json!({ "m": hx(&m) }))
        }
        _ => unreachable!(),
    }
}

/// The note every vector seals: ERC-5564's ETH token metadata (the 0xEe...Ee token
/// address and an amount of 1 ether), here encrypted.
fn note() -> Vec<u8> {
    let mut v = vec![0xee; 20];
    let mut amount = [0u8; 32];
    amount[24..].copy_from_slice(&1_000_000_000_000_000_000u64.to_be_bytes());
    v.extend_from_slice(&amount);
    v
}

struct Announcement {
    stealth: [u8; 20],
    eph: Vec<u8>,
    meta: Vec<u8>,
}

/// Section 3 and 6 for one suite: every intermediate value and the announcement.
fn derivation(k: &Keys, spend_sk: &Scalar, label: &str) -> (Value, Announcement, Scalar) {
    let (ct, ss_kem, randomness) = encaps(k, label);
    let ss = bind(k.id, &digest(&k.view_pk), &ct, &ss_kem);
    let base = tweak_base(&ss);
    let h = tweak_from_base(&base).expect("H(ss) in range for these labels");
    let tag = <Kdf as Derive<_, _>>::tag(&ss);
    let nk = note_key(&ss);
    let spend_pk = ProjectivePoint::GENERATOR * spend_sk;
    let stealth_pk = spend_pk + ProjectivePoint::GENERATOR * h;
    let stealth = address_of(&stealth_pk);
    let stealth_sk = spend_sk + h;
    assert_eq!(address_of(&(ProjectivePoint::GENERATOR * stealth_sk)), stealth);
    let mut ad = vec![k.id];
    ad.extend_from_slice(&ct);
    ad.push(tag);
    ad.extend_from_slice(&stealth);
    let sealed = ChaCha20Poly1305::new(&nk.into()).encrypt(&[0u8; 12].into(), Payload { msg: &note(), aad: &ad }).unwrap();
    let eph = [vec![k.id], ct.clone()].concat();
    let meta = [vec![tag], sealed.clone()].concat();
    let v = json!({
        "suite_id": format!("0x{:02x}", k.id),
        "suite": by_id(k.id).unwrap().name(),
        "receiver": { "view_pk": hx(&k.view_pk), "view_sk": k.view_sk, "keygen_inputs": k.keygen,
                      "spending_sk": hx(&spend_sk.to_bytes()), "spending_pk": hx(&compressed(&spend_pk)) },
        "encapsulation": { "randomness": randomness, "ct": hx(&ct), "ss_kem": hx(&ss_kem) },
        "derivation": {
            "sha3_256_view_pk": hx(&digest(&k.view_pk)),
            "ss": hx(&ss),
            "base": hx(&base),
            "H": hx(&h.to_bytes()),
            "view_tag": format!("{tag:02x}"),
            "note_key": hx(&nk),
            "stealth_pk": hx(&compressed(&stealth_pk)),
            "stealth_address": hx(&stealth),
            "stealth_sk": hx(&stealth_sk.to_bytes()),
        },
        "wire": {
            "schemeId": format!("0x{SCHEME_ID:x}"),
            "stealthAddress": hx(&stealth),
            "ephemeralPubKey": hx(&eph),
            "metadata": hx(&meta),
            "note": hx(&note()),
            "ad": hx(&ad),
            "sealed_note": hx(&sealed),
        },
        "stealthAddress_by_spending_scheme": {
            "0x01": hx(&stealth),
            "0x02": hx(&frame_account_address(&stealth)),
            "about": "Under 0x02 only stealthAddress changes: ad still binds address(stealth_pk), so ephemeralPubKey, metadata and sealed_note are as in wire.",
        },
    });
    (v, Announcement { stealth, eph, meta }, stealth_sk)
}

/// A receiver holding viewing keys `ks` and listing the spending schemes `spends`,
/// each with its key.
fn receiver(spends: &[(u8, Scalar)], ks: &[&Keys]) -> Wallet {
    let keys = ks.iter().map(|k| SuiteKeys { id: k.id, pk: k.view_pk.clone(), sk: k.crate_sk.clone() }).collect();
    Wallet {
        receiver: Some(Receiver { spends: spends.to_vec(), spend_advertised: spends.iter().map(|x| x.0).collect(), keys, advertised: ks.iter().map(|k| k.id).collect() }),
        ..Default::default()
    }
}

fn outcome(w: &Wallet, a: &Announcement) -> Value {
    match w.scan(&a.stealth, &a.eph, &a.meta) {
        None => json!({ "result": "skip" }),
        Some(p) => json!({ "result": "report", "spending_scheme": format!("0x{:02x}", p.spend),
                           "note": match p.note { Note::Opened(_) => "opened", Note::Invalid => "invalid", Note::Absent => "absent" },
                           "stealth_sk": hx(&p.stealth_sk.to_bytes()) }),
    }
}

fn ids(v: &[u8]) -> Vec<String> {
    v.iter().map(|id| format!("0x{id:02x}")).collect()
}

fn ann_json(a: &Announcement) -> Value {
    json!({ "stealthAddress": hx(&a.stealth), "ephemeralPubKey": hx(&a.eph), "metadata": hx(&a.meta) })
}

fn main() {
    let commit = String::from_utf8(std::process::Command::new("git").args(["rev-parse", "HEAD"]).output().unwrap().stdout).unwrap().trim().to_string();
    let dirty = !std::process::Command::new("git").args(["status", "--porcelain", "--untracked-files=no"]).output().unwrap().stdout.is_empty();
    let header = |what: &str| {
        json!({ "erc": "erc/erc-agile-kem-suites.md", "what": what, "generated_by": "cd wallet && cargo run --release --bin vectors",
                "commit": commit, "worktree_dirty": dirty, "label_prefix": String::from_utf8_lossy(PREFIX),
                "note": "Every key and every random value is derived from a public label: test values only." })
    };
    let dir = record::repo_root().join("erc/assets/vectors");
    std::fs::create_dir_all(&dir).unwrap();
    let write = |name: &str, v: Value| std::fs::write(dir.join(name), serde_json::to_string_pretty(&v).unwrap() + "\n").unwrap();

    // ---- Section 3 and 6: one receiver, every suite.
    let spend_sk = scalar("receiver/spending_sk");
    let k1 = keys(0x01, "receiver");
    let k3 = keys(0x03, "receiver");
    let mut rows = vec![];
    let mut anns = vec![];
    for k in [&k1, &k3] {
        let (v, a, ssk) = derivation(k, &spend_sk, &format!("payment/{:02x}", k.id));
        // The crate, scanning the announcement, finds it, opens the note and derives the
        // key, at the address of either spending scheme.
        let w = receiver(&[(SPEND_EOA, spend_sk), (SPEND_ACCOUNT, spend_sk)], &[k]);
        for (scheme, stealth) in [(SPEND_EOA, a.stealth), (SPEND_ACCOUNT, frame_account_address(&a.stealth))] {
            let p = w.scan(&stealth, &a.eph, &a.meta).expect("the crate finds its own vector");
            assert_eq!((p.spend, p.stealth_sk, p.note.bytes().to_vec()), (scheme, ssk, note()));
        }
        rows.push(v);
        anns.push(a);
    }
    let initcode = frame_account_initcode(&[0u8; 20]);
    let prefix = &initcode[..initcode.len() - 32];
    write("derivations.json", json!({
        "header": header("Section 3 derivations and section 6 wire mapping, one receiver, one payment per suite, with the one-time address of each spending scheme of section 2.3"),
        "spending_scheme_0x02": {
            "ACCOUNT_FACTORY": hx(&FRAME_FACTORY),
            "ACCOUNT_INITCODE_PREFIX": hx(prefix),
            "about": "The repository devnode's values (wallet/contracts/Create2Factory.yul in genesis, and the init code of wallet/contracts/FrameAccountProxy.yul): the ERC fixes them per chain at filing. account = keccak256(0xff || ACCOUNT_FACTORY || 32 zero bytes || keccak256(ACCOUNT_INITCODE_PREFIX || 12 zero bytes || address(stealth_pk)))[12..32].",
        },
        "vectors": rows }));

    // ---- Section 3: the range check.
    let n = hex::decode("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141").unwrap();
    let plus = |d: i8| {
        let mut v: [u8; 32] = n.clone().try_into().unwrap();
        if d < 0 { v[31] -= 1 } else { v[31] += d as u8 }
        v
    };
    let mut one = [0u8; 32];
    one[31] = 1;
    let cases = [("0", [0u8; 32]), ("1", one), ("n - 1", plus(-1)), ("n", plus(0)), ("n + 1", plus(1)), ("2^256 - 1", [0xff; 32])];
    let rc: Vec<Value> = cases
        .iter()
        .map(|(name, base)| json!({ "base_value": name, "base": hx(base), "H": tweak_from_base(base).map(|s| hx(&s.to_bytes())).unwrap_or_else(|| "fail".into()) }))
        .collect();
    write("range_check.json", json!({ "header": header("Section 3: H(ss) from base, 0 < u256be(base) < n or fail, never reduced"), "cases": rc,
        "about": "An announcement whose H(ss) fails cannot be produced without a SHA3-256 preimage, so section 7.1's range-check row is vectored here, at the function." }));

    // ---- Section 4: the meta-address.
    let spend_pk = compressed(&(ProjectivePoint::GENERATOR * spend_sk));
    let entry = |id: u8, pk: &[u8]| [vec![id], (pk.len() as u16).to_be_bytes().to_vec(), pk.to_vec()].concat();
    let meta = |spend: &[u8], es: &[Vec<u8>]| [vec![0x01], spend.to_vec(), vec![es.len() as u8], es.concat()].concat();
    // Version 2: spending entries `spend_id || u16be(len) || spend_pk`, then the KEM entries.
    let meta2 = |spends: &[Vec<u8>], es: &[Vec<u8>]| [vec![0x02, spends.len() as u8], spends.concat(), vec![es.len() as u8], es.concat()].concat();
    let spend_sk2 = scalar("receiver/spending_sk/0x02");
    let spend_pk2 = compressed(&(ProjectivePoint::GENERATOR * spend_sk2));
    let decode_json = |b: &[u8]| match MetaAddress::decode(b) {
        Ok(d) => json!({ "ok": true,
                          "spending_schemes": d.meta.spends.iter().map(|(id, k)| json!({ "spend_id": format!("0x{id:02x}"), "spend_pk": hx(&compressed(k)) })).collect::<Vec<_>>(),
                          "skipped_unknown_spending_schemes": ids(&d.skipped_spends),
                          "suites": d.meta.suites.iter().map(|(id, _)| format!("0x{id:02x}")).collect::<Vec<_>>(),
                          "skipped_unknown": ids(&d.skipped) }),
        Err(e) => json!({ "ok": false, "error": format!("{e:?}") }),
    };
    let unknown = entry(0x7e, b"a suite this decoder does not know");
    let mut bad_spend = spend_pk.clone();
    bad_spend[0] = 0x04;
    let mut off_curve = spend_pk.clone();
    off_curve[1..].copy_from_slice(&[0xff; 32]);
    let valid12 = meta(&spend_pk, &[entry(0x01, &k1.view_pk), entry(0x03, &k3.view_pk)]);
    let x_then_f = [entry(0x01, &k1.view_pk), entry(0x03, &k3.view_pk)];
    // An entry listing the ERC's candidate under the id held for it, with a key of the
    // candidate's length, then X-Wing: a decoder without the candidate skips it.
    let candidate = entry(0x02, &vec![0u8; 10_804]);
    let v2_21 = meta2(&[entry(0x02, &spend_pk), entry(0x01, &spend_pk)], &x_then_f);
    let unknown_spend = entry(0x7e, b"a spending scheme this decoder does not know");
    let mcases: Vec<(&str, Vec<u8>)> = vec![
        ("X-Wing then ML-KEM-1024", valid12.clone()),
        ("ML-KEM-1024 then X-Wing", meta(&spend_pk, &[entry(0x03, &k3.view_pk), entry(0x01, &k1.view_pk)])),
        ("an unknown suite, skipped, then X-Wing", meta(&spend_pk, &[unknown.clone(), entry(0x01, &k1.view_pk)])),
        ("the candidate's held suite 0x02, unknown, skipped, then X-Wing", meta(&spend_pk, &[candidate.clone(), entry(0x01, &k1.view_pk)])),
        ("the candidate's held suite 0x02 alone (decodes with no known suite; a sender must not pay)", meta(&spend_pk, &[candidate.clone()])),
        ("version 2: spending schemes 0x02 then 0x01, one key; X-Wing then ML-KEM-1024", v2_21.clone()),
        ("version 2: 0x01 and 0x02 with different keys; X-Wing", meta2(&[entry(0x01, &spend_pk), entry(0x02, &spend_pk2)], &[entry(0x01, &k1.view_pk)])),
        ("version 2: 0x01 alone (the same as version 1)", meta2(&[entry(0x01, &spend_pk)], &x_then_f)),
        ("version 2: an unknown spending scheme, skipped, then 0x02", meta2(&[unknown_spend.clone(), entry(0x02, &spend_pk)], &[entry(0x01, &k1.view_pk)])),
        ("version 2: only an unknown spending scheme (decodes; a sender must not pay)", meta2(&[unknown_spend.clone()], &[entry(0x01, &k1.view_pk)])),
        ("version 0x04 (unknown)", [vec![0x04], valid12[1..].to_vec()].concat()),
        ("a meta that is itself version 3 (the commitment to X-Wing then ML-KEM-1024)", commitment(&valid12).to_vec()),
        ("version 0x00", [vec![0x00], valid12[1..].to_vec()].concat()),
        ("version 2: spend_count 0", meta2(&[], &x_then_f)),
        ("version 2: duplicate spend_id 0x02", meta2(&[entry(0x02, &spend_pk), entry(0x02, &spend_pk)], &x_then_f)),
        ("version 2: reserved spend_id 0x00", meta2(&[entry(0x00, &spend_pk)], &x_then_f)),
        ("version 2: reserved spend_id 0xff", meta2(&[entry(0xff, &spend_pk)], &x_then_f)),
        ("version 2: 0x02's spend_pk one byte short", meta2(&[entry(0x02, &spend_pk[..32])], &x_then_f)),
        ("version 2: 0x01's spend_pk uncompressed (65 bytes)", meta2(&[entry(0x01, (ProjectivePoint::GENERATOR * spend_sk).to_affine().to_encoded_point(false).as_bytes())], &x_then_f)),
        ("version 2: 0x02's spend_pk with tag 0x04", meta2(&[entry(0x02, &bad_spend)], &x_then_f)),
        ("version 2: 0x02's spend_pk not on the curve", meta2(&[entry(0x02, &off_curve)], &x_then_f)),
        ("version 2: truncated spending entry", v2_21[..20].to_vec()),
        ("version 2: a trailing byte", [v2_21.clone(), vec![0x00]].concat()),
        ("version 2: reserved suite 0x00", meta2(&[entry(0x01, &spend_pk)], &[entry(0x00, b"k")])),
        ("a trailing byte", [valid12.clone(), vec![0x00]].concat()),
        ("spending key with tag 0x04", meta(&bad_spend, &[entry(0x01, &k1.view_pk)])),
        ("spending key not on the curve", meta(&off_curve, &[entry(0x01, &k1.view_pk)])),
        ("count 0", meta(&spend_pk, &[])),
        ("duplicate suite 0x01", meta(&spend_pk, &[entry(0x01, &k1.view_pk), entry(0x01, &k1.view_pk)])),
        ("reserved suite 0x00", meta(&spend_pk, &[entry(0x00, b"k")])),
        ("duplicate suite 0x02, unknown here", meta(&spend_pk, &[candidate.clone(), candidate.clone(), entry(0x01, &k1.view_pk)])),
        ("reserved suite 0xff", meta(&spend_pk, &[entry(0xff, b"k")])),
        ("X-Wing key one byte short", meta(&spend_pk, &[entry(0x01, &k1.view_pk[..1215])])),
        ("truncated entry", valid12[..100].to_vec()),
        ("empty (not registered)", vec![]),
    ];
    // Each meta that decodes also gives its version 3 commitment (section 4).
    let mrows: Vec<Value> = mcases
        .iter()
        .map(|(name, b)| {
            let c = MetaAddress::decode(b).ok().map(|_| hx(&commitment(b)));
            json!({ "case": name, "meta": hx(b), "decoded": decode_json(b), "commitment": c })
        })
        .collect();
    write("meta_address.json", json!({ "header": header("Section 4: meta-address encoding and decoding"), "cases": mrows }));

    // ---- Section 5: the sender's choice.
    let mut bad_ek = k3.view_pk.clone();
    bad_ek[0] = 0xff;
    bad_ek[1] |= 0x0f; // a coefficient >= q: fails FIPS 203's encapsulation key check
    let v2_only_unknown = meta2(&[unknown_spend.clone()], &[entry(0x01, &k1.view_pk)]);
    let v2_unknown_then_1 = meta2(&[unknown_spend.clone(), entry(0x01, &spend_pk)], &x_then_f);
    let choice_cases: Vec<(&str, Vec<u8>, Vec<u8>, Vec<u8>)> = vec![
        ("nothing denied", valid12.clone(), vec![], vec![]),
        ("0x01 denied", valid12.clone(), vec![0x01], vec![]),
        ("both denied", valid12.clone(), vec![0x01, 0x03], vec![]),
        ("ML-KEM-1024 key fails FIPS 203's check", meta(&spend_pk, &[entry(0x03, &bad_ek), entry(0x01, &k1.view_pk)]), vec![], vec![]),
        ("an unknown suite first", meta(&spend_pk, &[unknown.clone(), entry(0x03, &k3.view_pk)]), vec![], vec![]),
        ("the candidate's held id 0x02 first (unknown, skipped)", meta(&spend_pk, &[candidate.clone(), entry(0x01, &k1.view_pk)]), vec![], vec![]),
        ("only the candidate's held id 0x02", meta(&spend_pk, &[candidate.clone()]), vec![], vec![]),
        ("version 1, spending scheme 0x01 denied", valid12.clone(), vec![], vec![0x01]),
        ("version 2, 0x02 then 0x01, nothing denied", v2_21.clone(), vec![], vec![]),
        ("version 2, 0x02 then 0x01, spending scheme 0x02 denied", v2_21.clone(), vec![], vec![0x02]),
        ("version 2, 0x02 then 0x01, both spending schemes denied", v2_21.clone(), vec![], vec![0x01, 0x02]),
        ("version 2, 0x02 then 0x01, suite 0x01 denied", v2_21.clone(), vec![0x01], vec![]),
        ("version 2, an unknown spending scheme first", v2_unknown_then_1, vec![], vec![]),
        ("version 2, only an unknown spending scheme", v2_only_unknown, vec![], vec![]),
    ];
    let crows: Vec<Value> = choice_cases
        .iter()
        .map(|(name, b, deny, deny_spend)| {
            let w = Wallet { deny: deny.iter().copied().collect(), deny_spend: deny_spend.iter().copied().collect(), ..Default::default() };
            let chosen = MetaAddress::from_bytes(b).and_then(|m| {
                let (s, _) = w.choose(&m)?;
                let (sp, _) = w.choose_spend(&m)?;
                Some(json!({ "suite": format!("0x{:02x}", s.id()), "spending_scheme": format!("0x{sp:02x}") }))
            });
            json!({ "case": name, "meta": hx(b), "deny": ids(deny), "deny_spending_schemes": ids(deny_spend), "chosen": chosen.unwrap_or(Value::Null) })
        })
        .collect();
    write("sender_choice.json", json!({ "header": header("Section 5: the suite and the spending scheme a sender picks (null: it must not pay under SCHEME_ID)"), "cases": crows }));

    // ---- Section 4.1: version 3 commitments and a meta delivered off chain. A sender
    // reads the registered entries in order (the last is current) and receives one meta.
    let registrant: [u8; 20] = bytes_of("commitment/registrant", 20).try_into().unwrap();
    let f_then_x = meta(&spend_pk, &[entry(0x03, &k3.view_pk), entry(0x01, &k1.view_pk)]);
    let c12 = commitment(&valid12).to_vec();
    let c_new = commitment(&f_then_x).to_vec();
    let ccases: Vec<(&str, Vec<Vec<u8>>, Option<Vec<u8>>, bool)> = vec![
        ("a version 1 meta that matches the commitment", vec![c12.clone()], Some(valid12.clone()), false),
        ("the same, delivered in ERC-5564's text form", vec![c12.clone()], Some(valid12.clone()), true),
        ("a version 2 meta that matches the commitment", vec![commitment(&v2_21).to_vec()], Some(v2_21.clone()), false),
        ("no meta delivered", vec![c12.clone()], None, false),
        ("a meta that does not match (the same keys, ML-KEM-1024 first)", vec![c12.clone()], Some(f_then_x.clone()), false),
        ("a version 3 entry of 30 bytes", vec![c12[..30].to_vec()], Some(valid12.clone()), false),
        ("a version 3 entry of 32 bytes", vec![[c12.clone(), vec![0]].concat()], Some(valid12.clone()), false),
        ("a meta that is itself version 3, under the commitment to it", vec![commitment(&c12).to_vec()], Some(c12.clone()), false),
        ("a superseded commitment: the meta matches the old entry, not the current one", vec![c12.clone(), c_new.clone()], Some(valid12.clone()), false),
        ("the meta that matches the current entry, after the change", vec![c12.clone(), c_new.clone()], Some(f_then_x.clone()), false),
    ];
    let commit_rows: Vec<Value> = ccases
        .iter()
        .map(|(name, regs, delivered, text)| {
            let mut w = Wallet::default();
            for r in regs {
                w.update_entry(&registrant, r);
            }
            let current = match Entry::decode(regs.last().unwrap()) {
                Ok(Entry::Commitment(_)) => "commitment".to_string(),
                Ok(Entry::Meta(_)) => "meta".to_string(),
                Err(e) => format!("error: {e:?}"),
            };
            let delivery = delivered.as_ref().map(|m| format!("{:?}", w.deliver(&registrant, m)));
            let chosen = w.entry(&registrant).and_then(|m| {
                let (s, _) = w.choose(&m)?;
                let (sp, _) = w.choose_spend(&m)?;
                Some(json!({ "suite": format!("0x{:02x}", s.id()), "spending_scheme": format!("0x{sp:02x}") }))
            });
            let mut row = json!({ "case": name, "registered": regs.iter().map(|r| hx(r)).collect::<Vec<_>>(), "current_entry": current,
                                  "delivered": delivered.as_ref().map(|m| hx(m)), "delivery": delivery, "chosen": chosen.unwrap_or(Value::Null) });
            if *text {
                row["delivered_text"] = json!(to_st("eth", delivered.as_ref().unwrap()));
            }
            row
        })
        .collect();
    write("commitment.json", json!({
        "header": header("Sections 4 and 4.1: version 3 commitments, 0x03 || SHA3-256(\"pqsap/meta/v1\" || meta)[0..30], and a meta delivered off chain. `registered` lists the entries a sender read, in order, the last current; `delivery` is the sender's check of the delivered meta; `chosen` null: the sender must not pay under SCHEME_ID"),
        "label": "pqsap/meta/v1",
        "cases": commit_rows,
    }));

    // ---- Section 7.1: every row, for a receiver holding viewing keys for 0x01 only, and
    // listing spending schemes as each row says.
    let receivers: Vec<(&str, Vec<(u8, Scalar)>)> = vec![
        ("A", vec![(SPEND_EOA, spend_sk), (SPEND_ACCOUNT, spend_sk)]),
        ("B", vec![(SPEND_EOA, spend_sk)]),
        ("C", vec![(SPEND_EOA, spend_sk), (SPEND_ACCOUNT, spend_sk2)]),
    ];
    let wallet_of = |name: &str| receiver(&receivers.iter().find(|r| r.0 == name).unwrap().1, &[&k1]);
    let a = &anns[0]; // the 0x01 payment
    let mk = |stealth: [u8; 20], eph: Vec<u8>, meta: Vec<u8>| Announcement { stealth, eph, meta };
    let mut ct_short = a.eph.clone();
    ct_short.pop();
    let mut tag_flip = a.meta.clone();
    tag_flip[0] ^= 1;
    let mut other_addr = a.stealth;
    other_addr[0] ^= 1;
    let mut bad_note = a.meta.clone();
    *bad_note.last_mut().unwrap() ^= 1;
    let unknown_eph = [vec![0x7e], a.eph[1..].to_vec()].concat();
    let candidate_eph = [vec![0x02], a.eph[1..].to_vec()].concat();
    let account = frame_account_address(&a.stealth);
    // A payment under 0x02 to receiver C's own 0x02 key: same encapsulation as the
    // 0x01 payment, so the same H(ss), but another stealth key, and a note bound to it.
    let (_, a_c, _) = derivation(&k1, &spend_sk2, "payment/01");
    let account_c = frame_account_address(&a_c.stealth);
    let srows: Vec<(&str, &str, Option<Announcement>, &str)> = vec![
        ("ephemeralPubKey empty", "A", Some(mk(a.stealth, vec![], a.meta.clone())), ""),
        ("metadata empty", "A", Some(mk(a.stealth, a.eph.clone(), vec![])), ""),
        ("suite_id unknown", "A", Some(mk(a.stealth, unknown_eph, a.meta.clone())), ""),
        ("suite_id 0x02, held for the candidate and unknown here", "A", Some(mk(a.stealth, candidate_eph, a.meta.clone())), ""),
        ("no key held for the suite (0x03)", "A", Some(mk(anns[1].stealth, anns[1].eph.clone(), anns[1].meta.clone())), ""),
        ("len(ct) not the suite's length", "A", Some(mk(a.stealth, ct_short, a.meta.clone())), ""),
        ("view tag mismatch", "A", Some(mk(a.stealth, a.eph.clone(), tag_flip)), ""),
        ("H(ss) fails its range check", "A", None, "not reachable from an announcement without a SHA3-256 preimage; see range_check.json"),
        ("derived address differs from stealthAddress", "A", Some(mk(other_addr, a.eph.clone(), a.meta.clone())), ""),
        ("address matches, sealed_note fails to open", "A", Some(mk(a.stealth, a.eph.clone(), bad_note)), ""),
        ("address matches, sealed_note opens (control)", "A", Some(mk(a.stealth, a.eph.clone(), a.meta.clone())), ""),
        ("address matches, no sealed_note", "A", Some(mk(a.stealth, a.eph.clone(), a.meta[..1].to_vec())), ""),
        ("spending scheme 0x02: the account address matches", "A", Some(mk(account, a.eph.clone(), a.meta.clone())), ""),
        ("spending scheme 0x02's address, to a receiver listing 0x01 only", "B", Some(mk(account, a.eph.clone(), a.meta.clone())), ""),
        ("spending scheme 0x01's address, to a receiver listing 0x01 only (control)", "B", Some(mk(a.stealth, a.eph.clone(), a.meta.clone())), ""),
        ("spending scheme 0x02 with its own spending key", "C", Some(mk(account_c, a_c.eph.clone(), a_c.meta.clone())), ""),
        ("spending scheme 0x02's address from 0x01's key, to a receiver whose 0x02 key differs", "C", Some(mk(account, a.eph.clone(), a.meta.clone())), ""),
        ("meta version unknown, trailing bytes, invalid spending_pk, duplicate or reserved suite_id or spend_id, wrong key length", "A", None, "decoding errors: see meta_address.json"),
        ("ML-KEM encapsulation key fails FIPS 203's check", "A", None, "the sender does not use the entry: see sender_choice.json"),
    ];
    let srows: Vec<Value> = srows
        .iter()
        .map(|(row, who, ann, see)| match ann {
            Some(an) => json!({ "row": row, "receiver": who, "announcement": ann_json(an), "expected": outcome(&wallet_of(who), an) }),
            None => json!({ "row": row, "see": see }),
        })
        .collect();
    let receivers_json: serde_json::Map<String, Value> = receivers
        .iter()
        .map(|(name, sp)| (name.to_string(), json!({ "suites": ["0x01"],
            "spending_schemes": sp.iter().map(|(id, k)| json!({ "spend_id": format!("0x{id:02x}"), "spending_sk": hx(&k.to_bytes()) })).collect::<Vec<_>>() })))
        .collect();
    write("scan_rows.json", json!({ "header": header("Section 7.1: every row, scanned by a receiver holding viewing keys for 0x01 (in derivations.json) and listing the spending schemes given for it"),
        "receivers": receivers_json, "rows": srows }));

    // A digest of every file, for the README.
    let mut sums = vec![];
    let mut names: Vec<_> = std::fs::read_dir(&dir).unwrap().filter_map(|e| e.ok()).map(|e| e.file_name().into_string().unwrap()).filter(|n| n.ends_with(".json")).collect();
    names.sort();
    for n in names {
        sums.push(format!("{}  {n}", hx(&Sha3_256::digest(std::fs::read(dir.join(&n)).unwrap()))));
    }
    println!("{}", sums.join("\n"));
}
