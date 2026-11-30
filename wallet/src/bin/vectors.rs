//! Conformance vectors for erc/erc-agile-kem-suites.md, from this crate (its
//! reference implementation): the derivations of section 3 for every suite, the
//! range check, the meta-address encoding of section 4, the sender's choice of
//! section 5, the wire mapping of section 6, and every row of section 7.1.
//! Writes erc/assets/vectors/*.json.
//!
//! Usage (from wallet/): cargo run --release --bin vectors
//!
//! Every input comes from a public label, SHAKE256("erc-agile-kem-suites/vectors/v1/"
//! || label): the keys here are test values only. Keys and randomness are given in
//! each KEM's own format (the X-Wing draft's 32-byte seed and 64-byte eseed, FIPS 203's
//! d || z and m, and for FrodoKEM-640-AES the bytes it draws, in liboqs's order), so
//! other implementations can check them.

use chacha20poly1305::aead::{Aead as _, KeyInit, Payload};
use chacha20poly1305::ChaCha20Poly1305;
use k256::elliptic_curve::sec1::ToEncodedPoint;
use k256::elliptic_curve::PrimeField;
use k256::{ProjectivePoint, Scalar};
use libcrux_ml_kem::{mlkem1024, mlkem768};
use libcrux_traits::kem::arrayref::Kem as _;
use pqsap_wallet::kem::{bind, digest, Combiner};
use pqsap_wallet::sap::Derive;
use pqsap_wallet::spend::{address_of, note_key, tweak_base, tweak_from_base, Kdf};
use pqsap_wallet::suite::Note;
use pqsap_wallet::suites::{by_id, mlkem768_frodo640::Comb};
use pqsap_wallet::wallet::{MetaAddress, Receiver, SuiteKeys, Wallet, SCHEME_ID};
use pqsap_wallet::{oqs, record};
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

/// How many bytes FrodoKEM-640-AES draws for an operation, through liboqs.
fn frodo_draws(f: impl FnOnce()) -> usize {
    oqs::with_fixed_bytes(&[0u8; 4096], f).1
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
        0x02 => {
            let dz: [u8; 64] = bytes_of(&format!("{tag}/view/02/mlkem/d||z"), 64).try_into().unwrap();
            let kp = mlkem768::generate_key_pair(dz);
            let (ek, dk) = (kp.public_key().as_slice().to_vec(), kp.private_key().as_slice().to_vec());
            let n = frodo_draws(|| {
                oqs::frodo640().keypair();
            });
            let r = bytes_of(&format!("{tag}/view/02/frodo/keygen"), n);
            let ((pkf, skf), used) = oqs::with_fixed_bytes(&r, || oqs::frodo640().keypair());
            assert_eq!(used, n);
            let view_pk = [(ek.len() as u32).to_be_bytes().to_vec(), ek.clone(), pkf.clone()].concat();
            let inner = [(dk.len() as u32).to_be_bytes().to_vec(), dk.clone(), skf.clone()].concat();
            Keys {
                id,
                view_sk: json!({ "mlkem768_dk": hx(&dk), "frodo640_sk": hx(&skf) }),
                keygen: json!({ "mlkem768_d||z": hx(&dz), "frodo640_randombytes": hx(&r) }),
                crate_sk: crate_sk(&view_pk, inner),
                view_pk,
            }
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
        0x02 => {
            let ek = mlkem768::MlKem768PublicKey::from(<[u8; 1184]>::try_from(&k.view_pk[4..1188]).unwrap());
            let pkf = k.view_pk[1188..].to_vec();
            let m = b32(&format!("{label}/mlkem/m"));
            let (ctm, ssm) = mlkem768::encapsulate(&ek, m);
            let n = frodo_draws(|| {
                oqs::frodo640().encaps(&pkf);
            });
            let r = bytes_of(&format!("{label}/frodo/encaps"), n);
            let ((ssf, ctf), used) = oqs::with_fixed_bytes(&r, || oqs::frodo640().encaps(&pkf));
            assert_eq!(used, n);
            let (ctm, ctf) = (ctm.as_slice().to_vec(), ctf);
            let ss = <Comb as Combiner<_, _>>::combine(&ssm, &ssf, &ctm, &ctf);
            (
                [ctm.clone(), ctf.clone()].concat(),
                ss.to_vec(),
                json!({ "mlkem768_m": hx(&m), "frodo640_randombytes": hx(&r), "ss_mlkem768": hx(&ssm), "ss_frodo640": hx(&ssf) }),
            )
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
    });
    (v, Announcement { stealth, eph, meta }, stealth_sk)
}

fn receiver(spend_sk: Scalar, ks: &[&Keys]) -> Wallet {
    let keys = ks.iter().map(|k| SuiteKeys { id: k.id, pk: k.view_pk.clone(), sk: k.crate_sk.clone() }).collect();
    Wallet { receiver: Some(Receiver { spend_sk, keys, advertised: ks.iter().map(|k| k.id).collect() }), ..Default::default() }
}

fn outcome(w: &Wallet, a: &Announcement) -> Value {
    match w.scan(&a.stealth, &a.eph, &a.meta) {
        None => json!({ "result": "skip" }),
        Some(p) => json!({ "result": "report", "note": match p.note { Note::Opened(_) => "opened", Note::Invalid => "invalid", Note::Absent => "absent" },
                           "stealth_sk": hx(&p.stealth_sk.to_bytes()) }),
    }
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
    let k2 = keys(0x02, "receiver");
    let k3 = keys(0x03, "receiver");
    let mut rows = vec![];
    let mut anns = vec![];
    for k in [&k1, &k2, &k3] {
        let (v, a, ssk) = derivation(k, &spend_sk, &format!("payment/{:02x}", k.id));
        // The crate, scanning the announcement, finds it, opens the note and derives the key.
        let w = receiver(spend_sk, &[k]);
        let p = w.scan(&a.stealth, &a.eph, &a.meta).expect("the crate finds its own vector");
        assert_eq!((p.stealth_sk, p.note.bytes().to_vec()), (ssk, note()));
        rows.push(v);
        anns.push(a);
    }
    write("derivations.json", json!({ "header": header("Section 3 derivations and section 6 wire mapping, one receiver, one payment per suite"), "vectors": rows }));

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
    let decode_json = |b: &[u8]| match MetaAddress::decode(b) {
        Ok(d) => json!({ "ok": true, "suites": d.meta.suites.iter().map(|(id, _)| format!("0x{id:02x}")).collect::<Vec<_>>(),
                          "skipped_unknown": d.skipped.iter().map(|id| format!("0x{id:02x}")).collect::<Vec<_>>() }),
        Err(e) => json!({ "ok": false, "error": format!("{e:?}") }),
    };
    let unknown = entry(0x7e, b"a suite this decoder does not know");
    let mut bad_spend = spend_pk.clone();
    bad_spend[0] = 0x04;
    let mut off_curve = spend_pk.clone();
    off_curve[1..].copy_from_slice(&[0xff; 32]);
    let valid12 = meta(&spend_pk, &[entry(0x01, &k1.view_pk), entry(0x02, &k2.view_pk)]);
    let mcases: Vec<(&str, Vec<u8>)> = vec![
        ("X-Wing then ML-KEM-768 + FrodoKEM-640", valid12.clone()),
        ("ML-KEM-1024 then X-Wing", meta(&spend_pk, &[entry(0x03, &k3.view_pk), entry(0x01, &k1.view_pk)])),
        ("an unknown suite, skipped, then X-Wing", meta(&spend_pk, &[unknown.clone(), entry(0x01, &k1.view_pk)])),
        ("version 0x02", [vec![0x02], valid12[1..].to_vec()].concat()),
        ("a trailing byte", [valid12.clone(), vec![0x00]].concat()),
        ("spending key with tag 0x04", meta(&bad_spend, &[entry(0x01, &k1.view_pk)])),
        ("spending key not on the curve", meta(&off_curve, &[entry(0x01, &k1.view_pk)])),
        ("count 0", meta(&spend_pk, &[])),
        ("duplicate suite 0x01", meta(&spend_pk, &[entry(0x01, &k1.view_pk), entry(0x01, &k1.view_pk)])),
        ("reserved suite 0x00", meta(&spend_pk, &[entry(0x00, b"k")])),
        ("reserved suite 0xff", meta(&spend_pk, &[entry(0xff, b"k")])),
        ("X-Wing key one byte short", meta(&spend_pk, &[entry(0x01, &k1.view_pk[..1215])])),
        ("truncated entry", valid12[..100].to_vec()),
        ("empty (not registered)", vec![]),
    ];
    let mrows: Vec<Value> = mcases.iter().map(|(name, b)| json!({ "case": name, "meta": hx(b), "decoded": decode_json(b) })).collect();
    write("meta_address.json", json!({ "header": header("Section 4: meta-address encoding and decoding"), "cases": mrows }));

    // ---- Section 5: the sender's choice.
    let mut bad_ek = k3.view_pk.clone();
    bad_ek[0] = 0xff;
    bad_ek[1] |= 0x0f; // a coefficient >= q: fails FIPS 203's encapsulation key check
    let choice_cases: Vec<(&str, Vec<u8>, Vec<u8>)> = vec![
        ("nothing denied", valid12.clone(), vec![]),
        ("0x01 denied", valid12.clone(), vec![0x01]),
        ("both denied", valid12.clone(), vec![0x01, 0x02]),
        ("ML-KEM-1024 key fails FIPS 203's check", meta(&spend_pk, &[entry(0x03, &bad_ek), entry(0x01, &k1.view_pk)]), vec![]),
        ("an unknown suite first", meta(&spend_pk, &[unknown.clone(), entry(0x02, &k2.view_pk)]), vec![]),
    ];
    let crows: Vec<Value> = choice_cases
        .iter()
        .map(|(name, b, deny)| {
            let w = Wallet { deny: deny.iter().copied().collect(), ..Default::default() };
            let chosen = MetaAddress::from_bytes(b).and_then(|m| w.choose(&m).map(|(s, _)| format!("0x{:02x}", s.id())));
            json!({ "case": name, "meta": hx(b), "deny": deny.iter().map(|d| format!("0x{d:02x}")).collect::<Vec<_>>(),
                    "chosen": chosen.map(Value::from).unwrap_or(Value::Null) })
        })
        .collect();
    write("sender_choice.json", json!({ "header": header("Section 5: the suite a sender picks (null: it must not pay under SCHEME_ID)"), "cases": crows }));

    // ---- Section 7.1: every row, for a receiver holding keys for 0x01 and 0x02 only.
    let w = receiver(spend_sk, &[&k1, &k2]);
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
    let srows: Vec<(&str, Option<Announcement>, &str)> = vec![
        ("ephemeralPubKey empty", Some(mk(a.stealth, vec![], a.meta.clone())), ""),
        ("metadata empty", Some(mk(a.stealth, a.eph.clone(), vec![])), ""),
        ("suite_id unknown", Some(mk(a.stealth, unknown_eph, a.meta.clone())), ""),
        ("no key held for the suite (0x03)", Some(mk(anns[2].stealth, anns[2].eph.clone(), anns[2].meta.clone())), ""),
        ("len(ct) not the suite's length", Some(mk(a.stealth, ct_short, a.meta.clone())), ""),
        ("view tag mismatch", Some(mk(a.stealth, a.eph.clone(), tag_flip)), ""),
        ("H(ss) fails its range check", None, "not reachable from an announcement without a SHA3-256 preimage; see range_check.json"),
        ("derived address differs from stealthAddress", Some(mk(other_addr, a.eph.clone(), a.meta.clone())), ""),
        ("address matches, sealed_note fails to open", Some(mk(a.stealth, a.eph.clone(), bad_note)), ""),
        ("address matches, sealed_note opens (control)", Some(mk(a.stealth, a.eph.clone(), a.meta.clone())), ""),
        ("address matches, no sealed_note", Some(mk(a.stealth, a.eph.clone(), a.meta[..1].to_vec())), ""),
        ("meta version unknown, trailing bytes, invalid spending_pk, duplicate or reserved suite_id, wrong view_pk length", None, "decoding errors: see meta_address.json"),
        ("ML-KEM encapsulation key fails FIPS 203's check", None, "the sender does not use the entry: see sender_choice.json"),
    ];
    let srows: Vec<Value> = srows
        .iter()
        .map(|(row, ann, see)| match ann {
            Some(an) => json!({ "row": row, "announcement": ann_json(an), "expected": outcome(&w, an) }),
            None => json!({ "row": row, "see": see }),
        })
        .collect();
    write("scan_rows.json", json!({ "header": header("Section 7.1: every row, scanned by a receiver holding keys for 0x01 and 0x02 (its keys are in derivations.json)"),
        "receiver": { "spending_sk": hx(&spend_sk.to_bytes()), "suites": ["0x01", "0x02"] }, "rows": srows }));

    // A digest of every file, for the README.
    let mut sums = vec![];
    let mut names: Vec<_> = std::fs::read_dir(&dir).unwrap().filter_map(|e| e.ok()).map(|e| e.file_name().into_string().unwrap()).filter(|n| n.ends_with(".json")).collect();
    names.sort();
    for n in names {
        sums.push(format!("{}  {n}", hx(&Sha3_256::digest(std::fs::read(dir.join(&n)).unwrap()))));
    }
    println!("{}", sums.join("\n"));
}
