//! The check against erc/assets/delivery-vectors/: every file's SHA3-256 against the README's
//! table, then every value this crate computes from the files' inputs against the files'
//! outputs. The pointer's KEM in the vectors is the simulation's stand-in, a Diffie-Hellman KEM
//! over X25519 with no suite id; the body it seals is the draft's, and it is the body, the view
//! tag and the sealing that are checked here against [`crate::pointer::seal_raw`], the function
//! the suite pointers use.

use crate::pointer::{pointer_tag, seal_raw};
use crate::scheme::*;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

pub const FILES: [&str; 7] =
    ["padding.json", "shuffle.json", "select.json", "wrap-and-split.json", "derive-and-blind.json", "pointer.json", "commitment.json"];

pub fn dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../erc/assets/delivery-vectors")
}

/// One check: what, whether it passed, and the number of values compared.
#[derive(Debug)]
pub struct Check {
    pub what: String,
    pub pass: bool,
    pub compared: usize,
}

struct Acc {
    checks: Vec<Check>,
}

impl Acc {
    fn add(&mut self, what: &str, results: Vec<bool>) {
        let pass = !results.is_empty() && results.iter().all(|x| *x);
        self.checks.push(Check { what: what.into(), pass, compared: results.len() });
    }
}

fn hx(v: &Value) -> Vec<u8> {
    hex::decode(v.as_str().expect("hex string")).expect("hex")
}

fn h32(v: &Value) -> [u8; 32] {
    hx(v).try_into().expect("32 bytes")
}

fn load(name: &str) -> (Vec<u8>, Value) {
    let raw = std::fs::read(dir().join(name)).unwrap_or_else(|_| panic!("missing {name}"));
    let v = serde_json::from_slice(&raw).unwrap();
    (raw, v)
}

/// The stand-in KEM of delivery/sim.py: `ct = X25519(e, 9)`,
/// `ss = H("stand-in/dhkem" || X25519(e, pk) || ct || pk)`.
pub fn stand_in_encaps(pk: &[u8; 32], e: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
    use x25519_dalek::{x25519, X25519_BASEPOINT_BYTES};
    let ct = x25519(*e, X25519_BASEPOINT_BYTES);
    (ct, h(&[b"stand-in/dhkem", &x25519(*e, *pk), &ct, pk]))
}

pub fn stand_in_decaps(sk: &[u8; 32], pk: &[u8; 32], ct: &[u8; 32]) -> [u8; 32] {
    h(&[b"stand-in/dhkem", &x25519_dalek::x25519(*sk, *ct), ct, pk])
}

/// Runs every check. Panics only if a file is missing or malformed.
pub fn run() -> Vec<Check> {
    let mut acc = Acc { checks: vec![] };

    // The README's table of digests.
    let readme = std::fs::read_to_string(dir().join("README.md")).expect("README.md");
    let listed: Vec<(String, String)> = readme
        .lines()
        .filter_map(|l| {
            let cells: Vec<&str> = l.split('|').map(|c| c.trim().trim_matches('`')).collect();
            (cells.len() >= 4 && cells[1].ends_with(".json")).then(|| (cells[1].to_string(), cells[3].to_string()))
        })
        .collect();
    let mut r = vec![listed.len() == FILES.len()];
    for f in FILES {
        let (raw, _) = load(f);
        r.push(listed.iter().any(|(n, d)| n == f && *d == hex::encode(h(&[&raw]))));
    }
    acc.add("README: every file's SHA3-256 as listed", r);

    // Section 3, step 1.
    let (_, v) = load("padding.json");
    let mut r = vec![v["pad"].as_u64() == Some(PAD as u64)];
    for c in v["cases"].as_array().unwrap() {
        let m = hx(&c["c"]);
        let p = pad(&m);
        r.push(p.len() as u64 == c["padded_length"].as_u64().unwrap());
        r.push(p[m.len()..] == hx(&c["padded_tail"])[..]);
        r.push(unpad(&p).as_deref() == Some(&m[..]));
    }
    acc.add("padding: lengths, tails, unpadding", r);

    // Section 4: the shuffle.
    let (_, v) = load("shuffle.json");
    let mut r = vec![];
    for c in v["cases"].as_array().unwrap() {
        let count = c["count"].as_u64().unwrap();
        let seed = h32(&c["seed"]);
        let perm: Vec<u64> = (0..count).map(|i| compute_shuffled_index(i, count, &seed)).collect();
        let first: Vec<u64> = c["first_indices"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
        r.push(perm[..first.len()] == first[..]);
        let enc: Vec<u8> = perm.iter().flat_map(|x| (*x as u32).to_be_bytes()).collect();
        r.push(h(&[&enc]) == h32(&c["permutation_sha3_256_of_u32be"]));
    }
    acc.add("shuffle: compute_shuffled_index, first indices and whole permutations", r);

    // Section 4: Select.
    let (_, v) = load("select.json");
    let epoch = v["epoch"].as_u64().unwrap();
    let active: Vec<u64> = v["active_set"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
    let seed = h32(&v["seed"]);
    let mut r = vec![select_seed(&seed, epoch) == h32(&v["sel"])];
    for c in v["cases"].as_array().unwrap() {
        let n = c["n"].as_u64().unwrap() as u8;
        let want: Vec<u64> = c["servers"].as_array().unwrap().iter().map(|x| x.as_u64().unwrap()).collect();
        r.push(select(&seed, epoch, n, &active) == Some(want));
    }
    acc.add("select: sel and the servers for n = 5, 9, 32", r);

    // Section 3: the wrap, the key split, the fragments and the shares.
    let (_, split_v) = load("wrap-and-split.json");
    let mut r = vec![];
    for c in split_v["cases"].as_array().unwrap() {
        let (t, n) = (c["t"].as_u64().unwrap() as u8, c["n"].as_u64().unwrap() as u8);
        let m = hx(&c["C"]);
        r.push(pad(&m) == hx(&c["padded"]));
        let (key, nonce): ([u8; 32], [u8; 12]) = (h32(&c["K"]), hx(&c["nonce"]).try_into().unwrap());
        let cp = wrap(&m, &key, &nonce);
        r.push(cp == hx(&c["wrapped"]));
        r.push(cp.len() as u64 == c["wrapped_length"].as_u64().unwrap());
        r.push(unwrap(&key, &cp).as_ref() == Some(&m));
        let coeffs: Vec<Vec<u8>> = c["key_coefficients"].as_array().unwrap().iter().map(hx).collect();
        r.push(coeffs.len() == t as usize - 1);
        let key_shares = split_with(&key, n, &coeffs);
        r.push(key_shares == c["key_shares"].as_array().unwrap().iter().map(hx).collect::<Vec<_>>());
        r.push(rs_encode(&cp, t, n) == c["fragments"].as_array().unwrap().iter().map(hx).collect::<Vec<_>>());
        let shares = make_shares(&key_shares, &cp, t, n, ON_SERVERS);
        r.push(shares == c["shares_on_servers"].as_array().unwrap().iter().map(hx).collect::<Vec<_>>());
        r.push(make_shares(&key_shares, &cp, t, n, PUBLIC) == key_shares);
        for subset in [(1..=t).collect::<Vec<u8>>(), (n - t + 1..=n).collect()] {
            let on: Vec<_> = subset.iter().map(|&x| (x, shares[x as usize - 1].clone())).collect();
            r.push(rebuild(&on, t, ON_SERVERS, cp.len(), None).as_ref() == Some(&m));
            let public: Vec<_> = subset.iter().map(|&x| (x, key_shares[x as usize - 1].clone())).collect();
            r.push(rebuild(&public, t, PUBLIC, cp.len(), Some(&cp)).as_ref() == Some(&m));
        }
    }
    acc.add("wrap-and-split: the wrap, key shares from the coefficients, fragments, shares, rebuilt from two subsets in both placements", r);

    // Section 3: derivations and blinding, both placements and both modes.
    let case = &split_v["cases"][0];
    let on_shares: Vec<Vec<u8>> = case["shares_on_servers"].as_array().unwrap().iter().map(hx).collect();
    let key_shares: Vec<Vec<u8>> = case["key_shares"].as_array().unwrap().iter().map(hx).collect();
    let (_, v) = load("derive-and-blind.json");
    let seed = h32(&v["seed"]);
    let mut r = vec![salt(&seed) == h32(&v["salt"])];
    // blobs[(placement, mode)], share by share.
    let mut blobs: std::collections::BTreeMap<(u8, u8), Vec<Vec<u8>>> = Default::default();
    for p in v["per_share"].as_array().unwrap() {
        let i = p["i"].as_u64().unwrap() as u32;
        let (hd, k, d) = (handle(&seed, i), blind_key(&seed, i), delete_secret(&seed, i));
        r.push(hd.to_vec() == hx(&p["handle"]));
        r.push(k == h32(&p["blind_key"]));
        r.push(d == h32(&p["delete_secret"]));
        r.push(h(&[&d]) == h32(&p["delete_hash"]));
        for (placement, shares, name) in [(ON_SERVERS, &on_shares, "on_servers"), (PUBLIC, &key_shares, "public")] {
            let s = &shares[i as usize - 1];
            for (mode, field) in [(HASHED, "blob_hashed"), (SEALED, "blob_sealed")] {
                let b = blind(mode, &k, &hd, s);
                r.push(b == hx(&p[format!("{name}_{field}")]));
                r.push(unblind(mode, &k, &hd, &b).as_ref() == Some(s));
                blobs.entry((placement, mode)).or_default().push(b);
            }
            // A sealed share does not open under another share's handle.
            r.push(unblind(SEALED, &k, &handle(&seed, i + 1), &blind(SEALED, &k, &hd, s)).is_none());
        }
    }
    acc.add("derive-and-blind: handles, blinding keys, deletion secrets and hashes; both modes in both placements", r);

    // Section 5: the body, and the stand-in pointer sealed by this crate's sealing.
    let (_, v) = load("pointer.json");
    let epoch = v["epoch"].as_u64().unwrap();
    let c_bytes = hx(&case["C"]);
    let mut r = vec![];
    for row in v["cases"].as_array().unwrap() {
        let (placement, mode) = (row["placement"].as_u64().unwrap() as u8, row["mode"].as_u64().unwrap() as u8);
        let body = Body {
            mode,
            placement,
            t: case["t"].as_u64().unwrap() as u8,
            n: case["n"].as_u64().unwrap() as u8,
            cp_len: case["wrapped_length"].as_u64().unwrap() as u32,
            epoch,
            seed,
            hc: h(&[&c_bytes]),
            hashes: if mode == HASHED { blobs[&(placement, mode)].iter().map(|b| h(&[b])).collect() } else { vec![] },
        };
        let enc = body.encode();
        r.push(enc == hx(&row["body"]));
        r.push(enc.len() as u64 == row["body_length"].as_u64().unwrap());
        r.push(Body::decode(&enc).as_ref() == Some(&body));
        let k = &row["stand_in_kem"];
        let (view_sk, view_pk, e) = (h32(&k["view_sk"]), h32(&k["view_pk"]), h32(&k["e"]));
        r.push(x25519_dalek::x25519(view_sk, x25519_dalek::X25519_BASEPOINT_BYTES) == view_pk);
        let (ct, ss) = stand_in_encaps(&view_pk, &e);
        r.push(ct == h32(&k["kem_ct"]));
        r.push(ss == h32(&k["ss"]));
        r.push(vec![pointer_tag(&ss)] == hx(&k["view_tag"]));
        let full = seal_raw(&ct, &ss, &enc);
        r.push(full == hx(&k["pointer"]));
        // The receiver's side: decapsulate, compare the tag, open with ad = kem_ct || view_tag.
        let ss2 = stand_in_decaps(&view_sk, &view_pk, &ct);
        let opened = aead_open(&crate::pointer::pointer_key(&ss2), &full[33..], &full[..33]);
        r.push(pointer_tag(&ss2) == full[32] && opened.as_deref() == Some(&enc[..]));
    }
    // A body with t = 0, t > n, an unknown version, mode or placement, or a wrong length is refused.
    let good = hx(&v["cases"][1]["body"]);
    for (k, x) in [(0usize, 1u8), (0, 3), (1, 2), (2, 2), (3, 0), (3, 6)] {
        let mut b = good.clone();
        b[k] = x;
        r.push(Body::decode(&b).is_none());
    }
    r.push(Body::decode(&good[..good.len() - 1]).is_none());
    r.push(Body::decode(&[good.clone(), vec![0]].concat()).is_none());
    acc.add("pointer: body for three mode and placement pairs, stand-in KEM, view tag, sealing, opening, malformed bodies refused", r);

    // Section 8.
    let (_, v) = load("commitment.json");
    let s = h32(&v["seed"]);
    acc.add(
        "commitment: salt and com",
        vec![s == seed, salt(&s) == h32(&v["salt"]), commitment(&salt(&s), &c_bytes) == h32(&v["commitment"])],
    );

    acc.checks
}

/// The checks as JSON for a record.
pub fn to_json(checks: &[Check]) -> Value {
    json!(checks.iter().map(|c| json!({"check": c.what, "pass": c.pass, "values_compared": c.compared})).collect::<Vec<_>>())
}
