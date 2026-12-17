//! The wallet scenarios of PLAN.md section 4, each on a fresh local chain
//! (chain/devnode.py, EELS `bogota` with EIP-8141), recorded in
//! bench/results/<date>-wallet-scenarios.json with every transaction, timing and
//! check. Keys come from `PQSAP_RUN_SEED` or are random, and are never printed.
//! The record also names the delivery profile the payments run under and lists what each
//! scenario put on chain, read back at its end (wallet/src/produced.rs), for
//! checklist/experiments/check.py. Scenarios 6 and 7 start their own chain inside the
//! library, so theirs are read from the chain's log file (`Produced::tap`).
//!
//! Usage: cargo run --release --bin scenarios [scenario numbers, default all]

#[path = "../produced.rs"]
mod produced;

use pqsap_wallet::chain::{self, Rpc};
use pqsap_wallet::demo::{self, *};
use pqsap_wallet::frame;
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::spend::{address_of, scalar_from_seed, tweak_from_base, Address, NoteAead};
use pqsap_wallet::sap::Aead;
use k256::{ProjectivePoint, Scalar};
use pqsap_wallet::suite::Envelope;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{Receiver, Wallet};
use produced::Produced;
use serde_json::{json, Value};
use std::time::Instant;

const XWING: u8 = 0x01;
/// The receivers' second suite: ML-KEM-1024. (ML-KEM-768 + FrodoKEM-640, `0x02`, is the
/// ERC's candidate and outside its suite set.)
const SECOND: u8 = 0x03;

struct World {
    _node: Devnode,
    rpc: Rpc,
    c: Contracts,
    seed: [u8; 32],
    deploy_txs: Vec<Value>,
}

fn world(seed: &[u8; 32], extra_fund: &[Address]) -> World {
    let funded: Vec<_> = ["deployer", "receiver", "sender", "sender2", "poster", "attacker", "relayer"]
        .iter()
        .map(|l| (account(seed, l).address, 1_000 * ETHER))
        .chain(extra_fund.iter().map(|a| (*a, 1_000 * ETHER)))
        .collect();
    let node = Devnode::start(&funded, &frame::genesis_alloc());
    let rpc = Rpc::new(&node.url);
    let mut deploy_txs = vec![];
    let c = deploy_all(&rpc, &account(seed, "deployer"), &mut deploy_txs);
    World { _node: node, rpc, c, seed: *seed, deploy_txs }
}

fn receiver_wallet(seed: &[u8; 32], suites: &[u8]) -> Wallet {
    Wallet { receiver: Some(Receiver::from_seed(&sub_seed(seed, b"receiver keys"), suites)), ..Default::default() }
}

/// The scenario's record; then what it put on chain, read back while its chain still runs.
fn done(r: Run, w: &World, out: &mut Produced, place: &str) -> Value {
    let v = r.done();
    out.chain(&w.rpc, &w.c, 0, place);
    v
}

/// 1. A payment under X-Wing, scanned and spent.
fn scenario1(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("1: a payment under X-Wing, scanned and spent");
    let w = world(seed, &[]);
    r.txs.extend(w.deploy_txs.clone());
    let recv = receiver_wallet(&w.seed, &[XWING, SECOND]);
    let registrant = account(&w.seed, "receiver");
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let m = register(&w.rpc, &w.c, &registrant, &meta).unwrap();
    r.check("registry entry written", m.status, json!({ "entry_bytes": meta.to_bytes().len() }));
    r.tx("register X-Wing and ML-KEM-1024 (ERC-6538 registerKeys)", &m);
    r.measure("registry_entry_bytes", json!(meta.to_bytes().len()));
    r.measure("register_gas", json!(m.gas_used.to_string()));

    let sender = Wallet::default();
    let sent = pay_registrant(&w.rpc, &w.c, &sender, &account(&w.seed, "sender"), &registrant.address, ETHER, b"1 ether").unwrap();
    r.tx("pay 1 ether under X-Wing (StealthPay: transfer + ERC-5564 announce)", &sent.mined);
    r.check("sender chose X-Wing, the receiver's first suite", sent.suite == XWING, json!({ "suite": sent.suite }));
    r.measure("pay_gas_xwing", json!(sent.mined.gas_used.to_string()));
    r.measure("envelope_bytes_xwing", json!(sent.envelope_bytes));

    let (found, n, us) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let p = found.iter().find(|(a, _)| a.stealth == sent.stealth).map(|x| x.1.clone());
    r.check("receiver found the payment by scanning announcements", p.is_some(), json!({ "entries": n, "scan_us_per_entry": us }));
    let p = p.unwrap();
    r.check("sealed note opened", p.note.bytes() == b"1 ether", json!({ "note": String::from_utf8_lossy(p.note.bytes()) }));
    let before = w.rpc.balance(&registrant.address);
    let s = spend(&w.rpc, &p, &registrant.address).unwrap();
    r.tx("spend from the stealth address with the derived key", &s);
    let after = w.rpc.balance(&registrant.address);
    r.check("stealth key spends the payment", s.status && after > before, json!({ "received_wei": (after - before).to_string() }));
    done(r, &w, out, "scenario 1")
}

/// 2. Deny X-Wing; the sender falls back to the receiver's second suite with no
/// new registry entry; earlier X-Wing payments are still found.
fn scenario2(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("2: deny X-Wing, fall back with no receiver transaction");
    let w = world(seed, &[]);
    let recv = receiver_wallet(&w.seed, &[XWING, SECOND]);
    let registrant = account(&w.seed, "receiver");
    let m = register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    r.tx("register (once)", &m);
    let entry_before = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let nonce_before = w.rpc.nonce(&registrant.address);

    let mut sender = Wallet::default();
    let p1 = pay_registrant(&w.rpc, &w.c, &sender, &account(&w.seed, "sender"), &registrant.address, ETHER, b"before").unwrap();
    r.tx("pay under X-Wing", &p1.mined);
    sender.deny.insert(XWING); // the wallet's own decision
    let p2 = pay_registrant(&w.rpc, &w.c, &sender, &account(&w.seed, "sender"), &registrant.address, ETHER, b"after").unwrap();
    r.tx("pay after denying X-Wing", &p2.mined);
    r.check("sender fell back to ML-KEM-1024", p2.suite == SECOND, json!({ "suite": p2.suite }));
    r.measure("pay_gas_suite_0x03", json!(p2.mined.gas_used.to_string()));
    r.measure("envelope_bytes_suite_0x03", json!(p2.envelope_bytes));

    let entry_after = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let nonce_after = w.rpc.nonce(&registrant.address);
    r.check("no receiver transaction and no new registry entry",
        entry_before == entry_after && nonce_before == nonce_after,
        json!({ "receiver_nonce_before": nonce_before, "receiver_nonce_after": nonce_after, "entry_unchanged": entry_before == entry_after }));
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let got: Vec<_> = found.iter().map(|(_, p)| (p.suite, String::from_utf8_lossy(p.note.bytes()).to_string())).collect();
    r.check("receiver finds the fallback payment", found.iter().any(|(a, _)| a.stealth == p2.stealth), json!({ "found": got, "entries": n }));
    r.check("earlier X-Wing payment still found", found.iter().any(|(a, _)| a.stealth == p1.stealth), json!({}));
    sender.deny.insert(SECOND);
    let none = pay_registrant(&w.rpc, &w.c, &sender, &account(&w.seed, "sender"), &registrant.address, ETHER, b"x");
    r.check("with both suites denied the sender refuses to pay", none.is_err(), json!({ "error": none.err() }));
    done(r, &w, out, "scenario 2")
}

/// The module of the suite that scenario 3 swapped in.
const NEW_SUITE_FILE: &str = "wallet/src/suites/mlkem1024.rs";

/// 3. A new suite swapped in: a new Kem, its correctness test, one line in the
/// suite list. Runs for every registered suite beyond X-Wing.
fn scenario3(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("3: a new suite swapped in");
    let new: Vec<u8> = SUITES.iter().map(|s| s.id()).filter(|id| *id != XWING).collect();
    // The commit that added the new suite's module, and every file it touched.
    let root = record::repo_root();
    let git = |args: &[&str]| String::from_utf8_lossy(&std::process::Command::new("git").current_dir(&root).args(args).output().unwrap().stdout).trim().to_string();
    let commit = git(&["log", "--diff-filter=A", "--format=%H", "--", NEW_SUITE_FILE]);
    let numstat = git(&["show", "--numstat", "--format=", &commit]);
    let files: Vec<Value> = numstat
        .lines()
        .map(|l| {
            let f: Vec<&str> = l.split('\t').collect();
            json!({ "file": f[2], "added": f[0].parse::<u64>().unwrap_or(0), "deleted": f[1].parse::<u64>().unwrap_or(0) })
        })
        .collect();
    r.measure("suite_list_commit", json!(commit));
    r.measure("files_changed", json!(files));
    if new.is_empty() {
        r.notes.push("no suite beyond X-Wing is registered at this commit".into());
        return r.done();
    }
    let only_new_file_and_one_line = files.iter().all(|f| {
        let name = f["file"].as_str().unwrap();
        (name == "wallet/src/suites/mod.rs" && f["added"] == 1 && f["deleted"] == 0)
            || (name.starts_with("wallet/src/suites/") && f["deleted"] == 0 && name != "wallet/src/suites/mod.rs")
    }) && files.len() == 2;
    r.check("the commit adding the suite changes only the new suite's file and one line of the suite list", only_new_file_and_one_line, json!(files));
    let w = world(seed, &[]);
    let listed = produced::listed_suites(produced::WALLET);
    for id in new {
        let s = pqsap_wallet::suites::by_id(id).unwrap();
        let fails = s.correctness_failures(10_000);
        r.check(&format!("{}: decapsulation returns the encapsulated secret on 10^4 random cases", s.name()), fails == 0, json!({ "failures": fails }));
        let recv = receiver_wallet(&sub_seed(&w.seed, &[id]), &[id, XWING]);
        let registrant = account(&w.seed, "receiver");
        let m = register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
        r.tx(&format!("register {} first, X-Wing second", s.name()), &m);
        let sent = pay_registrant(&w.rpc, &w.c, &Wallet::default(), &account(&w.seed, "sender"), &registrant.address, ETHER, b"new suite").unwrap();
        r.tx(&format!("pay under {}", s.name()), &sent.mined);
        r.check(&format!("sender used {}", s.name()), sent.suite == id, json!({ "suite": sent.suite }));
        if !listed.contains(&id) {
            // Only a build with the `candidate` or `drill` feature has such a suite.
            out.mark(&sent.mined.hash, "skipped", Some(format!("suite 0x{id:02x} ({}) is in this build's suite list and not in the wallet profile's", s.name())));
        }
        let (found, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
        let p = found.into_iter().find(|(a, _)| a.stealth == sent.stealth).map(|x| x.1);
        r.check(&format!("receiver found and can spend the {} payment", s.name()), p.is_some(), json!({}));
        if let Some(p) = p {
            let sp = spend(&w.rpc, &p, &registrant.address).unwrap();
            r.tx("spend", &sp);
            r.check("spent", sp.status, json!({}));
        }
        r.measure(&format!("envelope_bytes_suite_0x{id:02x}"), json!(sent.envelope_bytes));
        r.measure(&format!("pay_gas_suite_0x{id:02x}"), json!(sent.mined.gas_used.to_string()));
    }
    done(r, &w, out, "scenario 3")
}

/// 4. An envelope relabelled with another suite's id must be refused.
fn scenario4(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("4: an envelope relabelled with another suite's id is refused");
    let w = world(seed, &[]);
    let recv = receiver_wallet(&w.seed, &[XWING, SECOND]);
    let registrant = account(&w.seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    let sent = pay_registrant(&w.rpc, &w.c, &Wallet::default(), &account(&w.seed, "sender"), &registrant.address, ETHER, b"real").unwrap();
    r.tx("pay under X-Wing", &sent.mined);
    let anns = announcements(&w.rpc, &w.c, 0);
    let real = anns.iter().find(|x| x.stealth == sent.stealth).unwrap().clone();
    let attacker = account(&w.seed, "attacker");
    let mut refused = vec![];
    for to in [SECOND, 0x7e] {
        let mut eph = real.eph.clone();
        eph[0] = to;
        let m = announce_raw(&w.rpc, &w.c, &attacker, &real.stealth, eph.clone(), real.meta.clone());
        r.tx(&format!("attacker re-announces the envelope relabelled 0x01 -> 0x{to:02x}"), &m);
        // Under the profile: a listed suite whose ciphertext length the X-Wing ciphertext
        // does not have, and an id the profile does not list.
        let expect = if to == SECOND { "invalid" } else { "skipped" };
        out.mark(&m.hash, expect, Some(format!("the attacker's copy of the X-Wing envelope, relabelled 0x01 -> 0x{to:02x}")));
        let parsed = Envelope::from_announcement(SUITES, &eph, &real.meta).is_some();
        let found = recv.scan(&real.stealth, &eph, &real.meta).is_some();
        refused.push(json!({ "relabel_to": to, "parsed": parsed, "found": found }));
    }
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    r.check("both relabelled envelopes refused", refused.iter().all(|x| x["found"] == false), json!(refused));
    r.check("the original is found exactly once", found.len() == 1 && found[0].0.tx == real.tx, json!({ "entries": n, "found": found.len() }));
    r.notes.push("Relabels between registered suites fail at parsing (the ciphertext length is the named suite's); tests/relabel.rs isolates the KDF binding with two suites sharing a key and a format.".into());
    done(r, &w, out, "scenario 4")
}

/// 5. A canary: revealing a challenge ciphertext's secret puts the suite on every
/// watching wallet's deny list.
fn scenario5(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("5: a claimed canary denies the suite in every watching wallet");
    let w = world(seed, &[]);
    let poster = account(&w.seed, "poster");
    let held = post_canary_keeping_secret(&w.rpc, &w.c, &poster, XWING, &mut r.txs);
    // Each wallet trusts this one poster for X-Wing (N = 1).
    let mut wallets: Vec<Wallet> = (0..3).map(|_| trusting(Wallet::default(), XWING, &[poster.address])).collect();
    let before: Vec<usize> = wallets.iter_mut().map(|x| watch_canaries(&w.rpc, &w.c, x, 0).len()).collect();
    r.check("before the claim no wallet denies anything", before.iter().all(|&n| n == 0), json!(before));
    let bad = chain::send(&w.rpc, &account(&w.seed, "attacker"), Some(&w.c.canary), 0,
        &alloy_sol_types::SolCall::abi_encode(&demo::claimCall { id: alloy_primitives::U256::from(held.id), secret: vec![0u8; 32].into() }), 1_000_000);
    r.check("a wrong secret does not claim the canary", bad.as_ref().map(|m| !m.status).unwrap_or(true), json!({ "result": bad.as_ref().map(|m| m.status).map_err(|e| e.to_string()) }));
    let m = claim_canary(&w.rpc, &w.c, &account(&w.seed, "attacker"), &held);
    r.tx("reveal the canary's secret (in the test, by the poster's key holder)", &m);
    r.check("claim mined", m.status, json!({}));
    let denied: Vec<Vec<u8>> = wallets.iter_mut().map(|x| watch_canaries(&w.rpc, &w.c, x, 0)).collect();
    r.check("every watching wallet put X-Wing on its deny list, from the chain alone", denied.iter().all(|d| d == &vec![XWING]), json!(denied));
    let recv = receiver_wallet(&w.seed, &[XWING, SECOND]);
    let registrant = account(&w.seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    let sent = pay_registrant(&w.rpc, &w.c, &wallets[0], &account(&w.seed, "sender"), &registrant.address, ETHER, b"after canary").unwrap();
    r.check("a watching sender now pays under the second suite", sent.suite == SECOND, json!({ "suite": sent.suite }));
    r.notes.push("A wallet trusts the canaries of posters it chooses; anyone can post one, so an untrusted poster could only deny a suite in wallets that follow it.".into());
    done(r, &w, out, "scenario 5")
}

/// `PRF(k, label, i) = SHAKE256(k || u8(len(label)) || label || u64be(i))`, 32 bytes:
/// a keyed sponge with the key first.
fn prf(k: &[u8; 32], label: &[u8], i: u64) -> [u8; 32] {
    use sha3::digest::{ExtendableOutput, Update, XofReader};
    let mut x = sha3::Shake256::default();
    x.update(k);
    x.update(&[label.len() as u8]);
    x.update(label);
    x.update(&i.to_be_bytes());
    let mut out = [0u8; 32];
    x.finalize_xof().read(&mut out);
    out
}

/// The ratchet `k <- H(k)`, with `H = SHA3-256("pqsap/no-pke/ratchet" || k)`.
fn ratchet(k: &[u8; 32]) -> [u8; 32] {
    use sha3::Digest;
    sha3::Sha3_256::new().chain_update(b"pqsap/no-pke/ratchet").chain_update(k).finalize().into()
}

/// The tweak of payment `i` under seed `k`: `PRF(k, "tweak", i)` as a scalar, range
/// checked as `H(ss)` is (in range or no address at `i`, never reduced).
fn tweak_at(k: &[u8; 32], i: u64) -> Option<Scalar> {
    tweak_from_base(&prf(k, b"tweak", i))
}

/// The transaction that paid `to` in blocks `from..=latest`: its calldata.
fn calldata_to(rpc: &Rpc, to: &Address, from: u64) -> Option<Vec<u8>> {
    (from..=rpc.block_number()).find_map(|n| {
        let b = rpc.call("eth_getBlockByNumber", json!([format!("0x{n:x}"), true])).ok()?;
        b["transactions"].as_array()?.iter().find(|t| t["to"].as_str().map(|a| chain::unhex(a) == to.to_vec()).unwrap_or(false))
            .map(|t| chain::unhex(t["input"].as_str().unwrap_or("0x")))
    })
}

/// Why scenario 8's payments are gaps in the record: the profile describes none of them.
const NO_KEM: &str = "no KEM per payment: Alice and Bob share a seed, and each payment goes to Alice's spending key tweaked by PRF(k_AB, tweak, i); nothing is announced or registered, and a memo, if any, travels sealed in the payment's calldata, so there is no envelope to read";

/// 8. No public-key encryption (POST.md, "When no PKE is left"): Alice and Bob share
/// a seed once; payment `i` goes to Alice's spending key tweaked by
/// `PRF(k_AB, "tweak", i)`, which only Alice can spend; a memo, if any, is sealed under
/// `PRF(k_AB, "memo", i)`; Alice scans a gap window; the seed ratchets at points both
/// sides agreed on, and Alice erases an old seed once its payments are swept.
fn scenario8(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("8: no public-key encryption: shared seed, spending key tweaked by a PRF, gap-limit scan, ratchet at agreed points");
    let w = world(seed, &[]);
    const GAP: u64 = 20;
    // Agreed when the seed was exchanged: both sides ratchet after every two payments.
    const PER_SEED: usize = 2;
    let g = ProjectivePoint::GENERATOR;
    // Alice's spending key. Bob holds only its public key, from her, and the seed.
    let alice_sk = scalar_from_seed(&sub_seed(&w.seed, b"alice spending key"));
    let alice_pk = g * alice_sk;
    let shared = sub_seed(&w.seed, b"seed shared once");
    let (mut bob_seed, mut alice_seed) = (shared, shared);
    // The seeds Alice holds, and the payments she has found under her current one:
    // the index and whether she has swept it.
    let mut alice_holds: Vec<[u8; 32]> = vec![alice_seed];
    let mut found_now: Vec<(u64, bool)> = vec![];
    let mut erased_addresses: Vec<Address> = vec![];
    let payer = account(&w.seed, "sender");
    let plan: [(u64, Option<&[u8]>); 4] = [(0, Some(b"invoice 17".as_slice())), (7, None), (0, None), (19, Some(b"rent, March".as_slice()))];
    let mut log = vec![];
    for (k, (index, memo)) in plan.into_iter().enumerate() {
        // Bob: the address and the memo, from the seed and Alice's public key.
        let t_bob = tweak_at(&bob_seed, index).expect("in range");
        let to = address_of(&(alice_pk + g * t_bob));
        let memo_ct = memo.map(|m| NoteAead::enc(&prf(&bob_seed, b"memo", index), &to, &m.to_vec())).unwrap_or_default();
        let from_block = w.rpc.block_number() + 1;
        let m = chain::send(&w.rpc, &payer, Some(&to), ETHER, &memo_ct, 0).unwrap();
        r.tx(&format!("payment {} to Alice's tweaked key at index {index}{}", k + 1, if memo.is_some() { ", with a sealed memo in its calldata" } else { "" }), &m);
        out.gap("scenario 8", NO_KEM, json!({ "payment": k + 1, "tx": m.hash, "index": index, "memo_bytes_in_calldata": memo_ct.len() }));
        // Every key Bob holds or can derive: the tweak, the memo key, the seed as a
        // scalar, and the key of this scenario's previous construction, which derived
        // the address's key from the seed alone.
        let bob_keys = [t_bob, scalar_from_seed(&prf(&bob_seed, b"memo", index)), scalar_from_seed(&bob_seed),
                        scalar_from_seed(&sub_seed(&bob_seed, &[b"prf/address/".as_slice(), &index.to_be_bytes()].concat()))];
        let bob_opens = bob_keys.iter().any(|x| chain::Account::new(*x).address == to);

        // Alice: the gap window under her current seed, skipping indices already found.
        let t = Instant::now();
        let hit = (0..GAP).filter(|i| !found_now.iter().any(|f| f.0 == *i)).find_map(|i| {
            let ti = tweak_at(&alice_seed, i)?;
            let a = address_of(&(alice_pk + g * ti));
            (w.rpc.balance(&a) > 0).then_some((i, ti, a))
        });
        let scan_ms = t.elapsed().as_secs_f64() * 1e3;
        let Some((i, ti, addr)) = hit else {
            r.check(&format!("payment {} found within the gap limit", k + 1), false, json!({ "paid_index": index }));
            return done(r, &w, out, "scenario 8");
        };
        let memo_read = memo.map(|_| calldata_to(&w.rpc, &addr, from_block).and_then(|c| NoteAead::dec(&prf(&alice_seed, b"memo", i), &addr, &c)));
        // The key that opens the address: Alice's spending key plus the tweak.
        let acct = chain::Account::new(alice_sk + ti);
        let bal = w.rpc.balance(&acct.address);
        let max_fee = w.rpc.base_fee() * 2 + 1_000_000_000;
        let swept = chain::send(&w.rpc, &acct, Some(&account(&w.seed, "receiver").address), bal - 100_000 * max_fee, &[], 100_000).unwrap();
        r.tx(&format!("Alice sweeps payment {} with her spending key plus the tweak", k + 1), &swept);
        found_now.push((i, swept.status));
        let row = json!({ "paid_index": index, "found_index": i, "gap_limit": GAP, "scan_ms": scan_ms, "payment_gas": m.gas_used.to_string(),
                          "memo_bytes_on_chain": memo_ct.len(), "memo_opened": memo_read.as_ref().map(|x| x.is_some()), "swept": swept.status });
        r.check(&format!("payment {} found at its index within the gap limit, and swept with Alice's spending key plus the tweak", k + 1),
                i == index && acct.address == to && swept.status, row.clone());
        if let (Some(m), Some(read)) = (memo, &memo_read) {
            r.check(&format!("payment {}'s memo opens under PRF(k_AB, memo, {index})", k + 1), read.as_deref() == Some(m), json!({ "memo_bytes_on_chain": memo_ct.len() }));
        }
        r.check(&format!("payment {}: the sender cannot produce the payment's private key", k + 1), !bob_opens,
                json!({ "keys_tried": ["the tweak PRF(k_AB, tweak, i)", "the memo key PRF(k_AB, memo, i)", "the seed as a scalar", "the previous construction's key, scalar_from_seed(sub_seed(seed, prf/address/i))"],
                        "why": "the address is address(spend_pk + t_i*G), whose key spend_sk + t_i needs Alice's spending key, which the sender never holds" }));
        log.push(row);

        // The agreed ratchet points.
        if (k + 1) % PER_SEED == 0 {
            bob_seed = ratchet(&bob_seed);
            let mut old = alice_seed;
            alice_seed = ratchet(&alice_seed);
            alice_holds.push(alice_seed);
            // Once every payment found under the old seed is swept, Alice no longer needs it.
            let pending: Vec<u64> = found_now.iter().filter(|f| !f.1).map(|f| f.0).collect();
            if pending.is_empty() {
                erased_addresses.extend(found_now.iter().filter_map(|f| tweak_at(&old, f.0)).map(|ti| address_of(&(alice_pk + g * ti))));
                alice_holds.retain(|x| x != &old);
                zeroize::Zeroize::zeroize(&mut old);
            }
            found_now.clear();
            r.check(&format!("after payment {} both sides ratchet to the same seed, and Alice erases the old one, its payments swept", k + 1),
                    bob_seed == alice_seed && alice_holds == vec![alice_seed] && pending.is_empty(), json!({ "seeds_alice_holds": alice_holds.len(), "pending_under_old_seed": pending.len() }));
        }
    }
    // A stolen phone now holds only the current seed: the gap window it gives does not
    // contain the addresses of erased seeds.
    let window: Vec<Address> = (0..GAP).filter_map(|i| tweak_at(&alice_seed, i)).map(|ti| address_of(&(alice_pk + g * ti))).collect();
    r.check("the current seed's addresses do not include those of erased seeds", !erased_addresses.is_empty() && erased_addresses.iter().all(|a| !window.contains(a)),
            json!({ "erased_payment_addresses": erased_addresses.len(), "window": GAP }));
    r.measure("payments", json!(log));
    r.measure("bytes_on_chain_beyond_the_transfer", json!(plan.iter().map(|(_, m)| m.map(|m| m.len() + 16).unwrap_or(0)).collect::<Vec<_>>()));
    r.notes.push("Nothing is announced and no public-key ciphertext is published. A memo, if any, travels as the payment's calldata, sealed with ChaCha20-Poly1305 under PRF(k_AB, memo, i) with the address as associated data; the cost is a channel to share the seed once and a scan of the gap window per payment.".into());
    r.notes.push("Until this record, scenario 8 derived each payment's key from the shared seed alone, so the sender held it. Each payment now goes to Alice's spending key tweaked by PRF(k_AB, tweak, i), as POST.md specifies.".into());
    done(r, &w, out, "scenario 8")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let want = |n: &str| args.is_empty() || args.iter().any(|a| a == n);
    let seed = run_seed();
    let t0 = Instant::now();
    let mut out = vec![];
    let mut p = Produced::default();
    if want("1") { out.push(scenario1(&sub_seed(&seed, b"s1"), &mut p)); }
    if want("2") { out.push(scenario2(&sub_seed(&seed, b"s2"), &mut p)); }
    if want("3") { out.push(scenario3(&sub_seed(&seed, b"s3"), &mut p)); }
    if want("4") { out.push(scenario4(&sub_seed(&seed, b"s4"), &mut p)); }
    if want("5") { out.push(scenario5(&sub_seed(&seed, b"s5"), &mut p)); }
    if want("6") { out.push(p.tap("scenario 6", || frame::scenario6(&sub_seed(&seed, b"s6")))); }
    if want("7") { out.push(p.tap("scenario 7", || frame::scenario7(&sub_seed(&seed, b"s7")))); }
    if want("8") { out.push(scenario8(&sub_seed(&seed, b"s8"), &mut p)); }
    let seconds = t0.elapsed().saturating_sub(p.spent).as_secs_f64().round();
    let pass = out.iter().all(|s| s["pass"] == true);
    let path = record::write("wallet-scenarios", json!({
        "inputs": { "scenarios": if args.is_empty() { "all".to_string() } else { args.join(",") },
                    "suites": SUITES.iter().map(|s| json!({"id": s.id(), "name": s.name()})).collect::<Vec<_>>(),
                    "chain": "chain/devnode.py (execution-specs devnets/frames/1, fork bogota)", "keys": "from PQSAP_RUN_SEED or random; not recorded" },
        "machine": record::machine(),
        "seconds": seconds,
        "all_pass": pass,
        "scenarios": out,
        "profiles": p.profiles(),
        "produced": p.items,
    }));
    println!("{} {}", path.display(), if pass { "all pass" } else { "SOME CHECKS FAIL" });
}
