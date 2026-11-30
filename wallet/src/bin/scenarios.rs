//! The wallet scenarios of PLAN.md section 4, each on a fresh local chain
//! (chain/devnode.py, EELS `bogota` with EIP-8141), recorded in
//! bench/results/<date>-wallet-scenarios.json with every transaction, timing and
//! check. Keys come from `PQSAP_RUN_SEED` or are random, and are never printed.
//!
//! Usage: cargo run --release --bin scenarios [scenario numbers, default all]

use pqsap_wallet::chain::{self, Rpc};
use pqsap_wallet::demo::{self, *};
use pqsap_wallet::frame;
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::spend::{scalar_from_seed, Address};
use pqsap_wallet::suite::Envelope;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{Receiver, Wallet};
use serde_json::{json, Value};
use std::time::Instant;

const XWING: u8 = 0x01;
const MLKEM_FRODO: u8 = 0x02;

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

/// 1. A payment under X-Wing, scanned and spent.
fn scenario1(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("1: a payment under X-Wing, scanned and spent");
    let w = world(seed, &[]);
    r.txs.extend(w.deploy_txs.clone());
    let recv = receiver_wallet(&w.seed, &[XWING, MLKEM_FRODO]);
    let registrant = account(&w.seed, "receiver");
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let m = register(&w.rpc, &w.c, &registrant, &meta).unwrap();
    r.check("registry entry written", m.status, json!({ "entry_bytes": meta.to_bytes().len() }));
    r.tx("register X-Wing and ML-KEM-768+FrodoKEM-640 (ERC-6538 registerKeys)", &m);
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
    r.done()
}

/// 2. Deny X-Wing; the sender falls back to the receiver's second suite with no
/// new registry entry; earlier X-Wing payments are still found.
fn scenario2(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("2: deny X-Wing, fall back with no receiver transaction");
    let w = world(seed, &[]);
    let recv = receiver_wallet(&w.seed, &[XWING, MLKEM_FRODO]);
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
    r.check("sender fell back to ML-KEM-768+FrodoKEM-640", p2.suite == MLKEM_FRODO, json!({ "suite": p2.suite }));
    r.measure("pay_gas_mlkem768_frodo640", json!(p2.mined.gas_used.to_string()));
    r.measure("envelope_bytes_mlkem768_frodo640", json!(p2.envelope_bytes));

    let entry_after = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let nonce_after = w.rpc.nonce(&registrant.address);
    r.check("no receiver transaction and no new registry entry",
        entry_before == entry_after && nonce_before == nonce_after,
        json!({ "receiver_nonce_before": nonce_before, "receiver_nonce_after": nonce_after, "entry_unchanged": entry_before == entry_after }));
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let got: Vec<_> = found.iter().map(|(_, p)| (p.suite, String::from_utf8_lossy(p.note.bytes()).to_string())).collect();
    r.check("receiver finds the fallback payment", found.iter().any(|(a, _)| a.stealth == p2.stealth), json!({ "found": got, "entries": n }));
    r.check("earlier X-Wing payment still found", found.iter().any(|(a, _)| a.stealth == p1.stealth), json!({}));
    sender.deny.insert(MLKEM_FRODO);
    let none = pay_registrant(&w.rpc, &w.c, &sender, &account(&w.seed, "sender"), &registrant.address, ETHER, b"x");
    r.check("with both suites denied the sender refuses to pay", none.is_err(), json!({ "error": none.err() }));
    r.done()
}

/// 3. A new suite swapped in: a new Kem, its correctness test, one line in the
/// suite list. Runs for every registered suite beyond the first two.
fn scenario3(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("3: a new suite swapped in");
    let new: Vec<u8> = SUITES.iter().map(|s| s.id()).filter(|id| *id != XWING && *id != MLKEM_FRODO).collect();
    // The commit that last changed the suite list, and every file it touched.
    let root = record::repo_root();
    let git = |args: &[&str]| String::from_utf8_lossy(&std::process::Command::new("git").current_dir(&root).args(args).output().unwrap().stdout).trim().to_string();
    let commit = git(&["log", "-1", "--format=%H", "--", "wallet/src/suites/mod.rs"]);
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
        r.notes.push("no suite beyond X-Wing and ML-KEM-768+FrodoKEM-640 is registered at this commit".into());
        return r.done();
    }
    let only_new_file_and_one_line = files.iter().all(|f| {
        let name = f["file"].as_str().unwrap();
        (name == "wallet/src/suites/mod.rs" && f["added"] == 1 && f["deleted"] == 0)
            || (name.starts_with("wallet/src/suites/") && f["deleted"] == 0 && name != "wallet/src/suites/mod.rs")
    }) && files.len() == 2;
    r.check("the commit adding the suite changes only the new suite's file and one line of the suite list", only_new_file_and_one_line, json!(files));
    let w = world(seed, &[]);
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
    r.done()
}

/// 4. An envelope relabelled with another suite's id must be refused.
fn scenario4(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("4: an envelope relabelled with another suite's id is refused");
    let w = world(seed, &[]);
    let recv = receiver_wallet(&w.seed, &[XWING, MLKEM_FRODO]);
    let registrant = account(&w.seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    let sent = pay_registrant(&w.rpc, &w.c, &Wallet::default(), &account(&w.seed, "sender"), &registrant.address, ETHER, b"real").unwrap();
    r.tx("pay under X-Wing", &sent.mined);
    let anns = announcements(&w.rpc, &w.c, 0);
    let real = anns.iter().find(|x| x.stealth == sent.stealth).unwrap().clone();
    let attacker = account(&w.seed, "attacker");
    let mut refused = vec![];
    for to in [MLKEM_FRODO, 0x7e] {
        let mut eph = real.eph.clone();
        eph[0] = to;
        let m = announce_raw(&w.rpc, &w.c, &attacker, &real.stealth, eph.clone(), real.meta.clone());
        r.tx(&format!("attacker re-announces the envelope relabelled 0x01 -> 0x{to:02x}"), &m);
        let parsed = Envelope::from_announcement(SUITES, &eph, &real.meta).is_some();
        let found = recv.scan(&real.stealth, &eph, &real.meta).is_some();
        refused.push(json!({ "relabel_to": to, "parsed": parsed, "found": found }));
    }
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    r.check("both relabelled envelopes refused", refused.iter().all(|x| x["found"] == false), json!(refused));
    r.check("the original is found exactly once", found.len() == 1 && found[0].0.tx == real.tx, json!({ "entries": n, "found": found.len() }));
    r.notes.push("Relabels between registered suites fail at parsing (the ciphertext length is the named suite's); tests/relabel.rs isolates the KDF binding with two suites sharing a key and a format.".into());
    r.done()
}

/// 5. A canary: revealing a challenge ciphertext's secret puts the suite on every
/// watching wallet's deny list.
fn scenario5(seed: &[u8; 32]) -> Value {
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
    let recv = receiver_wallet(&w.seed, &[XWING, MLKEM_FRODO]);
    let registrant = account(&w.seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    let sent = pay_registrant(&w.rpc, &w.c, &wallets[0], &account(&w.seed, "sender"), &registrant.address, ETHER, b"after canary").unwrap();
    r.check("a watching sender now pays under the second suite", sent.suite == MLKEM_FRODO, json!({ "suite": sent.suite }));
    r.notes.push("A wallet trusts the canaries of posters it chooses; anyone can post one, so an untrusted poster could only deny a suite in wallets that follow it.".into());
    r.done()
}

/// 8. No public-key encryption: a seed shared once, PRF addresses, a gap-limit
/// scan, the seed ratcheted after each payment.
fn scenario8(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("8: no public-key encryption: shared seed, PRF addresses, gap-limit scan, ratchet");
    let w = world(seed, &[]);
    const GAP: u64 = 20;
    let shared = sub_seed(&w.seed, b"seed shared once");
    let addr_at = |s: &[u8; 32], i: u64| chain::Account::new(scalar_from_seed(&sub_seed(s, &[b"prf/address/".as_slice(), &i.to_be_bytes()].concat())));
    let ratchet = |s: &[u8; 32]| sub_seed(s, b"prf/ratchet");
    let (mut sender_seed, mut receiver_seed) = (shared, shared);
    let payer = account(&w.seed, "sender");
    let mut log = vec![];
    for (k, index) in [0u64, 7, 19].into_iter().enumerate() {
        let to = addr_at(&sender_seed, index).address;
        let m = chain::send(&w.rpc, &payer, Some(&to), ETHER, &[], 0).unwrap();
        r.tx(&format!("payment {} to the PRF address at index {index}", k + 1), &m);
        sender_seed = ratchet(&sender_seed);
        let t = Instant::now();
        let hit = (0..GAP).find(|&i| w.rpc.balance(&addr_at(&receiver_seed, i).address) > 0);
        let scan_ms = t.elapsed().as_secs_f64() * 1e3;
        let spent = hit.map(|i| {
            let acct = addr_at(&receiver_seed, i);
            let bal = w.rpc.balance(&acct.address);
            let max_fee = w.rpc.base_fee() * 2 + 1_000_000_000;
            chain::send(&w.rpc, &acct, Some(&account(&w.seed, "receiver").address), bal - 100_000 * max_fee, &[], 100_000).unwrap()
        });
        if let Some(s) = &spent {
            r.tx("receiver sweeps it with the PRF-derived key", s);
        }
        receiver_seed = ratchet(&receiver_seed);
        log.push(json!({ "paid_index": index, "found_index": hit, "gap_limit": GAP, "scan_ms": scan_ms, "payment_gas": m.gas_used.to_string(),
                         "swept": spent.map(|s| s.status) }));
        r.check(&format!("payment {} found within the gap limit and swept", k + 1), hit == Some(index), json!(log.last()));
    }
    r.check("after each payment both sides ratcheted to the same seed", sender_seed == receiver_seed, json!({}));
    r.measure("payments", json!(log));
    r.measure("bytes_on_chain_beyond_the_transfer", json!(0));
    r.notes.push("Nothing is announced and no ciphertext is published; the cost is a channel to share the seed once and a scan of the gap window per payment.".into());
    r.done()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let want = |n: &str| args.is_empty() || args.iter().any(|a| a == n);
    let seed = run_seed();
    let t0 = Instant::now();
    let mut out = vec![];
    if want("1") { out.push(scenario1(&sub_seed(&seed, b"s1"))); }
    if want("2") { out.push(scenario2(&sub_seed(&seed, b"s2"))); }
    if want("3") { out.push(scenario3(&sub_seed(&seed, b"s3"))); }
    if want("4") { out.push(scenario4(&sub_seed(&seed, b"s4"))); }
    if want("5") { out.push(scenario5(&sub_seed(&seed, b"s5"))); }
    if want("6") { out.push(frame::scenario6(&sub_seed(&seed, b"s6"))); }
    if want("7") { out.push(frame::scenario7(&sub_seed(&seed, b"s7"))); }
    if want("8") { out.push(scenario8(&sub_seed(&seed, b"s8"))); }
    let pass = out.iter().all(|s| s["pass"] == true);
    let path = record::write("wallet-scenarios", json!({
        "inputs": { "scenarios": if args.is_empty() { "all".to_string() } else { args.join(",") },
                    "suites": SUITES.iter().map(|s| json!({"id": s.id(), "name": s.name()})).collect::<Vec<_>>(),
                    "chain": "chain/devnode.py (execution-specs devnets/frames/1, fork bogota)", "keys": "from PQSAP_RUN_SEED or random; not recorded" },
        "machine": record::machine(),
        "seconds": t0.elapsed().as_secs_f64().round(),
        "all_pass": pass,
        "scenarios": out,
    }));
    println!("{} {}", path.display(), if pass { "all pass" } else { "SOME CHECKS FAIL" });
}
