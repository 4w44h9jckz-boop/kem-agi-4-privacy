//! The behaviour tests of erc/erc-agile-kem-suites.md (Test Cases) that the
//! scenarios do not already run, on a local chain (chain/devnode.py):
//!
//! A. a receiver's entry is replaced after an ECDSA-break notice: the sender keeps
//!    its cached entry and accepts only removals;
//! B. one of N canaries is claimed by its own poster: the suite is not denied;
//! C. all N canaries are claimed: the suite is denied, and nothing else changes;
//! D. crafted ciphertexts arrive under a suite whose implementation is flagged as
//!    leaking: the scanner does not decapsulate them, keeps them, and scans them once
//!    a fixed implementation ships.
//!
//! (The other three, fallback, a new suite and a relabelled envelope, are scenarios
//! 2, 3 and 4 of `scenarios`.) Writes bench/results/<date>-erc-behaviour-tests.json.
//! Keys come from `PQSAP_RUN_SEED` or are random, and are never printed.
//!
//! Usage: cargo run --release --bin erc_behaviours

use pqsap_wallet::chain::{self, Rpc};
use pqsap_wallet::demo::*;
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::suite::decapsulations;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{EntryUpdate, Receiver, Wallet};
use serde_json::{json, Value};
use std::time::Instant;

const XWING: u8 = 0x01;
const SECOND: u8 = 0x02;

struct World {
    _node: Devnode,
    rpc: Rpc,
    c: Contracts,
}

fn world(seed: &[u8; 32], labels: &[&str]) -> World {
    let funded: Vec<_> = labels.iter().map(|l| (account(seed, l).address, 1_000 * ETHER)).collect();
    let node = Devnode::start(&funded, &[]);
    let rpc = Rpc::new(&node.url);
    let c = deploy_all(&rpc, &account(seed, "deployer"), &mut vec![]);
    World { _node: node, rpc, c }
}

fn receiver(seed: &[u8; 32], label: &str, suites: &[u8]) -> Wallet {
    Wallet { receiver: Some(Receiver::from_seed(&sub_seed(seed, label.as_bytes()), suites)), ..Default::default() }
}

/// A. After an ECDSA-break notice, the sender keeps its cached entry and accepts only removals.
fn ecdsa_break(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("A: a receiver's entry replaced after an ECDSA-break notice: the sender keeps its cached entry and accepts only removals");
    let w = world(seed, &["deployer", "receiver", "sender"]);
    let recv = receiver(seed, "receiver keys", &[XWING, SECOND]);
    let registrant = account(seed, "receiver");
    let m = register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    r.tx("the receiver registers X-Wing then ML-KEM-768 + FrodoKEM-640 (ordinary account, ECDSA)", &m);
    let mut sender = Wallet::default();
    let payer = account(seed, "sender");
    let read = |w: &World| lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let first = sender.update_entry(&registrant.address, &read(&w));
    r.check("before any notice the sender reads and caches the entry", first == EntryUpdate::Accepted, json!({ "update": format!("{first:?}") }));

    sender.ecdsa_broken = true; // a trusted notice that ECDSA has fallen
    // Whoever now holds the receiver's ECDSA key (the break) replaces its entry with keys of its own.
    let attacker = receiver(seed, "attacker keys", &[XWING]);
    let forged = attacker.receiver.as_ref().unwrap().meta_address();
    let fm = register(&w.rpc, &w.c, &registrant, &forged).unwrap();
    r.tx("a forged entry, written with the broken ECDSA key: the attacker's own keys", &fm);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    r.check("the sender refuses the forged entry and keeps its cached one", matches!(upd, EntryUpdate::KeptCached(_)), json!({ "update": format!("{upd:?}") }));
    let cached = sender.entry(&registrant.address).unwrap();
    let p = pay_meta(&w.rpc, &w.c, &sender, &payer, &cached, ETHER, b"after the notice").unwrap();
    r.tx("the sender pays under the cached entry", &p.mined);
    let (got_r, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let (got_a, _, _) = scan_chain(&w.rpc, &w.c, &attacker, 0);
    r.check("the receiver gets the payment and the attacker does not", got_r.iter().any(|(a, _)| a.stealth == p.stealth) && got_a.is_empty(), json!({}));

    // A removal (X-Wing dropped) is accepted; re-adding it afterwards is not.
    let mut removal = recv.receiver.as_ref().unwrap().meta_address();
    removal.suites.retain(|(id, _)| *id != XWING);
    let rm = register(&w.rpc, &w.c, &registrant, &removal).unwrap();
    r.tx("an entry that only removes X-Wing", &rm);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    r.check("a removal is accepted", upd == EntryUpdate::Accepted, json!({ "update": format!("{upd:?}") }));
    let p2 = pay_meta(&w.rpc, &w.c, &sender, &payer, &sender.entry(&registrant.address).unwrap(), ETHER, b"after the removal").unwrap();
    r.tx("the sender pays under the reduced entry", &p2.mined);
    r.check("and pays under the remaining suite", p2.suite == SECOND, json!({ "suite": p2.suite }));
    let readd = recv.receiver.as_ref().unwrap().meta_address();
    let ra = register(&w.rpc, &w.c, &registrant, &readd).unwrap();
    r.tx("an entry that adds X-Wing back", &ra);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    r.check("adding a suite back after the notice is refused", matches!(upd, EntryUpdate::KeptCached(_)), json!({ "update": format!("{upd:?}") }));
    let clear = pqsap_wallet::chain::send(&w.rpc, &registrant, Some(&w.c.registry), 0,
        &alloy_sol_types::SolCall::abi_encode(&registerKeysCall { schemeId: alloy_primitives::U256::from(pqsap_wallet::wallet::SCHEME_ID), stealthMetaAddress: Default::default() }), 0).unwrap();
    r.tx("an empty entry (leaving the scheme)", &clear);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    r.check("clearing is accepted, and the sender then treats the receiver as unregistered",
            upd == EntryUpdate::Accepted && sender.entry(&registrant.address).is_none(),
            json!({ "update": format!("{upd:?}"), "entry": sender.entry(&registrant.address).map(|m| m.suites.len()) }));
    r.notes.push("A forged entry can then at worst stop a payment (ERC section 5): the receiver's own removals still take effect.".into());
    r.done()
}

/// B and C. N = 3 posters per suite.
fn canaries(seed: &[u8; 32]) -> (Value, Value) {
    let mut b = Run::new("B: one of N = 3 canaries claimed by its own poster: the suite is not denied");
    let w = world(seed, &["deployer", "poster 1", "poster 2", "poster 3", "claimant", "receiver", "sender"]);
    let posters: Vec<_> = (1..=3).map(|i| account(seed, &format!("poster {i}"))).collect();
    let addrs: Vec<_> = posters.iter().map(|p| p.address).collect();
    // In the test every poster keeps its secret, standing in for a break that recovers them.
    let held: Vec<_> = posters.iter().map(|p| post_canary_keeping_secret(&w.rpc, &w.c, p, XWING, &mut b.txs)).collect();
    let mut wallets: Vec<Wallet> = (0..3).map(|_| trusting(Wallet::default(), XWING, &addrs)).collect();
    wallets[0] = trusting(receiver(seed, "receiver keys", &[XWING, SECOND]), XWING, &addrs);
    let registrant = account(seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &wallets[0].receiver.as_ref().unwrap().meta_address()).unwrap();
    let m = claim_canary(&w.rpc, &w.c, &posters[0], &held[0]);
    b.tx("poster 1 claims its own canary", &m);
    let denied: Vec<Vec<u8>> = wallets.iter_mut().map(|x| watch_canaries(&w.rpc, &w.c, x, 0)).collect();
    b.check("no watching wallet denies X-Wing", denied.iter().all(|d| d.is_empty()) && wallets.iter().all(|x| x.deny.is_empty()), json!({ "denied": denied }));
    let p = pay_registrant(&w.rpc, &w.c, &wallets[1], &account(seed, "sender"), &registrant.address, ETHER, b"still X-Wing").unwrap();
    b.check("senders still pay under X-Wing", p.suite == XWING, json!({ "suite": p.suite }));
    let b = b.done();

    let mut c = Run::new("C: all N = 3 canaries claimed: the suite is denied, and nothing else changes");
    let before: Vec<Value> = wallets.iter().map(state).collect();
    let nonces_before: Vec<u64> = ["receiver", "sender"].iter().map(|l| w.rpc.nonce(&account(seed, l).address)).collect();
    let entry_before = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    for h in &held[1..] {
        let m = claim_canary(&w.rpc, &w.c, &account(seed, "claimant"), h);
        c.tx("a claimant reveals another poster's canary secret", &m);
    }
    let denied: Vec<Vec<u8>> = wallets.iter_mut().map(|x| watch_canaries(&w.rpc, &w.c, x, 0)).collect();
    c.check("every watching wallet denies X-Wing", denied.iter().all(|d| d == &vec![XWING]), json!({ "denied": denied }));
    let after: Vec<Value> = wallets.iter().map(state).collect();
    let nonces_after: Vec<u64> = ["receiver", "sender"].iter().map(|l| w.rpc.nonce(&account(seed, l).address)).collect();
    c.check("nothing else changed: wallet state beyond the deny list, the wallets' accounts, the receiver's entry",
            before == after && nonces_before == nonces_after && lookup_bytes(&w.rpc, &w.c, &registrant.address) == entry_before,
            json!({ "wallet_state_without_deny_list": after }));
    let p = pay_registrant(&w.rpc, &w.c, &wallets[1], &account(seed, "sender"), &registrant.address, ETHER, b"after").unwrap();
    c.check("a watching sender now pays under the second suite", p.suite == SECOND, json!({ "suite": p.suite }));
    (b, c.done())
}

/// A wallet's state, without its deny list and the canary claims it has seen.
fn state(w: &Wallet) -> Value {
    json!({ "posters": w.canary_posters.iter().map(|(s, p)| (s.to_string(), p.len())).collect::<Vec<_>>(),
            "flagged": w.flagged.iter().collect::<Vec<_>>(), "deferred": w.deferred.len(),
            "cached_entries": w.cached_entries.len(), "ecdsa_broken": w.ecdsa_broken,
            "receiver_keys": w.receiver.as_ref().map(|r| r.keys.iter().map(|k| (k.id, chain::keccak(&k.pk)[0])).collect::<Vec<_>>()),
            "advertised": w.receiver.as_ref().map(|r| r.advertised.clone()) })
}

/// D. A flagged implementation: no decapsulation, announcements kept, scanned once fixed.
fn leaking_implementation(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("D: crafted ciphertexts under a suite whose implementation is flagged as leaking: not decapsulated until a fixed implementation ships");
    let w = world(seed, &["deployer", "receiver", "sender", "attacker"]);
    let mut recv = receiver(seed, "receiver keys", &[XWING, SECOND]);
    let registrant = account(seed, "receiver");
    register(&w.rpc, &w.c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    // A genuine payment under X-Wing (from a sender that has not flagged it), and one under the second suite.
    let real = pay_registrant(&w.rpc, &w.c, &Wallet::default(), &account(seed, "sender"), &registrant.address, ETHER, b"real X-Wing").unwrap();
    r.tx("a genuine payment under X-Wing", &real.mined);
    let other = pay_registrant(&w.rpc, &w.c, &Wallet { deny: [XWING].into_iter().collect(), ..Default::default() }, &account(seed, "sender"), &registrant.address, ETHER, b"second suite").unwrap();
    r.tx("a genuine payment under the second suite", &other.mined);
    // The attacker announces crafted X-Wing ciphertexts, of the right length, aimed at the scanner.
    let attacker = account(seed, "attacker");
    let ct_len = pqsap_wallet::suites::by_id(XWING).unwrap().ct_len();
    for i in 0..5u8 {
        let eph: Vec<u8> = [vec![XWING], (0..ct_len).map(|j| (j as u8).wrapping_mul(31).wrapping_add(i)).collect()].concat();
        let m = announce_raw(&w.rpc, &w.c, &attacker, &[i; 20], eph, vec![i, 0, 0]);
        r.tx(&format!("crafted X-Wing ciphertext {}", i + 1), &m);
    }
    recv.flag_implementation(XWING); // a notice that the X-Wing implementation leaks
    let anns = announcements(&w.rpc, &w.c, 0);
    let d0 = decapsulations();
    let mut found = vec![];
    for a in &anns {
        let before = decapsulations();
        let p = recv.scan_or_keep(&a.stealth, &a.eph, &a.meta);
        let used = decapsulations() - before;
        if a.eph.first() == Some(&XWING) {
            assert_eq!(used, 0);
        }
        if let Some(p) = p {
            found.push(p.suite);
        }
    }
    let xwing_entries = anns.iter().filter(|a| a.eph.first() == Some(&XWING)).count();
    r.check("no X-Wing announcement is decapsulated while the implementation is flagged",
            anns.iter().filter(|a| a.eph.first() == Some(&XWING)).count() == 6 && recv.deferred.len() == 6,
            json!({ "xwing_announcements": xwing_entries, "kept": recv.deferred.len(), "decapsulations_during_scan": decapsulations() - d0 }));
    r.check("the other suite is still scanned", found == vec![SECOND], json!({ "found": found }));
    r.check("X-Wing is on the deny list", recv.deny.contains(&XWING), json!({}));
    let d1 = decapsulations();
    let later = recv.implementation_fixed(XWING);
    r.check("once a fixed implementation ships, the kept announcements are scanned: the genuine payment is found, the crafted ones are skipped",
            later.len() == 1 && later[0].stealth == real.stealth && later[0].note.bytes() == b"real X-Wing" && recv.deferred.is_empty(),
            json!({ "found_after_fix": later.len(), "decapsulations_after_fix": decapsulations() - d1 }));
    r.done()
}

fn main() {
    let seed = run_seed();
    let t0 = Instant::now();
    let mut out = vec![ecdsa_break(&sub_seed(&seed, b"A"))];
    let (b, c) = canaries(&sub_seed(&seed, b"BC"));
    out.push(b);
    out.push(c);
    out.push(leaking_implementation(&sub_seed(&seed, b"D")));
    let pass = out.iter().all(|s| s["pass"] == true);
    let path = record::write("erc-behaviour-tests", json!({
        "inputs": { "erc": "erc/erc-agile-kem-suites.md, Test Cases", "suites": SUITES.iter().map(|s| json!({"id": s.id(), "name": s.name()})).collect::<Vec<_>>(),
                    "chain": "chain/devnode.py (execution-specs devnets/frames/1, fork bogota)", "keys": "from PQSAP_RUN_SEED or random; not recorded" },
        "machine": record::machine(),
        "seconds": t0.elapsed().as_secs_f64().round(),
        "all_pass": pass,
        "tests": out,
    }));
    println!("{} {}", path.display(), if pass { "all pass" } else { "SOME CHECKS FAIL" });
}
