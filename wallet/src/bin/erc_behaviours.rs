//! The behaviour tests of erc/erc-agile-kem-suites.md (Test Cases) that the
//! scenarios do not already run, on a local chain (chain/devnode.py):
//!
//! A. a receiver's entry is changed after an ECDSA-break notice, by a new key or a
//!    removal, without surviving authentication: the sender pauses payments to it;
//! B. one of N canaries is claimed by its own poster: the suite is not denied;
//! C. all N canaries are claimed: the suite is denied, and nothing else changes;
//! D. crafted ciphertexts arrive under a suite whose implementation is flagged as
//!    leaking: the scanner does not decapsulate them, keeps them, and scans them once
//!    a fixed implementation ships;
//! E. a receiver lists spending scheme 0x02: the sender pays the account address,
//!    and the receiver finds it, deploys the account and rotates its validator in one
//!    transaction (an EIP-8141 frame transaction);
//! F. keys off chain: a receiver registers a 31-byte commitment and hands its
//!    meta-address to a sender off chain; the sender checks it and pays, refuses a
//!    meta-address that does not match, and refuses the old one after a new commitment.
//!
//! (The other three, fallback, a new suite and a relabelled envelope, are scenarios
//! 2, 3 and 4 of `scenarios`.) Writes bench/results/<date>-erc-behaviour-tests.json.
//! Keys come from `PQSAP_RUN_SEED` or are random, and are never printed.
//!
//! Usage: cargo run --release --bin erc_behaviours

use pqsap_wallet::chain::{self, hex0x, Account, Rpc};
use pqsap_wallet::demo::*;
use pqsap_wallet::frame;
use pqsap_wallet::spend::{address_of, frame_account_address, SPEND_ACCOUNT, SPEND_EOA};
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::suite::decapsulations;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{parse_st, to_st, DeliveryError, EntryUpdate, Receiver, Wallet, COMMITMENT_LEN};
use serde_json::{json, Value};
use std::time::Instant;

const XWING: u8 = 0x01;
/// The second suite: ML-KEM-1024 (`0x02`, ML-KEM-768 + FrodoKEM-640, is the ERC's candidate).
const SECOND: u8 = 0x03;

struct World {
    _node: Devnode,
    rpc: Rpc,
    c: Contracts,
}

fn world(seed: &[u8; 32], labels: &[&str]) -> World {
    world_with(seed, labels, &[])
}

/// A world whose genesis also holds `alloc` (the frame account's factory and code).
fn world_with(seed: &[u8; 32], labels: &[&str], alloc: &[([u8; 20], Vec<u8>)]) -> World {
    let funded: Vec<_> = labels.iter().map(|l| (account(seed, l).address, 1_000 * ETHER)).collect();
    let node = Devnode::start(&funded, alloc);
    let rpc = Rpc::new(&node.url);
    let c = deploy_all(&rpc, &account(seed, "deployer"), &mut vec![]);
    World { _node: node, rpc, c }
}

fn receiver(seed: &[u8; 32], label: &str, suites: &[u8]) -> Wallet {
    Wallet { receiver: Some(Receiver::from_seed(&sub_seed(seed, label.as_bytes()), suites)), ..Default::default() }
}

/// A. After an ECDSA-break notice, any change the sender cannot authenticate pauses
/// payments to that receiver, removals included (ERC section 5 at 233ad7f).
fn ecdsa_break(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("A: an entry changed after an ECDSA-break notice, by a new key or a removal, without surviving authentication: the sender pauses payments to that receiver");
    let w = world(seed, &["deployer", "receiver", "sender"]);
    let recv = receiver(seed, "receiver keys", &[XWING, SECOND]);
    let registrant = account(seed, "receiver");
    let trusted = recv.receiver.as_ref().unwrap().meta_address();
    let m = register(&w.rpc, &w.c, &registrant, &trusted).unwrap();
    r.tx("the receiver registers X-Wing then ML-KEM-1024 (ordinary account, ECDSA)", &m);
    let mut sender = Wallet::default();
    let payer = account(seed, "sender");
    let read = |w: &World| lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let first = sender.update_entry(&registrant.address, &read(&w));
    r.check("before any notice the sender reads and trusts the entry", first == EntryUpdate::Accepted, json!({ "update": format!("{first:?}") }));

    sender.ecdsa_broken = true; // a trusted notice that ECDSA has fallen
    // Whoever now holds the receiver's ECDSA key (the break) changes its entry.
    let attacker = receiver(seed, "attacker keys", &[XWING]);
    let forged = attacker.receiver.as_ref().unwrap().meta_address();
    let fm = register(&w.rpc, &w.c, &registrant, &forged).unwrap();
    r.tx("a forged entry with a new key, written with the broken ECDSA key", &fm);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    let paid = sender.entry(&registrant.address).map(|m| pay_meta(&w.rpc, &w.c, &sender, &payer, &m, ETHER, b"x"));
    r.check("a new key pauses payments: the sender pays no one", matches!(upd, EntryUpdate::Paused(_)) && paid.is_none(), json!({ "update": format!("{upd:?}") }));
    let mut removal = trusted.clone();
    removal.suites.retain(|(id, _)| *id != SECOND); // forcing X-Wing alone, which few receivers might use
    let rm = register(&w.rpc, &w.c, &registrant, &removal).unwrap();
    r.tx("a forged removal (only X-Wing left), written with the broken key", &rm);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    let paid = sender.entry(&registrant.address).map(|m| pay_meta(&w.rpc, &w.c, &sender, &payer, &m, ETHER, b"x"));
    r.check("a removal pauses payments too", matches!(upd, EntryUpdate::Paused(_)) && paid.is_none(), json!({ "update": format!("{upd:?}") }));
    r.check("the sender still holds the entry it trusted", sender.cached_entries.get(&registrant.address) == Some(&trusted.to_bytes()), json!({}));
    let back = register(&w.rpc, &w.c, &registrant, &trusted).unwrap();
    r.tx("the registry shows the trusted entry again", &back);
    let upd = sender.update_entry(&registrant.address, &read(&w));
    let p = pay_meta(&w.rpc, &w.c, &sender, &payer, &sender.entry(&registrant.address).unwrap(), ETHER, b"resumed").unwrap();
    r.tx("the sender pays under the trusted entry", &p.mined);
    let (got_r, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let (got_a, _, _) = scan_chain(&w.rpc, &w.c, &attacker, 0);
    r.check("payments resume under the trusted entry: the receiver gets the payment, the forger never got one",
            upd == EntryUpdate::Unchanged && got_r.len() == 1 && got_a.is_empty(), json!({ "update": format!("{upd:?}"), "receiver_found": got_r.len(), "forger_found": got_a.len() }));
    r.notes.push("A forged entry can at worst stop payments, as long as the trusted entry predates any forgery (ERC section 5). An entry whose registrant's authorization survives the break (a contract account, through EIP-1271) is taken; tests/wallet.rs covers that branch.".into());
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

/// E. A receiver lists spending scheme 0x02 (ERC section 2.3 at 5f0ca25): the sender
/// pays the account address, and the receiver finds it, deploys the account and
/// rotates its validator in one transaction.
fn account_spending_scheme(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("E: a receiver listing spending scheme 0x02 is paid at the account address, finds it, and deploys the account and rotates its validator in one transaction");
    let w = world_with(seed, &["deployer", "receiver", "sender", "next"], &frame::genesis_alloc());
    let recv = Wallet { receiver: Some(Receiver::from_seed(&sub_seed(seed, b"receiver keys"), &[XWING, SECOND]).listing_spends(&[SPEND_ACCOUNT, SPEND_EOA])), ..Default::default() };
    let registrant = account(seed, "receiver");
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let m = register(&w.rpc, &w.c, &registrant, &meta).unwrap();
    r.tx("the receiver registers a version 2 entry: spending schemes 0x02 then 0x01, suites X-Wing then ML-KEM-1024", &m);
    let read = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    r.check("the registry holds a version 2 meta-address listing 0x02 first", read.first() == Some(&0x02) && lookup(&w.rpc, &w.c, &registrant.address).map(|m| m.spends.iter().map(|x| x.0).collect::<Vec<_>>()) == Some(vec![SPEND_ACCOUNT, SPEND_EOA]),
            json!({ "entry_bytes": read.len(), "version": read.first() }));

    let sender = Wallet::default();
    let sent = pay_registrant(&w.rpc, &w.c, &sender, &account(seed, "sender"), &registrant.address, ETHER, b"to the account").unwrap();
    r.tx("the sender reads the entry and pays 1 ether under X-Wing and spending scheme 0x02", &sent.mined);
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let p = found.into_iter().map(|x| x.1).find(|p| p.stealth == sent.stealth);
    let Some(p) = p else {
        r.check("the receiver finds the payment", false, json!({ "announcements": n }));
        return r.done();
    };
    let key = Account::new(p.stealth_sk);
    let account_ok = frame_account_address(&key.address) == sent.stealth && address_of(&(k256::ProjectivePoint::GENERATOR * p.stealth_sk)) != sent.stealth;
    r.check("the sender paid the account address, not the key's own address", account_ok && w.rpc.code(&sent.stealth).is_empty(),
            json!({ "stealth": hex0x(&sent.stealth), "has_code": !w.rpc.code(&sent.stealth).is_empty(), "balance_wei": w.rpc.balance(&sent.stealth).to_string() }));
    r.check("the receiver finds it under spending scheme 0x02 and opens the note", p.spend == SPEND_ACCOUNT && p.note.bytes() == b"to the account",
            json!({ "spending_scheme": format!("0x{:02x}", p.spend), "suite": format!("0x{:02x}", p.suite) }));

    // One frame transaction: deploy through the factory, verify the stealth key's
    // signature, and rotate to the next validator key. The account pays its own gas.
    let next = account(seed, "next");
    let mut tx = frame::new_tx(&w.rpc, &p.stealth, vec![frame::deploy_frame(&key.address), frame::self_verify_frame(), frame::rotate_frame(&p.stealth, &next.address)]);
    tx.sign(&key);
    let one = match frame::send_frame(&w.rpc, &tx) {
        Ok(m) => m,
        Err(e) => {
            r.check("the first transaction is mined", false, json!({ "error": e.to_string() }));
            return r.done();
        }
    };
    r.tx("ONE frame transaction: deploy the account, verify the stealth key, rotate the validator", &one);
    let frames = frame::frame_receipts(&one);
    let all_ok = frame::frames_ok(&one);
    r.check("mined, every frame succeeded, paid by the account itself",
            one.status && all_ok && one.receipt["payer"].as_str().map(|s| chain::unhex(s) == p.stealth.to_vec()).unwrap_or(false),
            json!({ "frames": frames, "payer": one.receipt["payer"], "gas_used": one.gas_used.to_string() }));
    r.check("the account is deployed and its validator is the next key", !w.rpc.code(&p.stealth).is_empty() && frame::current_signer(&w.rpc, &p.stealth) == Some(next.address), json!({}));
    // The stealth key signed once; after the rotation it no longer authorizes the account.
    let to = account(seed, "sender").address;
    let transfer = |signer: &Account| {
        let mut t = frame::new_tx(&w.rpc, &p.stealth, vec![frame::self_verify_frame(),
            frame::Frame { mode: frame::SENDER, flags: 0, target: Some(to), execution_gas: 30_000, state_gas: 0, value: 1, data: vec![], label: "transfer".into() }]);
        t.sign(signer);
        frame::send_frame(&w.rpc, &t)
    };
    let old = transfer(&key);
    r.check("the rotated-out stealth key is refused", old.is_err(), json!({ "refusal": old.as_ref().err().map(|e| e.to_string()) }));
    let new = transfer(&next);
    let new_ok = new.as_ref().map(|m| m.status).unwrap_or(false);
    if let Ok(m) = &new {
        r.tx("control: a transfer authorized by the new validator key", m);
    }
    r.check("control: the new validator key authorizes a transfer", new_ok, json!({}));
    r.measure("first_transaction_gas", json!(one.gas_used.to_string()));
    r.measure("registry_entry_bytes", json!(read.len()));
    r.notes.push("The account's validator here is a secp256k1 signer that can be replaced (wallet/contracts/FrameAccount.yul), so the rotation is to another secp256k1 key; a post-quantum validator would take the same frame, which this repository does not implement.".into());
    r.done()
}

/// F. Keys off chain (ERC sections 4 and 4.1 at 1fd883a).
fn keys_off_chain(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("F: a receiver registers a 31-byte commitment and delivers its meta-address off chain: the sender checks it and pays, refuses a meta-address that does not match, and refuses the old one after a new commitment");
    let w = world(seed, &["deployer", "receiver", "sender", "full entry"]);
    let recv = receiver(seed, "receiver keys", &[XWING, SECOND]);
    let rk = recv.receiver.clone().unwrap();
    let registrant = account(seed, "receiver");
    let meta = rk.meta_address().to_bytes();
    let c = rk.commitment();
    let m = register_bytes(&w.rpc, &w.c, &registrant, &c).unwrap();
    r.tx("the receiver registers its 31-byte commitment to X-Wing then ML-KEM-1024", &m);
    // The same entry in full, from another receiver, on the same chain.
    let full = receiver(seed, "full entry keys", &[XWING, SECOND]);
    let full_meta = full.receiver.as_ref().unwrap().meta_address();
    let fm = register(&w.rpc, &w.c, &account(seed, "full entry"), &full_meta).unwrap();
    r.tx("control: another receiver registers its full meta-address, X-Wing then ML-KEM-1024", &fm);

    let read = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    let slot = registry_entry_slot(&registrant.address);
    let word = w.rpc.storage(&w.c.registry, &slot);
    let next = w.rpc.storage(&w.c.registry, &chain::keccak(&slot));
    let one_slot = word[31] as usize == 2 * COMMITMENT_LEN && word[..31] == c[..] && next == [0u8; 32];
    r.check("the registry returns the 31-byte commitment, stored in one slot with its length (low byte 2 * 31 = 62) and nothing in a data slot",
            m.status && read == c && one_slot,
            json!({ "entry_bytes": read.len(), "slot": hex0x(&slot), "slot_word": hex0x(&word), "data_slot_word": hex0x(&next) }));
    r.measure("commitment_entry_bytes", json!(c.len()));
    r.measure("commitment_register_gas", json!(m.gas_used.to_string()));
    r.measure("full_entry_bytes", json!(full_meta.to_bytes().len()));
    r.measure("full_entry_register_gas", json!(fm.gas_used.to_string()));

    let mut sender = Wallet::default();
    let payer = account(seed, "sender");
    let upd = sender.update_entry(&registrant.address, &read);
    r.check("the sender reads and trusts the commitment; with no meta-address that matches it, the entry is not used",
            upd == EntryUpdate::Accepted && sender.entry(&registrant.address).is_none(), json!({ "update": format!("{upd:?}") }));
    let wrong = full_meta.to_bytes();
    let refused = sender.deliver(&registrant.address, &wrong);
    r.check("a meta-address that does not match the commitment (another receiver's) is refused, and nothing is paid",
            refused == Err(DeliveryError::Mismatch) && sender.entry(&registrant.address).is_none(), json!({ "delivery": format!("{refused:?}") }));
    let text = to_st("eth", &meta);
    let ok = sender.deliver(&registrant.address, &parse_st(&text).unwrap());
    let p = pay_meta(&w.rpc, &w.c, &sender, &payer, &sender.entry(&registrant.address).unwrap(), ETHER, b"keys off chain").unwrap();
    r.tx("the sender checks the meta-address delivered as st:eth:0x... against the commitment and pays", &p.mined);
    let (got, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    r.check("the receiver finds the payment under X-Wing and opens its note",
            ok.is_ok() && p.suite == XWING && got.iter().any(|(_, x)| x.stealth == p.stealth && x.note.bytes() == b"keys off chain"),
            json!({ "delivery": format!("{ok:?}"), "suite": p.suite, "found": got.len() }));

    // The receiver reorders its suites and registers a new commitment.
    let mut rk2 = rk.clone();
    rk2.advertised = vec![SECOND, XWING];
    let (meta2, c2) = (rk2.meta_address().to_bytes(), rk2.commitment());
    let m2 = register_bytes(&w.rpc, &w.c, &registrant, &c2).unwrap();
    r.tx("the receiver registers a new commitment, to ML-KEM-1024 then X-Wing", &m2);
    let upd = sender.update_entry(&registrant.address, &lookup_bytes(&w.rpc, &w.c, &registrant.address));
    let stale = sender.entry(&registrant.address);
    let old_again = sender.deliver(&registrant.address, &meta);
    r.check("after the new commitment, the old meta-address is refused, though the sender still holds it, and nothing is paid from it",
            upd == EntryUpdate::Accepted && stale.is_none() && old_again == Err(DeliveryError::Mismatch),
            json!({ "update": format!("{upd:?}"), "redelivery_of_old": format!("{old_again:?}") }));
    let ok2 = sender.deliver(&registrant.address, &meta2);
    let p2 = pay_meta(&w.rpc, &w.c, &sender, &payer, &sender.entry(&registrant.address).unwrap(), ETHER, b"new order").unwrap();
    r.tx("the sender pays from the new meta-address", &p2.mined);
    let (got, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    r.check("the receiver finds it under ML-KEM-1024, now listed first",
            ok2.is_ok() && p2.suite == SECOND && got.iter().any(|(_, x)| x.stealth == p2.stealth && x.note.bytes() == b"new order"),
            json!({ "suite": p2.suite, "found": got.len() }));
    r.notes.push("The meta-address is handed to the sender in process here, in ERC-5564's text form; the channel is the receiver's choice (ERC section 4.1). The pause rule over a forged commitment after an ECDSA-break notice is checked off chain in tests/wallet.rs (version_3_commitment_follows_section_4_1), as test A checks it for a full entry.".into());
    r.notes.push("Scenario 1 registered the same two-suite entry in full (2,825 bytes) for 9,996,696 gas (2026-11-30-wallet-scenarios-5.json); the control here measures it again on this run's chain.".into());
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
    out.push(account_spending_scheme(&sub_seed(&seed, b"E")));
    out.push(keys_off_chain(&sub_seed(&seed, b"F")));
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
