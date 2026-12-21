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
//!    transaction (an EIP-8141 frame transaction): once to another secp256k1 key, and
//!    once to WOTS+ one-time keys while writing the account's registry entry in the
//!    same transaction; the old ECDSA key and a spent one-time key are then refused;
//! F. keys off chain: a receiver registers a 31-byte commitment and hands its
//!    meta-address to a sender off chain; the sender checks it and pays, refuses a
//!    meta-address that does not match, and refuses the old one after a new commitment.
//!
//! (The other three, fallback, a new suite and a relabelled envelope, are scenarios
//! 2, 3 and 4 of `scenarios`.) Writes bench/results/<date>-erc-behaviour-tests.json.
//! Keys come from `PQSAP_RUN_SEED` or are random, and are never printed. The record also
//! names the delivery profile the payments run under and lists what each test put on chain,
//! read back at its end, and the meta-addresses F delivers off chain (wallet/src/produced.rs),
//! for checklist/experiments/check.py.
//!
//! Usage: cargo run --release --bin erc_behaviours [A|B|C|D|E|F ...]

#[path = "../produced.rs"]
mod produced;

use alloy_sol_types::SolCall;
use pqsap_wallet::chain::{self, hex0x, qty, Account, Rpc};
use pqsap_wallet::demo::*;
use pqsap_wallet::frame;
use pqsap_wallet::spend::{address_of, frame_account_address, SPEND_ACCOUNT, SPEND_EOA};
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::suite::decapsulations;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::spend::Address;
use pqsap_wallet::wallet::{parse_st, to_st, DeliveryError, EntryUpdate, Receiver, Wallet, COMMITMENT_LEN};
use pqsap_wallet::wots::KeyChain;
use produced::Produced;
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

/// The test's record; then what it put on chain, read back while its chain still runs.
fn done(r: Run, w: &World, out: &mut Produced, place: &str) -> Value {
    let v = r.done();
    out.chain(&w.rpc, &w.c, 0, place);
    v
}

/// A. After an ECDSA-break notice, any change the sender cannot authenticate pauses
/// payments to that receiver, removals included (ERC section 5 at 233ad7f).
fn ecdsa_break(seed: &[u8; 32], out: &mut Produced) -> Value {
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
    out.mark(&fm.hash, "valid", Some("forged with the receiver's broken ECDSA key after a break notice: well formed; the sender pauses payments to this receiver (the profile's agility.pause)".into()));
    let upd = sender.update_entry(&registrant.address, &read(&w));
    let paid = sender.entry(&registrant.address).map(|m| pay_meta(&w.rpc, &w.c, &sender, &payer, &m, ETHER, b"x"));
    r.check("a new key pauses payments: the sender pays no one", matches!(upd, EntryUpdate::Paused(_)) && paid.is_none(), json!({ "update": format!("{upd:?}") }));
    let mut removal = trusted.clone();
    removal.suites.retain(|(id, _)| *id != SECOND); // forcing X-Wing alone, which few receivers might use
    let rm = register(&w.rpc, &w.c, &registrant, &removal).unwrap();
    r.tx("a forged removal (only X-Wing left), written with the broken key", &rm);
    out.mark(&rm.hash, "valid", Some("a removal forged with the receiver's broken ECDSA key after a break notice: well formed; the sender pauses payments to this receiver (the profile's agility.pause)".into()));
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
    done(r, &w, out, "test A")
}

/// B and C. N = 3 posters per suite.
fn canaries(seed: &[u8; 32], out: &mut Produced) -> (Value, Value) {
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
    let b_end = out.chain(&w.rpc, &w.c, 0, "test B");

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
    let c = c.done();
    out.chain(&w.rpc, &w.c, b_end + 1, "test C");
    (b, c)
}

/// A wallet's state, without its deny list and the canary claims it has seen.
fn state(w: &Wallet) -> Value {
    json!({ "posters": w.canary_posters.iter().map(|(s, p)| (s.to_string(), p.len())).collect::<Vec<_>>(),
            "flagged": w.flagged.iter().collect::<Vec<_>>(), "deferred": w.deferred.len(),
            "cached_entries": w.cached_entries.len(), "ecdsa_broken": w.ecdsa_broken,
            "receiver_keys": w.receiver.as_ref().map(|r| r.keys.iter().map(|k| (k.id, chain::keccak(&k.pk)[0])).collect::<Vec<_>>()),
            "advertised": w.receiver.as_ref().map(|r| r.advertised.clone()) })
}

/// What D's crafted announcements are under the profile.
const CRAFTED: &str = "crafted by the attacker: a ciphertext of X-Wing's length that no one encapsulated, and a 2-byte sealed_note, shorter than ChaCha20-Poly1305's 16-byte tag; the profile's sealed_note is empty or at least 16 bytes, so its reading gives invalid, while the wallet's parser splits the bytes into their fields and its scan skips the announcement on the view tag or the address";

/// D. A flagged implementation: no decapsulation, announcements kept, scanned once fixed.
fn leaking_implementation(seed: &[u8; 32], out: &mut Produced) -> Value {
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
        out.mark(&m.hash, "invalid", Some(CRAFTED.into()));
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
    done(r, &w, out, "test D")
}

/// E. A receiver lists spending scheme 0x02 (ERC section 2.3 at 5f0ca25): the sender
/// pays the account address, and the receiver finds it, deploys the account and
/// rotates its validator in one transaction. It runs twice: with the account's
/// replaceable secp256k1 signer (`account_secp256k1`), and with WOTS+ one-time keys
/// (`account_wots`).
struct PaidAccount {
    p: pqsap_wallet::wallet::Payment,
    key: Account,
}

/// E's first part, the same for both validators: register, pay, find.
fn paid_account(seed: &[u8; 32], w: &World, r: &mut Run) -> Option<PaidAccount> {
    let recv = Wallet { receiver: Some(Receiver::from_seed(&sub_seed(seed, b"receiver keys"), &[XWING, SECOND]).listing_spends(&[SPEND_ACCOUNT, SPEND_EOA])), ..Default::default() };
    let registrant = account(seed, "receiver");
    let meta = recv.receiver.as_ref().unwrap().meta_address();
    let m = register(&w.rpc, &w.c, &registrant, &meta).unwrap();
    r.tx("the receiver registers a version 2 entry: spending schemes 0x02 then 0x01, suites X-Wing then ML-KEM-1024", &m);
    let read = lookup_bytes(&w.rpc, &w.c, &registrant.address);
    r.check("the registry holds a version 2 meta-address listing 0x02 first", read.first() == Some(&0x02) && lookup(&w.rpc, &w.c, &registrant.address).map(|m| m.spends.iter().map(|x| x.0).collect::<Vec<_>>()) == Some(vec![SPEND_ACCOUNT, SPEND_EOA]),
            json!({ "entry_bytes": read.len(), "version": read.first() }));
    r.measure("registry_entry_bytes", json!(read.len()));

    let sender = Wallet::default();
    let sent = pay_registrant(&w.rpc, &w.c, &sender, &account(seed, "sender"), &registrant.address, ETHER, b"to the account").unwrap();
    r.tx("the sender reads the entry and pays 1 ether under X-Wing and spending scheme 0x02", &sent.mined);
    let (found, n, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    let p = found.into_iter().map(|x| x.1).find(|p| p.stealth == sent.stealth);
    let Some(p) = p else {
        r.check("the receiver finds the payment", false, json!({ "announcements": n }));
        return None;
    };
    let key = Account::new(p.stealth_sk);
    let account_ok = frame_account_address(&key.address) == sent.stealth && address_of(&(k256::ProjectivePoint::GENERATOR * p.stealth_sk)) != sent.stealth;
    r.check("the sender paid the account address, not the key's own address", account_ok && w.rpc.code(&sent.stealth).is_empty(),
            json!({ "stealth": hex0x(&sent.stealth), "has_code": !w.rpc.code(&sent.stealth).is_empty(), "balance_wei": w.rpc.balance(&sent.stealth).to_string() }));
    r.check("the receiver finds it under spending scheme 0x02 and opens the note", p.spend == SPEND_ACCOUNT && p.note.bytes() == b"to the account",
            json!({ "spending_scheme": format!("0x{:02x}", p.spend), "suite": format!("0x{:02x}", p.suite) }));
    Some(PaidAccount { p, key })
}

/// The frames of a mined frame transaction, with their labels and gas.
fn frames_json(tx: &frame::FrameTx, m: &chain::Mined) -> Value {
    let receipts = frame::frame_receipts(m);
    json!(tx.frames.iter().zip(receipts.as_array().cloned().unwrap_or_default()).map(|(f, r)| {
        let mut r = r.clone();
        r["frame"] = json!(f.label);
        r["execution_gas_limit"] = json!(f.execution_gas);
        r["state_gas_limit"] = json!(f.state_gas);
        r
    }).collect::<Vec<_>>())
}

fn account_secp256k1(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("E, secp256k1 validator: a receiver listing spending scheme 0x02 is paid at the account address, finds it, and deploys the account and rotates its validator in one transaction");
    let w = world_with(seed, &["deployer", "receiver", "sender", "next"], &frame::genesis_alloc());
    let Some(PaidAccount { p, key }) = paid_account(seed, &w, &mut r) else { return done(r, &w, out, "test E, secp256k1 validator") };

    // One frame transaction: deploy through the factory, verify the stealth key's
    // signature, and rotate to the next validator key. The account pays its own gas.
    let next = account(seed, "next");
    let mut tx = frame::new_tx(&w.rpc, &p.stealth, vec![frame::deploy_frame(&key.address), frame::self_verify_frame(), frame::rotate_frame(&p.stealth, &next.address)]);
    tx.sign(&key);
    let one = match frame::send_frame(&w.rpc, &tx) {
        Ok(m) => m,
        Err(e) => {
            r.check("the first transaction is mined", false, json!({ "error": e.to_string() }));
            return done(r, &w, out, "test E, secp256k1 validator");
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
    r.notes.push("The validator here is the account's replaceable secp256k1 signer (wallet/contracts/FrameAccount.yul), so the rotation is to another secp256k1 key. The next run of E, the WOTS+ validator, rotates its account to hash-based one-time keys.".into());
    done(r, &w, out, "test E, secp256k1 validator")
}

/// A WOTS+ frame transaction from `acct`: the VERIFY frame, the frame that
/// advances the commitment, then `actions`; signed with `chain`'s current key.
fn wots_tx(w: &World, acct: &Address, ch: &mut KeyChain, actions: Vec<frame::Frame>) -> (frame::FrameTx, frame::WotsLimit) {
    let next = ch.commitment(ch.next + 1);
    let frames = [vec![frame::wots_verify_frame(0), frame::wots_advance_frame(acct, &next)], actions].concat();
    let (mut tx, lim) = frame::wots_choose_limit(&w.rpc, acct, &ch.key(ch.next), frames);
    tx.sign_wots(ch);
    (tx, lim)
}

/// One WOTS+ VERIFY frame: the model's figures and what the chain used.
fn wots_verify_json(label: &str, tx: &frame::FrameTx, lim: &frame::WotsLimit, used: u64) -> Value {
    json!({ "transaction": label, "chain_steps": lim.steps, "unrolled_blocks_entered": lim.blocks, "frames": tx.frames.len(),
            "predicted_execution_gas": lim.predicted_gas, "execution_gas_used": used, "execution_gas_limit": tx.frames[0].execution_gas,
            "limits_tried": lim.tries })
}

/// The model's VERIFY gas (`frame::wots_verify_gas`) over all digests, nibbles
/// taken as uniform: its mean, its most, and the chance that a digest needs more
/// than `limit`. Exact, by counting digests per (steps, block overhead) of the
/// 64 message chains; the 3 checksum chains follow from the steps.
fn wots_verify_gas_distribution(frames: u64, limit: u64) -> Value {
    const PER_STEP: u64 = 74; // the cost of one step inside a block
    let block = |s: usize| frame::WOTS_BLOCK_GAS.iter().filter(|(b, _)| s & b != 0).map(|(_, g)| *g).sum::<u64>();
    let over = |s: usize| (block(s) - PER_STEP * s as u64) as usize;
    let (smax, omax) = (15 * 64, over(15) * 64);
    // p[s][o]: probability that the 64 message chains take s steps with block overhead o.
    let mut p = vec![vec![0f64; omax + 1]; smax + 1];
    p[0][0] = 1.0;
    for i in 0..64 {
        let mut q = vec![vec![0f64; omax + 1]; smax + 1];
        for s in 0..=15 * i {
            for o in 0..=over(15) * i {
                if p[s][o] == 0.0 { continue; }
                for t in 0..16 {
                    q[s + t][o + over(t)] += p[s][o] / 16.0;
                }
            }
        }
        p = q;
    }
    let (mut mean, mut most, mut tail) = (0f64, 0u64, 0f64);
    for (s, row) in p.iter().enumerate() {
        let checksum: u64 = [s >> 8, (s >> 4) & 15, s & 15].iter().map(|d| block(15 - d)).sum();
        for (o, &pr) in row.iter().enumerate() {
            if pr == 0.0 { continue; }
            let g = frame::WOTS_VERIFY_BASE + frame::WOTS_VERIFY_PER_FRAME * frames + PER_STEP * s as u64 + o as u64 + checksum;
            mean += pr * g as f64;
            most = most.max(g);
            if g > limit { tail += pr; }
        }
    }
    json!({ "frames": frames, "execution_gas_limit": limit, "mean_execution_gas": mean.round() as u64, "most_execution_gas": most,
            "probability_a_digest_needs_more_than_the_limit": format!("{tail:.3e}"),
            "model": "frame::wots_verify_gas: WOTS_VERIFY_BASE + WOTS_VERIFY_PER_FRAME * frames + the blocks of 8, 4, 2 and 1 steps each chain enters (613, 317, 177, 79 gas)" })
}

fn account_wots(seed: &[u8; 32], out: &mut Produced) -> Value {
    let mut r = Run::new("E, WOTS+ validator: a receiver listing spending scheme 0x02 is paid at the account address, finds it, and in one transaction deploys the account, rotates its validator from the stealth secp256k1 key to WOTS+ one-time keys and writes the account's registry entry; the old ECDSA key and a spent one-time key are refused, and each fresh one-time key authorizes one update");
    let w = world_with(seed, &["deployer", "receiver", "sender", "relayer"], &frame::genesis_alloc());
    let Some(PaidAccount { p, key }) = paid_account(seed, &w, &mut r) else { return done(r, &w, out, "test E, WOTS+ validator") };
    let acct = p.stealth;
    // The account's one-time keys, from the receiver's seed and the account's address.
    let mut ch = KeyChain::new(sub_seed(&sub_seed(seed, b"receiver keys"), &[b"wots+ chain ".as_slice(), &acct].concat()));
    let c0 = ch.commitment(0);
    // The entry the account writes: fresh viewing keys, X-Wing then ML-KEM-1024.
    let entry1 = Receiver::from_seed(&sub_seed(seed, b"account keys 1"), &[XWING, SECOND]).meta_address().to_bytes();

    // ONE frame transaction: deploy, verify the stealth key (secp256k1), rotate to
    // the first WOTS+ commitment, write the account's registry entry.
    let mut tx = frame::new_tx(&w.rpc, &acct, vec![frame::deploy_frame(&key.address), frame::self_verify_frame(),
                                                   frame::wots_enable_frame(&acct, &c0), frame::register_frame(&w.c, &entry1)]);
    tx.sign(&key);
    r.measure("first_transaction_mempool_static_check", tx.mempool_static_check("see validation_trace"));
    let one = match frame::send_frame(&w.rpc, &tx) {
        Ok(m) => m,
        Err(e) => {
            r.check("the first transaction is mined", false, json!({ "error": e.to_string() }));
            return done(r, &w, out, "test E, WOTS+ validator");
        }
    };
    r.tx("ONE frame transaction: deploy the account, verify the stealth key, rotate to WOTS+ one-time keys, write the account's registry entry", &one);
    r.measure("first_transaction_frames", frames_json(&tx, &one));
    r.measure("first_transaction_gas", json!(one.gas_used.to_string()));
    r.measure("first_transaction_validation_trace", one.receipt["validationTrace"].clone());
    r.check("mined, every frame succeeded, paid by the account itself",
            one.status && frame::frames_ok(&one) && one.receipt["payer"].as_str().map(|s| chain::unhex(s) == acct.to_vec()).unwrap_or(false),
            json!({ "gas_used": one.gas_used.to_string(), "payer": one.receipt["payer"] }));
    let entry_now = lookup_bytes(&w.rpc, &w.c, &acct);
    r.check("the account is deployed, its key slot holds the first WOTS+ commitment, and the registry holds its entry",
            !w.rpc.code(&acct).is_empty() && frame::current_commitment(&w.rpc, &acct) == Some(c0) && frame::current_signer(&w.rpc, &acct) != Some(key.address) && entry_now == entry1,
            json!({ "entry_bytes": entry1.len() }));

    // The broken ECDSA key: a frame transaction it signs, and an EIP-1271 write.
    let forged = Receiver::from_seed(&sub_seed(seed, b"attacker keys"), &[XWING]).meta_address().to_bytes();
    let mut t = frame::new_tx(&w.rpc, &acct, vec![frame::self_verify_frame(), frame::register_frame(&w.c, &forged)]);
    t.sign(&key);
    let refused = frame::send_frame(&w.rpc, &t);
    r.check("an update signed by the old ECDSA key in a frame transaction is refused (not mined)",
            refused.is_err() && lookup_bytes(&w.rpc, &w.c, &acct) == entry1, json!({ "refusal": refused.as_ref().err().map(|e| e.to_string()) }));
    let digest = on_behalf_digest(&w.rpc, &w.c, &acct, &forged);
    let sig = key.sign_rsv(&digest);
    let answer = w.rpc.eth_call(&acct, &frame::isValidSignatureCall { hash: digest.into(), signature: sig.clone().into() }.abi_encode()).map(|o| hex0x(&o[..4])).unwrap_or_default();
    let call = registerKeysOnBehalfCall { registrant: a(&acct), schemeId: alloy_primitives::U256::from(pqsap_wallet::wallet::SCHEME_ID), signature: sig.into(), stealthMetaAddress: forged.clone().into() }.abi_encode();
    let mined = chain::send(&w.rpc, &account(seed, "relayer"), Some(&w.c.registry), 0, &call, 2_000_000).unwrap();
    r.tx("forged registerKeysOnBehalf signed by the old ECDSA key", &mined);
    r.check("an update signed by the old ECDSA key through registerKeysOnBehalf is mined and reverts: the account answers 0xffffffff to EIP-1271",
            !mined.status && answer == "0xffffffff" && lookup_bytes(&w.rpc, &w.c, &acct) == entry1, json!({ "account_isValidSignature": answer }));

    // A fresh one-time key (key 0) authorizes the next update: advance to key 1's
    // commitment and replace the entry (ML-KEM-1024 alone, fresh keys).
    let entry2 = Receiver::from_seed(&sub_seed(seed, b"account keys 2"), &[SECOND]).meta_address().to_bytes();
    let (tx1, lim1) = wots_tx(&w, &acct, &mut ch, vec![frame::register_frame(&w.c, &entry2)]);
    let static1 = tx1.mempool_static_check("see validation_trace");
    let decoded = frame::eels_decode(&tx1);
    let up = match frame::send_frame(&w.rpc, &tx1) {
        Ok(m) => m,
        Err(e) => {
            r.check("the update signed by the first one-time key is mined", false, json!({ "error": e.to_string(), "data": e.data,
                "rust_verify": pqsap_wallet::wots::verify(&c0, &tx1.sig_hash(), &tx1.signatures[0].signature),
                "eels_sig_hash": decoded["sigHash"], "rust_sig_hash": hex0x(&tx1.sig_hash()) }));
            return done(r, &w, out, "test E, WOTS+ validator");
        }
    };
    r.tx("ONE frame transaction signed by one-time key 0: verify WOTS+, advance to key 1, replace the registry entry", &up);
    let c1 = ch.commitment(1);
    r.check("a fresh one-time key authorizes the next update: mined, every frame succeeded, the entry is replaced and the commitment is key 1's",
            up.status && frame::frames_ok(&up) && lookup_bytes(&w.rpc, &w.c, &acct) == entry2 && frame::current_commitment(&w.rpc, &acct) == Some(c1)
            && decoded["sigHash"].as_str() == Some(hex0x(&tx1.sig_hash()).as_str()),
            json!({ "entry_bytes": entry2.len(), "gas_used": up.gas_used.to_string(), "eels_sig_hash_equals_wallet_sig_hash": decoded["sigHash"].as_str() == Some(hex0x(&tx1.sig_hash()).as_str()) }));
    let sig0 = tx1.signatures[0].signature.clone();
    let wots_verify_gas = |m: &chain::Mined| qty(&m.receipt["frameReceipts"][0]["gasUsed"][0]) as u64;
    let g1 = wots_verify_gas(&up);
    let trace1 = up.receipt["validationTrace"].clone();
    r.measure("update_frames", frames_json(&tx1, &up));
    r.measure("update_gas", json!(up.gas_used.to_string()));
    r.measure("update_intrinsic", json!({ "intrinsic_execution_gas": decoded["staticValidation"]["intrinsicExecutionGas"], "calldata_floor_gas": decoded["staticValidation"]["calldataFloorGas"],
                                          "signature_bytes": sig0.len() }));
    r.measure("update_mempool_static_check", static1.clone());
    r.measure("update_validation_trace", trace1.clone());

    // Replays of the spent key 0.
    let resent = frame::send_frame(&w.rpc, &tx1);
    let c2 = ch.commitment(2);
    let replay_frames = vec![frame::wots_verify_frame(tx1.frames[0].execution_gas), frame::wots_advance_frame(&acct, &c2), frame::register_frame(&w.c, &forged)];
    let mut moved = frame::new_tx(&w.rpc, &acct, replay_frames.clone());
    let i = moved.add_arbitrary();
    moved.signatures[i].signature = sig0.clone();
    let moved_res = frame::send_frame(&w.rpc, &moved);
    let mut again = frame::new_tx(&w.rpc, &acct, replay_frames);
    let i = again.add_arbitrary();
    let h = again.sig_hash();
    again.signatures[i].signature = ch.key(0).sign(&h);
    let again_res = frame::send_frame(&w.rpc, &again);
    r.check("a replay of the spent one-time signature is refused: the same transaction again, and its signature in a new transaction",
            resent.is_err() && moved_res.is_err(),
            json!({ "same_transaction": resent.as_ref().err().map(|e| e.to_string()), "signature_in_a_new_transaction": moved_res.as_ref().err().map(|e| e.to_string()) }));
    r.check("the spent one-time key signing a new update is refused: its commitment is gone",
            again_res.is_err() && lookup_bytes(&w.rpc, &w.c, &acct) == entry2 && frame::current_commitment(&w.rpc, &acct) == Some(c1),
            json!({ "refusal": again_res.as_ref().err().map(|e| e.to_string()) }));

    // Control: the next fresh key (key 1) authorizes a transfer.
    let to = account(seed, "sender").address;
    let to2 = account(seed, "relayer").address;
    let transfer = |to: Address| frame::Frame { mode: frame::SENDER, flags: 0, target: Some(to), execution_gas: 30_000, state_gas: 0, value: 1, data: vec![], label: "transfer".into() };
    let (tx2, lim2) = wots_tx(&w, &acct, &mut ch, vec![transfer(to), transfer(to2)]);
    let ctl = frame::send_frame(&w.rpc, &tx2);
    let ctl_ok = ctl.as_ref().map(|m| m.status && frame::frames_ok(m)).unwrap_or(false) && frame::current_commitment(&w.rpc, &acct) == Some(c2);
    let g2 = ctl.as_ref().map(wots_verify_gas).unwrap_or(0);
    if let Ok(m) = &ctl {
        r.tx("control: two transfers authorized by one-time key 1, advancing to key 2", m);
        r.measure("control_frames", frames_json(&tx2, m));
    }
    r.check("control: the next one-time key authorizes two transfers and the commitment moves to key 2", ctl_ok, json!({ "error": ctl.as_ref().err().map(|e| e.to_string()) }));

    // The VERIFY frame's gas against EIP-8141's VERIFY limits.
    let verify = json!([wots_verify_json("update (key 0)", &tx1, &lim1, g1), wots_verify_json("control (key 1)", &tx2, &lim2, g2)]);
    r.measure("wots_verify_frames", verify.clone());
    let dist = wots_verify_gas_distribution(3, frame::MAX_VERIFY_GAS - frame::ARBITRARY_SIG_GAS);
    r.measure("wots_verify_gas_distribution", dist.clone());
    let trace2 = ctl.as_ref().map(|m| m.receipt["validationTrace"].clone()).unwrap_or(Value::Null);
    r.measure("control_validation_trace", trace2.clone());
    r.check("the wallet's gas model for the WOTS+ VERIFY frame matches the gas each one used",
            g1 == lim1.predicted_gas && g2 == lim2.predicted_gas, json!({ "verify_frames": verify }));
    r.check("WOTS+ verification fits the VERIFY frame: the validation prefix [self_verify] within MAX_VERIFY_GAS (100,000, execution limits plus signature validation) and MAX_VERIFY_STATE_GAS",
            static1["static_rules_pass"] == true && tx2.mempool_static_check("")["static_rules_pass"] == true && g1 <= tx1.frames[0].execution_gas && g2 <= tx2.frames[0].execution_gas,
            json!({ "update": static1, "verify_frames": verify, "distribution": dist }));
    r.check("WOTS+ verification keeps EIP-8141's validation trace rules as chain/devnode.py models them: no banned opcode, storage read only from the sender, calls only to code",
            trace1["violations"] == json!(0) && trace2["violations"] == json!(0),
            json!({ "update_violations": trace1["violations"], "control_violations": trace2["violations"], "rules": trace1["rules"] }));
    r.notes.push("WOTS+ over keccak256 with n = 32, w = 16, len = 67 (wallet/src/wots.rs, wallet/contracts/WotsValidator.yul). Each signature is an ARBITRARY signature entry of 2,176 bytes over the canonical signature hash, which covers the next frame, wotsAdvance(next commitment).".into());
    done(r, &w, out, "test E, WOTS+ validator")
}

/// F. Keys off chain (ERC sections 4 and 4.1 at 1fd883a).
fn keys_off_chain(seed: &[u8; 32], out: &mut Produced) -> Value {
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
    out.address("test F", &wrong, &c, "invalid", Some("another receiver's meta-address, delivered against this receiver's commitment"));
    r.check("a meta-address that does not match the commitment (another receiver's) is refused, and nothing is paid",
            refused == Err(DeliveryError::Mismatch) && sender.entry(&registrant.address).is_none(), json!({ "delivery": format!("{refused:?}") }));
    let text = to_st("eth", &meta);
    let delivered = parse_st(&text).unwrap();
    let ok = sender.deliver(&registrant.address, &delivered);
    out.address("test F", &delivered, &c, "valid", None);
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
    out.address("test F", &meta, &c2, "invalid", Some("the old meta-address, delivered against the new commitment"));
    r.check("after the new commitment, the old meta-address is refused, though the sender still holds it, and nothing is paid from it",
            upd == EntryUpdate::Accepted && stale.is_none() && old_again == Err(DeliveryError::Mismatch),
            json!({ "update": format!("{upd:?}"), "redelivery_of_old": format!("{old_again:?}") }));
    let ok2 = sender.deliver(&registrant.address, &meta2);
    out.address("test F", &meta2, &c2, "valid", None);
    let p2 = pay_meta(&w.rpc, &w.c, &sender, &payer, &sender.entry(&registrant.address).unwrap(), ETHER, b"new order").unwrap();
    r.tx("the sender pays from the new meta-address", &p2.mined);
    let (got, _, _) = scan_chain(&w.rpc, &w.c, &recv, 0);
    r.check("the receiver finds it under ML-KEM-1024, now listed first",
            ok2.is_ok() && p2.suite == SECOND && got.iter().any(|(_, x)| x.stealth == p2.stealth && x.note.bytes() == b"new order"),
            json!({ "suite": p2.suite, "found": got.len() }));
    r.notes.push("The meta-address is handed to the sender in process here, in ERC-5564's text form; the channel is the receiver's choice (ERC section 4.1). The pause rule over a forged commitment after an ECDSA-break notice is checked off chain in tests/wallet.rs (version_3_commitment_follows_section_4_1), as test A checks it for a full entry.".into());
    r.notes.push("Scenario 1 registered the same two-suite entry in full (2,825 bytes) for 9,996,696 gas (2026-11-30-wallet-scenarios-5.json); the control here measures it again on this run's chain.".into());
    done(r, &w, out, "test F")
}

fn main() {
    let seed = run_seed();
    let t0 = Instant::now();
    // Test letters given as arguments run alone (B and C run together).
    let args: Vec<String> = std::env::args().skip(1).collect();
    let want = |t: &str| args.is_empty() || args.iter().any(|a| t.contains(a.as_str()));
    let mut out = vec![];
    let mut p = Produced::default();
    if want("A") {
        out.push(ecdsa_break(&sub_seed(&seed, b"A"), &mut p));
    }
    if want("BC") {
        let (b, c) = canaries(&sub_seed(&seed, b"BC"), &mut p);
        out.push(b);
        out.push(c);
    }
    if want("D") {
        out.push(leaking_implementation(&sub_seed(&seed, b"D"), &mut p));
    }
    if want("E") {
        out.push(account_secp256k1(&sub_seed(&seed, b"E"), &mut p));
        out.push(account_wots(&sub_seed(&seed, b"E WOTS+"), &mut p));
    }
    if want("F") {
        out.push(keys_off_chain(&sub_seed(&seed, b"F"), &mut p));
    }
    let seconds = t0.elapsed().saturating_sub(p.spent).as_secs_f64().round();
    let pass = out.iter().all(|s| s["pass"] == true);
    let path = record::write("erc-behaviour-tests", json!({
        "inputs": { "tests": if args.is_empty() { "all".to_string() } else { args.join(",") },
                    "erc": "erc/erc-agile-kem-suites.md, Test Cases", "suites": SUITES.iter().map(|s| json!({"id": s.id(), "name": s.name()})).collect::<Vec<_>>(),
                    "chain": "chain/devnode.py (execution-specs devnets/frames/1, fork bogota)", "keys": "from PQSAP_RUN_SEED or random; not recorded" },
        "machine": record::machine(),
        "seconds": seconds,
        "all_pass": pass,
        "tests": out,
        "profiles": p.profiles(),
        "produced": p.items,
    }));
    println!("{} {}", path.display(), if pass { "all pass" } else { "SOME CHECKS FAIL" });
}
