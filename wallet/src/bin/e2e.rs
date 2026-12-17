//! The end-to-end run of PLAN.md section 5: from a clean chain, one receiver
//! through every step of the swap (prepare, pay, detect, decide, switch,
//! migrate, retire) on one chain and one wallet state, recording each step's
//! transactions, timings and wallet state in bench/results/<date>-e2e.json.
//!
//! The Railgun legs (pay and switch inside Railgun) run railgun/e2e-leg.mjs
//! against the same chain when railgun/ is built (see railgun/README.md); without
//! it they are recorded as not run and the run does not pass.
//!
//! The record also names the delivery profile the wallet's payments run under and lists
//! every announcement and registry entry of the run, read back from the chain at its end
//! (wallet/src/produced.rs), then the envelopes and addresses the Railgun legs list under
//! Railgun's profiles, for checklist/experiments/check.py.
//!
//! Usage: cargo run --release --bin e2e

#[path = "../produced.rs"]
mod produced;

use pqsap_wallet::chain::{self, hex0x, Rpc};
use pqsap_wallet::demo::*;
use pqsap_wallet::frame::{self, current_signer, deploy_frame, frame_receipts, new_tx, register_frame, rotate_frame, self_verify_frame, send_frame};
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::spend::{frame_account_address, Address};
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{Receiver, Wallet};
use produced::Produced;
use serde_json::{json, Value};
use std::collections::HashMap;
use std::time::Instant;

const XWING: u8 = 0x01;
/// The second suite: ML-KEM-1024 (`0x02`, ML-KEM-768 + FrodoKEM-640, is the ERC's candidate).
const SECOND: u8 = 0x03;

struct E2e {
    steps: Vec<Value>,
    cur: Option<Run>,
}

impl E2e {
    fn step(&mut self, name: &str) -> &mut Run {
        if let Some(r) = self.cur.take() {
            self.steps.push(r.done());
        }
        self.cur = Some(Run::new(name));
        self.cur.as_mut().unwrap()
    }
    fn finish(mut self) -> Vec<Value> {
        if let Some(r) = self.cur.take() {
            self.steps.push(r.done());
        }
        self.steps
    }
}

fn wallet_state(name: &str, w: &Wallet) -> Value {
    json!({ "wallet": name, "deny": w.deny.iter().collect::<Vec<_>>(),
            "advertised": w.receiver.as_ref().map(|r| r.advertised.clone()),
            "keys_held": w.receiver.as_ref().map(|r| r.keys.iter().map(|k| k.id).collect::<Vec<_>>()) })
}

/// The Railgun leg of a step, run by railgun/e2e-leg.mjs on the same chain.
/// Keys go through the environment, never on the command line.
fn railgun_leg(url: &str, step: &str, seed: &[u8; 32], state_dir: &std::path::Path) -> Option<Value> {
    let root = record::repo_root();
    let script = root.join("railgun/e2e-leg.mjs");
    if !script.exists() {
        return None;
    }
    let out = std::process::Command::new("node")
        .arg(&script)
        .arg(step)
        .arg(url)
        .arg(state_dir)
        .env("RAILGUN_E2E_SEED", hex::encode(sub_seed(seed, b"railgun")))
        .env("RAILGUN_PK", hex0x(&account(seed, "railgun funder").sk.to_bytes()))
        .output()
        .ok()?;
    let v: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|_| {
        json!({ "pass": false, "error": String::from_utf8_lossy(&out.stderr).chars().take(4000).collect::<String>() })
    });
    Some(v)
}

/// Records a Railgun leg's checks and transactions in step `r`, and moves the bytes it produced
/// (its `produced` items) to `legs`, for the record's `produced` list.
fn record_railgun(r: &mut Run, what: &str, leg: Option<Value>, legs: &mut Vec<Value>) {
    match leg {
        Some(mut v) => {
            if let Some(Value::Array(items)) = v.as_object_mut().and_then(|o| o.remove("produced")) {
                legs.extend(items);
            }
            if let Some(o) = v.as_object_mut() {
                o.remove("profiles");
            }
            let pass = v["pass"] == true;
            r.check(what, pass, v.clone());
            if let Some(txs) = v["transactions"].as_array() {
                r.txs.extend(txs.iter().cloned());
            }
        }
        None => r.check(what, false, json!({ "error": "railgun/e2e-leg.mjs not present: the Railgun leg did not run" })),
    }
}

fn main() {
    let seed = run_seed();
    let t0 = Instant::now();
    let mut e = E2e { steps: vec![], cur: None };
    let mut legs: Vec<Value> = vec![];

    // Accounts and the receiver's frame account (signer K0).
    let k0 = account(&seed, "receiver signing key 0");
    let k1 = account(&seed, "receiver signing key 1");
    let receiver_account = frame_account_address(&k0.address);
    let funded: Vec<_> = ["deployer", "sender a", "sender b", "poster", "claimant", "relayer", "faucet", "railgun funder"]
        .iter()
        .map(|l| (account(&seed, l).address, 1_000 * ETHER))
        .collect();
    let node = Devnode::start(&funded, &frame::genesis_alloc());
    let rpc = Rpc::new(&node.url);
    let state_dir = std::env::temp_dir().join(format!("e2e-{}", hex::encode(&sub_seed(&seed, b"dir")[..6])));
    std::fs::create_dir_all(&state_dir).unwrap();

    // ---------------------------------------------------------------- prepare
    let r = e.step("prepare");
    let c = deploy_all(&rpc, &account(&seed, "deployer"), &mut r.txs);
    let suites_at_prepare: Vec<u8> = SUITES.iter().map(|s| s.id()).collect();
    let mut receiver = Wallet { receiver: Some(Receiver::from_seed(&sub_seed(&seed, b"receiver view keys"), &[XWING, SECOND])), ..Default::default() };
    let mut sender_a = Wallet::default();
    let mut sender_b = Wallet::default();
    let poster = account(&seed, "poster");
    // Every watching wallet trusts this one poster for X-Wing (N = 1).
    receiver = trusting(receiver, XWING, &[poster.address]);
    sender_a = trusting(sender_a, XWING, &[poster.address]);
    sender_b = trusting(sender_b, XWING, &[poster.address]);
    let canary = post_canary_keeping_secret(&rpc, &c, &poster, XWING, &mut r.txs);
    let fund = chain::send(&rpc, &account(&seed, "faucet"), Some(&receiver_account), 10 * ETHER, &[], 0).unwrap();
    r.tx("fund the receiver's frame account at its counterfactual address", &fund);
    let entry0 = receiver.receiver.as_ref().unwrap().meta_address().to_bytes();
    let mut tx = new_tx(&rpc, &receiver_account, vec![deploy_frame(&k0.address), self_verify_frame(), register_frame(&c, &entry0)]);
    tx.sign(&k0);
    let m = send_frame(&rpc, &tx).expect("prepare frame transaction");
    r.tx("receiver's frame account: deploy, verify, register X-Wing then ML-KEM-1024 (one frame transaction)", &m);
    r.measure("receiver_frame_account", json!(hex0x(&receiver_account)));
    r.check("registry entry lists X-Wing then ML-KEM-1024",
            lookup(&rpc, &c, &receiver_account).map(|x| x.suites.iter().map(|s| s.0).collect::<Vec<_>>()) == Some(vec![XWING, SECOND]),
            json!({ "entry_bytes": entry0.len(), "frames": frame_receipts(&m) }));
    r.check("both suites are already in the wallet", suites_at_prepare.contains(&XWING) && suites_at_prepare.contains(&SECOND), json!({ "suites": suites_at_prepare }));
    let rg = railgun_leg(&node.url, "prepare", &seed, &state_dir);
    record_railgun(r, "Railgun deployed on the same chain; the receiver's Railgun wallet lists the X-Wing-like hybrid and the second suite", rg, &mut legs);
    let code_after_prepare: Vec<(Address, Vec<u8>)> = [c.announcer, c.registry, c.pay, c.canary, receiver_account].iter().map(|a| (*a, rpc.code(a))).collect();
    let block_after_prepare = rpc.block_number();
    r.measure("wallet_state", json!([wallet_state("receiver", &receiver), wallet_state("sender a", &sender_a), wallet_state("sender b", &sender_b)]));

    // ---------------------------------------------------------------- pay
    let r = e.step("pay");
    let pay1 = pay_registrant(&rpc, &c, &sender_a, &account(&seed, "sender a"), &receiver_account, ETHER, b"pay: X-Wing").unwrap();
    r.tx("sender a pays the receiver under X-Wing (SAP)", &pay1.mined);
    let (found, n, us) = scan_chain(&rpc, &c, &receiver, 0);
    let p1 = found.iter().find(|(a, _)| a.stealth == pay1.stealth).map(|x| x.1.clone());
    r.check("SAP: paid under X-Wing and found by scanning", pay1.suite == XWING && p1.is_some(), json!({ "entries": n, "scan_us_per_entry": us }));
    let spend1 = spend(&rpc, p1.as_ref().unwrap(), &account(&seed, "faucet").address).unwrap();
    r.tx("receiver spends it", &spend1);
    r.check("SAP: spend succeeds", spend1.status, json!({}));
    record_railgun(r, "Railgun: a transfer under the X-Wing-like hybrid, proved, mined, found and spent", railgun_leg(&node.url, "pay", &seed, &state_dir), &mut legs);

    // ---------------------------------------------------------------- detect
    let r = e.step("detect");
    let cm = claim_canary(&rpc, &c, &account(&seed, "claimant"), &canary);
    r.tx("X-Wing's canary is claimed", &cm);
    let watchers: Vec<Vec<u8>> = [&mut receiver, &mut sender_a, &mut sender_b]
        .into_iter()
        .map(|w| watch_canaries(&rpc, &c, w, 0))
        .collect();
    r.check("every watching wallet sees the claim from the chain alone", watchers.iter().all(|d| d == &vec![XWING]), json!({ "denied_by_each_wallet": watchers }));

    // ---------------------------------------------------------------- decide
    let r = e.step("decide");
    let before = rpc.block_number();
    let all_deny = [&receiver, &sender_a, &sender_b].iter().all(|w| w.deny.contains(&XWING));
    r.check("each wallet has X-Wing on its own deny list", all_deny, json!([wallet_state("receiver", &receiver), wallet_state("sender a", &sender_a), wallet_state("sender b", &sender_b)]));
    r.check("no global switch and no admin key: deciding sent no transaction", rpc.block_number() == before,
            json!({ "contracts_have_no_owner": "ERC5564Announcer, ERC6538Registry, StealthPay and SuiteCanary have no owner or admin function" }));

    // ---------------------------------------------------------------- switch
    let r = e.step("switch");
    let nonce_before = rpc.nonce(&receiver_account);
    let entry_before = lookup_bytes(&rpc, &c, &receiver_account);
    let pay2 = pay_registrant(&rpc, &c, &sender_b, &account(&seed, "sender b"), &receiver_account, ETHER, b"switch: second suite").unwrap();
    r.tx("sender b pays the receiver; X-Wing denied, the second suite is used", &pay2.mined);
    let (found, _, _) = scan_chain(&rpc, &c, &receiver, 0);
    r.check("new payments use the second suite and are found", pay2.suite == SECOND && found.iter().any(|(a, _)| a.stealth == pay2.stealth), json!({ "suite": pay2.suite }));
    let code_now: Vec<(Address, Vec<u8>)> = code_after_prepare.iter().map(|(a, _)| (*a, rpc.code(a))).collect();
    r.check("no receiver transaction and no contract change",
            rpc.nonce(&receiver_account) == nonce_before && lookup_bytes(&rpc, &c, &receiver_account) == entry_before && code_now == code_after_prepare,
            json!({ "receiver_nonce": nonce_before }));
    record_railgun(r, "Railgun: the post-quantum half switched to FrodoKEM-640, with no contract or circuit change", railgun_leg(&node.url, "switch", &seed, &state_dir), &mut legs);

    // ---------------------------------------------------------------- migrate
    let r = e.step("migrate");
    // A fresh viewing key for the second suite; the spend key stays the receiver's.
    let fresh = Receiver::from_seed(&sub_seed(&seed, b"receiver view keys after migration"), &[SECOND]);
    let entry1 = pqsap_wallet::wallet::MetaAddress::v1(receiver.receiver.as_ref().unwrap().spend_pub(), vec![(SECOND, fresh.keys[0].pk.clone())]).to_bytes();
    let mut tx = new_tx(&rpc, &receiver_account, vec![self_verify_frame(), rotate_frame(&receiver_account, &k1.address), register_frame(&c, &entry1)]);
    tx.sign(&k0);
    let m = send_frame(&rpc, &tx).unwrap();
    r.tx("ONE frame transaction: verify with K0, rotate to K1, replace the registry entry", &m);
    r.check("one transaction rotated the key and replaced the entry",
            m.status && current_signer(&rpc, &receiver_account) == Some(k1.address) && lookup_bytes(&rpc, &c, &receiver_account) == entry1,
            json!({ "gas_used": m.gas_used.to_string(), "frames": frame_receipts(&m) }));
    let forged_entry = Receiver::from_seed(&sub_seed(&seed, b"attacker"), &[XWING]).meta_address().to_bytes();
    let digest = on_behalf_digest(&rpc, &c, &receiver_account, &forged_entry);
    let relayer = account(&seed, "relayer");
    let call = alloy_sol_types::SolCall::abi_encode(&registerKeysOnBehalfCall {
        registrant: a(&receiver_account),
        schemeId: alloy_primitives::U256::from(pqsap_wallet::wallet::SCHEME_ID),
        signature: k0.sign_rsv(&digest).into(),
        stealthMetaAddress: forged_entry.clone().into(),
    });
    let forged = chain::send(&rpc, &relayer, Some(&c.registry), 0, &call, 2_000_000).unwrap();
    r.tx("forged registerKeysOnBehalf signed by the rotated-out key K0", &forged);
    r.check("the forged registry write is refused", !forged.status && lookup_bytes(&rpc, &c, &receiver_account) == entry1, json!({}));
    // The receiver advertises the new key and keeps the old ones for scanning.
    if let Some(rcv) = receiver.receiver.as_mut() {
        rcv.keys.insert(0, fresh.keys[0].clone());
        rcv.advertised = vec![SECOND];
    }
    r.measure("wallet_state", json!([wallet_state("receiver", &receiver)]));

    // ---------------------------------------------------------------- retire
    let r = e.step("retire");
    receiver.receiver.as_mut().unwrap().retire(XWING);
    let pay3 = pay_registrant(&rpc, &c, &Wallet::default(), &account(&seed, "sender a"), &receiver_account, ETHER, b"after migration").unwrap();
    r.tx("a wallet that never denied X-Wing pays after the migration", &pay3.mined);
    r.check("nothing new under X-Wing: even a wallet without the deny list uses the second suite", pay3.suite == SECOND, json!({ "suite": pay3.suite }));
    let (found, n, _) = scan_chain(&rpc, &c, &receiver, 0);
    let summary: Vec<Value> = found.iter().map(|(a, p)| json!({ "block": a.block, "suite": p.suite, "exposed": p.exposed, "note": String::from_utf8_lossy(p.note.bytes()) })).collect();
    let xwing_found = found.iter().filter(|(_, p)| p.suite == XWING).count();
    r.check("old X-Wing payments are still found, as public", xwing_found == 1 && found.iter().filter(|(_, p)| p.suite == XWING).all(|(_, p)| p.exposed), json!(summary));
    r.check("nothing lost: every payment to the receiver is found", found.len() == 3, json!({ "entries": n, "found": found.len() }));
    let xwing_after_detect = announcements(&rpc, &c, 0).iter().filter(|x| x.block > cm.block && x.eph.first() == Some(&XWING)).count();
    r.check("no X-Wing announcement after the canary", xwing_after_detect == 0, json!({}));
    let deployments_after_prepare = (block_after_prepare + 1..=rpc.block_number())
        .filter(|b| {
            let blk = rpc.call("eth_getBlockByNumber", json!([format!("0x{b:x}"), true])).unwrap();
            blk["transactions"].as_array().unwrap().iter().any(|t| {
                // A contract creation, or a frame transaction with a deploy frame.
                let created = !rpc.receipt(t["hash"].as_str().unwrap())["contractAddress"].is_null();
                let factory = hex0x(&pqsap_wallet::spend::FRAME_FACTORY);
                let deploy_frame = t["frames"].as_array().map(|fs| fs.iter().any(|f| f["target"].as_str() == Some(factory.as_str()))).unwrap_or(false);
                created || deploy_frame
            })
        })
        .count();
    r.check("no code was added after prepare: no deployment, the same suites in the wallet",
            deployments_after_prepare == 0 && SUITES.iter().map(|s| s.id()).collect::<Vec<_>>() == suites_at_prepare, json!({}));
    r.measure("wallet_state", json!([wallet_state("receiver", &receiver), wallet_state("sender a", &sender_a), wallet_state("sender b", &sender_b)]));

    let steps = e.finish();
    let seconds = t0.elapsed().as_secs_f64().round();
    // What the run put on chain, each item under the step whose transaction it is.
    let step_of: HashMap<String, String> = steps.iter()
        .flat_map(|s| s["transactions"].as_array().cloned().unwrap_or_default().into_iter()
            .filter_map(|t| Some((t["hash"].as_str()?.to_lowercase(), format!("e2e, {}", s["scenario"].as_str().unwrap_or("?"))))))
        .collect();
    let mut p = Produced::default();
    p.chain_by_tx(&rpc, &c.announcer, &c.registry, 0, &|tx| step_of.get(&tx.to_lowercase()).cloned().unwrap_or_else(|| "e2e".into()));
    p.items.extend(legs);
    let pass = steps.iter().all(|s| s["pass"] == true);
    let path = record::write("e2e", json!({
        "inputs": { "suites": SUITES.iter().map(|s| json!({"id": s.id(), "name": s.name()})).collect::<Vec<_>>(),
                    "chain": "chain/devnode.py (execution-specs devnets/frames/1, fork bogota), one chain for the whole run",
                    "keys": "from PQSAP_RUN_SEED or random; not recorded" },
        "machine": record::machine(),
        "seconds": seconds,
        "all_pass": pass,
        "steps": steps,
        "profiles": p.profiles(),
        "produced": p.items,
    }));
    drop(node);
    let _ = std::fs::remove_dir_all(&state_dir);
    println!("{} {}", path.display(), if pass { "all pass" } else { "SOME CHECKS FAIL" });
}
