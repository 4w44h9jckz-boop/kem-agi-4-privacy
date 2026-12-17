//! The bytes an experiment produced, for `checklist/experiments/check.py` to read under the
//! delivery profile the experiment runs under (PLAN 12.3). A record gets two members:
//!
//! - `profiles`: each profile file its items name, repository-relative, with the profile's id
//!   as computed here: keccak256 of the RFC 8785 encoding of the file's `profile` member;
//! - `produced`: every ERC-5564 Announcement of the run's announcer and every ERC-6538
//!   StealthMetaAddressSet event of its registry, of any schemeId, read back from the chain at
//!   the end of each scenario or test; each meta-address delivered off chain against a version 3
//!   commitment; and each payment the profile cannot describe, as a gap.
//!
//! Each item carries `expect`, what the experiment meant the bytes to be under the profile:
//! `valid` for what the wallet sends and registers, and what a test marks for the bytes it
//! posts on purpose (`Produced::mark`). Each item is also read by the wallet's own decoders;
//! where the wallet reads it otherwise, the item gets a `note` naming the wallet's check.
//!
//! Included by the `scenarios`, `erc_behaviours` and `e2e` binaries with `#[path]`; the
//! library does not declare it.
#![allow(dead_code)]

use alloy_primitives::{FixedBytes, U256};
use alloy_sol_types::SolEvent;
use pqsap_wallet::chain::{hex0x, keccak, qty, unhex, Rpc};
use pqsap_wallet::demo::{Announcement, Contracts, StealthMetaAddressSet};
use pqsap_wallet::record;
use pqsap_wallet::spend::Address;
use pqsap_wallet::suite::Envelope;
use pqsap_wallet::suites::{by_id, SUITES};
use pqsap_wallet::wallet::{commitment, Entry, MetaAddress, SCHEME_ID};
use serde_json::{json, Map, Value};
use std::collections::HashMap;
use std::time::{Duration, Instant};

/// The wallet's delivery profile: ERC-5564 and ERC-6538 under schemeId 0x50514147, with
/// suites 0x01 (X-Wing) and 0x03 (ML-KEM-1024).
pub const WALLET: &str = "checklist/descriptors/profiles/wallet.json";

// ------------------------------------------------------------------------------------ profile ids

/// RFC 8785 (JCS) for descriptors: object members sorted by the UTF-16 code units of their
/// names, no whitespace, strings escaped as ECMAScript's JSON.stringify escapes them, integers
/// in decimal. Descriptors hold no floats. The members are sorted here, whatever order
/// serde_json keeps them in.
pub fn canonical(v: &Value) -> String {
    let mut out = String::new();
    put(v, &mut out);
    out
}

fn put(v: &Value, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => match (n.as_u64(), n.as_i64()) {
            (Some(u), _) => out.push_str(&u.to_string()),
            (_, Some(i)) => out.push_str(&i.to_string()),
            _ => panic!("descriptors hold no floats: {n}"),
        },
        Value::String(s) => put_str(s, out),
        Value::Array(a) => {
            out.push('[');
            for (i, x) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                put(x, out);
            }
            out.push(']');
        }
        Value::Object(o) => {
            let mut keys: Vec<&String> = o.keys().collect();
            keys.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
            out.push('{');
            for (i, k) in keys.into_iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                put_str(k, out);
                out.push(':');
                put(&o[k], out);
            }
            out.push('}');
        }
    }
}

fn put_str(s: &str, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A profile file (repository-relative), parsed.
pub fn profile_doc(rel: &str) -> Value {
    let p = record::repo_root().join(rel);
    serde_json::from_str(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))).unwrap()
}

/// A profile's id: `0x` and keccak256 of the RFC 8785 encoding of its `profile` member.
pub fn profile_id(rel: &str) -> String {
    hex0x(&keccak(canonical(&profile_doc(rel)["profile"]).as_bytes()))
}

/// The suite ids a profile lists.
pub fn listed_suites(rel: &str) -> Vec<u8> {
    profile_doc(rel)["profile"]["agility"]["suites"]
        .as_array()
        .map(|a| a.iter().filter_map(|s| u8::from_str_radix(s["id"].as_str()?.trim_start_matches("0x"), 16).ok()).collect())
        .unwrap_or_default()
}

// ------------------------------------------------------------------------------------ the wallet's own reading

/// The wallet's reading of an announcement: (verdict, the check that gives it).
fn wallet_announcement(scheme: U256, eph: &[u8], meta: &[u8]) -> (&'static str, String) {
    if scheme != U256::from(SCHEME_ID) {
        return ("outside", format!("the wallet scans schemeId {SCHEME_ID:#x} only"));
    }
    let Some(&id) = eph.first() else { return ("invalid", "Envelope::from_announcement: no suite id".into()) };
    let Some(s) = by_id(id) else { return ("skipped", format!("the wallet has no suite 0x{id:02x}")) };
    if meta.is_empty() {
        return ("invalid", "Envelope::from_announcement: metadata holds no view tag".into());
    }
    match Envelope::from_announcement(SUITES, eph, meta) {
        Some(_) => ("valid", "Envelope::from_announcement".into()),
        None => ("invalid", format!("Envelope::from_announcement: a {}-byte ciphertext, where suite 0x{id:02x} ({}) has {}", eph.len() - 1, s.name(), s.ct_len())),
    }
}

/// The wallet's reading of a registry entry.
fn wallet_entry(scheme: U256, b: &[u8]) -> (&'static str, String) {
    if scheme != U256::from(SCHEME_ID) {
        return ("outside", format!("the wallet reads schemeId {SCHEME_ID:#x} only"));
    }
    match Entry::decode(b) {
        Ok(_) => ("valid", "Entry::decode".into()),
        Err(e) => ("invalid", format!("Entry::decode (wallet/src/wallet.rs) gives MetaError::{e:?}")),
    }
}

/// The wallet's reading of a meta-address delivered against a version 3 commitment.
fn wallet_address(b: &[u8], c: &[u8]) -> (&'static str, String) {
    match MetaAddress::decode(b) {
        Err(e) => ("invalid", format!("MetaAddress::decode (wallet/src/wallet.rs) gives MetaError::{e:?}")),
        Ok(_) if commitment(b)[..] != *c => ("invalid", "Wallet::deliver: DeliveryError::Mismatch, its commitment differs".into()),
        Ok(_) => ("valid", "Wallet::deliver".into()),
    }
}

/// The note on an item the wallet reads otherwise than the experiment expects under the profile.
fn disagreement(expect: &str, (got, why): (&str, String)) -> Option<String> {
    match (expect, got) {
        (e, g) if e == g => None,
        ("valid", "invalid") => Some(format!("the profile's reading accepts these bytes and the wallet refuses them: {why}")),
        (_, g) => Some(format!("the wallet reads these bytes as {g}: {why}")),
    }
}

// ------------------------------------------------------------------------------------ the items

/// What an experiment meant one transaction's bytes to be, where it posts them on purpose.
#[derive(Clone)]
pub struct Mark {
    pub expect: &'static str,
    pub note: Option<String>,
    pub profile: Option<String>,
}

#[derive(Default)]
pub struct Produced {
    pub items: Vec<Value>,
    marks: HashMap<String, Mark>,
    /// The time spent reading back, which the record's `seconds` leave out.
    pub spent: Duration,
}

impl Produced {
    /// The bytes of transaction `tx` are meant to read as `expect` (rather than `valid`).
    pub fn mark(&mut self, tx: &str, expect: &'static str, note: Option<String>) {
        self.marks.insert(tx.to_lowercase(), Mark { expect, note, profile: None });
    }

    /// The bytes of transaction `tx` run under profile `profile`, and are meant to read as `expect`.
    pub fn mark_under(&mut self, tx: &str, profile: &str, expect: &'static str, note: Option<String>) {
        self.marks.insert(tx.to_lowercase(), Mark { expect, note, profile: Some(profile.into()) });
    }

    fn item(&self, tx: &str, place: &str, mut it: Value, wallet: (&'static str, String), default: &'static str) -> Value {
        let m = self.marks.get(&tx.to_lowercase());
        let expect = m.map(|m| m.expect).unwrap_or(default);
        let notes: Vec<String> = m.and_then(|m| m.note.clone()).into_iter().chain(disagreement(expect, wallet)).collect();
        it["profile"] = json!(m.and_then(|m| m.profile.clone()).unwrap_or_else(|| WALLET.into()));
        it["where"] = json!(place);
        it["expect"] = json!(expect);
        it["tx"] = json!(tx);
        if !notes.is_empty() {
            it["note"] = json!(notes.join(" "));
        }
        it
    }

    /// Every Announcement of `announcer` and every StealthMetaAddressSet of `registry`, of any
    /// schemeId, in blocks `from` to the latest, in the chain's order; `place` names the scenario
    /// or test of each transaction. Returns the last block read.
    pub fn chain_by_tx(&mut self, rpc: &Rpc, announcer: &Address, registry: &Address, from: u64, place: &dyn Fn(&str) -> String) -> u64 {
        let t = Instant::now();
        let to = rpc.block_number();
        let logs = |addr: &Address, topic0: &[u8]| {
            rpc.logs(json!({ "address": hex0x(addr), "fromBlock": format!("{from:#x}"), "toBlock": format!("{to:#x}"), "topics": [hex0x(topic0)] }))
        };
        let announcements = logs(announcer, Announcement::SIGNATURE_HASH.as_slice());
        let entries = logs(registry, StealthMetaAddressSet::SIGNATURE_HASH.as_slice());
        self.take(announcements, entries, place);
        self.spent += t.elapsed();
        to
    }

    /// Items from Announcement and StealthMetaAddressSet logs in the eth_getLogs format, in the
    /// chain's order.
    fn take(&mut self, announcements: Vec<Value>, entries: Vec<Value>, place: &dyn Fn(&str) -> String) {
        let topics = |l: &Value| -> Vec<FixedBytes<32>> {
            l["topics"].as_array().unwrap().iter().map(|t| FixedBytes::<32>::from_slice(&unhex(t.as_str().unwrap()))).collect()
        };
        let mut found: Vec<(u64, u64, Value)> = vec![];
        for l in announcements {
            let ev = Announcement::decode_raw_log(topics(&l), &unhex(l["data"].as_str().unwrap())).expect("an Announcement log");
            let tx = l["transactionHash"].as_str().unwrap();
            let default = if ev.schemeId == U256::from(SCHEME_ID) { "valid" } else { "outside" };
            let it = json!({ "kind": "announcement", "schemeId": format!("{:#x}", ev.schemeId), "stealthAddress": hex0x(ev.stealthAddress.as_slice()),
                             "ephemeralPubKey": hex0x(&ev.ephemeralPubKey), "metadata": hex0x(&ev.metadata) });
            let it = self.item(tx, &place(tx), it, wallet_announcement(ev.schemeId, &ev.ephemeralPubKey, &ev.metadata), default);
            found.push((qty(&l["blockNumber"]) as u64, qty(&l["logIndex"]) as u64, it));
        }
        for l in entries {
            let ev = StealthMetaAddressSet::decode_raw_log(topics(&l), &unhex(l["data"].as_str().unwrap())).expect("a StealthMetaAddressSet log");
            let tx = l["transactionHash"].as_str().unwrap();
            let default = if ev.schemeId == U256::from(SCHEME_ID) { "valid" } else { "outside" };
            let it = json!({ "kind": "registry-entry", "schemeId": format!("{:#x}", ev.schemeId), "bytes": hex0x(&ev.stealthMetaAddress),
                             "registrant": hex0x(ev.registrant.as_slice()) });
            let it = self.item(tx, &place(tx), it, wallet_entry(ev.schemeId, &ev.stealthMetaAddress), default);
            found.push((qty(&l["blockNumber"]) as u64, qty(&l["logIndex"]) as u64, it));
        }
        found.sort_by_key(|(b, i, _)| (*b, *i));
        self.items.extend(found.into_iter().map(|x| x.2));
    }

    /// Runs `run`, a scenario that starts its own chain and drops it before it returns, with
    /// the chain's log tap on: chain/devnode.py appends every mined log to the file env
    /// `PQSAP_DEVNODE_LOGS` names, and a node inherits the variable when the scenario starts
    /// it. Then reads the file's Announcement and StealthMetaAddressSet logs, of any emitter
    /// and any schemeId, as `chain_by_tx` reads the chain's, and deletes the file.
    pub fn tap<T>(&mut self, place: &str, run: impl FnOnce() -> T) -> T {
        const VAR: &str = "PQSAP_DEVNODE_LOGS";
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let path = std::env::temp_dir().join(format!("pqsap-logs-{}-{nanos}.jsonl", std::process::id()));
        assert!(std::env::var_os(VAR).is_none(), "{VAR} is already set");
        std::env::set_var(VAR, &path);
        let out = run();
        std::env::remove_var(VAR);
        let t = Instant::now();
        let text = std::fs::read_to_string(&path).unwrap_or_default();
        let _ = std::fs::remove_file(&path);
        let logs: Vec<Value> = text.lines().map(|l| serde_json::from_str(l).expect("a log line")).collect();
        let with = |topic0: &[u8]| -> Vec<Value> {
            logs.iter().filter(|l| l["topics"][0].as_str() == Some(hex0x(topic0).as_str())).cloned().collect()
        };
        let announcements = with(Announcement::SIGNATURE_HASH.as_slice());
        let entries = with(StealthMetaAddressSet::SIGNATURE_HASH.as_slice());
        self.take(announcements, entries, &|_| place.to_string());
        self.spent += t.elapsed();
        out
    }

    /// `chain_by_tx` with every transaction in one scenario or test.
    pub fn chain(&mut self, rpc: &Rpc, c: &Contracts, from: u64, place: &str) -> u64 {
        self.chain_by_tx(rpc, &c.announcer, &c.registry, from, &|_| place.to_string())
    }

    /// A meta-address delivered off chain against the version 3 entry `c`.
    pub fn address(&mut self, place: &str, meta: &[u8], c: &[u8], expect: &'static str, note: Option<&str>) {
        let notes: Vec<String> = note.map(String::from).into_iter().chain(disagreement(expect, wallet_address(meta, c))).collect();
        let mut it = json!({ "kind": "address", "profile": WALLET, "where": place, "expect": expect, "bytes": hex0x(meta), "commitment": hex0x(c) });
        if !notes.is_empty() {
            it["note"] = json!(notes.join(" "));
        }
        self.items.push(it);
    }

    /// A payment the profile cannot describe (PLAN 12.4), with what identifies it.
    pub fn gap(&mut self, place: &str, reason: &str, detail: Value) {
        let mut it = json!({ "kind": "gap", "where": place, "expect": "gap", "reason": reason });
        if let (Value::Object(o), Value::Object(d)) = (&mut it, detail) {
            o.extend(d);
        }
        self.items.push(it);
    }

    /// The record's `profiles`: the wallet profile and every profile an item names, with their ids.
    pub fn profiles(&self) -> Value {
        let mut m = Map::new();
        for p in std::iter::once(WALLET).chain(self.items.iter().filter_map(|it| it["profile"].as_str())) {
            if !m.contains_key(p) {
                m.insert(p.to_string(), json!(profile_id(p)));
            }
        }
        Value::Object(m)
    }
}
