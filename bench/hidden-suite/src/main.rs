//! PLAN 10.3, the cost of hiding the suite id: a measurement. Envelopes with no suite id, padded
//! to the longest ciphertext the wallet knows (`hidden_suite`), scanned by trying each listed
//! suite, against today's envelope scanned by the wallet's own `Wallet::scan`.
//!
//! 1. Consistency: with no padding, the hidden form's sender gives the wallet's envelope.
//! 2. Checks, on `envelopes` payments to four receivers listing X-Wing and ML-KEM-1024, ML-KEM-1024
//!    and X-Wing, X-Wing alone, and ML-KEM-1024 alone: every receiver scans every envelope in
//!    both forms; each payment must be found by its receiver alone, under its suite, with its
//!    note. In the hidden form every key a receiver holds is tried on every envelope, and each
//!    trial is counted by whether the key's suite is the envelope's: how often the view tag
//!    passes, the AEAD opens the note (tried on every trial, with the announced address as
//!    `bind`), and, after a view tag pass, the stealth address matches.
//! 3. Timing, per entry, in `rounds` rounds of `per-kind` entries of each kind, for one receiver
//!    listing X-Wing, ML-KEM-1024, or both: today's envelope by `Wallet::scan`, the hidden form,
//!    and today's envelope through the hidden form's code (`Scanner::scan_visible`, a control).
//! 4. An observation beyond the plan: whether the padded field still shows its suite, by two
//!    tests on its bytes.
//!
//! Usage: cargo run --release -- [envelopes] [rounds] [per-kind]
//! Writes bench/results/<date>-hidden-suite.json.

use hidden_suite::{ad, pad_len, send, tag_of, tweak_of, Hidden, Scanner};
use k256::ProjectivePoint;
use pqsap_wallet::record;
use pqsap_wallet::sap::Aead;
use pqsap_wallet::spend::{address_of, note_key, Address, NoteAead, SPEND_EOA};
use pqsap_wallet::suite::{random_seed, Note};
use pqsap_wallet::suites::{by_id, SUITES};
use pqsap_wallet::wallet::{Receiver, Wallet};
use serde_json::{json, Value};
use std::hint::black_box;
use std::time::Instant;

/// The note every envelope seals: a token address (20) and an amount (32), as in `measure`.
const NOTE_LEN: usize = 52;
const XWING: u8 = 0x01;
const MLKEM1024: u8 = 0x03;
/// ML-KEM-1024's `c1`: 4 polynomials of 256 coefficients, 11 bits each (FIPS 203, d_u = 11).
const MLKEM1024_C1_BYTES: usize = 4 * 256 * 11 / 8;
const Q: u32 = 3329;

fn loadavg() -> String {
    std::fs::read_to_string("/proc/loadavg").map(|s| s.trim().to_string()).unwrap_or_default()
}

fn hex_id(id: u8) -> String {
    format!("0x{id:02x}")
}

fn pk(r: &Receiver, id: u8) -> &[u8] {
    &r.keys.iter().find(|k| k.id == id).expect("a key for the suite").pk
}

fn note() -> Vec<u8> {
    (0..NOTE_LEN).map(|_| rand::random()).collect()
}

/// Trials of one kind: a key tried on an envelope.
#[derive(Default)]
struct Trials {
    trials: u64,
    tag: u64,
    aead: u64,
    tag_and_address: u64,
}

impl Trials {
    fn json(&self, expect_all: bool) -> Value {
        let n = self.trials as f64;
        let p = 1.0 / 256.0;
        let expected = n * p;
        let z = if n > 0.0 { (self.tag as f64 - expected) / (n * p * (1.0 - p)).sqrt() } else { 0.0 };
        let mut v = json!({ "trials": self.trials, "view_tag_passes": self.tag, "aead_opens": self.aead,
                            "view_tag_and_address_pass": self.tag_and_address });
        if !expect_all {
            v["view_tag_passes_expected_by_chance"] = json!((expected * 10.0).round() / 10.0);
            v["view_tag_rate"] = json!(if n > 0.0 { self.tag as f64 / n } else { 0.0 });
            v["view_tag_z_score"] = json!((z * 100.0).round() / 100.0);
        }
        v
    }
}

/// What a form's scans made of the payments.
#[derive(Default)]
struct Outcomes {
    payments: u64,
    found_correctly: u64,
    missed: u64,
    found_under_another_suite: u64,
    note_not_as_sent: u64,
    found_by_another_receiver: u64,
}

impl Outcomes {
    fn take(&mut self, own: bool, sent_suite: u8, sent_note: &[u8], got: Option<(u8, Note)>) {
        match (own, got) {
            (true, None) => self.missed += 1,
            (true, Some((suite, _))) if suite != sent_suite => self.found_under_another_suite += 1,
            (true, Some((_, n))) if n != Note::Opened(sent_note.to_vec()) => self.note_not_as_sent += 1,
            (true, Some(_)) => self.found_correctly += 1,
            (false, Some(_)) => self.found_by_another_receiver += 1,
            (false, None) => {}
        }
    }
    fn json(&self) -> Value {
        json!({ "payments": self.payments, "found_by_their_receiver_under_their_suite_with_their_note": self.found_correctly,
                "missed": self.missed, "found_under_another_suite": self.found_under_another_suite,
                "note_not_as_sent": self.note_not_as_sent, "found_by_another_receiver": self.found_by_another_receiver })
    }
}

/// Compress_11 (FIPS 203) of every `x` mod q: the 11-bit values with two preimages.
fn compress11_doubles() -> Vec<bool> {
    let mut count = [0u8; 2048];
    for x in 0..Q {
        count[((((x << 11) + Q / 2) / Q) & 2047) as usize] += 1;
    }
    count.iter().map(|c| *c == 2).collect()
}

/// The 11-bit little-endian groups of `field` wholly inside bytes `from..to`, at ML-KEM-1024's
/// `c1` alignment: the share whose value has two preimages under Compress_11.
fn doubles_share(field: &[u8], from: usize, to: usize, doubles: &[bool]) -> f64 {
    let bit = |i: usize| (field[i / 8] >> (i % 8)) & 1;
    let (first, last) = ((8 * from).div_ceil(11), 8 * to / 11);
    let mut d = 0;
    for c in first..last {
        let v = (0..11).fold(0usize, |v, j| v | (bit(11 * c + j) as usize) << j);
        d += doubles[v] as usize;
    }
    d as f64 / (last - first) as f64
}

#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// Today's envelope, scanned by `Wallet::scan`.
    Today,
    /// The hidden form, scanned by `Scanner::scan`.
    Hidden,
    /// Today's envelope, scanned by `Scanner::scan_visible`.
    Control,
}

impl Form {
    fn name(self) -> &'static str {
        match self {
            Form::Today => "today",
            Form::Hidden => "hidden",
            Form::Control => "today_through_the_hidden_forms_code",
        }
    }
}

/// An announcement: stealth address, `ephemeralPubKey`, `metadata`.
type Ann = (Address, Vec<u8>, Vec<u8>);

struct Kind {
    name: String,
    own: bool,
    suite: u8,
}

struct Config {
    form: Form,
    list: Vec<u8>,
    wallet: Wallet,
    scanner: Scanner,
    kinds: Vec<Kind>,
}

impl Config {
    fn scan(&self, a: &Ann) -> bool {
        match self.form {
            Form::Today => self.wallet.scan(&a.0, &a.1, &a.2).is_some(),
            Form::Hidden => self.scanner.scan(&a.0, &a.1, &a.2).is_some(),
            Form::Control => self.scanner.scan_visible(&a.0, &a.1, &a.2).is_some(),
        }
    }
}

fn round3(x: f64) -> f64 {
    (x * 1000.0).round() / 1000.0
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = v.len();
    if n % 2 == 1 { v[n / 2] } else { (v[n / 2 - 1] + v[n / 2]) / 2.0 }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let envelopes: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(20_000);
    let rounds: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(25);
    let per_kind: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(64);
    let pad = pad_len(SUITES);
    let load_start = loadavg();
    let started = Instant::now();

    // 1. Consistency with the wallet's sender.
    let consistency_cases = 200;
    let mut consistency_equal = 0;
    for s in SUITES {
        for _ in 0..consistency_cases {
            let r = Receiver::from_seed(&random_seed(), &[s.id()]);
            let (seed, n) = (random_seed(), note());
            let (st, env) = s.send_under(pk(&r, s.id()), SPEND_EOA, &r.spend_pub(), &n, &seed).unwrap();
            let (st2, h) = send(*s, pk(&r, s.id()), &r.spend_pub(), &n, &seed, s.ct_len()).unwrap();
            consistency_equal += ((st, env.ct, env.tag, env.sealed) == (st2, h.field, h.tag, h.sealed)) as usize;
        }
    }
    eprintln!("consistency: {consistency_equal} of {} equal", consistency_cases * SUITES.len());

    // 2. Checks.
    let lists: [&[u8]; 4] = [&[XWING, MLKEM1024], &[MLKEM1024, XWING], &[XWING], &[MLKEM1024]];
    let receivers: Vec<Receiver> = lists.iter().map(|l| Receiver::from_seed(&random_seed(), l)).collect();
    let wallets: Vec<Wallet> = receivers.iter().map(|r| Wallet { receiver: Some(r.clone()), ..Default::default() }).collect();
    let scanners: Vec<Scanner> = receivers.iter().map(|r| Scanner::of(r, pad)).collect();
    let spend_pubs: Vec<ProjectivePoint> = receivers.iter().map(|r| r.spend_pub()).collect();
    // Trials by (the envelope is the receiver's, the key's suite is the envelope's).
    let mut trials: [[Trials; 2]; 2] = Default::default();
    let (mut today, mut hidden) = (Outcomes::default(), Outcomes::default());
    let mut by_suite = std::collections::BTreeMap::<u8, u64>::new();
    // The observation: per suite, envelopes, top bit of byte 1119 set, share of 11-bit doubles
    // (summed), and envelopes classified as ML-KEM-1024.
    let doubles = compress11_doubles();
    let n_doubles = doubles.iter().filter(|d| **d).count();
    let p_uniform = n_doubles as f64 / 2048.0;
    let p_mlkem = 2.0 * n_doubles as f64 / Q as f64;
    let threshold = (p_uniform + p_mlkem) / 2.0;
    let xwing_ct = by_id(XWING).unwrap().ct_len();
    let mut observed = std::collections::BTreeMap::<u8, (u64, u64, f64, u64, u64)>::new();
    let t_checks = Instant::now();
    for j in 0..envelopes {
        if j % 2000 == 0 {
            eprintln!("checks: {j} of {envelopes}");
        }
        let owner = rand::random::<usize>() % receivers.len();
        let id = lists[owner][rand::random::<usize>() % lists[owner].len()];
        *by_suite.entry(id).or_default() += 1;
        let s = by_id(id).unwrap();
        let n = note();
        let r = &receivers[owner];
        let (st_h, h): (Address, Hidden) = send(s, pk(r, id), &r.spend_pub(), &n, &random_seed(), pad).unwrap();
        let (st_t, env) = s.send_under(pk(r, id), SPEND_EOA, &r.spend_pub(), &n, &random_seed()).unwrap();
        let (h_meta, t_eph, t_meta) = (h.metadata(), env.ephemeral_pub_key(), env.metadata());
        today.payments += 1;
        hidden.payments += 1;
        for y in 0..receivers.len() {
            let own = y == owner;
            let sc = &scanners[y];
            let got = sc.scan_observed(&st_h, &h.field, &h_meta, true, |ki, ss| {
                let key_suite = sc.keys[ki].suite.id();
                let t = &mut trials[own as usize][(key_suite == id) as usize];
                t.trials += 1;
                t.aead += NoteAead::dec(&note_key(ss), &ad(key_suite, &h.field, h.tag, &st_h), &h.sealed).is_some() as u64;
                if tag_of(ss) == h.tag {
                    t.tag += 1;
                    let addr = tweak_of(ss).map(|tw| address_of(&(spend_pubs[y] + ProjectivePoint::GENERATOR * tw)));
                    t.tag_and_address += (addr == Some(st_h)) as u64;
                }
            });
            hidden.take(own, id, &n, got.map(|f| (f.suite, f.note)));
            let got = wallets[y].scan(&st_t, &t_eph, &t_meta);
            today.take(own, id, &n, got.map(|p| (p.suite, p.note)));
        }
        let o = observed.entry(id).or_default();
        let top = h.field[xwing_ct - 1] & 0x80 != 0;
        let share = doubles_share(&h.field, xwing_ct, MLKEM1024_C1_BYTES, &doubles);
        o.0 += 1;
        o.1 += top as u64;
        o.2 += share;
        o.3 += (share > threshold) as u64;
        o.4 += (top || share > threshold) as u64;
    }
    let checks_s = t_checks.elapsed().as_secs_f64();
    eprintln!("checks: {checks_s:.0} s");

    // 3. Timing.
    let me = random_seed();
    let other = Receiver::from_seed(&random_seed(), &[XWING, MLKEM1024]);
    let me_both = Receiver::from_seed(&me, &[XWING, MLKEM1024]);
    // Entries by (form is hidden, kind name): `per_kind` announcements each.
    let mut entries = std::collections::BTreeMap::<(bool, String), Vec<Ann>>::new();
    let mut bytes = std::collections::BTreeMap::<(bool, u8), usize>::new();
    for &id in &[XWING, MLKEM1024] {
        let s = by_id(id).unwrap();
        for (own, r) in [(false, &other), (true, &me_both)] {
            let kind = format!("{}_{}", if own { "receivers" } else { "not_receivers" }, hex_id(id));
            for _ in 0..per_kind {
                let n = note();
                let (st, h) = send(s, pk(r, id), &r.spend_pub(), &n, &random_seed(), pad).unwrap();
                bytes.insert((true, id), h.to_bytes().len());
                entries.entry((true, kind.clone())).or_default().push((st, h.field.clone(), h.metadata()));
                let (st, env) = s.send_under(pk(r, id), SPEND_EOA, &r.spend_pub(), &n, &random_seed()).unwrap();
                bytes.insert((false, id), env.to_bytes().len());
                entries.entry((false, kind.clone())).or_default().push((st, env.ephemeral_pub_key(), env.metadata()));
            }
        }
    }
    let mut configs = Vec::new();
    for form in [Form::Today, Form::Hidden, Form::Control] {
        for list in [vec![XWING], vec![MLKEM1024], vec![XWING, MLKEM1024]] {
            let r = Receiver::from_seed(&me, &list);
            let mut kinds = Vec::new();
            for &id in &[XWING, MLKEM1024] {
                kinds.push(Kind { name: format!("not_receivers_{}", hex_id(id)), own: false, suite: id });
            }
            for &id in &list {
                kinds.push(Kind { name: format!("receivers_{}", hex_id(id)), own: true, suite: id });
            }
            configs.push(Config {
                form,
                list,
                wallet: Wallet { receiver: Some(r.clone()), ..Default::default() },
                scanner: Scanner::of(&r, pad),
                kinds,
            });
        }
    }
    // samples[config][kind] pooled; round_means[config][kind][round].
    let mut samples: Vec<Vec<Vec<f64>>> = configs.iter().map(|c| c.kinds.iter().map(|_| Vec::new()).collect()).collect();
    let mut round_means: Vec<Vec<Vec<f64>>> = configs.iter().map(|c| c.kinds.iter().map(|_| Vec::new()).collect()).collect();
    let mut wrong_results = vec![0u64; configs.len()];
    let load_timing_start = loadavg();
    let t_timing = Instant::now();
    for round in 0..rounds {
        eprintln!("timing: round {} of {rounds}, load {}", round + 1, loadavg());
        for c in 0..configs.len() {
            let ci = (c + round) % configs.len();
            let cfg = &configs[ci];
            let hidden_form = cfg.form == Form::Hidden;
            for (ki, kind) in cfg.kinds.iter().enumerate() {
                let es = &entries[&(hidden_form, kind.name.clone())];
                let mut sum = 0.0;
                for a in es {
                    let t = Instant::now();
                    let got = black_box(cfg.scan(black_box(a)));
                    let us = t.elapsed().as_secs_f64() * 1e6;
                    wrong_results[ci] += (got != kind.own) as u64;
                    samples[ci][ki].push(us);
                    sum += us;
                }
                round_means[ci][ki].push(sum / es.len() as f64);
            }
        }
    }
    let timing_s = t_timing.elapsed().as_secs_f64();
    let load_timing_end = loadavg();

    let mut timing_rows = Vec::new();
    let mut summary = Vec::new();
    for (ci, cfg) in configs.iter().enumerate() {
        let hidden_form = cfg.form == Form::Hidden;
        let mut per_kind_json = serde_json::Map::new();
        for (ki, kind) in cfg.kinds.iter().enumerate() {
            let rm = &round_means[ci][ki];
            let mut v = record::stats(samples[ci][ki].clone());
            v["round_means_us"] = json!({ "median": round3(median(rm.clone())),
                                          "min": round3(rm.iter().cloned().fold(f64::INFINITY, f64::min)),
                                          "max": round3(rm.iter().cloned().fold(0.0, f64::max)) });
            v["suite"] = json!(hex_id(kind.suite));
            per_kind_json.insert(kind.name.clone(), v);
        }
        // A stream of entries not the receiver's, half under each suite: per round, the mean of
        // the two kinds' round means.
        let stream: Vec<f64> = (0..rounds).map(|r| (round_means[ci][0][r] + round_means[ci][1][r]) / 2.0).collect();
        let stream_json = json!({ "median_over_rounds": round3(median(stream.clone())),
                                  "min": round3(stream.iter().cloned().fold(f64::INFINITY, f64::min)),
                                  "max": round3(stream.iter().cloned().fold(0.0, f64::max)), "rounds": rounds });
        let b01 = bytes[&(hidden_form, XWING)];
        let b03 = bytes[&(hidden_form, MLKEM1024)];
        let list: Vec<String> = cfg.list.iter().map(|id| hex_id(*id)).collect();
        timing_rows.push(json!({
            "form": cfg.form.name(), "suites_listed": list,
            "bytes_per_entry": { "0x01": b01, "0x03": b03, "stream_half_each": (b01 + b03) as f64 / 2.0 },
            "scan_us_per_entry": Value::Object(per_kind_json),
            "stream_of_entries_not_the_receivers_half_each_suite_mean_us": stream_json.clone(),
            "scan_results_not_as_expected": wrong_results[ci],
        }));
        if cfg.form != Form::Control {
            summary.push(json!({ "form": cfg.form.name(), "suites_listed": list,
                                 "bytes_per_entry": { "0x01": b01, "0x03": b03, "stream_half_each": (b01 + b03) as f64 / 2.0 },
                                 "scan_us_per_entry_not_the_receivers_stream_half_each": { "median_over_rounds": stream_json["median_over_rounds"],
                                                                                            "min": stream_json["min"], "max": stream_json["max"] } }));
        }
    }

    let observation: Vec<Value> = observed
        .iter()
        .map(|(id, o)| {
            json!({ "suite": hex_id(*id), "envelopes": o.0,
                    "byte_1119_top_bit_set": o.1,
                    "mean_share_of_11_bit_groups_with_two_preimages": round3(o.2 / o.0 as f64),
                    "classified_mlkem1024_by_share": o.3,
                    "classified_mlkem1024_by_top_bit_or_share": o.4 })
        })
        .collect();

    let suites: Vec<Value> = SUITES.iter().map(|s| json!({ "suite_id": hex_id(s.id()), "suite": s.name(), "ct_bytes": s.ct_len() })).collect();
    let lists_json: Vec<Vec<String>> = lists.iter().map(|l| l.iter().map(|id| hex_id(*id)).collect()).collect();
    let path = record::write("hidden-suite", json!({
        "command": format!("cd bench/hidden-suite && cargo run --release -- {}", args[1..].join(" ")),
        "item": "PLAN.md 10.3, the cost of hiding the suite id: a measurement",
        "inputs": { "envelopes": envelopes, "rounds": rounds, "entries_per_kind_per_round": per_kind,
                    "note_bytes": NOTE_LEN, "suites": suites, "pad_to_bytes": pad,
                    "check_receivers_lists": lists_json,
                    "check_payments": "each to a receiver drawn uniformly from the four, under a suite drawn uniformly from its list, spending scheme 0x01, a random 52-byte note; made in both forms with independent randomness",
                    "keys": "random, not recorded" },
        "machine": record::machine(),
        "load": { "loadavg_at_start": load_start, "loadavg_timing_start": load_timing_start, "loadavg_timing_end": load_timing_end,
                  "note": "/proc/loadavg on a 4-CPU machine shared with other jobs; the run itself is one thread" },
        "seconds": { "checks": checks_s.round(), "timing": timing_s.round(), "total": started.elapsed().as_secs_f64().round() },
        "hidden_form": {
            "envelope": "field || view_tag || sealed_note, field = ct || pad, len(field) = the longest ct of the suites the wallet knows",
            "pad": "SHAKE256 of the sender's seed under the label hidden/pad (kem::expand), apart from the KEM's coins",
            "ss": "SHA3-256('pqsap/kdf/v1' || suite_id || SHA3-256(view_pk) || u32be(len(field)) || field || ss_kem): the whole padded field is bound",
            "ad": "suite_id || field || view_tag || bind",
            "scan": "for each viewing key held, in order: decapsulate the key's suite's prefix of the field, derive ss with that suite's id, compare the view tag, then each spending scheme's one-time address; on a match, check the key and open the note",
            "code": "bench/hidden-suite/src/lib.rs, over the wallet crate's suites, kem::bind, spend::Kdf, note_key and NoteAead; wallet/src unchanged",
        },
        "consistency": { "statement": "with no padding, the hidden form's sender gives the wallet's send_under's stealth address, ciphertext, view tag and sealed note on the same seed",
                         "cases": consistency_cases * SUITES.len(), "equal": consistency_equal },
        "checks": {
            "payments_by_suite": by_suite.iter().map(|(k, v)| (hex_id(*k), json!(v))).collect::<serde_json::Map<_, _>>(),
            "today_by_wallet_scan": today.json(),
            "hidden": hidden.json(),
            "hidden_trials": {
                "statement": "every key each receiver holds, tried on every hidden envelope (after a match too); the AEAD is tried on every trial with bind = the announced stealth address; the address is compared after a view tag pass",
                "receivers_envelope_right_suite": trials[1][1].json(true),
                "receivers_envelope_wrong_suite": trials[1][0].json(false),
                "another_receivers_envelope_same_suite": trials[0][1].json(false),
                "another_receivers_envelope_other_suite": trials[0][0].json(false),
            },
        },
        "timing": {
            "scan_entry_definition": "one ERC-5564 announcement entry, timed alone: today's by Wallet::scan (parse, spending keys' points, decapsulate under the named suite, bind, view tag, and on a match the address, key check and note); the hidden form's by Scanner::scan (the same steps for each key held, on the padded field)",
            "stream_definition": "per round, the mean of the round means of the two kinds of entries not the receiver's, one under each suite",
            "rows": timing_rows,
        },
        "summary": summary,
        "observation_suite_shown_by_the_bytes": {
            "statement": "beyond the plan's criteria: two tests an observer can run on a hidden field. (a) Byte 1119's top bit: X-Wing's ciphertext ends with an X25519 u-coordinate, below 2^255, so the bit is 0; in ML-KEM-1024's c1 it is a bit of a compressed coefficient. (b) The share of the 11-bit groups wholly in bytes 1120 to 1407 (X-Wing's padding, ML-KEM-1024's c1) whose value has two preimages under Compress_11: about 1281/2048 for random bytes, 2*1281/3329 for compressed uniform values mod q; classified ML-KEM-1024 above the midpoint",
            "values_with_two_preimages": n_doubles, "expected_share_random": round3(p_uniform), "expected_share_mlkem1024": round3(p_mlkem),
            "threshold": round3(threshold),
            "by_suite": observation,
        },
    }));
    println!("{}", path.display());
}
