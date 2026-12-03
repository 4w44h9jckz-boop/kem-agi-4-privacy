//! Threshold delivery end to end on the local chain (erc/erc-threshold-envelope-delivery.md):
//! a devnode with the ERC-5564 announcer and the ERC-6538 registry, twelve share servers as
//! separate processes in test mode, a server set file per epoch, a receiver registered with
//! suites `0x01` and `0x03`, a sender wallet, and an adversary after a break.
//!
//! ```text
//! cd delivery-node && cargo build --release --bins && ./target/release/delivery-demo
//! ```
//!
//! Every payment pays a stealth address in one transaction, and its pointer goes out in
//! another, as `announce(POINTER_SCHEME_ID, address(0), suite_id || kem_ct, view_tag ||
//! sealed_body)` from a relayer account (with `C'` appended in placement 1), with other traffic
//! between the two. `C` is the wallet's envelope for the payment, which is no longer announced:
//! it is wrapped under a fresh key, the key is split, and the wrapped `C'` is erasure-coded
//! across the same servers (placement 0) or published with the pointer (placement 1). The run is written to bench/results/<date>-delivery-node.json with a pass flag
//! per check.

use alloy_primitives::{Address as A, Bytes, FixedBytes, U256};
use alloy_sol_types::{sol, SolCall, SolEvent};
use k256::ProjectivePoint;
use pqsap_delivery::client::{delete_all, deliver, fetch, fits_set, smallest_t, Delivery, Fetched, Net, SendError};
use pqsap_delivery::conformance;
use pqsap_delivery::payment::{self, read_with_view_keys, Read};
use pqsap_delivery::pointer::Pointer;
use pqsap_delivery::scheme::*;
use pqsap_delivery::set::{Server, ServerSet};
use pqsap_wallet::chain::{self, qty, unhex, Account, Mined, Rpc};
use pqsap_wallet::demo::{self, Contracts, Devnode, Run, ETHER};
use pqsap_wallet::kem::sub_seed;
use pqsap_wallet::record;
use pqsap_wallet::spend::Address;
use pqsap_wallet::wallet::{MetaAddress, Payment, Receiver, SuiteKeys, Wallet};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::io::BufRead;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};

sol! {
    function announce(uint256 schemeId, address stealthAddress, bytes ephemeralPubKey, bytes metadata);
    event Announcement(uint256 indexed schemeId, address indexed stealthAddress, address indexed caller, bytes ephemeralPubKey, bytes metadata);
}

/// The first epoch of the run (the vectors' epoch).
const E0: u64 = 482_120;
/// The draft's RECOMMENDED values.
const RETENTION: u64 = 17;
const EPOCH_SECONDS: u64 = 86_400;
const LOOKAHEAD: u64 = 2;
/// The set's `maxShareBytes` in this run: the servers' limit and the senders'.
const MAX_SHARE_BYTES: u64 = 65_536;
const T: u8 = 3;
const N: u8 = 5;
/// The note sealed in the envelope, as in the wallet's runs (a 1,190-byte X-Wing envelope).
const NOTE_LEN: usize = 52;
/// Servers 1 to 9 make up the set until the rotation, 10 and 11 join then, 12 is outside the
/// set and takes the interface checks.
const SERVERS: u64 = 12;
const INITIAL: std::ops::RangeInclusive<u64> = 1..=9;
const SPARE: u64 = 12;

/// The creation code of a helper that pays and announces in one transaction, for the check that
/// a pointer in the paying transaction links the payment: calldata `stealth (20 bytes) ||
/// announcer (20 bytes) || announce call`; it sends the call's value to `stealth`, then
/// forwards the announce call (no ABI, 59 bytes of runtime code).
fn pay_then_announce_initcode() -> Vec<u8> {
    #[rustfmt::skip]
    let runtime: Vec<u8> = vec![
        0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, // retSize, retOffset, argsSize, argsOffset = 0
        0x34,                                           // value = CALLVALUE
        0x60, 0x00, 0x35, 0x60, 0x60, 0x1c,             // to = calldata[0..20]
        0x5a, 0xf1,                                     // GAS, CALL
        0x15, 0x60, 0x35, 0x57,                         // revert unless it succeeded
        0x60, 0x28, 0x36, 0x03,                         // len = CALLDATASIZE - 40
        0x80, 0x60, 0x28, 0x60, 0x00, 0x37,             // memory[0..len] = calldata[40..]
        0x60, 0x00, 0x60, 0x00, 0x82, 0x60, 0x00,       // retSize, retOffset = 0, argsSize = len, argsOffset = 0
        0x60, 0x00,                                     // value = 0
        0x60, 0x14, 0x35, 0x60, 0x60, 0x1c,             // to = calldata[20..40]
        0x5a, 0xf1,                                     // GAS, CALL
        0x15, 0x60, 0x35, 0x57,                         // revert unless it succeeded
        0x00,                                           // STOP
        0x5b, 0x60, 0x00, 0x60, 0x00, 0xfd,             // 0x35: REVERT(0, 0)
    ];
    assert_eq!(runtime.len(), 0x3b);
    let mut code = vec![0x60, runtime.len() as u8, 0x80, 0x60, 0x0b, 0x60, 0x00, 0x39, 0x60, 0x00, 0xf3];
    code.extend(runtime);
    code
}

/// Share servers as child processes, killed on drop.
struct Servers {
    procs: Vec<Child>,
    endpoint: BTreeMap<u64, String>,
}

impl Servers {
    fn start() -> Self {
        let bin = std::env::current_exe().unwrap().with_file_name("share-server");
        assert!(bin.exists(), "no share-server next to this binary: run cargo build --release --bins");
        let mut s = Servers { procs: vec![], endpoint: BTreeMap::new() };
        for id in 1..=SERVERS {
            let mut child = Command::new(&bin)
                .args(["--port", "0", "--test-mode", "--epoch", &E0.to_string()])
                .args(["--retention", &RETENTION.to_string(), "--epoch-seconds", &EPOCH_SECONDS.to_string()])
                .args(["--max-share-bytes", &MAX_SHARE_BYTES.to_string()])
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()
                .expect("start share-server");
            let mut line = String::new();
            std::io::BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
            let ep = line.trim().strip_prefix("listening ").expect("listening line").to_string();
            s.procs.push(child);
            s.endpoint.insert(id, ep);
        }
        s
    }
}

impl Drop for Servers {
    fn drop(&mut self) {
        for p in &mut self.procs {
            let _ = p.kill();
            let _ = p.wait();
        }
    }
}

/// A payment as the sender made it.
struct Paid {
    stealth: Address,
    c: Vec<u8>,
    note: Vec<u8>,
    amount: u128,
    d: Delivery,
    pointer: Pointer,
    pay_tx: Mined,
    pointer_tx: Mined,
}

/// A pointer as read back from the chain.
#[derive(Clone)]
struct OnChain {
    tx: String,
    stealth: Address,
    caller: Address,
    eph: Vec<u8>,
    meta: Vec<u8>,
}

/// What the receiver did with one pointer it opened.
struct Got {
    tx: String,
    body: Body,
    fetched: Fetched,
    payment: Option<Payment>,
    balance: u128,
    deletes: Vec<u16>,
}

struct World {
    rpc: Rpc,
    c: Contracts,
    pay_then_announce: Address,
    payer: Account,
    relayer: Account,
    other: Account,
    bystander: Address,
    receiver: Receiver,
    rx: Wallet,
    meta: MetaAddress,
    servers: Servers,
    set: ServerSet,
    set_path: PathBuf,
    sender_net: Net,
    receiver_net: Net,
    admin: Net,
    clock: u64,
    first_block: u64,
    paid: u64,
}

fn topic_addr(t: &Value) -> Address {
    unhex(t.as_str().unwrap())[12..].try_into().unwrap()
}

impl World {
    fn ep(&self, id: u64) -> &str {
        &self.servers.endpoint[&id]
    }

    /// The set file: `S_e` for every epoch from `from` to `to`, all equal to `ids`.
    fn write_set(&mut self, from: u64, to: u64, ids: &[u64]) {
        for e in from..=to {
            let s = ids.iter().map(|id| Server { id: *id, endpoint: self.ep(*id).to_string() }).collect();
            self.set.epochs.insert(e, s);
        }
        self.set.save(&self.set_path);
    }

    /// The set as a party reads it: from the file.
    fn read_set(&self) -> ServerSet {
        ServerSet::load(&self.set_path).expect("set file")
    }

    /// Moves every server's manual clock to `e`; true if all of them then report `e`.
    fn set_clock(&mut self, e: u64) -> bool {
        self.clock = e;
        let eps: Vec<String> = self.servers.endpoint.values().cloned().collect();
        eps.iter().all(|ep| self.admin.test_post(ep, "epoch", json!({"epoch": e})) == 200 && self.admin.epoch(ep) == Some((e, RETENTION, MAX_SHARE_BYTES)))
    }

    fn behave(&self, ids: &[u64], b: &str) {
        for id in ids {
            assert_eq!(self.admin.test_post(self.ep(*id), "behaviour", json!({"behaviour": b})), 200);
        }
    }

    fn all_honest(&self) {
        let ids: Vec<u64> = self.servers.endpoint.keys().copied().collect();
        self.behave(&ids, "honest");
    }

    fn announce_pointer(&self, from: &Account, p: &Pointer) -> Mined {
        let data = announceCall {
            schemeId: U256::from(POINTER_SCHEME_ID),
            stealthAddress: A::ZERO,
            ephemeralPubKey: Bytes::from(p.eph()),
            metadata: Bytes::from(p.meta()),
        }
        .abi_encode();
        let m = chain::send(&self.rpc, from, Some(&self.c.announcer), 0, &data, 0).expect("announce");
        assert!(m.status);
        m
    }

    /// One payment: the envelope `C` from the sender's wallet, wrapped and delivered `T`-of-`N`
    /// in `mode` and `placement`, the pointer sealed to the receiver's suite list (with `C'` in
    /// placement 1); the payment, other traffic, then the
    /// pointer, or (with `together`) the payment and the pointer in one transaction.
    fn pay(&mut self, sender: &Wallet, mode: u8, placement: u8, together: bool) -> Paid {
        self.paid += 1;
        let note: Vec<u8> = (0..NOTE_LEN).map(|_| rand::random()).collect();
        let amount = ETHER / 1000 * (10 + self.paid as u128);
        let (stealth, env) = sender.pay(&self.meta, &note).expect("pay");
        let c = env.to_bytes();
        let set = self.read_set();
        let d = deliver(&self.sender_net, &set, self.clock, &c, T, N, mode, placement).expect("delivery");
        let published = (placement == PUBLIC).then_some(&d.cp[..]);
        let (pointer, _) = Pointer::seal(sender, &self.meta, &d.body.encode(), published).expect("pointer");
        let (pay_tx, pointer_tx) = if together {
            let call = announceCall {
                schemeId: U256::from(POINTER_SCHEME_ID),
                stealthAddress: A::ZERO,
                ephemeralPubKey: Bytes::from(pointer.eph()),
                metadata: Bytes::from(pointer.meta()),
            }
            .abi_encode();
            let data = [&stealth[..], &self.c.announcer[..], &call].concat();
            let m = chain::send(&self.rpc, &self.payer, Some(&self.pay_then_announce), amount, &data, 0).expect("pay and announce");
            assert!(m.status);
            (m.clone(), m)
        } else {
            let p = chain::send(&self.rpc, &self.payer, Some(&stealth), amount, &[], 0).expect("payment");
            assert!(p.status);
            let o = chain::send(&self.rpc, &self.other, Some(&self.bystander), ETHER / 1000, &[], 0).expect("other traffic");
            assert!(o.status);
            let q = self.announce_pointer(&self.relayer, &pointer);
            (p, q)
        };
        Paid { stealth, c, note, amount, d, pointer, pay_tx, pointer_tx }
    }

    /// Every announcement under `POINTER_SCHEME_ID` from `from_block`.
    fn pointers(&self, from_block: u64) -> Vec<OnChain> {
        let topic0 = chain::hex0x(Announcement::SIGNATURE_HASH.as_slice());
        let scheme = chain::hex0x(&U256::from(POINTER_SCHEME_ID).to_be_bytes::<32>());
        self.rpc
            .logs(json!({"address": chain::hex0x(&self.c.announcer), "fromBlock": format!("0x{from_block:x}"), "toBlock": "latest", "topics": [topic0, scheme]}))
            .into_iter()
            .map(|l| {
                let topics: Vec<FixedBytes<32>> =
                    l["topics"].as_array().unwrap().iter().map(|t| FixedBytes::<32>::from_slice(&unhex(t.as_str().unwrap()))).collect();
                let ev = Announcement::decode_raw_log(topics, &unhex(l["data"].as_str().unwrap())).unwrap();
                OnChain {
                    tx: l["transactionHash"].as_str().unwrap().to_string(),
                    stealth: topic_addr(&l["topics"][2]),
                    caller: topic_addr(&l["topics"][3]),
                    eph: ev.ephemeralPubKey.to_vec(),
                    meta: ev.metadata.to_vec(),
                }
            })
            .collect()
    }

    /// The receiver from `from_block`: scans pointers, opens its own, fetches, recovers `C`,
    /// processes it as the wallet would an announcement, and deletes the shares.
    fn receive(&self, from_block: u64) -> Vec<Got> {
        let set = self.read_set();
        self.pointers(from_block)
            .into_iter()
            .filter_map(|x| {
                let opened = Pointer::from_announcement(&x.eph, &x.meta)?.open(&self.receiver)?;
                // Section 6: a body naming more servers than S_e holds is skipped, unfetched.
                fits_set(&set, &opened.body).then_some(())?;
                let body = opened.body;
                let fetched = fetch(&self.receiver_net, &set, &body, opened.published.as_deref());
                let payment = fetched.c.as_ref().and_then(|c| payment::process(&self.rx, c));
                let balance = payment.as_ref().map_or(0, |p| self.rpc.balance(&p.stealth));
                let deletes = delete_all(&self.receiver_net, &set, &body);
                Some(Got { tx: x.tx, body, fetched, payment, balance, deletes })
            })
            .collect()
    }

    /// Requests each server received, by kind (store, fetch, delete, epoch), and what it holds.
    fn server_counts(&self) -> BTreeMap<u64, (BTreeMap<String, u64>, u64, u64)> {
        self.servers
            .endpoint
            .iter()
            .map(|(id, ep)| {
                let v = self.admin.test_get(ep, "counts").expect("counts");
                let mut by_kind = BTreeMap::new();
                for (k, n) in v["counts"].as_object().unwrap() {
                    *by_kind.entry(k.split(' ').next().unwrap().to_string()).or_default() += n.as_u64().unwrap();
                }
                (*id, (by_kind, v["held"].as_u64().unwrap(), v["kept"].as_u64().unwrap()))
            })
            .collect()
    }

    /// Requests the clients sent, by server and kind.
    fn client_counts(&self) -> BTreeMap<u64, BTreeMap<String, u64>> {
        let by_ep: HashMap<&str, u64> = self.servers.endpoint.iter().map(|(id, ep)| (ep.as_str(), *id)).collect();
        let mut out: BTreeMap<u64, BTreeMap<String, u64>> = BTreeMap::new();
        for net in [&self.sender_net, &self.receiver_net, &self.admin] {
            for ((ep, kind), n) in net.sent() {
                *out.entry(by_ep[ep.as_str()]).or_default().entry(kind.to_string()).or_default() += n;
            }
        }
        out
    }

    fn kind_total(&self, kind: &str) -> u64 {
        self.server_counts().values().map(|(k, _, _)| k.get(kind).copied().unwrap_or(0)).sum()
    }

    fn dump(&self, id: u64) -> Value {
        self.admin.test_get(self.ep(id), "dump").expect("dump")
    }

    /// The servers of a delivered payment, by share index, as ids.
    fn ids_of(d: &Delivery, idx: std::ops::Range<usize>) -> Vec<u64> {
        d.servers[idx].to_vec()
    }
}

fn got_json(g: &Got) -> Value {
    json!({
        "pointer_tx": g.tx, "mode": g.body.mode, "t": g.body.t, "n": g.body.n, "epoch": g.body.epoch,
        "fetches": g.fetched.fetches, "rejected": g.fetched.rejected, "missing": g.fetched.missing,
        "trace": g.fetched.trace.iter().map(|(i, s)| format!("{i}:{s}")).collect::<Vec<_>>(),
        "recovered": g.fetched.c.is_some(), "found": g.payment.is_some(), "deletes": g.deletes,
    })
}

/// The checks every found payment gets: one pointer opened, `C` back, the wallet's scan finds
/// the paid address with the note, the balance is on chain, and the shares are deleted.
fn check_found(run: &mut Run, what: &str, p: &Paid, got: &[Got], want_fetches: u32, want_rejected: u32) {
    let g = got.iter().find(|g| g.tx == p.pointer_tx.hash);
    run.check(&format!("{what}: the receiver opens exactly this pointer"), got.len() == 1 && g.is_some(), json!(got.iter().map(got_json).collect::<Vec<_>>()));
    let Some(g) = g else { return };
    run.check(&format!("{what}: C recovered, H(C) matches"), g.fetched.c.as_deref() == Some(&p.c[..]), json!({"c_bytes": p.c.len()}));
    let ok = g.payment.as_ref().is_some_and(|x| x.stealth == p.stealth && x.note.bytes() == &p.note[..]);
    run.check(&format!("{what}: the wallet's scan of C finds the paid address and opens the note"), ok, json!({"stealth": chain::hex0x(&p.stealth)}));
    run.check(&format!("{what}: the payment is on chain at that address"), g.balance == p.amount, json!({"balance_wei": g.balance.to_string(), "paid_wei": p.amount.to_string()}));
    run.check(
        &format!("{what}: {want_fetches} fetches, {want_rejected} rejected"),
        g.fetched.fetches == want_fetches && g.fetched.rejected == want_rejected,
        json!({"fetches": g.fetched.fetches, "rejected": g.fetched.rejected, "trace": got_json(g)["trace"].clone()}),
    );
    run.check(&format!("{what}: all {N} deletions accepted"), g.deletes == vec![204; N as usize], json!(g.deletes));
}

fn main() {
    let seed = demo::run_seed();
    let deployer = demo::account(&seed, "delivery/deployer");
    let payer = demo::account(&seed, "delivery/payer");
    let relayer = demo::account(&seed, "delivery/relayer");
    let other = demo::account(&seed, "delivery/other");
    let registrant = demo::account(&seed, "delivery/registrant");
    let bystander = demo::account(&seed, "delivery/bystander").address;
    let fund: Vec<(Address, u128)> =
        [&deployer, &payer, &relayer, &other, &registrant].iter().map(|x| (x.address, 1000 * ETHER)).collect();
    eprintln!("starting the devnode and {SERVERS} share servers");
    let node = Devnode::start(&fund, &[]);
    let rpc = Rpc::new(&node.url);
    let mut deploy_log = vec![];
    let c = demo::deploy_all(&rpc, &deployer, &mut deploy_log);
    let pta = chain::deploy(&rpc, &deployer, &pay_then_announce_initcode(), 0).expect("deploy");
    assert!(pta.status);
    deploy_log.push(demo::tx_json("deploy pay-then-announce helper", &pta));

    let receiver = Receiver::from_seed(&sub_seed(&seed, b"delivery/receiver"), &[0x01, 0x03]);
    let reg = demo::register(&rpc, &c, &registrant, &receiver.meta_address()).expect("register");
    assert!(reg.status);
    let meta = demo::lookup(&rpc, &c, &registrant.address).expect("registry entry");
    let rx = Wallet { receiver: Some(receiver.clone()), ..Default::default() };
    let set_dir = std::env::temp_dir().join(format!("delivery-set-{}", std::process::id()));
    std::fs::create_dir_all(&set_dir).unwrap();
    let mut w = World {
        rpc,
        first_block: 0,
        c,
        pay_then_announce: pta.contract_address(),
        payer,
        relayer,
        other,
        bystander,
        receiver,
        rx,
        meta,
        servers: Servers::start(),
        set: ServerSet { epoch_seconds: EPOCH_SECONDS, retention_epochs: RETENTION, max_share_bytes: MAX_SHARE_BYTES, epochs: BTreeMap::new() },
        set_path: set_dir.join("server-set.json"),
        sender_net: Net::new(),
        receiver_net: Net::new(),
        admin: Net::new(),
        clock: E0,
        paid: 0,
    };
    w.first_block = w.rpc.block_number();
    let initial: Vec<u64> = INITIAL.collect();
    w.write_set(E0, E0 + 60, &initial);
    let sender = Wallet::default();
    let mut runs = vec![];

    // ------------------------------------------------------------ conformance
    let mut run = Run::new("conformance to erc/assets/delivery-vectors");
    for ch in conformance::run() {
        run.check(&ch.what, ch.pass, json!({"values_compared": ch.compared}));
    }
    runs.push(run.done());

    // ------------------------------------------------------------ the server's interface
    let mut run = Run::new("share server interface (Section 7), on a server outside the set");
    let ep = w.ep(SPARE).to_string();
    run.check(
        "clock set on every server, each reports (epoch, retention, maxShareBytes) of the set",
        w.set_clock(E0),
        json!({"epoch": E0, "retention": RETENTION, "max_share_bytes": MAX_SHARE_BYTES}),
    );
    let (hd, d): ([u8; 16], [u8; 32]) = (rand::random(), rand::random());
    let hdx = hex::encode(hd);
    let blob = vec![7u8; 1280];
    let st = |s: u16, want: u16| s == want;
    let codes = vec![
        ("store, current epoch", w.admin.put_share(&ep, &hd, &h(&[&d]), E0, &blob), 201),
        ("store, same handle again", w.admin.put_share(&ep, &hd, &h(&[&d]), E0, &blob), 409),
        ("store, previous epoch", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0 - 1, &blob), 201),
        ("store, two epochs back", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0 - 2, &blob), 422),
        ("store, next epoch", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0 + 1, &blob), 422),
        ("store, blob of maxShareBytes", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0, &vec![0u8; MAX_SHARE_BYTES as usize]), 201),
        ("store, blob of maxShareBytes + 1", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0, &vec![0u8; MAX_SHARE_BYTES as usize + 1]), 413),
        ("store, empty blob", w.admin.put_share(&ep, &rand::random(), &h(&[&d]), E0, &[]), 400),
        ("fetch, held", w.admin.get_share(&ep, &hd).map(|b| if b == blob { 200 } else { 500 }).unwrap_or_else(|s| s), 200),
        ("fetch, unknown", w.admin.get_share(&ep, &rand::random()).err().unwrap_or(200), 404),
        ("delete, wrong secret", w.admin.delete_share(&ep, &hd, &rand::random()), 403),
        ("delete, right secret", w.admin.delete_share(&ep, &hd, &d), 204),
        ("delete, again", w.admin.delete_share(&ep, &hd, &d), 404),
        ("fetch, after deletion", w.admin.get_share(&ep, &hd).err().unwrap_or(200), 404),
    ];
    let pass = codes.iter().all(|(_, s, want)| st(*s, *want));
    run.check(
        "statuses: 201, 409, 422 outside the current and previous epoch, 201 at maxShareBytes and 413 above it, 400, 200, 404, 403, 204, 404",
        pass,
        json!(codes.iter().map(|(what, s, want)| json!({"request": what, "status": s, "expected": want})).collect::<Vec<_>>()),
    );
    // A second server without --test-mode, outside the run's set.
    let agent: ureq::Agent = ureq::Agent::config_builder().proxy(None).http_status_as_error(false).build().into();
    let bad = vec![
        w.admin.raw(&ep, "store", "PUT", &format!("/v1/share/{}", &hdx[..30]), json!({"del_hash": hex::encode(d), "epoch": E0, "blob": "07"})),
        w.admin.raw(&ep, "store", "PUT", &format!("/v1/share/{hdx}"), json!({"del_hash": "00", "epoch": E0, "blob": "07"})),
        w.admin.raw(&ep, "store", "PUT", &format!("/v1/share/{hdx}"), json!({"del_hash": hex::encode(d), "epoch": "x", "blob": "07"})),
        w.admin.raw(&ep, "delete", "POST", &format!("/v1/delete/{hdx}"), json!({"d": "zz"})),
    ];
    run.check("malformed handle, deletion hash, epoch, or secret: 400", bad == vec![400; 4], json!(bad));
    let test_off = std::process::Command::new(std::env::current_exe().unwrap().with_file_name("share-server")).arg("--port").arg("0").stdout(Stdio::piped()).spawn();
    if let Ok(mut child) = test_off {
        let mut line = String::new();
        std::io::BufReader::new(child.stdout.take().unwrap()).read_line(&mut line).unwrap();
        let plain = line.trim().strip_prefix("listening ").unwrap().to_string();
        let routes: Vec<u16> = ["dump", "counts"]
            .iter()
            .map(|r| agent.get(format!("{plain}/test/{r}").as_str()).call().map(|x| x.status().as_u16()).unwrap_or(0))
            .chain(["epoch", "behaviour"].iter().map(|r| agent.post(format!("{plain}/test/{r}").as_str()).send_json(json!({})).map(|x| x.status().as_u16()).unwrap_or(0)))
            .collect();
        let real_epoch = agent.get(format!("{plain}/v1/epoch").as_str()).call().ok().and_then(|mut x| x.body_mut().read_json::<Value>().ok());
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs() / EPOCH_SECONDS;
        run.check(
            "without --test-mode: no /test routes (404) and the clock is unix time / epochSeconds",
            routes == vec![404; 4] && real_epoch.as_ref().and_then(|v| v["epoch"].as_u64()).is_some_and(|e| e == now || e + 1 == now),
            json!({"test_routes": routes, "epoch": real_epoch}),
        );
        let _ = child.kill();
        let _ = child.wait();
    }
    // The shares stored for the previous epoch and at the limit are dropped by expiry below.
    runs.push(run.done());

    // ------------------------------------------------------------ delivery: placement 0 in both modes, placement 1
    for (placement, mode) in [(ON_SERVERS, HASHED), (ON_SERVERS, SEALED), (PUBLIC, HASHED)] {
        let mut run = Run::new(&format!("delivery {T}-of-{N}, placement {placement}, mode {mode}, all servers honest"));
        let p = w.pay(&sender, mode, placement, false);
        run.tx("payment", &p.pay_tx);
        run.tx("pointer", &p.pointer_tx);
        run.check(
            "payment and pointer in separate transactions, other traffic between",
            p.pay_tx.hash != p.pointer_tx.hash && p.pointer_tx.block > p.pay_tx.block + 1,
            json!({"payment_block": p.pay_tx.block, "pointer_block": p.pointer_tx.block}),
        );
        let on = w.pointers(p.pointer_tx.block);
        let tail: &[u8] = if placement == PUBLIC { &p.d.cp } else { &[] };
        let layout = [&[p.pointer.tag][..], &(p.pointer.sealed.len() as u16).to_be_bytes(), &p.pointer.sealed, tail].concat();
        run.check(
            if placement == PUBLIC {
                "pointer announced as announce(POINTER_SCHEME_ID, address(0), suite_id || kem_ct, view_tag || u16be(len(sealed_body)) || sealed_body || C')"
            } else {
                "pointer announced as announce(POINTER_SCHEME_ID, address(0), suite_id || kem_ct, view_tag || u16be(len(sealed_body)) || sealed_body), nothing after it"
            },
            on.len() == 1 && on[0].stealth == [0u8; 20] && on[0].eph == p.pointer.eph() && on[0].meta == layout && on[0].caller == w.relayer.address,
            json!({"scheme_id": format!("0x{POINTER_SCHEME_ID:08x}"), "suite": p.pointer.suite, "ephemeral_pub_key_bytes": p.pointer.eph().len(), "metadata_bytes": layout.len()}),
        );
        let want_share = blob_len(mode, placement, T, p.d.cp.len());
        run.check(
            if placement == PUBLIC { "servers hold key shares only: 32 bytes a share" } else { "servers hold a key share and a fragment of C'" },
            p.d.blob_len == want_share && p.d.cp.len() == 12 + pad(&p.c).len() + 16 && p.d.cp.len() == cp_len_for(p.c.len()) && want_share as u64 <= MAX_SHARE_BYTES,
            json!({"blob_bytes": p.d.blob_len, "wrapped_bytes": p.d.cp.len()}),
        );
        run.check("sender: one seed, every server acknowledged", p.d.attempts == 1, json!({"servers": p.d.servers}));
        let got = w.receive(p.pay_tx.block);
        check_found(&mut run, "receiver", &p, &got, T as u32, 0);
        run.measure("c_bytes", json!(p.c.len()));
        run.measure("padded_bytes", json!(pad(&p.c).len()));
        run.measure("wrapped_bytes", json!(p.d.cp.len()));
        run.measure("blob_bytes", json!(p.d.blob_len));
        run.measure("stored_bytes_per_payment", json!(p.d.blob_len * N as usize));
        run.measure("body_bytes", json!(p.d.body.encode().len()));
        run.measure("pointer_bytes", json!(p.pointer.to_bytes().len()));
        run.measure("pointer_gas", json!(p.pointer_tx.gas_used.to_string()));
        run.measure("payment_gas", json!(p.pay_tx.gas_used.to_string()));
        if placement == ON_SERVERS && mode == HASHED {
            // What announcing an envelope costs instead, measured on one of the same length to a
            // throwaway receiver (not this payment's C, which never goes on chain).
            let throwaway = Receiver::from_seed(&rand::random(), &[0x01]);
            let (st, env) = sender.pay(&throwaway.meta_address(), &[0u8; NOTE_LEN]).expect("pay");
            let m = demo::announce_raw(&w.rpc, &w.c, &w.relayer, &st, env.ephemeral_pub_key(), env.metadata());
            run.check("the comparison envelope has C's length", m.status && env.to_bytes().len() == p.c.len(), json!(env.to_bytes().len()));
            run.measure("announcing_an_envelope_instead_gas", json!(m.gas_used.to_string()));
        }
        runs.push(run.done());
    }

    // ------------------------------------------------------------ withholding
    for mode in [HASHED, SEALED] {
        let mut run = Run::new(&format!("withholding, mode {mode}: found with n - t withholding, lost with n - t + 1"));
        let p = w.pay(&sender, mode, ON_SERVERS, false);
        let withheld = World::ids_of(&p.d, 0..(N - T) as usize);
        w.behave(&withheld, "withhold");
        let got = w.receive(p.pay_tx.block);
        w.all_honest();
        check_found(&mut run, &format!("{} servers withholding", N - T), &p, &got, N as u32, 0);
        let q = w.pay(&sender, mode, ON_SERVERS, false);
        let withheld = World::ids_of(&q.d, 0..(N - T + 1) as usize);
        w.behave(&withheld, "withhold");
        let got = w.receive(q.pay_tx.block);
        w.all_honest();
        let g = got.iter().find(|g| g.tx == q.pointer_tx.hash);
        run.check(
            &format!("{} servers withholding: the pointer opens, {} valid shares, C lost", N - T + 1, T - 1),
            g.is_some_and(|g| g.fetched.c.is_none() && g.payment.is_none() && g.fetched.missing == (N - T + 1) as u32 && g.fetched.fetches == N as u32),
            json!(got.iter().map(got_json).collect::<Vec<_>>()),
        );
        run.check(
            "the lost payment is on chain, at an address the receiver cannot derive",
            w.rpc.balance(&q.stealth) == q.amount,
            json!({"balance_wei": w.rpc.balance(&q.stealth).to_string()}),
        );
        runs.push(run.done());
    }

    // ------------------------------------------------------------ one corrupt share
    for mode in [HASHED, SEALED] {
        let mut run = Run::new(&format!("one corrupt share, mode {mode}: rejected on its own, t + 1 fetches"));
        let p = w.pay(&sender, mode, ON_SERVERS, false);
        w.behave(&World::ids_of(&p.d, 0..1), "corrupt");
        let got = w.receive(p.pay_tx.block);
        w.all_honest();
        let how = if mode == HASHED { "its hash" } else { "its tag" };
        check_found(&mut run, &format!("share 1 fails {how}"), &p, &got, T as u32 + 1, 1);
        if let Some(g) = got.first() {
            run.check("the rejected share is share 1 and only it", g.fetched.trace.first().map(|x| x.1.as_str()) == Some("rejected") && g.fetched.trace.iter().skip(1).all(|x| x.1 == "ok"), got_json(g)["trace"].clone());
        }
        runs.push(run.done());
    }

    // ------------------------------------------------------------ the suite list
    {
        let mut run = Run::new("pointer under the receiver's second suite: the sender denies 0x01");
        let denying = Wallet { deny: BTreeSet::from([0x01]), ..Default::default() };
        let p = w.pay(&denying, HASHED, ON_SERVERS, false);
        run.check("envelope and pointer both under suite 0x03", p.pointer.suite == 0x03 && p.c[0] == 0x03, json!({"pointer_suite": p.pointer.suite, "envelope_suite": p.c[0]}));
        let got = w.receive(p.pay_tx.block);
        check_found(&mut run, "receiver", &p, &got, T as u32, 0);
        run.measure("c_bytes", json!(p.c.len()));
        run.measure("blob_bytes", json!(p.d.blob_len));
        run.measure("pointer_bytes", json!(p.pointer.to_bytes().len()));
        run.measure("pointer_gas", json!(p.pointer_tx.gas_used.to_string()));
        runs.push(run.done());
    }

    // ------------------------------------------------------------ maxShareBytes
    {
        let mut run = Run::new("maxShareBytes (Sections 2, 4, 7): every blinded share within it, and a size refusal not retried");
        let set = w.read_set();
        let e = w.clock;
        // A C whose 1-of-5 share is just above the limit, and whose request still fits a
        // server's read cap, so a server parses it and answers 413 on the share's length.
        let big: Vec<u8> = (0..65_400).map(|_| rand::random()).collect();
        let cpl = cp_len_for(big.len());
        let s0 = w.sender_net.total("store");
        let at1 = deliver(&w.sender_net, &set, e, &big, 1, N, HASHED, ON_SERVERS);
        let up1 = w.sender_net.total("store") - s0;
        run.check(
            &format!("a {}-byte C at 1-of-{N}, placement 0: its share, {} bytes, is above maxShareBytes, and the sender uploads nothing", big.len(), blob_len(HASHED, ON_SERVERS, 1, cpl)),
            matches!(&at1, Err(SendError::TooLarge { statuses, .. }) if statuses.is_empty()) && up1 == 0,
            json!({"c_bytes": big.len(), "wrapped_bytes": cpl, "blob_bytes": blob_len(HASHED, ON_SERVERS, 1, cpl), "max_share_bytes": MAX_SHARE_BYTES, "uploads": up1}),
        );
        let t = smallest_t(&set, big.len(), N, HASHED, ON_SERVERS);
        let d = t.and_then(|t| deliver(&w.sender_net, &set, e, &big, t, N, HASHED, ON_SERVERS).ok());
        let f = d.as_ref().map(|d| fetch(&w.receiver_net, &set, &d.body, None));
        let dels = d.as_ref().map(|d| delete_all(&w.receiver_net, &set, &d.body)).unwrap_or_default();
        run.check(
            &format!("the sender chooses the smallest t that fits, 2: one seed, each share within maxShareBytes, C recovered from 2 fetches, {N} deletions accepted"),
            t == Some(2)
                && d.as_ref().is_some_and(|d| d.attempts == 1 && d.blob_len as u64 <= MAX_SHARE_BYTES)
                && f.as_ref().is_some_and(|f| f.c.as_deref() == Some(&big[..]) && f.fetches == 2)
                && dels == vec![204; N as usize],
            json!({"t": t, "blob_bytes": d.as_ref().map(|d| d.blob_len), "fetches": f.as_ref().map(|f| f.fetches), "deletions": dels}),
        );
        // A sender reading a larger limit than the set's: every server refuses with 413, and the
        // sender does not draw a new seed, since a new seed does not change the share's size.
        let wrong = ServerSet { max_share_bytes: 2 * MAX_SHARE_BYTES, ..set.clone() };
        let (s0, d0) = (w.sender_net.total("store"), w.sender_net.total("delete"));
        let r = deliver(&w.sender_net, &wrong, e, &big, 1, N, HASHED, ON_SERVERS);
        let (up, del) = (w.sender_net.total("store") - s0, w.sender_net.total("delete") - d0);
        let statuses = match &r {
            Err(SendError::TooLarge { statuses, .. }) => statuses.clone(),
            _ => vec![],
        };
        run.check(
            &format!("a size refusal is not retried: one seed, {N} uploads each refused with 413, no deletions (none acknowledged)"),
            statuses == vec![413; N as usize] && up == N as u64 && del == 0,
            json!({"sender_max_share_bytes": 2 * MAX_SHARE_BYTES, "statuses": statuses, "uploads": up, "deletions": del}),
        );
        runs.push(run.done());
    }

    // ------------------------------------------------------------ the set changes
    {
        let mut run = Run::new("server set changes between the payment's epoch and the fetch");
        let e = w.clock;
        let p = w.pay(&sender, HASHED, ON_SERVERS, false);
        // Share 1's server exits and two servers join, effective at e + LOOKAHEAD.
        let exiting = p.d.servers[0];
        let mut next: Vec<u64> = initial.iter().copied().filter(|x| *x != exiting).chain([10, 11]).collect();
        next.sort();
        w.write_set(e + LOOKAHEAD, E0 + 60, &next);
        let ok_clock = w.set_clock(e + LOOKAHEAD + 1);
        let set = w.read_set();
        let now_ids = set.ids(w.clock).unwrap();
        run.check(
            "set file: S_e fixed for the payment's epoch, a different S at the fetch epoch, the exited server outside it",
            ok_clock && set.ids(e).unwrap() == initial && now_ids == next && !now_ids.contains(&exiting),
            json!({"payment_epoch": e, "fetch_epoch": w.clock, "S_payment": initial, "S_fetch": next, "exited": exiting}),
        );
        let wrong = select(&p.d.body.seed, e, N, &now_ids).unwrap();
        run.check(
            "Select over the fetch epoch's set would name other servers",
            wrong != p.d.servers,
            json!({"from_S_payment": p.d.servers, "from_S_fetch": wrong}),
        );
        let got = w.receive(p.pay_tx.block);
        check_found(&mut run, "receiver resolving from the pointer's epoch", &p, &got, T as u32, 0);
        run.check(
            "the exited server served share 1",
            got.first().is_some_and(|g| g.fetched.trace.first() == Some(&(1, "ok".to_string()))),
            json!({"exited": exiting}),
        );
        runs.push(run.done());
    }

    // ------------------------------------------------------------ retention
    {
        let mut run = Run::new("fetched after retention: lost, and honest servers hold nothing");
        let e = w.clock;
        let p = w.pay(&sender, HASHED, ON_SERVERS, false);
        let set = w.read_set();
        let first = set.endpoint(e, p.d.servers[0]).unwrap().to_string();
        let ok1 = w.set_clock(e + RETENTION);
        let last_day = w.admin.get_share(&first, &handle(&p.d.body.seed, 1)).is_ok();
        let ok2 = w.set_clock(e + RETENTION + 1);
        run.check(
            &format!("share 1 still served in epoch e + retentionEpochs = e + {RETENTION}"),
            ok1 && last_day,
            json!({"payment_epoch": e, "epoch": e + RETENTION}),
        );
        let got = w.receive(p.pay_tx.block);
        let g = got.iter().find(|g| g.tx == p.pointer_tx.hash);
        run.check(
            &format!("in epoch e + {} the pointer opens and every fetch misses: C lost", RETENTION + 1),
            ok2 && g.is_some_and(|g| g.fetched.c.is_none() && g.fetched.missing == N as u32),
            json!(got.iter().map(got_json).collect::<Vec<_>>()),
        );
        let counts = w.server_counts();
        let held: BTreeMap<u64, u64> = counts.iter().map(|(id, (_, held, _))| (*id, *held)).collect();
        run.check("every server holds no share", held.values().all(|x| *x == 0), json!(held));
        runs.push(run.done());
    }

    // ------------------------------------------------------------ harvest after a break
    {
        let mut run = Run::new("harvest after a break: view keys, the chain (with C' in placement 1) and the retaining servers' dumps");
        // In each placement, payment A has t of its servers keep what they should delete, and
        // payment B has t - 1 do.
        let mut cases = vec![];
        let mut retaining: BTreeSet<u64> = BTreeSet::new();
        for (placement, mode) in [(ON_SERVERS, HASHED), (ON_SERVERS, SEALED), (PUBLIC, HASHED), (PUBLIC, SEALED)] {
            let k = if cases.len() % 2 == 0 { T as usize } else { T as usize - 1 };
            let p = w.pay(&sender, mode, placement, false);
            let ret = World::ids_of(&p.d, 0..k);
            w.behave(&ret, "retain");
            let got = w.receive(p.pay_tx.block);
            w.all_honest();
            run.check(
                &format!("placement {placement}, {k} retaining: received and deleted as usual"),
                got.len() == 1 && got[0].payment.is_some() && got[0].deletes == vec![204; N as usize],
                got_json(&got[0]),
            );
            retaining.extend(&ret);
            cases.push((placement, k, p, ret));
        }
        // The break: the adversary holds the receiver's viewing keys, reads the chain, and gets
        // every dump of the servers that retained.
        let dumps: Vec<Value> = retaining.iter().map(|id| w.dump(*id)).collect();
        let keys: Vec<SuiteKeys> = w.receiver.keys.clone();
        let spends = w.meta.spends.clone();
        let reads = adversary(&w, &keys, &spends, &dumps, w.first_block);
        for (placement, k, p, _) in &cases {
            let r = reads.iter().find(|r| r.tx == p.pointer_tx.hash);
            if *k == T as usize {
                run.check(
                    &format!("placement {placement}, {T} servers retained: read (paid address and note)"),
                    r.is_some_and(|r| r.read.as_ref() == Some(&Read { stealth: p.stealth, note: Some(p.note.clone()) })),
                    json!(r.map(|r| r.json())),
                );
            } else {
                run.check(
                    &format!("placement {placement}, {k} servers retained: not read{}", if *placement == PUBLIC { ", though C' is on chain" } else { "" }),
                    r.is_some_and(|r| r.opened && r.read.is_none() && r.valid_shares == *k),
                    json!(r.map(|r| r.json())),
                );
            }
        }
        let mine: BTreeSet<&str> = cases.iter().map(|c| c.2.pointer_tx.hash.as_str()).collect();
        let others: Vec<&AdvRead> = reads.iter().filter(|r| !mine.contains(r.tx.as_str())).collect();
        run.check(
            "every other pointer on chain opens with the viewing keys, and none is read",
            others.iter().all(|r| r.opened && r.read.is_none()) && !others.is_empty(),
            json!({"pointers": others.len(), "read": others.iter().filter(|r| r.read.is_some()).count()}),
        );
        run.measure("retaining_servers", json!(cases.iter().map(|c| json!({"placement": c.0, "retaining": c.3})).collect::<Vec<_>>()));
        runs.push(run.done());
    }

    // ------------------------------------------------------------ pointer with or apart from the payment
    {
        let mut run = Run::new("after a break, shares deleted: pointer in the paying transaction vs apart");
        let together = w.pay(&sender, HASHED, ON_SERVERS, true);
        let apart = w.pay(&sender, HASHED, ON_SERVERS, false);
        run.tx("payment and pointer in one transaction", &together.pay_tx);
        run.tx("payment", &apart.pay_tx);
        run.tx("pointer", &apart.pointer_tx);
        let got = w.receive(together.pay_tx.block);
        run.check(
            "the receiver finds both payments and deletes every share",
            got.len() == 2 && got.iter().all(|g| g.payment.is_some() && g.deletes == vec![204; N as usize]),
            json!(got.iter().map(got_json).collect::<Vec<_>>()),
        );
        let on = w.pointers(together.pay_tx.block);
        run.check(
            "both pointers announced with address(0)",
            on.len() == 2 && on.iter().all(|x| x.stealth == [0u8; 20]),
            json!(on.iter().map(|x| json!({"tx": x.tx, "caller": chain::hex0x(&x.caller)})).collect::<Vec<_>>()),
        );
        // The break: viewing keys and the chain; no server retained these shares.
        let keys: Vec<SuiteKeys> = w.receiver.keys.clone();
        let all_dumps: Vec<Value> = (1..=SERVERS).map(|id| w.dump(id)).collect();
        let reads = adversary(&w, &keys, &w.meta.spends.clone(), &all_dumps, together.pay_tx.block);
        let index = payments_index(&w, together.pay_tx.block);
        let linked = |tx: &str| -> Vec<Address> { index.iter().filter(|(h, _)| h == tx).map(|(_, a)| *a).collect() };
        let rt = reads.iter().find(|r| r.tx == together.pointer_tx.hash);
        let ra = reads.iter().find(|r| r.tx == apart.pointer_tx.hash);
        run.check(
            "neither C is read: every server's dump lacks their shares",
            rt.is_some_and(|r| r.opened && r.read.is_none() && r.valid_shares == 0) && ra.is_some_and(|r| r.opened && r.read.is_none() && r.valid_shares == 0),
            json!({"together": rt.map(|r| r.json()), "apart": ra.map(|r| r.json())}),
        );
        let lt = linked(&together.pointer_tx.hash);
        let la = linked(&apart.pointer_tx.hash);
        run.check(
            "pointer in the paying transaction: the opened pointer links the payment",
            lt == vec![together.stealth],
            json!({"payments_in_the_pointer's_transaction": lt.iter().map(|x| chain::hex0x(x)).collect::<Vec<_>>()}),
        );
        run.check(
            "pointer apart: no payment in the pointer's transaction",
            la.is_empty() && index.iter().any(|(_, x)| *x == apart.stealth),
            json!({"payments_in_the_pointer's_transaction": la.len(), "payment_tx": apart.pay_tx.hash, "pointer_tx": apart.pointer_tx.hash}),
        );
        run.measure("pay_and_announce_gas", json!(together.pay_tx.gas_used.to_string()));
        runs.push(run.done());
    }

    // ------------------------------------------------------------ malformed bodies
    {
        let mut run = Run::new("malformed bodies (Section 6): sealed to the receiver, each decrypts and is skipped, unfetched");
        let set = w.read_set();
        let e = w.clock;
        let in_set = set.ids(e).unwrap().len() as u8;
        let body = |mode: u8, placement: u8, t: u8, n: u8| Body {
            mode,
            placement,
            t,
            n,
            cp_len: 1308,
            epoch: e,
            seed: rand::random(),
            hc: rand::random(),
            hashes: if mode == HASHED { (0..n).map(|_| rand::random()).collect() } else { vec![] },
        };
        let ok = body(HASHED, ON_SERVERS, T, N).encode();
        let with = |f: &dyn Fn(&mut Vec<u8>)| {
            let mut b = ok.clone();
            f(&mut b);
            b
        };
        let cp = vec![9u8; 1308];
        let cases: Vec<(String, Vec<u8>, Option<Vec<u8>>)> = vec![
            ("version 0x01".into(), with(&|b| b[0] = 0x01), None),
            ("mode 2".into(), with(&|b| b[1] = 2), None),
            ("placement 2".into(), with(&|b| b[2] = 2), None),
            ("t = 0".into(), with(&|b| b[3] = 0), None),
            (format!("t = {} > n = {N}", N + 1), with(&|b| b[3] = N + 1), None),
            (format!("n = {} above len(S_e) = {in_set}", in_set + 1), body(HASHED, ON_SERVERS, T, in_set + 1).encode(), None),
            (format!("mode 1 with 81 + 32n = {} bytes", ok.len()), with(&|b| b[1] = SEALED), None),
            ("mode 0 with 81 bytes".into(), ok[..BODY_FIXED].to_vec(), None),
            ("len(C') = 1,300, not 28 more than a multiple of PAD".into(), with(&|b| b[5..9].copy_from_slice(&1300u32.to_be_bytes())), None),
            ("len(C') = 28, no padded block".into(), with(&|b| b[5..9].copy_from_slice(&28u32.to_be_bytes())), None),
            ("placement 1, C' one byte short of len(C')".into(), body(HASHED, PUBLIC, T, N).encode(), Some(cp[..1307].to_vec())),
            ("placement 1, no C'".into(), body(HASHED, PUBLIC, T, N).encode(), None),
            ("placement 0, bytes after the sealed body".into(), ok.clone(), Some(cp.clone())),
        ];
        let from = w.rpc.block_number() + 1;
        let mut announced = vec![];
        for (what, b, tail) in &cases {
            let (p, _) = Pointer::seal(&sender, &w.meta, b, tail.as_deref()).expect("pointer");
            announced.push((what.clone(), w.announce_pointer(&w.relayer, &p).hash));
        }
        // A well-formed control in the same blocks, naming shares no server holds.
        let (control, _) = Pointer::seal(&sender, &w.meta, &ok, None).expect("pointer");
        let control_tx = w.announce_pointer(&w.relayer, &control).hash;
        let on = w.pointers(from);
        let decrypts: Vec<Value> = announced
            .iter()
            .map(|(what, tx)| {
                let p = on.iter().find(|x| &x.tx == tx).and_then(|x| Pointer::from_announcement(&x.eph, &x.meta));
                json!({"case": what, "decrypts": p.as_ref().is_some_and(|p| p.decrypt(&w.receiver).is_some()), "opens": p.as_ref().and_then(|p| p.open(&w.receiver)).is_some_and(|o| fits_set(&set, &o.body))})
            })
            .collect();
        run.check(
            &format!("{} malformed pointers on chain, each sealed to the receiver: every one decrypts under its keys", cases.len()),
            on.len() == cases.len() + 1 && decrypts.iter().all(|x| x["decrypts"] == true),
            json!(decrypts),
        );
        let (f0, d0) = (w.receiver_net.total("fetch"), w.receiver_net.total("delete"));
        let got = w.receive(from);
        let (f, d) = (w.receiver_net.total("fetch") - f0, w.receiver_net.total("delete") - d0);
        run.check(
            &format!("the receiver's scan skips all {} and processes only the control, which misses at its {N} servers", cases.len()),
            got.len() == 1 && got[0].tx == control_tx && got[0].fetched.missing == N as u32 && got[0].fetched.c.is_none(),
            json!(got.iter().map(got_json).collect::<Vec<_>>()),
        );
        run.check(
            &format!("no request for a malformed pointer: {N} fetches and {N} deletions in all, the control's"),
            f == N as u64 && d == N as u64,
            json!({"fetches": f, "deletions": d}),
        );
        runs.push(run.done());
    }

    // ------------------------------------------------------------ accounting
    {
        let mut run = Run::new("accounting over five payments: n uploads, t fetches, n deletions, one pointer each");
        let before_srv: BTreeMap<String, u64> = ["store", "fetch", "delete"].iter().map(|k| (k.to_string(), w.kind_total(k))).collect();
        let before = (w.sender_net.total("store"), w.receiver_net.total("fetch"), w.receiver_net.total("delete"));
        let from = w.rpc.block_number() + 1;
        let mut found = 0;
        for k in 0..5 {
            let p = w.pay(&sender, if k % 2 == 0 { HASHED } else { SEALED }, ON_SERVERS, false);
            let got = w.receive(p.pay_tx.block);
            found += got.iter().filter(|g| g.payment.as_ref().is_some_and(|x| x.stealth == p.stealth)).count();
        }
        let uploads = w.sender_net.total("store") - before.0;
        let fetches = w.receiver_net.total("fetch") - before.1;
        let deletes = w.receiver_net.total("delete") - before.2;
        let pointers = w.pointers(from).len();
        run.check("five payments found", found == 5, json!(found));
        run.check(
            &format!("sender: {} uploads; receiver: {} fetches and {} deletions; {} pointers", 5 * N as u64, 5 * T as u64, 5 * N as u64, 5),
            uploads == 5 * N as u64 && fetches == 5 * T as u64 && deletes == 5 * N as u64 && pointers == 5,
            json!({"uploads": uploads, "fetches": fetches, "deletions": deletes, "pointers": pointers}),
        );
        let after_srv: BTreeMap<String, u64> = ["store", "fetch", "delete"].iter().map(|k| (k.to_string(), w.kind_total(k) - before_srv[*k])).collect();
        run.check(
            "the servers received exactly those requests",
            after_srv["store"] == uploads && after_srv["fetch"] == fetches && after_srv["delete"] == deletes,
            json!(after_srv),
        );
        runs.push(run.done());
    }

    // ------------------------------------------------------------ the whole run: no server-to-server message
    {
        let mut run = Run::new("whole run: every request a server received was sent by a client");
        let srv = w.server_counts();
        let cli = w.client_counts();
        let mut rows = vec![];
        let mut equal = true;
        for (id, (kinds, held, kept)) in &srv {
            let c = cli.get(id).cloned().unwrap_or_default();
            for k in ["store", "fetch", "delete", "epoch"] {
                let (s, x) = (kinds.get(k).copied().unwrap_or(0), c.get(k).copied().unwrap_or(0));
                equal &= s == x;
            }
            rows.push(json!({"server": id, "received": kinds, "sent_by_clients": c, "held": held, "kept": kept}));
        }
        run.check(
            "per server and kind, received = sent by the sender, the receiver and the test driver (so no server sent another a message)",
            equal,
            json!(rows),
        );
        run.check("no server holds a share at the end", srv.values().all(|(_, held, _)| *held == 0), json!(srv.iter().map(|(id, x)| (id.to_string(), x.1)).collect::<BTreeMap<_, _>>()));
        runs.push(run.done());
    }

    let all_pass = runs.iter().all(|r| r["pass"] == true);
    let checks: usize = runs.iter().map(|r| r["checks"].as_array().unwrap().len()).sum();
    let failed: usize = runs.iter().map(|r| r["checks"].as_array().unwrap().iter().filter(|c| c["pass"] != true).count()).sum();
    let payload = json!({
        "what": "threshold delivery (erc/erc-threshold-envelope-delivery.md at c72564c, vectors at c3e5e32) end to end on the local chain: share servers, sender, receiver, adversary",
        "inputs": {
            "t": T, "n": N, "modes": [0, 1], "placements": [0, 1], "first_epoch": E0, "retention_epochs": RETENTION, "epoch_seconds": EPOCH_SECONDS, "max_share_bytes": MAX_SHARE_BYTES,
            "lookahead": LOOKAHEAD, "servers": SERVERS, "initial_set": initial, "note_bytes": NOTE_LEN,
            "receiver_suites": [1, 3], "pointer_scheme_id": format!("0x{POINTER_SCHEME_ID:08x}"),
            "vectors": "erc/assets/delivery-vectors (generated at c3e5e32)",
            "run_seed": "random unless PQSAP_RUN_SEED is set; not recorded",
        },
        "deploy": deploy_log,
        "machine": record::machine(),
        "checks": checks,
        "failed": failed,
        "all_pass": all_pass,
        "scenarios": runs,
    });
    let path = record::write("delivery-node", payload);
    let _ = std::fs::remove_dir_all(&set_dir);
    drop(node);
    eprintln!("{checks} checks, {failed} failed; wrote {}", path.display());
    if !all_pass {
        std::process::exit(1);
    }
}

/// What the adversary got for one pointer on chain.
struct AdvRead {
    tx: String,
    opened: bool,
    valid_shares: usize,
    read: Option<Read>,
}

impl AdvRead {
    fn json(&self) -> Value {
        json!({"pointer_tx": self.tx, "opened": self.opened, "valid_shares_in_dumps": self.valid_shares,
               "read": self.read.as_ref().map(|r| json!({"stealth": chain::hex0x(&r.stealth), "note_opened": r.note.is_some()}))})
    }
}

/// The adversary after a break: the receiver's viewing keys, the spending public keys from the
/// registry, every pointer on chain from `from_block`, and the dumps it was handed. It opens each
/// pointer, looks up the payment's handles in the dumps, checks each blob, and rebuilds `C`
/// from any `t` valid shares.
fn adversary(w: &World, keys: &[SuiteKeys], spends: &[(u8, ProjectivePoint)], dumps: &[Value], from_block: u64) -> Vec<AdvRead> {
    let mut by_handle: HashMap<String, Vec<Vec<u8>>> = HashMap::new();
    for d in dumps {
        for row in d["held"].as_array().unwrap().iter().chain(d["kept"].as_array().unwrap()) {
            by_handle.entry(row["handle"].as_str().unwrap().to_string()).or_default().push(hex::decode(row["blob"].as_str().unwrap()).unwrap());
        }
    }
    let broken = Receiver { spends: vec![], spend_advertised: vec![], keys: keys.to_vec(), advertised: vec![] };
    w.pointers(from_block)
        .into_iter()
        .map(|x| {
            let opened = Pointer::from_announcement(&x.eph, &x.meta).and_then(|p| p.open(&broken));
            let Some(opened) = opened else { return AdvRead { tx: x.tx, opened: false, valid_shares: 0, read: None } };
            let body = &opened.body;
            let mut good = vec![];
            for i in 1..=body.n as u32 {
                let (hd, k) = (handle(&body.seed, i), blind_key(&body.seed, i));
                for blob in by_handle.get(&hex::encode(hd)).into_iter().flatten() {
                    let ok = body.mode == SEALED || body.hashes[i as usize - 1] == h(&[blob]);
                    if let Some(s) = unblind(body.mode, &k, &hd, blob).filter(|_| ok) {
                        good.push((i as u8, s));
                        break;
                    }
                }
            }
            let valid = good.len();
            let c = (valid >= body.t as usize)
                .then(|| rebuild(&good[..body.t as usize], body.t, body.placement, body.cp_len as usize, opened.published.as_deref()))
                .flatten()
                .filter(|c| h(&[c]) == body.hc);
            let read = c.and_then(|c| read_with_view_keys(keys, spends, &c));
            AdvRead { tx: x.tx, opened: true, valid_shares: valid, read }
        })
        .collect()
}

/// The chain's payments from `from_block`, as an observer indexes them: (transaction, address
/// paid) for every transfer of value to an account, and for the pay-then-announce helper the
/// address its call pays.
fn payments_index(w: &World, from_block: u64) -> Vec<(String, Address)> {
    let mut out = vec![];
    for b in from_block..=w.rpc.block_number() {
        let block = w.rpc.call("eth_getBlockByNumber", json!([format!("0x{b:x}"), true])).expect("block");
        for tx in block["transactions"].as_array().unwrap() {
            let Some(to) = tx["to"].as_str() else { continue };
            let to: Address = unhex(to).try_into().unwrap();
            let input = unhex(tx["input"].as_str().unwrap_or("0x"));
            let paid = if to == w.pay_then_announce {
                input.get(..20).map(|x| x.try_into().unwrap())
            } else if qty(&tx["value"]) > 0 && input.is_empty() {
                Some(to)
            } else {
                None
            };
            if let Some(p) = paid {
                out.push((tx["hash"].as_str().unwrap().to_string(), p));
            }
        }
    }
    out
}
