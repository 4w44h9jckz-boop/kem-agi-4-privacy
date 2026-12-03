//! The wallet on a chain: a devnode started for a run, the contracts
//! (ERC-5564 announcer, ERC-6538 registry, the pay-and-announce helper, the
//! canary), and the wallet's operations as transactions. Used by the
//! `scenarios` and `e2e` binaries.

use crate::chain::{self, qty, unhex, Account, Mined, Rpc, RpcError};
use crate::kem::sub_seed;
use crate::spend::{scalar_from_seed, Address};
use crate::suites::by_id;
use crate::wallet::{MetaAddress, Payment, Wallet, SCHEME_ID};
use alloy_primitives::{Address as A, Bytes, FixedBytes, U256};
use alloy_sol_types::{sol, SolCall, SolEvent};
use zeroize::Zeroize;
use serde_json::{json, Value};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

sol! {
    function announce(uint256 schemeId, address stealthAddress, bytes ephemeralPubKey, bytes metadata);
    event Announcement(uint256 indexed schemeId, address indexed stealthAddress, address indexed caller, bytes ephemeralPubKey, bytes metadata);
    function registerKeys(uint256 schemeId, bytes stealthMetaAddress);
    function registerKeysOnBehalf(address registrant, uint256 schemeId, bytes signature, bytes stealthMetaAddress);
    function stealthMetaAddressOf(address registrant, uint256 schemeId) returns (bytes);
    function nonceOf(address registrant) returns (uint256);
    function DOMAIN_SEPARATOR() returns (bytes32);
    event StealthMetaAddressSet(address indexed registrant, uint256 indexed schemeId, bytes stealthMetaAddress);
    function pay(address announcer, uint256 schemeId, address stealthAddress, bytes ephemeralPubKey, bytes metadata);
    function post(uint8 suite, bytes publicKey, bytes ciphertext, bytes32 secretHash) returns (uint256);
    function claim(uint256 id, bytes secret);
    event CanaryPosted(uint256 indexed id, uint8 indexed suite, address indexed poster, bytes32 secretHash, bytes publicKey, bytes ciphertext);
    event CanaryClaimed(uint256 indexed id, uint8 indexed suite, address indexed poster, address claimant, bytes secret);
}

pub const ETHER: u128 = 1_000_000_000_000_000_000;

pub fn a(x: &Address) -> A {
    A::from(*x)
}

pub fn from_a(x: &A) -> Address {
    x.0 .0
}

fn topic_addr(t: &Value) -> Address {
    unhex(t.as_str().unwrap())[12..].try_into().unwrap()
}

/// The directory holding chain/devnode.py and chain/frametool.py: `PQSAP_CHAIN_DIR`
/// if set, else the chain/ directory next to this crate's source. That is where a
/// crate depending on this one through git finds them too, whatever repository it
/// runs from (`record::repo_root` is the caller's).
pub fn chain_dir() -> std::path::PathBuf {
    std::env::var_os("PQSAP_CHAIN_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../chain"))
}

/// A devnode process for one run, killed on drop.
pub struct Devnode {
    child: Child,
    pub url: String,
    pub started: Instant,
}

impl Devnode {
    /// Starts devnode.py (in `chain_dir()`) on a free port with `fund` prefunded. The
    /// Python interpreter is `DEVNODE_PYTHON` (default /root/deps/venv/bin/python, the
    /// venv chain/setup.sh makes).
    pub fn start(fund: &[(Address, u128)], alloc: &[(Address, Vec<u8>)]) -> Self {
        let port = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
        let python = std::env::var("DEVNODE_PYTHON").unwrap_or_else(|_| "/root/deps/venv/bin/python".into());
        let mut cmd = Command::new(python);
        cmd.arg(chain_dir().join("devnode.py")).arg("--port").arg(port.to_string());
        for (addr, wei) in fund {
            cmd.arg("--fund").arg(format!("{}={wei}", chain::hex0x(addr)));
        }
        for (addr, code) in alloc {
            cmd.arg("--alloc").arg(format!("{}={}", chain::hex0x(addr), chain::hex0x(code)));
        }
        let log = std::fs::File::create(std::env::temp_dir().join(format!("devnode-{port}.log"))).unwrap();
        let child = cmd.stdout(Stdio::null()).stderr(log).spawn().expect("start devnode");
        let url = format!("http://127.0.0.1:{port}");
        let rpc = Rpc::new(&url);
        let t = Instant::now();
        while rpc.call("eth_chainId", json!([])).is_err() {
            assert!(t.elapsed() < Duration::from_secs(120), "devnode did not start");
            std::thread::sleep(Duration::from_millis(200));
        }
        Self { child, url, started: Instant::now() }
    }
}

impl Drop for Devnode {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Accounts derived from one run seed (from the environment or random), never printed.
pub fn account(seed: &[u8; 32], label: &str) -> Account {
    Account::new(scalar_from_seed(&sub_seed(seed, label.as_bytes())))
}

/// The run seed: `PQSAP_RUN_SEED` (64 hex digits) if set, else random.
pub fn run_seed() -> [u8; 32] {
    std::env::var("PQSAP_RUN_SEED")
        .ok()
        .and_then(|s| hex::decode(s.trim()).ok())
        .and_then(|b| b.try_into().ok())
        .unwrap_or_else(rand::random)
}

#[derive(Clone, Debug)]
pub struct Contracts {
    pub announcer: Address,
    pub registry: Address,
    pub pay: Address,
    pub canary: Address,
}

/// A transaction worth recording: what it did, its hash, block and gas.
pub fn tx_json(what: &str, m: &Mined) -> Value {
    json!({ "what": what, "hash": m.hash, "block": m.block, "gas_used": m.gas_used.to_string(), "status": m.status })
}

pub fn deploy_all(rpc: &Rpc, deployer: &Account, log: &mut Vec<Value>) -> Contracts {
    let mut d = |name: &str| {
        let m = chain::deploy(rpc, deployer, &chain::bytecode(name), 0).expect("deploy");
        assert!(m.status, "deploy {name}");
        log.push(tx_json(&format!("deploy {name}"), &m));
        m.contract_address()
    };
    Contracts { announcer: d("ERC5564Announcer"), registry: d("ERC6538Registry"), pay: d("StealthPay"), canary: d("SuiteCanary") }
}

/// Registers `meta` for `registrant` with `registerKeys`.
pub fn register(rpc: &Rpc, c: &Contracts, registrant: &Account, meta: &MetaAddress) -> Result<Mined, RpcError> {
    let data = registerKeysCall { schemeId: U256::from(SCHEME_ID), stealthMetaAddress: Bytes::from(meta.to_bytes()) }.abi_encode();
    chain::send(rpc, registrant, Some(&c.registry), 0, &data, 0)
}

/// Registers raw entry bytes for `registrant` with `registerKeys`: a version 3
/// commitment, or any other value.
pub fn register_bytes(rpc: &Rpc, c: &Contracts, registrant: &Account, entry: &[u8]) -> Result<Mined, RpcError> {
    let data = registerKeysCall { schemeId: U256::from(SCHEME_ID), stealthMetaAddress: Bytes::copy_from_slice(entry) }.abi_encode();
    chain::send(rpc, registrant, Some(&c.registry), 0, &data, 0)
}

/// The storage slot of `registrant`'s entry under `SCHEME_ID` in the ERC-6538 registry,
/// whose `stealthMetaAddressOf` mapping is its first state variable (slot 0): Solidity
/// keeps a `bytes` value of at most 31 bytes in this slot with its length, and a longer
/// one's length here and its data from `keccak256(slot)` on.
pub fn registry_entry_slot(registrant: &Address) -> [u8; 32] {
    let mut outer = [0u8; 64];
    outer[12..32].copy_from_slice(registrant);
    let outer = chain::keccak(&outer);
    let mut inner = [0u8; 64];
    inner[24..32].copy_from_slice(&SCHEME_ID.to_be_bytes());
    inner[32..].copy_from_slice(&outer);
    chain::keccak(&inner)
}

/// Reads a registrant's entry from the registry.
pub fn lookup(rpc: &Rpc, c: &Contracts, registrant: &Address) -> Option<MetaAddress> {
    let data = stealthMetaAddressOfCall { registrant: a(registrant), schemeId: U256::from(SCHEME_ID) }.abi_encode();
    let out = rpc.eth_call(&c.registry, &data).ok()?;
    let b = stealthMetaAddressOfCall::abi_decode_returns(&out).ok()?;
    MetaAddress::from_bytes(&b)
}

/// The raw entry bytes, for checking an entry did not change.
pub fn lookup_bytes(rpc: &Rpc, c: &Contracts, registrant: &Address) -> Vec<u8> {
    let data = stealthMetaAddressOfCall { registrant: a(registrant), schemeId: U256::from(SCHEME_ID) }.abi_encode();
    let out = rpc.eth_call(&c.registry, &data).unwrap();
    stealthMetaAddressOfCall::abi_decode_returns(&out).unwrap().to_vec()
}

/// A payment as sent: the transaction, the stealth address and the envelope's suite and size.
#[derive(Clone, Debug)]
pub struct Sent {
    pub mined: Mined,
    pub stealth: Address,
    pub suite: u8,
    pub envelope_bytes: usize,
}

/// `wallet` pays `amount` wei to the receiver registered as `registrant`, from `payer`.
pub fn pay_registrant(rpc: &Rpc, c: &Contracts, wallet: &Wallet, payer: &Account, registrant: &Address, amount: u128, note: &[u8]) -> Result<Sent, String> {
    let meta = lookup(rpc, c, registrant).ok_or("no registry entry")?;
    pay_meta(rpc, c, wallet, payer, &meta, amount, note)
}

/// `wallet` pays `amount` wei to the receiver of `meta`, from `payer`.
pub fn pay_meta(rpc: &Rpc, c: &Contracts, wallet: &Wallet, payer: &Account, meta: &MetaAddress, amount: u128, note: &[u8]) -> Result<Sent, String> {
    let (stealth, env) = wallet.pay(meta, note).map_err(|e| format!("{e:?}"))?;
    let data = payCall {
        announcer: a(&c.announcer),
        schemeId: U256::from(SCHEME_ID),
        stealthAddress: a(&stealth),
        ephemeralPubKey: Bytes::from(env.ephemeral_pub_key()),
        metadata: Bytes::from(env.metadata()),
    }
    .abi_encode();
    let mined = chain::send(rpc, payer, Some(&c.pay), amount, &data, 0).map_err(|e| e.to_string())?;
    if !mined.status {
        return Err("payment reverted".into());
    }
    Ok(Sent { mined, stealth, suite: env.suite, envelope_bytes: env.to_bytes().len() })
}

/// Announces raw fields (for tampered envelopes), without paying.
pub fn announce_raw(rpc: &Rpc, c: &Contracts, from: &Account, stealth: &Address, eph: Vec<u8>, meta: Vec<u8>) -> Mined {
    let data = announceCall { schemeId: U256::from(SCHEME_ID), stealthAddress: a(stealth), ephemeralPubKey: Bytes::from(eph), metadata: Bytes::from(meta) }.abi_encode();
    chain::send(rpc, from, Some(&c.announcer), 0, &data, 0).unwrap()
}

/// An announcement read back from the chain.
#[derive(Clone, Debug)]
pub struct OnChainAnnouncement {
    pub block: u64,
    pub tx: String,
    pub stealth: Address,
    pub eph: Vec<u8>,
    pub meta: Vec<u8>,
}

/// Every announcement under this scheme from `from_block`.
pub fn announcements(rpc: &Rpc, c: &Contracts, from_block: u64) -> Vec<OnChainAnnouncement> {
    let topic0 = chain::hex0x(Announcement::SIGNATURE_HASH.as_slice());
    let scheme = chain::hex0x(&U256::from(SCHEME_ID).to_be_bytes::<32>());
    rpc.logs(json!({"address": chain::hex0x(&c.announcer), "fromBlock": format!("0x{from_block:x}"), "toBlock": "latest", "topics": [topic0, scheme]}))
        .into_iter()
        .map(|l| {
            let topics: Vec<FixedBytes<32>> = l["topics"].as_array().unwrap().iter().map(|t| FixedBytes::<32>::from_slice(&unhex(t.as_str().unwrap()))).collect();
            let ev = Announcement::decode_raw_log(topics, &unhex(l["data"].as_str().unwrap())).unwrap();
            OnChainAnnouncement {
                block: qty(&l["blockNumber"]) as u64,
                tx: l["transactionHash"].as_str().unwrap().to_string(),
                stealth: topic_addr(&l["topics"][2]),
                eph: ev.ephemeralPubKey.to_vec(),
                meta: ev.metadata.to_vec(),
            }
        })
        .collect()
}

/// Scans every announcement: the payments found, and the time per entry.
pub fn scan_chain(rpc: &Rpc, c: &Contracts, wallet: &Wallet, from_block: u64) -> (Vec<(OnChainAnnouncement, Payment)>, usize, f64) {
    let anns = announcements(rpc, c, from_block);
    let t = Instant::now();
    let found: Vec<_> = anns.iter().filter_map(|x| wallet.scan(&x.stealth, &x.eph, &x.meta).map(|p| (x.clone(), p))).collect();
    let us = t.elapsed().as_secs_f64() * 1e6 / anns.len().max(1) as f64;
    (found, anns.len(), us)
}

/// Spends a found payment: sends its balance, less gas, from the stealth address to `to`.
pub fn spend(rpc: &Rpc, p: &Payment, to: &Address) -> Result<Mined, RpcError> {
    let acct = Account::new(p.stealth_sk);
    assert_eq!(acct.address, p.stealth, "stealth key opens the stealth address");
    let bal = rpc.balance(&acct.address);
    let gas = 100_000u64;
    let max_fee = rpc.base_fee() * 2 + 1_000_000_000;
    chain::send(rpc, &acct, Some(to), bal - gas as u128 * max_fee, &[], gas)
}

/// A canary under `suite`: its key pair is the poster's; the secret is the
/// suite's shared secret, whose keccak256 goes on chain.
pub struct CanaryHeld {
    pub id: u64,
    pub suite: u8,
    pub secret: Vec<u8>,
}

/// Makes a canary for `suite` (ERC section 8): a key pair for the suite, an
/// encapsulation to it, and the shared secret `ss_kem` whose keccak256 goes on chain.
fn make_canary(suite: u8) -> (Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>) {
    let s = by_id(suite).unwrap();
    let (pk, sk) = s.keygen(&rand::random());
    let mut coins: [u8; 32] = rand::random();
    let (ss_kem, ct) = s.kem_encaps(&pk, &coins).unwrap();
    coins.zeroize();
    (pk, sk, ct, ss_kem)
}

fn post(rpc: &Rpc, c: &Contracts, poster: &Account, suite: u8, pk: Vec<u8>, ct: Vec<u8>, ss_kem: &[u8], log: &mut Vec<Value>) -> u64 {
    let id = canary_count(rpc, c);
    let data = postCall { suite, publicKey: Bytes::from(pk), ciphertext: Bytes::from(ct), secretHash: FixedBytes::from(chain::keccak(ss_kem)) }.abi_encode();
    let m = chain::send(rpc, poster, Some(&c.canary), 0, &data, 0).unwrap();
    assert!(m.status);
    log.push(tx_json(&format!("post canary for suite 0x{suite:02x}"), &m));
    id
}

/// Posts a canary as ERC section 8 requires: afterwards the poster erases the
/// decapsulation key, the encapsulation randomness and `ss_kem` (here, its own
/// copies, zeroized). Returns the canary's id.
pub fn post_canary(rpc: &Rpc, c: &Contracts, poster: &Account, suite: u8, log: &mut Vec<Value>) -> u64 {
    let (pk, mut sk, ct, mut ss_kem) = make_canary(suite);
    let id = post(rpc, c, poster, suite, pk, ct, &ss_kem, log);
    sk.zeroize();
    ss_kem.zeroize();
    id
}

/// A canary whose poster keeps its decapsulation key, as a party that breaks the
/// suite (or a poster that broke the rule) would: the test's stand-in for a break.
pub fn post_canary_keeping_secret(rpc: &Rpc, c: &Contracts, poster: &Account, suite: u8, log: &mut Vec<Value>) -> CanaryHeld {
    let (pk, sk, ct, ss_kem) = make_canary(suite);
    let id = post(rpc, c, poster, suite, pk, ct.clone(), &ss_kem, log);
    // The secret is recovered by decapsulating, which only the key holder can do.
    let secret = by_id(suite).unwrap().kem_decaps(&sk, &ct).unwrap();
    assert_eq!(secret, ss_kem);
    CanaryHeld { id, suite, secret }
}

fn canary_count(rpc: &Rpc, c: &Contracts) -> u64 {
    let sel = &chain::keccak(b"count()")[..4];
    let out = rpc.eth_call(&c.canary, sel).unwrap();
    U256::from_be_slice(&out).to::<u64>()
}

pub fn claim_canary(rpc: &Rpc, c: &Contracts, claimant: &Account, h: &CanaryHeld) -> Mined {
    let data = claimCall { id: U256::from(h.id), secret: Bytes::from(h.secret.clone()) }.abi_encode();
    chain::send(rpc, claimant, Some(&c.canary), 0, &data, 0).unwrap()
}

/// What a watching wallet does on its own: reads every claimed canary and lets the
/// wallet's N-poster rule decide (ERC section 8). Returns the suites it denied.
pub fn watch_canaries(rpc: &Rpc, c: &Contracts, wallet: &mut Wallet, from_block: u64) -> Vec<u8> {
    let topic0 = chain::hex0x(CanaryClaimed::SIGNATURE_HASH.as_slice());
    let mut denied = vec![];
    for l in rpc.logs(json!({"address": chain::hex0x(&c.canary), "fromBlock": format!("0x{from_block:x}"), "toBlock": "latest", "topics": [topic0]})) {
        let suite = unhex(l["topics"][2].as_str().unwrap())[31];
        let poster = topic_addr(&l["topics"][3]);
        if wallet.observe_canary_claim(suite, &poster) {
            denied.push(suite);
        }
    }
    denied
}

/// A wallet that trusts `posters` for `suite`'s canaries.
pub fn trusting(mut w: Wallet, suite: u8, posters: &[Address]) -> Wallet {
    w.canary_posters.insert(suite, posters.iter().copied().collect());
    w
}

/// The EIP-712 digest `registerKeysOnBehalf` checks.
pub fn on_behalf_digest(rpc: &Rpc, c: &Contracts, registrant: &Address, meta: &[u8]) -> [u8; 32] {
    let ds = rpc.eth_call(&c.registry, &DOMAIN_SEPARATORCall {}.abi_encode()).unwrap();
    let nonce = rpc.eth_call(&c.registry, &nonceOfCall { registrant: a(registrant) }.abi_encode()).unwrap();
    let type_hash = chain::keccak(b"Erc6538RegistryEntry(uint256 schemeId,bytes stealthMetaAddress,uint256 nonce)");
    let mut enc = type_hash.to_vec();
    enc.extend_from_slice(&U256::from(SCHEME_ID).to_be_bytes::<32>());
    enc.extend_from_slice(&chain::keccak(meta));
    enc.extend_from_slice(&nonce);
    let struct_hash = chain::keccak(&enc);
    chain::keccak(&[b"\x19\x01".as_slice(), &ds, &struct_hash].concat())
}

pub fn register_on_behalf(rpc: &Rpc, c: &Contracts, relayer: &Account, registrant: &Address, signature: Vec<u8>, meta: &[u8]) -> Result<Mined, RpcError> {
    let data = registerKeysOnBehalfCall {
        registrant: a(registrant),
        schemeId: U256::from(SCHEME_ID),
        signature: Bytes::from(signature),
        stealthMetaAddress: Bytes::from(meta.to_vec()),
    }
    .abi_encode();
    chain::send(rpc, relayer, Some(&c.registry), 0, &data, 0)
}

/// One scenario's record.
pub struct Run {
    pub name: String,
    pub txs: Vec<Value>,
    pub checks: Vec<Value>,
    pub measures: serde_json::Map<String, Value>,
    pub notes: Vec<String>,
    t0: Instant,
}

impl Run {
    pub fn new(name: &str) -> Self {
        eprintln!("== {name}");
        Self { name: name.into(), txs: vec![], checks: vec![], measures: Default::default(), notes: vec![], t0: Instant::now() }
    }
    pub fn check(&mut self, what: &str, pass: bool, detail: Value) {
        eprintln!("  [{}] {what}", if pass { "pass" } else { "FAIL" });
        self.checks.push(json!({ "check": what, "pass": pass, "detail": detail }));
    }
    pub fn tx(&mut self, what: &str, m: &chain::Mined) {
        self.txs.push(tx_json(what, m));
    }
    pub fn measure(&mut self, k: &str, v: Value) {
        self.measures.insert(k.into(), v);
    }
    pub fn done(self) -> Value {
        let pass = self.checks.iter().all(|c| c["pass"] == true);
        json!({ "scenario": self.name, "pass": pass, "seconds": (self.t0.elapsed().as_secs_f64() * 10.0).round() / 10.0,
                "checks": self.checks, "transactions": self.txs, "measures": self.measures, "notes": self.notes })
    }
}

