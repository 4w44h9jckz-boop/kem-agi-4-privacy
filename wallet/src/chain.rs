//! A small client for the local chain: JSON-RPC over HTTP, EIP-1559 transactions
//! signed with k256, contract deployment, logs. The chain automines, so a
//! transaction's receipt exists as soon as `eth_sendRawTransaction` returns.

use crate::spend::{address_of, Address};
use k256::ecdsa::SigningKey;
use k256::{ProjectivePoint, Scalar};
use serde_json::{json, Value};
use sha3::{Digest, Keccak256};
use std::cell::Cell;

#[derive(Debug, Clone)]
pub struct RpcError {
    pub code: i64,
    pub message: String,
    pub data: Option<Value>,
}

impl std::fmt::Display for RpcError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match &self.data {
            Some(Value::String(d)) => write!(f, "rpc error {}: {} (data {d})", self.code, self.message),
            _ => write!(f, "rpc error {}: {}", self.code, self.message),
        }
    }
}

pub struct Rpc {
    url: String,
    agent: ureq::Agent,
    id: Cell<u64>,
}

pub fn hex0x(b: &[u8]) -> String {
    format!("0x{}", hex::encode(b))
}

pub fn unhex(s: &str) -> Vec<u8> {
    hex::decode(s.trim_start_matches("0x")).expect("hex")
}

pub fn qty(v: &Value) -> u128 {
    u128::from_str_radix(v.as_str().unwrap_or("0x0").trim_start_matches("0x"), 16).unwrap_or(0)
}

pub fn addr_hex(a: &Address) -> String {
    hex0x(a)
}

impl Rpc {
    pub fn new(url: &str) -> Self {
        let agent: ureq::Agent = ureq::Agent::config_builder().proxy(None).http_status_as_error(false).build().into();
        Self { url: url.to_string(), agent, id: Cell::new(1) }
    }
    pub fn call(&self, method: &str, params: Value) -> Result<Value, RpcError> {
        let id = self.id.get();
        self.id.set(id + 1);
        let body = json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params});
        let mut resp = self
            .agent
            .post(&self.url)
            .send_json(&body)
            .map_err(|e| RpcError { code: -1, message: format!("transport: {e}"), data: None })?;
        let v: Value = resp.body_mut().read_json().map_err(|e| RpcError { code: -1, message: format!("decode: {e}"), data: None })?;
        if let Some(e) = v.get("error") {
            return Err(RpcError { code: e["code"].as_i64().unwrap_or(0), message: e["message"].as_str().unwrap_or("").to_string(), data: e.get("data").cloned() });
        }
        Ok(v["result"].clone())
    }
    pub fn chain_id(&self) -> u64 {
        qty(&self.call("eth_chainId", json!([])).unwrap()) as u64
    }
    pub fn block_number(&self) -> u64 {
        qty(&self.call("eth_blockNumber", json!([])).unwrap()) as u64
    }
    pub fn balance(&self, a: &Address) -> u128 {
        qty(&self.call("eth_getBalance", json!([addr_hex(a), "latest"])).unwrap())
    }
    pub fn nonce(&self, a: &Address) -> u64 {
        qty(&self.call("eth_getTransactionCount", json!([addr_hex(a), "latest"])).unwrap()) as u64
    }
    pub fn code(&self, a: &Address) -> Vec<u8> {
        unhex(self.call("eth_getCode", json!([addr_hex(a), "latest"])).unwrap().as_str().unwrap())
    }
    pub fn base_fee(&self) -> u128 {
        let b = self.call("eth_getBlockByNumber", json!(["latest", false])).unwrap();
        qty(&b["baseFeePerGas"])
    }
    /// One storage word of `a` at `slot`.
    pub fn storage(&self, a: &Address, slot: &[u8; 32]) -> [u8; 32] {
        let v = unhex(self.call("eth_getStorageAt", json!([addr_hex(a), hex0x(slot), "latest"])).unwrap().as_str().unwrap());
        let mut w = [0u8; 32];
        w[32 - v.len()..].copy_from_slice(&v);
        w
    }
    pub fn eth_call(&self, to: &Address, data: &[u8]) -> Result<Vec<u8>, RpcError> {
        let r = self.call("eth_call", json!([{"to": addr_hex(to), "data": hex0x(data)}, "latest"]))?;
        Ok(unhex(r.as_str().unwrap_or("0x")))
    }
    pub fn send_raw(&self, raw: &[u8]) -> Result<String, RpcError> {
        Ok(self.call("eth_sendRawTransaction", json!([hex0x(raw)]))?.as_str().unwrap().to_string())
    }
    pub fn receipt(&self, hash: &str) -> Value {
        self.call("eth_getTransactionReceipt", json!([hash])).unwrap()
    }
    pub fn logs(&self, filter: Value) -> Vec<Value> {
        self.call("eth_getLogs", json!([filter])).unwrap().as_array().cloned().unwrap_or_default()
    }
}

/// Minimal RLP: byte strings and lists.
pub enum Rlp {
    B(Vec<u8>),
    L(Vec<Rlp>),
}

pub fn rlp_uint(x: u128) -> Rlp {
    let b = x.to_be_bytes();
    let i = b.iter().position(|&v| v != 0).unwrap_or(16);
    Rlp::B(b[i..].to_vec())
}

pub fn rlp_u256(b: &[u8; 32]) -> Rlp {
    let i = b.iter().position(|&v| v != 0).unwrap_or(32);
    Rlp::B(b[i..].to_vec())
}

fn rlp_len(prefix: u8, n: usize, out: &mut Vec<u8>) {
    if n < 56 {
        out.push(prefix + n as u8);
    } else {
        let b = (n as u64).to_be_bytes();
        let i = b.iter().position(|&v| v != 0).unwrap();
        out.push(prefix + 55 + (8 - i) as u8);
        out.extend_from_slice(&b[i..]);
    }
}

impl Rlp {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        match self {
            Rlp::B(b) if b.len() == 1 && b[0] < 0x80 => out.push(b[0]),
            Rlp::B(b) => {
                rlp_len(0x80, b.len(), &mut out);
                out.extend_from_slice(b);
            }
            Rlp::L(items) => {
                let body: Vec<u8> = items.iter().flat_map(|i| i.encode()).collect();
                rlp_len(0xc0, body.len(), &mut out);
                out.extend(body);
            }
        }
        out
    }
}

pub fn keccak(b: &[u8]) -> [u8; 32] {
    Keccak256::digest(b).into()
}

/// An account that signs transactions. Its key comes from the caller (the
/// environment or a seed) and is never printed.
pub struct Account {
    pub sk: Scalar,
    pub address: Address,
}

impl Account {
    pub fn new(sk: Scalar) -> Self {
        Self { address: address_of(&(ProjectivePoint::GENERATOR * sk)), sk }
    }
    /// A recoverable ECDSA signature over a 32-byte digest: (y_parity, r, s), low-s.
    pub fn sign_digest(&self, digest: &[u8; 32]) -> (u8, [u8; 32], [u8; 32]) {
        let key = SigningKey::from_bytes(&self.sk.to_bytes()).unwrap();
        let (sig, rec) = key.sign_prehash_recoverable(digest).unwrap();
        let b = sig.to_bytes();
        (rec.to_byte(), b[..32].try_into().unwrap(), b[32..].try_into().unwrap())
    }
    /// The 65-byte `r || s || v` form (v = 27 + parity) that `ecrecover` callers expect.
    pub fn sign_rsv(&self, digest: &[u8; 32]) -> Vec<u8> {
        let (v, r, s) = self.sign_digest(digest);
        [r.as_slice(), s.as_slice(), &[27 + v]].concat()
    }
}

/// A mined transaction's receipt, with what the scenarios record.
#[derive(Debug, Clone)]
pub struct Mined {
    pub hash: String,
    pub block: u64,
    pub gas_used: u128,
    pub status: bool,
    pub receipt: Value,
}

impl Mined {
    pub fn from_receipt(hash: String, r: Value) -> Self {
        Self { block: qty(&r["blockNumber"]) as u64, gas_used: qty(&r["gasUsed"]), status: qty(&r["status"]) == 1, receipt: r, hash }
    }
    pub fn contract_address(&self) -> Address {
        unhex(self.receipt["contractAddress"].as_str().expect("contract address")).try_into().unwrap()
    }
}

/// `eth_estimateGas` for a call from `from`.
pub fn estimate(rpc: &Rpc, from: &Address, to: Option<&Address>, value: u128, data: &[u8]) -> Result<u64, RpcError> {
    let mut call = json!({"from": hex0x(from), "value": format!("0x{value:x}"), "data": hex0x(data)});
    if let Some(t) = to {
        call["to"] = json!(hex0x(t));
    }
    Ok(qty(&rpc.call("eth_estimateGas", json!([call, "latest"]))?) as u64)
}

/// Signs and sends an EIP-1559 transaction, returning its receipt. `gas == 0`
/// estimates the limit (plus a quarter).
pub fn send(rpc: &Rpc, from: &Account, to: Option<&Address>, value: u128, data: &[u8], gas: u64) -> Result<Mined, RpcError> {
    let gas = if gas == 0 { estimate(rpc, &from.address, to, value, data)? * 5 / 4 } else { gas };
    let chain_id = rpc.chain_id() as u128;
    let nonce = rpc.nonce(&from.address) as u128;
    let prio = 1_000_000_000u128;
    let max_fee = rpc.base_fee() * 2 + prio;
    let fields = |sig: Option<(u8, [u8; 32], [u8; 32])>| {
        let mut f = vec![
            rlp_uint(chain_id),
            rlp_uint(nonce),
            rlp_uint(prio),
            rlp_uint(max_fee),
            rlp_uint(gas as u128),
            Rlp::B(to.map(|a| a.to_vec()).unwrap_or_default()),
            rlp_uint(value),
            Rlp::B(data.to_vec()),
            Rlp::L(vec![]),
        ];
        if let Some((v, r, s)) = sig {
            f.push(rlp_uint(v as u128));
            f.push(rlp_u256(&r));
            f.push(rlp_u256(&s));
        }
        [vec![0x02], Rlp::L(f).encode()].concat()
    };
    let sig = from.sign_digest(&keccak(&fields(None)));
    let hash = rpc.send_raw(&fields(Some(sig)))?;
    let r = rpc.receipt(&hash);
    Ok(Mined::from_receipt(hash, r))
}

/// Deploys `bytecode` (creation code, constructor arguments appended).
pub fn deploy(rpc: &Rpc, from: &Account, bytecode: &[u8], gas: u64) -> Result<Mined, RpcError> {
    send(rpc, from, None, 0, bytecode, gas)
}

/// The creation code of a compiled contract in wallet/contracts/build.
pub fn artifact(name: &str) -> Value {
    let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("contracts/build").join(format!("{name}.json"));
    serde_json::from_str(&std::fs::read_to_string(&p).unwrap_or_else(|_| panic!("missing {}", p.display()))).unwrap()
}

pub fn bytecode(name: &str) -> Vec<u8> {
    unhex(artifact(name)["bytecode"].as_str().unwrap())
}
