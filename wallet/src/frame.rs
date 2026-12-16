//! EIP-8141 frame transactions as execution-specs implements them at
//! devnets/frames/1 (commit 21f50fe, fork bogota), the frame account
//! (contracts/FrameAccount.yul behind contracts/FrameAccountProxy.yul, with
//! contracts/WotsValidator.yul for WOTS+ one-time keys), and scenarios 6 and 7.
//!
//! Payload: rlp([chain_id, nonce_keys, nonce_seq, sender, frames, signatures,
//! fees, blob_versioned_hashes]) with frames [mode, flags, target, [execution,
//! state], value, data], signatures [scheme, signer, msg, signature] and fees
//! [max_priority_fee_per_gas, max_fee_per_gas, max_fee_per_blob_gas]. The
//! signature hash is keccak(0x06 || rlp(tx)) with every empty-msg signature's
//! bytes emptied. `chain/frametool.py decode` checks this encoder against EELS.

use crate::chain::{self, hex0x, keccak, qty, rlp_uint, unhex, Account, Mined, Rlp, Rpc, RpcError};
use crate::demo::*;
use crate::kem::sub_seed;
use crate::spend::{frame_account_address, frame_account_initcode, Address, FRAME_FACTORY, SPEND_ACCOUNT, SPEND_EOA};
use crate::wallet::{Receiver, Wallet, SCHEME_ID};
use alloy_primitives::{Bytes, U256};
use alloy_sol_types::{sol, SolCall};
use serde_json::{json, Value};

/// Where the devnode puts the shared FrameAccount implementation.
pub const FRAME_ACCOUNT_IMPL: Address = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x81, 0x41, 0xa0];
/// Where the devnode puts the WOTS+ validator FrameAccount delegates to.
pub const FRAME_WOTS_VALIDATOR: Address = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x81, 0x41, 0xa1];

pub const DEFAULT: u8 = 0;
pub const VERIFY: u8 = 1;
pub const SENDER: u8 = 2;
pub const APPROVE_PAYMENT: u8 = 1;
pub const APPROVE_EXECUTION: u8 = 2;
pub const ARBITRARY: u8 = 0;
pub const SECP256K1: u8 = 1;
pub const P256: u8 = 2;

/// EIP-8141 public-mempool limits (EIP text, Mempool, Constants).
pub const MAX_VERIFY_GAS: u64 = 100_000;
pub const MAX_VERIFY_STATE_GAS: u64 = 500_000;
/// The intrinsic cost of validating one SECP256K1 signature (EIP text, Transaction Signatures).
pub const SECP256K1_SIG_GAS: u64 = 2_800;
/// The same for P256 and ARBITRARY entries (vm/gas.py:193, 204, 212 at 21f50fe).
pub const P256_SIG_GAS: u64 = 6_700;
pub const ARBITRARY_SIG_GAS: u64 = 100;

/// The intrinsic signature validation gas of a scheme.
pub fn sig_gas(scheme: u8) -> u64 {
    match scheme {
        ARBITRARY => ARBITRARY_SIG_GAS,
        P256 => P256_SIG_GAS,
        _ => SECP256K1_SIG_GAS,
    }
}

/// The execution gas a WOTS+ frame must give `wotsAdvance` (WotsValidator.yul).
pub const WOTS_ADVANCE_GAS: u64 = 20_000;

sol! {
    function isValidSignature(bytes32 hash, bytes signature) returns (bytes4);
    function rotate(address next);
    function signer() returns (address);
    function setCanary(address canary, uint256 id);
    function wotsEnable(bytes32 commitment);
    function wotsAdvance(bytes32 next);
    function wotsCommitment() returns (bytes32);
}

#[derive(Clone, Debug)]
pub struct Frame {
    pub mode: u8,
    pub flags: u8,
    pub target: Option<Address>,
    pub execution_gas: u64,
    pub state_gas: u64,
    pub value: u128,
    pub data: Vec<u8>,
    pub label: String,
}

#[derive(Clone, Debug)]
pub struct Sig {
    pub scheme: u8,
    pub signer: Vec<u8>,
    pub msg: Vec<u8>,
    pub signature: Vec<u8>,
}

#[derive(Clone, Debug)]
pub struct FrameTx {
    pub chain_id: u64,
    pub nonce_seq: u64,
    pub sender: Address,
    pub frames: Vec<Frame>,
    pub signatures: Vec<Sig>,
    pub max_priority_fee: u128,
    pub max_fee: u128,
}

impl FrameTx {
    fn rlp(&self, elide: bool) -> Rlp {
        let frames = self
            .frames
            .iter()
            .map(|f| {
                Rlp::L(vec![
                    rlp_uint(f.mode as u128),
                    rlp_uint(f.flags as u128),
                    Rlp::B(f.target.map(|t| t.to_vec()).unwrap_or_default()),
                    Rlp::L(vec![rlp_uint(f.execution_gas as u128), rlp_uint(f.state_gas as u128)]),
                    rlp_uint(f.value),
                    Rlp::B(f.data.clone()),
                ])
            })
            .collect();
        let sigs = self
            .signatures
            .iter()
            .map(|s| {
                let bytes = if elide && s.msg.is_empty() { vec![] } else { s.signature.clone() };
                Rlp::L(vec![rlp_uint(s.scheme as u128), Rlp::B(s.signer.clone()), Rlp::B(s.msg.clone()), Rlp::B(bytes)])
            })
            .collect();
        Rlp::L(vec![
            rlp_uint(self.chain_id as u128),
            Rlp::L(vec![rlp_uint(0)]), // nonce_keys = (0,): the account nonce
            rlp_uint(self.nonce_seq as u128),
            Rlp::B(self.sender.to_vec()),
            Rlp::L(frames),
            Rlp::L(sigs),
            Rlp::L(vec![rlp_uint(self.max_priority_fee), rlp_uint(self.max_fee), rlp_uint(0)]),
            Rlp::L(vec![]),
        ])
    }
    pub fn sig_hash(&self) -> [u8; 32] {
        keccak(&[vec![0x06], self.rlp(true).encode()].concat())
    }
    pub fn raw(&self) -> Vec<u8> {
        [vec![0x06], self.rlp(false).encode()].concat()
    }
    /// Adds a SECP256K1 signature by `key` over the canonical signature hash.
    pub fn sign(&mut self, key: &Account) {
        self.signatures.push(Sig { scheme: SECP256K1, signer: key.address.to_vec(), msg: vec![], signature: vec![] });
        let (v, r, s) = key.sign_digest(&self.sig_hash());
        self.signatures.last_mut().unwrap().signature = [vec![v], r.to_vec(), s.to_vec()].concat();
    }
    /// Adds an empty ARBITRARY entry (empty msg, so the signature hash elides
    /// its bytes) and returns its index.
    pub fn add_arbitrary(&mut self) -> usize {
        self.signatures.push(Sig { scheme: ARBITRARY, signer: vec![], msg: vec![], signature: vec![] });
        self.signatures.len() - 1
    }
    /// Signs with `chain`'s current WOTS+ key into a new ARBITRARY entry. The
    /// frames must already hold `wotsAdvance(chain.commitment(chain.next + 1))`.
    pub fn sign_wots(&mut self, chain: &mut crate::wots::KeyChain) {
        let i = self.add_arbitrary();
        let h = self.sig_hash();
        self.signatures[i].signature = chain.sign_next(&h);
    }
    /// The frames up to and including the first frame that can set the payer.
    fn validation_prefix(&self) -> &[Frame] {
        let end = self.frames.iter().position(|f| f.mode == VERIFY && f.flags & APPROVE_PAYMENT != 0).map(|i| i + 1).unwrap_or(0);
        &self.frames[..end]
    }
    /// The structural public-mempool rules of EIP-8141 that can be checked
    /// without tracing: a recognized self-relay prefix ([self_verify] or
    /// [deploy, self_verify]), the prefix's execution gas (plus signature
    /// validation) within MAX_VERIFY_GAS and its state gas within
    /// MAX_VERIFY_STATE_GAS, and no VERIFY frame after it. The trace rules
    /// (storage reads outside the sender, banned opcodes) need a mempool
    /// implementation, which EELS does not have; `trace_note` records what the
    /// account's own code does.
    pub fn mempool_static_check(&self, trace_note: &str) -> Value {
        let p = self.validation_prefix();
        let shape: Vec<&str> = p
            .iter()
            .map(|f| match (f.mode, f.flags) {
                (DEFAULT, 0) => "deploy",
                (VERIFY, 3) => "self_verify",
                (VERIFY, 2) => "only_verify",
                (VERIFY, 1) => "pay",
                _ => "other",
            })
            .collect();
        let recognized = shape == ["self_verify"] || shape == ["deploy", "self_verify"];
        let exec: u64 = p.iter().map(|f| f.execution_gas).sum::<u64>() + self.signatures.iter().map(|s| sig_gas(s.scheme)).sum::<u64>();
        let state: u64 = p.iter().map(|f| f.state_gas).sum();
        let verify_after = self.frames[p.len()..].iter().any(|f| f.mode == VERIFY);
        json!({
            "validation_prefix": shape, "recognized_prefix": recognized,
            "prefix_execution_gas_with_signatures": exec, "max_verify_gas": MAX_VERIFY_GAS, "within_max_verify_gas": exec <= MAX_VERIFY_GAS,
            "prefix_state_gas": state, "max_verify_state_gas": MAX_VERIFY_STATE_GAS, "within_max_verify_state_gas": state <= MAX_VERIFY_STATE_GAS,
            "no_verify_after_prefix": !verify_after,
            "static_rules_pass": recognized && exec <= MAX_VERIFY_GAS && state <= MAX_VERIFY_STATE_GAS && !verify_after,
            "trace_rules": trace_note,
        })
    }
}

/// Code the devnode puts in genesis: the CREATE2 factory, the shared
/// FrameAccount implementation and its WOTS+ validator.
pub fn genesis_alloc() -> Vec<(Address, Vec<u8>)> {
    let runtime = |n: &str| unhex(chain::artifact(n)["runtime"].as_str().unwrap());
    vec![(FRAME_FACTORY, runtime("Create2Factory")), (FRAME_ACCOUNT_IMPL, runtime("FrameAccount")),
         (FRAME_WOTS_VALIDATOR, runtime("WotsValidator"))]
}

/// A frame transaction from `sender`, unsigned, with current fees and nonce.
pub fn new_tx(rpc: &Rpc, sender: &Address, frames: Vec<Frame>) -> FrameTx {
    let prio = 1_000_000_000u128;
    FrameTx { chain_id: rpc.chain_id(), nonce_seq: rpc.nonce(sender), sender: *sender, frames, signatures: vec![], max_priority_fee: prio, max_fee: rpc.base_fee() * 2 + prio }
}

/// Sends a signed frame transaction; on success its receipt.
pub fn send_frame(rpc: &Rpc, tx: &FrameTx) -> Result<Mined, RpcError> {
    let hash = rpc.send_raw(&tx.raw())?;
    Ok(Mined::from_receipt(hash.clone(), rpc.receipt(&hash)))
}

/// `chain/frametool.py decode` on the raw transaction: EELS's own decoding.
pub fn eels_decode(tx: &FrameTx) -> Value {
    let python = std::env::var("DEVNODE_PYTHON").unwrap_or_else(|_| "/root/deps/venv/bin/python".into());
    let out = std::process::Command::new(python).arg(crate::demo::chain_dir().join("frametool.py")).arg("decode").arg(hex0x(&tx.raw())).output().unwrap();
    serde_json::from_slice(&out.stdout).unwrap_or(json!({ "error": String::from_utf8_lossy(&out.stderr) }))
}

pub fn deploy_frame(signer: &Address) -> Frame {
    Frame { mode: DEFAULT, flags: 0, target: Some(FRAME_FACTORY), execution_gas: 60_000, state_gas: 400_000, value: 0, data: frame_account_initcode(signer), label: "deploy".into() }
}

pub fn self_verify_frame() -> Frame {
    Frame { mode: VERIFY, flags: APPROVE_PAYMENT | APPROVE_EXECUTION, target: None, execution_gas: 30_000, state_gas: 0, value: 0, data: vec![], label: "self_verify".into() }
}

pub fn rotate_frame(account: &Address, next: &Address) -> Frame {
    Frame { mode: SENDER, flags: 0, target: Some(*account), execution_gas: 50_000, state_gas: 0, value: 0,
            data: rotateCall { next: a(next) }.abi_encode(), label: "rotate signing key".into() }
}

/// A SENDER frame replacing the account's secp256k1 signer by a WOTS+ commitment.
pub fn wots_enable_frame(account: &Address, commitment: &[u8; 32]) -> Frame {
    Frame { mode: SENDER, flags: 0, target: Some(*account), execution_gas: 30_000, state_gas: 0, value: 0,
            data: wotsEnableCall { commitment: (*commitment).into() }.abi_encode(), label: "rotate to WOTS+ keys".into() }
}

/// The VERIFY frame of a WOTS+ account, with `execution_gas` for the validator.
pub fn wots_verify_frame(execution_gas: u64) -> Frame {
    Frame { mode: VERIFY, flags: APPROVE_PAYMENT | APPROVE_EXECUTION, target: None, execution_gas, state_gas: 0, value: 0, data: vec![], label: "self_verify (WOTS+)".into() }
}

/// The SENDER frame that must follow a WOTS+ VERIFY frame: the next commitment.
pub fn wots_advance_frame(account: &Address, next: &[u8; 32]) -> Frame {
    Frame { mode: SENDER, flags: 0, target: Some(*account), execution_gas: WOTS_ADVANCE_GAS, state_gas: 0, value: 0,
            data: wotsAdvanceCall { next: (*next).into() }.abi_encode(), label: "advance the WOTS+ commitment".into() }
}

/// Execution gas of WotsValidator's VERIFY frame for a digest `m`, in a
/// transaction of `frames` frames with one signature entry, the VERIFY frame
/// first. Each chain i runs 15 - d_i steps in unrolled blocks of 8, 4, 2 and 1
/// steps, entered by the bits of 15 - d_i, costing `WOTS_BLOCK_GAS` each; the
/// rest is `WOTS_VERIFY_BASE` plus `WOTS_VERIFY_PER_FRAME` for each frame the
/// validator scans for POST_TX. The block costs come from the compiled code;
/// the base was measured on the devnode, and `erc_behaviours` checks the model
/// against the gas used by every WOTS+ VERIFY frame it sends.
pub const WOTS_BLOCK_GAS: [(usize, u64); 4] = [(8, 613), (4, 317), (2, 177), (1, 79)];
pub const WOTS_VERIFY_BASE: u64 = 30_325;
pub const WOTS_VERIFY_PER_FRAME: u64 = 68;

/// The block gas of the chains alone (see `wots_verify_gas`).
pub fn wots_chain_gas(m: &[u8; 32]) -> u64 {
    crate::wots::positions(m).iter()
        .map(|d| WOTS_BLOCK_GAS.iter().filter(|(b, _)| (crate::wots::W - 1 - d) & b != 0).map(|(_, g)| g).sum::<u64>())
        .sum()
}

pub fn wots_verify_gas(m: &[u8; 32], frames: usize) -> u64 {
    WOTS_VERIFY_BASE + WOTS_VERIFY_PER_FRAME * frames as u64 + wots_chain_gas(m)
}

/// What `wots_choose_limit` settled on.
pub struct WotsLimit {
    /// Chain steps the verifier runs: sum of 15 - d_i.
    pub steps: usize,
    /// Unrolled blocks the verifier enters.
    pub blocks: usize,
    /// The model's execution gas for the VERIFY frame.
    pub predicted_gas: u64,
    /// How many limits were tried before one fit (1 when the first did).
    pub tries: u64,
}

/// An unsigned transaction from `account` with `frames`, the first a WOTS+ VERIFY
/// frame, whose execution gas limit this sets: the most the public mempool takes
/// for a one-entry [self_verify] prefix (MAX_VERIFY_GAS less ARBITRARY_SIG_GAS),
/// lowered by one while the signature `key` would make needs more than the
/// limit. The signature hash covers the limit, so each try changes the chain
/// steps; nothing is signed until one fits.
pub fn wots_choose_limit(rpc: &Rpc, account: &Address, key: &crate::wots::OneTimeKey, frames: Vec<Frame>) -> (FrameTx, WotsLimit) {
    let c = key.commitment();
    let mut tx = new_tx(rpc, account, frames);
    tx.signatures.clear();
    tx.add_arbitrary();
    let mut limit = MAX_VERIFY_GAS - ARBITRARY_SIG_GAS;
    let mut tries = 1;
    loop {
        tx.frames[0].execution_gas = limit;
        let m = crate::wots::digest(&key.pub_seed, &c, &tx.sig_hash());
        let predicted_gas = wots_verify_gas(&m, tx.frames.len());
        if predicted_gas <= limit {
            tx.signatures.clear();
            let blocks = crate::wots::positions(&m).iter()
                .map(|d| ((crate::wots::W - 1 - d) as u32).count_ones() as usize).sum();
            return (tx, WotsLimit { steps: crate::wots::verify_steps(&m), blocks, predicted_gas, tries });
        }
        limit -= 1;
        tries += 1;
    }
}

/// The account's WOTS+ commitment, or zero if its signer is a secp256k1 key.
pub fn current_commitment(rpc: &Rpc, account: &Address) -> Option<[u8; 32]> {
    let out = rpc.eth_call(account, &wotsCommitmentCall {}.abi_encode()).ok()?;
    out.try_into().ok()
}

pub fn register_frame(c: &Contracts, meta: &[u8]) -> Frame {
    Frame { mode: SENDER, flags: 0, target: Some(c.registry), execution_gas: 8_000_000, state_gas: 60_000_000, value: 0,
            data: registerKeysCall { schemeId: U256::from(SCHEME_ID), stealthMetaAddress: Bytes::from(meta.to_vec()) }.abi_encode(),
            label: "registerKeys".into() }
}

pub fn frame_receipts(m: &Mined) -> Value {
    json!(m.receipt["frameReceipts"].as_array().map(|v| v.iter().map(|f| json!({
        "status": f["statusName"], "gas_used_execution": qty(&f["gasUsed"][0]).to_string(), "gas_used_state": qty(&f["gasUsed"][1]).to_string() })).collect::<Vec<_>>()))
}

pub fn current_signer(rpc: &Rpc, account: &Address) -> Option<Address> {
    let out = rpc.eth_call(account, &signerCall {}.abi_encode()).ok()?;
    (out.len() == 32).then(|| out[12..].try_into().unwrap())
}

pub fn frames_ok(m: &Mined) -> bool {
    m.receipt["frameReceipts"].as_array().map(|v| v.iter().all(|f| qty(&f["status"]) == 1)).unwrap_or(false)
}

/// A payment to a receiver whose entry lists spending scheme `0x02` first: the
/// sender reads the entry, pays the account address it chooses, and the receiver
/// scans and returns the payment.
pub fn stealth_frame_payment(w: &Contracts, rpc: &Rpc, seed: &[u8; 32], recv: &Wallet, registrant: &Account, r: &mut Run) -> crate::wallet::Payment {
    let meta = lookup(rpc, w, &registrant.address).unwrap();
    let sender = Wallet::default();
    assert_eq!(sender.choose_spend(&meta).map(|x| x.0), Some(SPEND_ACCOUNT), "the entry lists spending scheme 0x02 first");
    let (stealth, env) = sender.pay(&meta, b"to a frame account").unwrap();
    let data = payCall { announcer: a(&w.announcer), schemeId: U256::from(SCHEME_ID), stealthAddress: a(&stealth),
                         ephemeralPubKey: Bytes::from(env.ephemeral_pub_key()), metadata: Bytes::from(env.metadata()) }.abi_encode();
    let m = chain::send(rpc, &account(seed, "sender"), Some(&w.pay), ETHER, &data, 0).unwrap();
    r.tx("pay 1 ether under X-Wing to a stealth address that is a (not yet deployed) frame account", &m);
    let (found, _, _) = scan_chain(rpc, w, recv, 0);
    found.into_iter().map(|x| x.1).find(|p| p.stealth == stealth).expect("receiver finds the frame-account payment")
}

/// 6. A stealth address that is a frame account rotates its signing key and
/// writes its new ERC-6538 entry in one frame transaction; a registry write on
/// its behalf with an ECDSA signature it did not make is refused through the
/// EIP-1271 path.
pub fn scenario6(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("6: a stealth frame account rotates its key and writes its registry entry in one frame transaction");
    let funded: Vec<_> = ["deployer", "receiver", "sender", "relayer"].iter().map(|l| (account(seed, l).address, 1_000 * ETHER)).collect();
    let node = Devnode::start(&funded, &genesis_alloc());
    let rpc = Rpc::new(&node.url);
    let c = deploy_all(&rpc, &account(seed, "deployer"), &mut r.txs);
    // The receiver lists spending scheme 0x02 (the frame account) before 0x01, with
    // one spending key: a version 2 meta-address (ERC section 10.5).
    let receiver = Receiver::from_seed(&sub_seed(seed, b"receiver keys"), &[0x01, 0x03]).listing_spends(&[SPEND_ACCOUNT, SPEND_EOA]);
    let recv = Wallet { receiver: Some(receiver), ..Default::default() };
    let registrant = account(seed, "receiver");
    let m = register(&rpc, &c, &registrant, &recv.receiver.as_ref().unwrap().meta_address()).unwrap();
    r.tx("receiver's first registry entry, listing spending schemes 0x02 then 0x01 (from an ordinary account)", &m);

    let p = stealth_frame_payment(&c, &rpc, seed, &recv, &registrant, &mut r);
    r.check("the receiver found a payment at a frame-account stealth address, under spending scheme 0x02", p.spend == SPEND_ACCOUNT,
            json!({ "stealth": hex0x(&p.stealth), "has_code_before": !rpc.code(&p.stealth).is_empty() }));
    let stealth_key = Account::new(p.stealth_sk);
    assert_eq!(frame_account_address(&stealth_key.address), p.stealth);

    // The new entry this account writes: fresh keys for the ERC's suites, X-Wing then
    // ML-KEM-1024 (the entry of the ERC's cost table).
    let new_keys = Receiver::from_seed(&sub_seed(seed, b"rotated keys"), &[0x01, 0x03]);
    let new_meta = new_keys.meta_address().to_bytes();
    let next = account(seed, "next signing key");

    let mut tx = new_tx(&rpc, &p.stealth, vec![deploy_frame(&stealth_key.address), self_verify_frame(), rotate_frame(&p.stealth, &next.address), register_frame(&c, &new_meta)]);
    tx.sign(&stealth_key);
    let decoded = eels_decode(&tx);
    let sig_ok = decoded.to_string().contains(&hex0x(&tx.sig_hash())[2..]);
    r.check("EELS decodes the Rust-encoded frame transaction and computes the same signature hash", sig_ok, json!({ "sig_hash": hex0x(&tx.sig_hash()) }));
    r.measure("frame_tx_mempool_static_check", tx.mempool_static_check("the validation prefix (deploy via the CREATE2 factory, then the account's VERIFY) reads only the account's own storage (slot 0) and the factory's and implementation's code; the account uses no banned opcode in VERIFY (GAS appears only before DELEGATECALL)"));
    let one = send_frame(&rpc, &tx);
    let one = match one {
        Ok(m) => m,
        Err(e) => {
            r.check("the single frame transaction is mined", false, json!({ "error": e.to_string() }));
            return r.done();
        }
    };
    r.tx("ONE frame transaction: deploy the account, verify the stealth key, rotate the signing key, write the new registry entry", &one);
    r.measure("single_frame_tx_frames", frame_receipts(&one));
    r.check("mined, every frame succeeded", one.status && frames_ok(&one), json!({ "frames": frame_receipts(&one), "payer": one.receipt["payer"] }));
    let signer_now = current_signer(&rpc, &p.stealth);
    r.check("the account's signing key is the new key", signer_now == Some(next.address), json!({}));
    r.check("the registry holds the new entry for the stealth frame account", lookup_bytes(&rpc, &c, &p.stealth) == new_meta, json!({ "entry_bytes": new_meta.len() }));
    r.check("gas was paid by the account itself (no outside funder)", one.receipt["payer"].as_str().map(|s| unhex(s) == p.stealth.to_vec()).unwrap_or(false), json!({}));

    // Forged writes on its behalf, mined with a fixed gas limit so the refusal is on chain.
    let forged_meta = Receiver::from_seed(&sub_seed(seed, b"attacker keys"), &[0x01]).meta_address().to_bytes();
    let relayer = account(seed, "relayer");
    let digest = on_behalf_digest(&rpc, &c, &p.stealth, &forged_meta);
    let forge = |who: &Account| {
        let sig = who.sign_rsv(&digest);
        let call = registerKeysOnBehalfCall { registrant: a(&p.stealth), schemeId: U256::from(SCHEME_ID), signature: Bytes::from(sig.clone()), stealthMetaAddress: Bytes::from(forged_meta.clone()) }.abi_encode();
        let why = rpc.call("eth_call", json!([{"from": hex0x(&relayer.address), "to": hex0x(&c.registry), "data": hex0x(&call)}, "latest"])).err().map(|e| e.to_string());
        let answer = rpc.eth_call(&p.stealth, &isValidSignatureCall { hash: digest.into(), signature: Bytes::from(sig) }.abi_encode()).map(|o| hex0x(&o[..4])).unwrap_or_default();
        let m = chain::send(&rpc, &relayer, Some(&c.registry), 0, &call, 2_000_000).unwrap();
        (m, why, answer)
    };
    let (old_tx, old_why, old_1271) = forge(&stealth_key);
    r.tx("forged registerKeysOnBehalf signed by the rotated-out stealth key", &old_tx);
    r.check("a registry write on its behalf signed with the rotated-out stealth key is refused through EIP-1271", !old_tx.status && old_1271 == "0xffffffff",
            json!({ "mined_status": old_tx.status, "revert": old_why, "account_isValidSignature": old_1271,
                    "why_eip1271": "the registrant is a contract with no key, so ecrecover cannot equal it and the registry asks the account" }));
    let stranger = account(seed, "stranger");
    let (st_tx, st_why, st_1271) = forge(&stranger);
    r.tx("forged registerKeysOnBehalf signed by an unrelated key", &st_tx);
    r.check("a registry write on its behalf signed with an unrelated key is refused", !st_tx.status && st_1271 == "0xffffffff",
            json!({ "mined_status": st_tx.status, "revert": st_why, "account_isValidSignature": st_1271 }));
    r.check("the entry is unchanged", lookup_bytes(&rpc, &c, &p.stealth) == new_meta, json!({}));
    let good_meta = Receiver::from_seed(&sub_seed(seed, b"rotated keys 2"), &[0x01, 0x03]).meta_address().to_bytes();
    let digest2 = on_behalf_digest(&rpc, &c, &p.stealth, &good_meta);
    let by_new = register_on_behalf(&rpc, &c, &relayer, &p.stealth, next.sign_rsv(&digest2), &good_meta);
    let accepted_new = by_new.as_ref().map(|m| m.status).unwrap_or(false);
    r.check("control: the same path accepts a signature by the current key", accepted_new && lookup_bytes(&rpc, &c, &p.stealth) == good_meta, json!({}));
    if let Ok(m) = &by_new {
        r.tx("control: registerKeysOnBehalf signed by the current key (EIP-1271)", m);
    }

    // The same steps sent separately, on a second stealth frame account.
    let p2 = stealth_frame_payment(&c, &rpc, seed, &recv, &registrant, &mut r);
    let k2 = Account::new(p2.stealth_sk);
    let next2 = account(seed, "next signing key 2");
    let new_meta2 = Receiver::from_seed(&sub_seed(seed, b"rotated keys 3"), &[0x01, 0x03]).meta_address().to_bytes();
    let mut steps = vec![];
    let mut t1 = new_tx(&rpc, &p2.stealth, vec![deploy_frame(&k2.address), self_verify_frame()]);
    t1.sign(&k2);
    steps.push(("deploy the account", send_frame(&rpc, &t1)));
    let mut t2 = new_tx(&rpc, &p2.stealth, vec![self_verify_frame(), rotate_frame(&p2.stealth, &next2.address)]);
    t2.sign(&k2);
    steps.push(("rotate the signing key", send_frame(&rpc, &t2)));
    let mut t3 = new_tx(&rpc, &p2.stealth, vec![self_verify_frame(), register_frame(&c, &new_meta2)]);
    t3.sign(&next2);
    steps.push(("write the registry entry", send_frame(&rpc, &t3)));
    let mut separate_gas = 0u128;
    let mut all_ok = true;
    for (what, res) in &steps {
        match res {
            Ok(m) => {
                separate_gas += m.gas_used;
                all_ok &= m.status && frames_ok(m);
                r.tx(&format!("separately: {what}"), m);
            }
            Err(e) => {
                all_ok = false;
                r.notes.push(format!("separately, {what}: {e}"));
            }
        }
    }
    r.check("the same steps sent as three frame transactions also succeed", all_ok && lookup_bytes(&rpc, &c, &p2.stealth) == new_meta2, json!({}));
    r.measure("gas_single_frame_transaction", json!(one.gas_used.to_string()));
    r.measure("gas_three_separate_frame_transactions", json!(separate_gas.to_string()));
    r.measure("gas_saved_by_one_transaction", json!((separate_gas as i128 - one.gas_used as i128).to_string()));
    r.measure("registry_entry_bytes", json!(new_meta.len()));
    r.notes.push("The registry entries here list X-Wing (1,216-byte key) then ML-KEM-1024 (1,568-byte key) and the spend key; their storage dominates the gas of both variants.".into());
    drop(node);
    r.done()
}

/// 7 (optional). The account's validation refuses a scheme whose canary was
/// claimed. On the devnode (no mempool), block-level validity; the public
/// mempool's verdict is read from the EIP's rules.
pub fn scenario7(seed: &[u8; 32]) -> Value {
    let mut r = Run::new("7 (optional): the account's validation refuses a scheme whose canary was claimed");
    let funded: Vec<_> = ["deployer", "receiver", "sender", "poster", "attacker"].iter().map(|l| (account(seed, l).address, 1_000 * ETHER)).collect();
    let node = Devnode::start(&funded, &genesis_alloc());
    let rpc = Rpc::new(&node.url);
    let c = deploy_all(&rpc, &account(seed, "deployer"), &mut r.txs);
    // A frame account with signing key `k`, funded at its counterfactual address.
    let k = account(seed, "account key");
    let acct = frame_account_address(&k.address);
    let fund = chain::send(&rpc, &account(seed, "sender"), Some(&acct), ETHER, &[], 0).unwrap();
    r.tx("fund the frame account's address", &fund);
    // A canary for the account's own signature scheme (secp256k1 ECDSA, canary
    // "suite" 0x81): the secret is the discrete log of a canary key, whose
    // keccak256 is posted.
    let canary_key = account(seed, "canary key");
    let secret = canary_key.sk.to_bytes().to_vec();
    let post = postCall { suite: 0x81, publicKey: Bytes::from(canary_key.address.to_vec()), ciphertext: Bytes::new(), secretHash: keccak(&secret).into() }.abi_encode();
    let pm = chain::send(&rpc, &account(seed, "poster"), Some(&c.canary), 0, &post, 0).unwrap();
    r.tx("post a canary for secp256k1 ECDSA", &pm);
    let mut setup = new_tx(&rpc, &acct, vec![deploy_frame(&k.address), self_verify_frame(),
        Frame { mode: SENDER, flags: 0, target: Some(acct), execution_gas: 60_000, state_gas: 200_000, value: 0,
                data: setCanaryCall { canary: a(&c.canary), id: U256::ZERO }.abi_encode(), label: "setCanary".into() }]);
    setup.sign(&k);
    let s = send_frame(&rpc, &setup).unwrap();
    r.tx("deploy the account and point its validation at the canary", &s);
    r.check("account deployed and configured", s.status && frames_ok(&s), json!({ "frames": frame_receipts(&s) }));
    let mut before = new_tx(&rpc, &acct, vec![self_verify_frame(), Frame { mode: SENDER, flags: 0, target: Some(account(seed, "receiver").address), execution_gas: 30_000, state_gas: 0, value: 1, data: vec![], label: "transfer".into() }]);
    before.sign(&k);
    let b = send_frame(&rpc, &before);
    r.check("before the claim the account's frame transactions are valid", b.as_ref().map(|m| m.status).unwrap_or(false), json!({ "result": b.as_ref().map(|m| m.hash.clone()).map_err(|e| e.to_string()) }));
    r.measure("mempool_static_check_with_canary_read", before.mempool_static_check("VERIFY reads the canary contract's storage through STATICCALL: 'execution reads storage outside tx.sender' is a validation trace rule violation, so the public mempool must reject it (EIP-8141, Mempool, Validation Trace Rules); a local or private mempool may still accept it"));
    let claim = claimCall { id: U256::ZERO, secret: Bytes::from(secret) }.abi_encode();
    let cm = chain::send(&rpc, &account(seed, "attacker"), Some(&c.canary), 0, &claim, 0).unwrap();
    r.tx("claim the ECDSA canary", &cm);
    let mut after = new_tx(&rpc, &acct, vec![self_verify_frame(), Frame { mode: SENDER, flags: 0, target: Some(account(seed, "receiver").address), execution_gas: 30_000, state_gas: 0, value: 1, data: vec![], label: "transfer".into() }]);
    after.sign(&k);
    let refused = send_frame(&rpc, &after);
    r.check("after the claim the account's own validation refuses the ECDSA-signed transaction (invalid, not mined)", refused.is_err(),
            json!({ "refusal": refused.as_ref().err().map(|e| e.to_string()) }));
    r.notes.push("Block-level result from the devnode. EELS implements no mempool. By the EIP's mempool rules, reading the canary's storage in VERIFY makes the transaction ineligible for the public mempool (the read is outside tx.sender), so this check can live only in a local or private mempool, or the canary's state must be copied into the account's own storage by a transaction of its own.".into());
    drop(node);
    r.done()
}
