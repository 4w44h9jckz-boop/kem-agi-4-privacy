//! The checklist kit's adapter for this repository's wallet (wallet/). It answers the kit's
//! requests (checklist/README.md, "The adapter protocol"), one JSON object per line on stdin and
//! one per line on stdout, with the wallet crate's own code: `Wallet::pay`, `Wallet::scan`,
//! `Wallet::update_entry`, `Wallet::entry`, `Wallet::observe_canary_claim`,
//! `MetaAddress::decode`, suites 0x01 and 0x03's KEMs, and, for the `chain` request, the local
//! chain and contracts of `demo`.
//!
//! The alias suite 0x7e is X-Wing under another id, with the same key pair and ciphertext
//! format (as in wallet/tests/relabel.rs): only the suite id in the KDF tells the two apart.
//!
//! With `--broken` it is the kit's control: the same wallet with four faults, each of which a
//! check must catch. The alias suite leaves its id out of the KDF (step 4); the receiver's
//! spending key is derived from its first viewing key, as in ERC-5564's one-key form, so a
//! party holding the viewing keys can spend (step 3); registry updates are accepted after a
//! signature-break notice (step 7); and one claimed canary denies a suite (step 12).

use k256::elliptic_curve::ops::Reduce;
use k256::{ProjectivePoint, Scalar, U256};
use pqsap_wallet::chain::Rpc;
use pqsap_wallet::demo;
use pqsap_wallet::kem::{Bound, Kem, KemBytes};
use pqsap_wallet::spend::{one_time_address, Address, SPEND_EOA, SPEND_SCHEMES};
use pqsap_wallet::suite::{spend_pub, DynSuite, Envelope, Note, SuiteDef, SuiteImpl};
use pqsap_wallet::suites::xwing::{self as xw, XWing, XWingKem};
use pqsap_wallet::suites::{by_id, SUITES};
use pqsap_wallet::wallet::{commitment, EntryUpdate, MetaAddress, Receiver, SuiteKeys, Wallet, SCHEME_ID};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, Write};

const ALIAS: u8 = 0x7e;
const ALIAS_OF: u8 = 0x01;

/// X-Wing under the alias id, bound to it by the KDF.
type XWingAlias = Bound<XWingKem, ALIAS>;
static ALIAS_BOUND: SuiteImpl<XWingAlias> = SuiteImpl::<XWingAlias>::NEW;

/// The control's alias: labelled 0x7e, but its KDF binds 0x01 (wallet/tests/relabel.rs's
/// `Unbound`).
struct Unbound;
impl Kem for Unbound {
    type Pk = <XWing as Kem>::Pk;
    type Sk = <XWing as Kem>::Sk;
    type Ct = <XWing as Kem>::Ct;
    type Ss = <XWing as Kem>::Ss;
    type Coins = <XWing as Kem>::Coins;
    fn keygen(c: &Self::Coins) -> (Self::Pk, Self::Sk) {
        XWing::keygen(c)
    }
    fn encaps(pk: &Self::Pk, c: &Self::Coins) -> (Self::Ss, Self::Ct) {
        XWing::encaps(pk, c)
    }
    fn decaps(sk: &Self::Sk, ct: &Self::Ct) -> Self::Ss {
        XWing::decaps(sk, ct)
    }
}
impl KemBytes for Unbound {
    const CT_LEN: usize = XWing::CT_LEN;
    const PK_LEN: usize = XWing::PK_LEN;
    fn pk_to_bytes(pk: &Self::Pk) -> Vec<u8> {
        XWing::pk_to_bytes(pk)
    }
    fn pk_from_bytes(b: &[u8]) -> Option<Self::Pk> {
        XWing::pk_from_bytes(b)
    }
    fn sk_to_bytes(sk: &Self::Sk) -> Vec<u8> {
        XWing::sk_to_bytes(sk)
    }
    fn sk_from_bytes(b: &[u8]) -> Option<Self::Sk> {
        XWing::sk_from_bytes(b)
    }
    fn ct_to_bytes(ct: &Self::Ct) -> Vec<u8> {
        XWing::ct_to_bytes(ct)
    }
    fn ct_from_bytes(b: &[u8]) -> Option<Self::Ct> {
        XWing::ct_from_bytes(b)
    }
    fn ss_to_bytes(ss: &Self::Ss) -> Vec<u8> {
        XWing::ss_to_bytes(ss)
    }
    fn coins_from_seed(s: &[u8; 32]) -> Self::Coins {
        XWing::coins_from_seed(s)
    }
}
/// No prepared form for the alias: the adapter decapsulates it with `decaps`.
impl pqsap_wallet::kem::Prepare for Unbound {
    type Prepared = core::convert::Infallible;
    fn prepare(_: &<Self as Kem>::Sk) -> Option<Self::Prepared> {
        None
    }
    fn decaps_prepared(key: &Self::Prepared, _: &<Self as Kem>::Ct) -> <Self as Kem>::Ss {
        match *key {}
    }
}
impl SuiteDef for Unbound {
    const ID: u8 = ALIAS;
    const NAME: &'static str = "X-Wing labelled 0x7e, bound to 0x01";
    fn kem_correctness_failures(n: usize) -> usize {
        XWing::kem_correctness_failures(n)
    }
    fn raw_encaps(pk: &[u8], seed: &[u8; 32]) -> Option<(Vec<u8>, Vec<u8>)> {
        XWing::raw_encaps(pk, seed)
    }
    fn raw_decaps(sk: &[u8], ct: &[u8]) -> Option<Vec<u8>> {
        XWing::raw_decaps(sk, ct)
    }
}
static ALIAS_UNBOUND: SuiteImpl<Unbound> = SuiteImpl::<Unbound>::NEW;

/// A payment as the sender announced it.
struct Paid {
    stealth: Address,
    eph: Vec<u8>,
    meta: Vec<u8>,
}

struct State {
    broken: bool,
    receivers: Vec<Receiver>,
    paid: Vec<Paid>,
    /// The wallet as sender and watcher: deny list, trusted entries, canary rule.
    w: Wallet,
    devnode: Option<demo::Devnode>,
}

type Answer = Result<Value, String>;

fn unhex(v: &Value) -> Result<Vec<u8>, String> {
    hex::decode(v.as_str().ok_or("expected a hex string")?.trim_start_matches("0x")).map_err(|e| e.to_string())
}
fn ids(v: &Value) -> Vec<u8> {
    v.as_array().map(|a| a.iter().filter_map(|x| x.as_u64()).map(|x| x as u8).collect()).unwrap_or_default()
}
fn idx(req: &Value, k: &str) -> Result<usize, String> {
    req[k].as_u64().map(|x| x as usize).ok_or(format!("missing {k}"))
}
/// A scalar from 32 bytes, as the control derives its spending key and the attacker tries keys.
fn scalar_of(b: &[u8]) -> Option<Scalar> {
    let b: [u8; 32] = b.try_into().ok()?;
    let s = <Scalar as Reduce<U256>>::reduce_bytes(&b.into());
    (s != Scalar::ZERO).then_some(s)
}
/// A registrant's address from its name in the kit's requests.
fn registrant(req: &Value) -> Result<Address, String> {
    use sha3::{Digest, Sha3_256};
    let name = req["registrant"].as_str().ok_or("missing registrant")?;
    let h = Sha3_256::digest(name.as_bytes());
    Ok(h[..20].try_into().unwrap())
}
fn note_json(n: &Note) -> Value {
    match n {
        Note::Opened(b) => json!({ "note_state": "opened", "note": hex::encode(b) }),
        Note::Absent => json!({ "note_state": "absent" }),
        Note::Invalid => json!({ "note_state": "invalid" }),
    }
}

impl State {
    fn alias(&self) -> &'static dyn DynSuite {
        if self.broken {
            &ALIAS_UNBOUND
        } else {
            &ALIAS_BOUND
        }
    }

    fn hello(&self) -> Value {
        let mut suites: Vec<Value> = SUITES.iter().map(|s| json!({ "id": s.id(), "name": s.name() })).collect();
        suites.push(json!({ "id": ALIAS, "name": self.alias().name(), "alias_of": ALIAS_OF }));
        json!({
            "name": if self.broken { "control" } else { "wallet" },
            "protocol": "ERC-5564 profile of erc/erc-agile-kem-suites.md (wallet/)",
            "suites": suites,
            "kems": [{ "name": "X-Wing", "native": true }, { "name": "ML-KEM-1024", "native": true }],
            "ops": ["receiver", "describe", "pay", "scan", "open", "attacker_spend", "receiver_spend", "decode_meta", "choose",
                    "entry_update", "signature_break_notice", "authorization_survives", "pay_registrant",
                    "canary_posters", "canary_claim", "undeny", "state", "kem", "chain"],
        })
    }

    fn receiver(&mut self, req: &Value) -> Answer {
        let order = ids(&req["suites"]);
        if order.is_empty() {
            return Err("no suites".into());
        }
        let real: Vec<u8> = order.iter().copied().filter(|id| by_id(*id).is_some()).collect();
        if order.iter().any(|id| by_id(*id).is_none() && *id != ALIAS) {
            return Err("unknown suite".into());
        }
        if order.contains(&ALIAS) && !real.contains(&ALIAS_OF) {
            return Err("the alias needs 0x01 in the same list".into());
        }
        let mut r = Receiver::from_seed(&rand::random(), &real);
        if order.contains(&ALIAS) {
            let k = r.keys.iter().find(|k| k.id == ALIAS_OF).unwrap().clone();
            r.keys.push(SuiteKeys::new(ALIAS, k.pk.clone(), k.sk().to_vec()));
        }
        // The alias's keys are held for scanning; the address lists the registered suites only.
        r.advertised = real.clone();
        if self.broken {
            // ERC-5564's one-key form: the spending key from the first viewing key.
            let first = r.keys.iter().find(|k| k.id == real[0]).unwrap().sk();
            r.spends = vec![(SPEND_EOA, scalar_of(&first[..32]).ok_or("zero key")?)];
        }
        let address = r.meta_address().to_bytes();
        self.receivers.push(r);
        Ok(json!({ "rid": self.receivers.len() - 1, "address": hex::encode(address) }))
    }

    /// The receiver's part of its delivery descriptor, from the wallet's own `Receiver`: its
    /// suites and keys in order, its spending keys, and the version 3 commitment to its address.
    fn describe(&self, req: &Value) -> Answer {
        use k256::elliptic_curve::sec1::ToEncodedPoint;
        let r = self.receivers.get(idx(req, "rid")?).ok_or("no such receiver")?;
        let m = r.meta_address();
        Ok(json!({
            "suites": m.suites.iter().map(|(id, pk)| json!({ "id": format!("0x{id:02x}"), "pk": hex::encode(pk) })).collect::<Vec<_>>(),
            "spending": m.spends.iter().map(|(id, k)| json!({ "id": format!("0x{id:02x}"),
                "pk": hex::encode(k.to_affine().to_encoded_point(true).as_bytes()) })).collect::<Vec<_>>(),
            "commitment": hex::encode(r.commitment()),
        }))
    }

    fn pay_meta(&mut self, meta: &MetaAddress, req: &Value) -> Answer {
        let mut w = self.w.clone();
        w.deny.extend(ids(&req["deny"]));
        w.deny_spend.extend(ids(&req["deny_spend"]));
        let note = req.get("note").map(unhex).transpose()?.unwrap_or_else(|| b"checklist".to_vec());
        match w.pay(meta, &note) {
            Ok((stealth, env)) => {
                self.paid.push(Paid { stealth, eph: env.ephemeral_pub_key(), meta: env.metadata() });
                Ok(json!({ "pid": self.paid.len() - 1, "suite": env.suite, "envelope": hex::encode(env.ephemeral_pub_key()) }))
            }
            Err(e) => Ok(json!({ "refused": format!("{e:?}") })),
        }
    }

    fn pay(&mut self, req: &Value) -> Answer {
        let meta = MetaAddress::decode(&unhex(&req["address"])?).map_err(|e| format!("{e:?}"))?.meta;
        self.pay_meta(&meta, req)
    }

    fn pay_registrant(&mut self, req: &Value) -> Answer {
        match self.w.entry(&registrant(req)?) {
            Some(meta) => self.pay_meta(&meta, req),
            None => Ok(json!({ "refused": "no trusted entry for this registrant, or payments to it are paused" })),
        }
    }

    /// The scan of one announcement: the wallet's `scan`, or for the alias id the same steps
    /// with the alias suite.
    fn scan_one(&self, r: &Receiver, stealth: &Address, eph: &[u8], meta: &[u8]) -> Option<(u8, u8, Scalar, Note, bool)> {
        if eph.first() == Some(&ALIAS) {
            let s = self.alias();
            let env = Envelope::from_announcement(&[s], eph, meta)?;
            let spends: Vec<(u8, ProjectivePoint)> = r.spends.iter().map(|(id, sk)| (*id, spend_pub(sk))).collect();
            let (i, got) = r.keys.iter().filter(|k| k.id == ALIAS).find_map(|k| s.scan_under(k.sk(), &spends, stealth, &env))?;
            let (spend, spend_sk) = r.spends[i];
            let stealth_sk = spend_sk + got.tweak;
            (one_time_address(spend, &(ProjectivePoint::GENERATOR * stealth_sk)) == Some(*stealth))
                .then_some((ALIAS, spend, stealth_sk, got.note, false))
        } else {
            let mut w = self.w.clone();
            w.receiver = Some(r.clone());
            w.scan(stealth, eph, meta).map(|p| (p.suite, p.spend, p.stealth_sk, p.note, p.exposed))
        }
    }

    fn scan(&self, req: &Value) -> Answer {
        let r = self.receivers.get(idx(req, "rid")?).ok_or("no such receiver")?;
        let p = self.paid.get(idx(req, "pid")?).ok_or("no such payment")?;
        let eph = unhex(&req["envelope"])?;
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.scan_one(r, &p.stealth, &eph, &p.meta)));
        match got {
            Err(_) => Ok(json!({ "error": "the scan panicked" })),
            Ok(None) => Ok(json!({ "found": false })),
            Ok(Some((suite, _, _, note, exposed))) => {
                let mut v = json!({ "found": true, "suite": suite, "exposed": exposed });
                v.as_object_mut().unwrap().extend(note_json(&note).as_object().unwrap().clone());
                Ok(v)
            }
        }
    }

    /// What the receiver's viewing side holds for a payment: its viewing secret keys for the
    /// suite, the tweak the shared secret gives, and the opened note. A KEM break gives an
    /// attacker this much, and with a key-recovery break the viewing keys too.
    fn open(&self, req: &Value) -> Answer {
        let r = self.receivers.get(idx(req, "rid")?).ok_or("no such receiver")?;
        let p = self.paid.get(idx(req, "pid")?).ok_or("no such payment")?;
        let (suite, spend, stealth_sk, note, _) = self.scan_one(r, &p.stealth, &p.eph, &p.meta).ok_or("not the receiver's payment")?;
        let spend_sk = r.spends.iter().find(|(id, _)| *id == spend).unwrap().1;
        let tweak = stealth_sk - spend_sk;
        let view: Vec<String> = r.keys.iter().filter(|k| k.id == suite).map(|k| hex::encode(k.sk())).collect();
        Ok(json!({ "opening": { "suite": suite, "view_sks": view, "tweak": hex::encode(tweak.to_bytes()),
                                "note": hex::encode(match &note { Note::Opened(b) => b.clone(), _ => vec![] }) } }))
    }

    /// The attacker holds the opening and none of the receiver's other secrets. It tries the
    /// tweak, and every 32-byte window of the viewing keys and the note as a key, alone and
    /// plus the tweak. A key is accepted if it controls the stealth address under a spending
    /// scheme: then a transaction it signs from that address is valid.
    fn attacker_spend(&self, req: &Value) -> Answer {
        let p = self.paid.get(idx(req, "pid")?).ok_or("no such payment")?;
        let o = &req["opening"];
        let tweak_b: [u8; 32] = unhex(&o["tweak"])?.try_into().map_err(|_| "tweak length")?;
        let tweak = Option::<Scalar>::from(<Scalar as k256::elliptic_curve::PrimeField>::from_repr(tweak_b.into())).ok_or("tweak")?;
        let mut blobs: Vec<Vec<u8>> = o["view_sks"].as_array().ok_or("view_sks")?.iter().map(unhex).collect::<Result<_, _>>()?;
        blobs.push(unhex(&o["note"])?);
        let controls = |k: &Scalar| {
            let pt = ProjectivePoint::GENERATOR * k;
            SPEND_SCHEMES.iter().any(|id| one_time_address(*id, &pt) == Some(p.stealth))
        };
        let mut tried = 1usize;
        if controls(&tweak) {
            return Ok(json!({ "accepted": true, "key": "the tweak alone", "tried": tried }));
        }
        for (bi, b) in blobs.iter().enumerate() {
            for off in 0..b.len().saturating_sub(31) {
                let Some(s) = scalar_of(&b[off..off + 32]) else { continue };
                tried += 2;
                if controls(&s) || controls(&(s + tweak)) {
                    return Ok(json!({ "accepted": true, "key": format!("from opening part {bi}, offset {off}"), "tried": tried }));
                }
            }
        }
        Ok(json!({ "accepted": false, "tried": tried }))
    }

    fn receiver_spend(&self, req: &Value) -> Answer {
        let r = self.receivers.get(idx(req, "rid")?).ok_or("no such receiver")?;
        let p = self.paid.get(idx(req, "pid")?).ok_or("no such payment")?;
        let Some((_, spend, stealth_sk, _, _)) = self.scan_one(r, &p.stealth, &p.eph, &p.meta) else {
            return Ok(json!({ "accepted": false, "why": "not found" }));
        };
        let ok = one_time_address(spend, &(ProjectivePoint::GENERATOR * stealth_sk)) == Some(p.stealth);
        Ok(json!({ "accepted": ok }))
    }

    /// `MetaAddress::decode`, in erc/assets/vectors/meta_address.json's form.
    fn decode_meta(&self, req: &Value) -> Answer {
        use k256::elliptic_curve::sec1::ToEncodedPoint;
        let b = unhex(&req["meta"])?;
        let x = |v: &[u8]| v.iter().map(|i| format!("0x{i:02x}")).collect::<Vec<_>>();
        let decoded = match MetaAddress::decode(&b) {
            Ok(d) => json!({ "ok": true,
                "spending_schemes": d.meta.spends.iter().map(|(id, k)| json!({ "spend_id": format!("0x{id:02x}"),
                    "spend_pk": hex::encode(k.to_affine().to_encoded_point(true).as_bytes()) })).collect::<Vec<_>>(),
                "skipped_unknown_spending_schemes": x(&d.skipped_spends),
                "suites": d.meta.suites.iter().map(|(id, _)| format!("0x{id:02x}")).collect::<Vec<_>>(),
                "skipped_unknown": x(&d.skipped) }),
            Err(e) => json!({ "ok": false, "error": format!("{e:?}") }),
        };
        let c = MetaAddress::decode(&b).ok().map(|_| hex::encode(commitment(&b)));
        Ok(json!({ "decoded": decoded, "commitment": c }))
    }

    /// The sender's choice, in erc/assets/vectors/sender_choice.json's form, for a `meta` from
    /// the vectors or an `address` from `receiver`.
    fn choose(&self, req: &Value) -> Answer {
        let b = unhex(if req["meta"].is_null() { &req["address"] } else { &req["meta"] })?;
        let mut w = self.w.clone();
        w.deny.extend(ids(&req["deny"]));
        w.deny_spend.extend(ids(&req["deny_spend"]));
        let chosen = MetaAddress::from_bytes(&b).and_then(|m| {
            let (s, _) = w.choose(&m)?;
            let (sp, _) = w.choose_spend(&m)?;
            Some(json!({ "suite": format!("0x{:02x}", s.id()), "spending_scheme": format!("0x{sp:02x}") }))
        });
        Ok(json!({ "chosen": chosen }))
    }

    fn entry_update(&mut self, req: &Value) -> Answer {
        let who = registrant(req)?;
        let entry = unhex(&req["entry"])?;
        let notice = self.w.ecdsa_broken;
        if self.broken {
            self.w.ecdsa_broken = false; // the fault: the pause rule is not applied
        }
        let r = self.w.update_entry(&who, &entry);
        self.w.ecdsa_broken = notice;
        Ok(match r {
            EntryUpdate::Accepted => json!({ "result": "accepted" }),
            EntryUpdate::Unchanged => json!({ "result": "unchanged" }),
            EntryUpdate::Paused(why) => json!({ "result": "paused", "why": why }),
        })
    }

    fn canary_claim(&mut self, req: &Value) -> Answer {
        let suite = req["suite"].as_u64().ok_or("suite")? as u8;
        let poster = registrant(&json!({ "registrant": req["poster"] }))?;
        let denied = if self.broken {
            self.w.canary_claims.entry(suite).or_default().insert(poster);
            self.w.deny.insert(suite) // the fault: one claim denies
        } else {
            self.w.observe_canary_claim(suite, &poster)
        };
        Ok(json!({ "denied": denied }))
    }

    /// The deny list, and a digest of every other part of the wallet's state.
    fn state(&self) -> Value {
        use sha3::{Digest, Sha3_256};
        let w = &self.w;
        let rest = format!(
            "{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{:?}|{}|{}",
            w.deny_spend, w.flagged, w.deferred, w.cached_entries, w.paused, w.delivered, w.ecdsa_broken,
            w.authorization_survives, self.receivers.len(), self.paid.len()
        );
        json!({ "deny": w.deny.iter().collect::<Vec<_>>(), "digest_of_the_rest": hex::encode(Sha3_256::digest(rest.as_bytes())) })
    }

    /// The suites' KEMs on their own inputs: FIPS 203's `d || z` and `m` for ML-KEM-1024,
    /// X-Wing's 32-byte seed and 64-byte `eseed`; with the suites' input checks.
    fn kem(&self, req: &Value) -> Answer {
        use kem_ct::mlkem1024 as k;
        let kem = req["kem"].as_str().ok_or("kem")?;
        let what = req["do"].as_str().ok_or("do")?;
        let refused = |e: &str| Ok(json!({ "error": e }));
        match (kem, what) {
            ("X-Wing", "keygen") => {
                let seed: [u8; 32] = unhex(&req["seed"])?.try_into().map_err(|_| "seed length")?;
                Ok(json!({ "pk": hex::encode(xw::keypair(&seed)), "sk": hex::encode(seed) }))
            }
            ("X-Wing", "encaps") => {
                let e: [u8; 64] = unhex(&req["m"])?.try_into().map_err(|_| "eseed length")?;
                match xw::encaps_derand(&unhex(&req["pk"])?, &e) {
                    Some((ct, ss)) => Ok(json!({ "ct": hex::encode(ct), "ss": hex::encode(ss) })),
                    None => refused("key refused"),
                }
            }
            ("X-Wing", "decaps") => match xw::decaps_checked(&unhex(&req["sk"])?, &unhex(&req["ct"])?) {
                Some(ss) => Ok(json!({ "ss": hex::encode(ss) })),
                None => refused("ciphertext refused"),
            },
            ("ML-KEM-1024", "keygen") => {
                let s = unhex(&req["seed"])?;
                if s.len() != 64 {
                    return Err("seed length".into());
                }
                let (ek, dk) = k::keygen_derand(s[..32].try_into().unwrap(), s[32..].try_into().unwrap());
                Ok(json!({ "pk": hex::encode(ek), "sk": hex::encode(dk) }))
            }
            ("ML-KEM-1024", "encaps") => {
                let m: [u8; 32] = unhex(&req["m"])?.try_into().map_err(|_| "m length")?;
                match k::encaps_derand(&unhex(&req["pk"])?, &m) {
                    Ok((ct, ss)) => Ok(json!({ "ct": hex::encode(ct), "ss": hex::encode(ss) })),
                    Err(_) => refused("key refused"),
                }
            }
            ("ML-KEM-1024", "decaps") => match k::decaps(&unhex(&req["sk"])?, &unhex(&req["ct"])?) {
                Ok(ss) => Ok(json!({ "ss": hex::encode(ss) })),
                Err(_) => refused("refused"),
            },
            _ => Err(format!("no KEM operation {kem} {what}")),
        }
    }

    /// A local chain (chain/devnode.py) with the contracts of `demo`, receivers registered
    /// under SCHEME_ID with the given suite lists, and `payments` payments announced, in
    /// turn to each receiver. The chain runs until this adapter exits.
    fn chain(&mut self, req: &Value) -> Answer {
        let lists: Vec<Vec<u8>> = req["receivers"].as_array().ok_or("receivers")?.iter().map(ids).collect();
        let payments = req["payments"].as_u64().unwrap_or(0) as usize;
        let seed: [u8; 32] = rand::random();
        let deployer = demo::account(&seed, "deployer");
        let payer = demo::account(&seed, "payer");
        let regs: Vec<_> = (0..lists.len()).map(|i| demo::account(&seed, &format!("registrant/{i}"))).collect();
        let mut fund = vec![(deployer.address, 1000 * demo::ETHER), (payer.address, 1000 * demo::ETHER)];
        fund.extend(regs.iter().map(|a| (a.address, demo::ETHER)));
        let node = demo::Devnode::start(&fund, &[]);
        let rpc = Rpc::new(&node.url);
        let mut log = vec![];
        let c = demo::deploy_all(&rpc, &deployer, &mut log);
        let from_block = rpc.block_number();
        let mut metas = vec![];
        for (acct, list) in regs.iter().zip(&lists) {
            let r = Receiver::from_seed(&rand::random(), list);
            let m = demo::register(&rpc, &c, acct, &r.meta_address()).map_err(|e| e.to_string())?;
            if !m.status {
                return Err("registration reverted".into());
            }
            metas.push(r.meta_address());
        }
        let mut by_suite: BTreeMap<String, usize> = BTreeMap::new();
        let w = Wallet::default();
        for j in 0..payments {
            let s = demo::pay_meta(&rpc, &c, &w, &payer, &metas[j % metas.len()], 1_000_000, b"")?;
            *by_suite.entry(format!("0x{:02x}", s.suite)).or_default() += 1;
        }
        let listing_two = lists.iter().filter(|l| l.len() >= 2).count();
        let mut receivers_per_suite: BTreeMap<String, usize> = BTreeMap::new();
        for l in &lists {
            for id in l.iter().collect::<BTreeSet<_>>() {
                *receivers_per_suite.entry(format!("0x{id:02x}")).or_default() += 1;
            }
        }
        let url = node.url.clone();
        self.devnode = Some(node);
        Ok(json!({
            "rpc": url, "announcer": pqsap_wallet::chain::hex0x(&c.announcer), "registry": pqsap_wallet::chain::hex0x(&c.registry),
            "scheme_id": SCHEME_ID, "from_block": from_block,
            "truth": { "registered": lists.len(), "listing_two_or_more_suites": listing_two, "announcements": payments,
                       "announcements_by_suite": by_suite, "receivers_per_listed_suite": receivers_per_suite },
        }))
    }

    fn handle(&mut self, req: &Value) -> Answer {
        match req["op"].as_str().unwrap_or("") {
            "hello" => Ok(self.hello()),
            "receiver" => self.receiver(req),
            "describe" => self.describe(req),
            "pay" => self.pay(req),
            "scan" => self.scan(req),
            "open" => self.open(req),
            "attacker_spend" => self.attacker_spend(req),
            "receiver_spend" => self.receiver_spend(req),
            "decode_meta" => self.decode_meta(req),
            "choose" => self.choose(req),
            "entry_update" => self.entry_update(req),
            "signature_break_notice" => {
                self.w.ecdsa_broken = true;
                Ok(json!({}))
            }
            "authorization_survives" => {
                self.w.authorization_survives.insert(registrant(req)?);
                Ok(json!({}))
            }
            "pay_registrant" => self.pay_registrant(req),
            "canary_posters" => {
                let suite = req["suite"].as_u64().ok_or("suite")? as u8;
                let posters = req["posters"].as_array().ok_or("posters")?.iter()
                    .map(|p| registrant(&json!({ "registrant": p }))).collect::<Result<BTreeSet<_>, _>>()?;
                self.w.canary_posters.insert(suite, posters);
                Ok(json!({}))
            }
            "canary_claim" => self.canary_claim(req),
            "undeny" => {
                let suite = req["suite"].as_u64().ok_or("suite")? as u8;
                Ok(json!({ "removed": self.w.deny.remove(&suite) }))
            }
            "state" => Ok(self.state()),
            "kem" => self.kem(req),
            "chain" => self.chain(req),
            other => Err(format!("unsupported op {other:?}")),
        }
    }
}

fn main() {
    let broken = std::env::args().any(|a| a == "--broken");
    let mut st = State { broken, receivers: vec![], paid: vec![], w: Wallet::default(), devnode: None };
    let stdin = std::io::stdin();
    let mut out = std::io::stdout().lock();
    for line in stdin.lock().lines() {
        let Ok(line) = line else { break };
        if line.trim().is_empty() {
            continue;
        }
        let ans = match serde_json::from_str::<Value>(&line) {
            Ok(req) => st.handle(&req).unwrap_or_else(|e| json!({ "unsupported_or_bad_request": e })),
            Err(e) => json!({ "unsupported_or_bad_request": e.to_string() }),
        };
        writeln!(out, "{ans}").unwrap();
        out.flush().unwrap();
    }
}
