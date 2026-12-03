//! The sender and the receiver of the delivery draft over the share servers' HTTP interface:
//! Section 3 (wrap, split and blind), Section 4 (select and upload, waiting for every
//! acknowledgement, every blinded share at most `maxShareBytes`), Section 6 (skip a body whose
//! `n` exceeds `S_e`; fetch, check, unblind, rebuild, unwrap, unpad, check `H(C)`, delete). Transport is plain HTTP to local servers: the demo has no TLS and no anonymity
//! network, which the draft leaves to a deployment.

use crate::scheme::*;
use crate::set::ServerSet;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::sync::Mutex;

/// An HTTP client that counts every request it sends, by endpoint and kind.
pub struct Net {
    agent: ureq::Agent,
    sent: Mutex<BTreeMap<(String, &'static str), u64>>,
}

impl Default for Net {
    fn default() -> Self {
        Self::new()
    }
}

impl Net {
    pub fn new() -> Self {
        let agent = ureq::Agent::config_builder().proxy(None).http_status_as_error(false).build().into();
        Self { agent, sent: Mutex::new(BTreeMap::new()) }
    }

    fn note(&self, endpoint: &str, kind: &'static str) {
        *self.sent.lock().unwrap().entry((endpoint.to_string(), kind)).or_default() += 1;
    }

    /// Requests sent so far, by endpoint and kind (`store`, `fetch`, `delete`, `epoch`).
    pub fn sent(&self) -> BTreeMap<(String, &'static str), u64> {
        self.sent.lock().unwrap().clone()
    }

    /// Requests of one kind sent so far, over every endpoint.
    pub fn total(&self, kind: &str) -> u64 {
        self.sent.lock().unwrap().iter().filter(|((_, k), _)| *k == kind).map(|(_, v)| v).sum()
    }

    fn send(&self, method: &str, url: &str, body: Option<Value>) -> (u16, Option<Value>) {
        let r = match (method, body) {
            ("GET", _) => self.agent.get(url).call(),
            ("PUT", Some(b)) => self.agent.put(url).send_json(b),
            ("POST", Some(b)) => self.agent.post(url).send_json(b),
            _ => unreachable!(),
        };
        match r {
            Ok(mut resp) => {
                let status = resp.status().as_u16();
                let v = resp.body_mut().read_json::<Value>().ok();
                (status, v)
            }
            Err(_) => (0, None),
        }
    }

    pub fn put_share(&self, endpoint: &str, handle: &[u8; 16], del_hash: &[u8; 32], epoch: u64, blob: &[u8]) -> u16 {
        self.note(endpoint, "store");
        let body = json!({"del_hash": hex::encode(del_hash), "epoch": epoch, "blob": hex::encode(blob)});
        self.send("PUT", &format!("{endpoint}/v1/share/{}", hex::encode(handle)), Some(body)).0
    }

    pub fn get_share(&self, endpoint: &str, handle: &[u8; 16]) -> Result<Vec<u8>, u16> {
        self.note(endpoint, "fetch");
        match self.send("GET", &format!("{endpoint}/v1/share/{}", hex::encode(handle)), None) {
            (200, Some(v)) => v["blob"].as_str().and_then(|b| hex::decode(b).ok()).ok_or(200),
            (s, _) => Err(s),
        }
    }

    pub fn delete_share(&self, endpoint: &str, handle: &[u8; 16], d: &[u8; 32]) -> u16 {
        self.note(endpoint, "delete");
        self.send("POST", &format!("{endpoint}/v1/delete/{}", hex::encode(handle)), Some(json!({"d": hex::encode(d)}))).0
    }

    /// A server's `(epoch, retention, max_share_bytes)`.
    pub fn epoch(&self, endpoint: &str) -> Option<(u64, u64, u64)> {
        self.note(endpoint, "epoch");
        let (_, v) = self.send("GET", &format!("{endpoint}/v1/epoch"), None);
        let v = v?;
        Some((v["epoch"].as_u64()?, v["retention"].as_u64()?, v["max_share_bytes"].as_u64()?))
    }

    /// A request with a raw path and body (malformed ones, for the interface checks), counted
    /// as `kind`. Returns the status.
    pub fn raw(&self, endpoint: &str, kind: &'static str, method: &str, path: &str, body: Value) -> u16 {
        self.note(endpoint, kind);
        self.send(method, &format!("{endpoint}{path}"), Some(body)).0
    }

    /// Test mode only; not counted.
    pub fn test_post(&self, endpoint: &str, what: &str, body: Value) -> u16 {
        self.send("POST", &format!("{endpoint}/test/{what}"), Some(body)).0
    }

    /// Test mode only; not counted.
    pub fn test_get(&self, endpoint: &str, what: &str) -> Option<Value> {
        self.send("GET", &format!("{endpoint}/test/{what}"), None).1
    }
}

/// A delivered payment, as the sender knows it.
#[derive(Clone, Debug)]
pub struct Delivery {
    pub body: Body,
    /// `C'`, which goes on the public channel with the pointer in placement 1.
    pub cp: Vec<u8>,
    /// `Select(seed, e, n)`: the ids of the payment's servers, share `i` at entry `i - 1`.
    pub servers: Vec<u64>,
    /// Seeds drawn: more than one if a server refused or did not answer.
    pub attempts: u32,
    pub blob_len: usize,
}

#[derive(Debug)]
pub enum SendError {
    /// `n` exceeds the number of servers in `S_e`, or the set file does not fix `S_e`.
    NoSet,
    /// A blinded share would be longer than `maxShareBytes`: refused by the sender before any
    /// upload (`statuses` empty), or by a server (a 413 among `statuses`), which a new seed does
    /// not change, so the sender does not retry.
    TooLarge { blob_len: usize, max: u64, statuses: Vec<u16> },
    /// Every attempt had a server refuse or not answer.
    Refused(Vec<u16>),
}

/// How many times a sender draws a new `K`, nonce and seed after a refusal or a server that
/// does not answer (Section 4 step 2 bounds it; this is the reference implementation's bound).
pub const ATTEMPTS: u32 = 4;

/// The smallest `t <= n` for which every blinded share of a `C` of `c_len` bytes is at most the
/// set's `maxShareBytes` in `mode` and `placement`, if there is one (Section 4).
pub fn smallest_t(set: &ServerSet, c_len: usize, n: u8, mode: u8, placement: u8) -> Option<u8> {
    (1..=n).find(|t| blob_len(mode, placement, *t, cp_len_for(c_len)) as u64 <= set.max_share_bytes)
}

/// Section 6: an opened body names `n` servers of `S_e`, which the set must hold.
pub fn fits_set(set: &ServerSet, body: &Body) -> bool {
    set.active(body.epoch).is_some_and(|s| body.n as usize <= s.len())
}

/// The sender: wraps `C` under a fresh key, splits the key and, in placement 0, erasure-codes
/// `C'` into the shares; selects the servers of epoch `e`, blinds and uploads, and waits for
/// every acknowledgement. Every blinded share is at most `maxShareBytes`, or nothing is sent.
/// On a refusal, or a server that does not answer, it sends `d_i` to every server that
/// acknowledged and starts again from Section 3 step 2 with a new `K`, nonce and seed, at most
/// [`ATTEMPTS`] times in all; a size refusal is not retried (Section 4). Returns the pointer
/// body to seal.
pub fn deliver(net: &Net, set: &ServerSet, epoch: u64, c: &[u8], t: u8, n: u8, mode: u8, placement: u8) -> Result<Delivery, SendError> {
    assert!(1 <= t && t <= n && mode <= SEALED && placement <= PUBLIC);
    let ids = set.ids(epoch).ok_or(SendError::NoSet)?;
    let want = blob_len(mode, placement, t, cp_len_for(c.len()));
    if want as u64 > set.max_share_bytes {
        return Err(SendError::TooLarge { blob_len: want, max: set.max_share_bytes, statuses: vec![] });
    }
    let mut last = vec![];
    for attempt in 1..=ATTEMPTS {
        let (key, nonce): ([u8; 32], [u8; 12]) = (rand::random(), rand::random());
        let cp = wrap(c, &key, &nonce);
        let shares = make_shares(&split(&key, t, n), &cp, t, n, placement);
        let seed: [u8; 32] = rand::random();
        let servers = select(&seed, epoch, n, &ids).ok_or(SendError::NoSet)?;
        let mut statuses = vec![];
        let mut hashes = vec![];
        let mut blob_len = 0;
        for i in 1..=n as u32 {
            let (hd, k, d) = (handle(&seed, i), blind_key(&seed, i), delete_secret(&seed, i));
            let b = blind(mode, &k, &hd, &shares[i as usize - 1]);
            blob_len = b.len();
            hashes.push(h(&[&b]));
            let ep = set.endpoint(epoch, servers[i as usize - 1]).unwrap();
            statuses.push(net.put_share(ep, &hd, &h(&[&d]), epoch, &b));
        }
        if statuses.iter().all(|s| *s == 201) {
            let body = Body {
                mode,
                placement,
                t,
                n,
                cp_len: cp.len() as u32,
                epoch,
                seed,
                hc: h(&[c]),
                hashes: if mode == HASHED { hashes } else { vec![] },
            };
            return Ok(Delivery { body, cp, servers, attempts: attempt, blob_len });
        }
        // Delete what was stored under this seed before drawing a new one, or stopping.
        for (i, s) in statuses.iter().enumerate() {
            if *s == 201 {
                let ep = set.endpoint(epoch, servers[i]).unwrap();
                net.delete_share(ep, &handle(&seed, i as u32 + 1), &delete_secret(&seed, i as u32 + 1));
            }
        }
        if statuses.contains(&413) {
            return Err(SendError::TooLarge { blob_len, max: set.max_share_bytes, statuses });
        }
        last = statuses;
    }
    Err(SendError::Refused(last))
}

/// What a receiver got from the servers for one pointer.
#[derive(Clone, Debug, Default)]
pub struct Fetched {
    /// `C`, if `t` valid shares were fetched, interpolated, unpadded and `H(C)` matched.
    pub c: Option<Vec<u8>>,
    /// GET requests sent.
    pub fetches: u32,
    /// Shares returned that failed their hash or tag.
    pub rejected: u32,
    /// Requests that returned no share.
    pub missing: u32,
    /// Per share index tried: the outcome (`ok`, `rejected`, or the HTTP status).
    pub trace: Vec<(u32, String)>,
    /// `t` valid shares, but `C` did not rebuild, unwrap or match `H(C)`.
    pub hc_mismatch: bool,
}

/// The receiver, Section 6, steps 1 to 4: resolves the servers from `S_e` of the pointer's
/// epoch (not the current one), fetches in index order until it holds `t` valid shares,
/// discarding any that fails its check, then recovers `K` and `C'` (from the fragments, or the
/// copy published with the pointer), unwraps, unpads and checks `H(C)`.
pub fn fetch(net: &Net, set: &ServerSet, body: &Body, published: Option<&[u8]>) -> Fetched {
    let mut out = Fetched::default();
    let Some(servers) = set.ids(body.epoch).and_then(|ids| select(&body.seed, body.epoch, body.n, &ids)) else { return out };
    let mut good: Vec<(u8, Vec<u8>)> = vec![];
    for i in 1..=body.n as u32 {
        if good.len() == body.t as usize {
            break;
        }
        let (hd, k) = (handle(&body.seed, i), blind_key(&body.seed, i));
        let ep = set.endpoint(body.epoch, servers[i as usize - 1]).unwrap();
        out.fetches += 1;
        let blob = match net.get_share(ep, &hd) {
            Ok(b) => b,
            Err(status) => {
                out.missing += 1;
                out.trace.push((i, status.to_string()));
                continue;
            }
        };
        let ok = body.mode == SEALED || body.hashes.get(i as usize - 1) == Some(&h(&[&blob]));
        match unblind(body.mode, &k, &hd, &blob).filter(|_| ok) {
            Some(s) if s.len() == share_len(body.placement, body.t, body.cp_len as usize) => {
                out.trace.push((i, "ok".into()));
                good.push((i as u8, s));
            }
            _ => {
                out.rejected += 1;
                out.trace.push((i, "rejected".into()));
            }
        }
    }
    if good.len() < body.t as usize {
        return out;
    }
    match rebuild(&good, body.t, body.placement, body.cp_len as usize, published) {
        Some(c) if h(&[&c]) == body.hc => out.c = Some(c),
        _ => out.hc_mismatch = true,
    }
    out
}

/// Section 6, step 6: sends `d_i` to each of the `n` servers. Returns the statuses.
pub fn delete_all(net: &Net, set: &ServerSet, body: &Body) -> Vec<u16> {
    let Some(servers) = set.ids(body.epoch).and_then(|ids| select(&body.seed, body.epoch, body.n, &ids)) else { return vec![] };
    (1..=body.n as u32)
        .map(|i| net.delete_share(set.endpoint(body.epoch, servers[i as usize - 1]).unwrap(), &handle(&body.seed, i), &delete_secret(&body.seed, i)))
        .collect()
}
