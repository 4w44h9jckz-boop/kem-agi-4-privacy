//! A share server (Section 7 of the delivery draft), standalone: it holds no key, decrypts
//! nothing, sends no message to any other server, and keeps no record of requests beyond
//! counts by kind. Its wire encoding is the reference one, HTTP with JSON and bytes in hex:
//!
//! | request | answers |
//! |---|---|
//! | `PUT /v1/share/<handle, 32 hex>` `{"del_hash": hex32, "epoch": int, "blob": hex}` | 201 stored; 400 malformed; 409 handle already held; 413 above `maxShareBytes`; 422 epoch neither the current one nor the one before |
//! | `GET /v1/share/<handle>` | 200 `{"blob": hex}` until the end of epoch `e + retention`; 404 otherwise |
//! | `POST /v1/delete/<handle>` `{"d": hex32}` | 204 if `SHA3-256(d)` is the stored `del_hash`; 403 if not; 404 unknown |
//! | `GET /v1/epoch` | 200 `{"epoch": int, "retention": int, "max_share_bytes": int}` |
//!
//! A share is dropped once the current epoch passes `e + retention`. The clock is
//! `(unix time - genesis) / epoch_seconds`, or, in test mode only, a manual one. Test mode adds
//! (all 404 without it):
//!
//! | request | does |
//! |---|---|
//! | `POST /test/epoch` `{"epoch": int}` | sets the manual clock |
//! | `POST /test/behaviour` `{"behaviour": "honest" \| "withhold" \| "corrupt" \| "retain"}` | withhold: accept, never return; corrupt: flip the last byte of every blob it returns; retain: keep a copy of every share it should delete |
//! | `GET /test/dump` | what the server could hand an adversary: every share it holds and every copy it kept |
//! | `GET /test/counts` | requests received, by kind and status |

use crate::scheme::h;
use serde_json::{json, Value};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Behaviour {
    Honest,
    Withhold,
    Corrupt,
    Retain,
}

impl Behaviour {
    pub fn parse(s: &str) -> Option<Self> {
        Some(match s {
            "honest" => Self::Honest,
            "withhold" => Self::Withhold,
            "corrupt" => Self::Corrupt,
            "retain" => Self::Retain,
            _ => return None,
        })
    }
    pub fn name(&self) -> &'static str {
        match self {
            Self::Honest => "honest",
            Self::Withhold => "withhold",
            Self::Corrupt => "corrupt",
            Self::Retain => "retain",
        }
    }
}

#[derive(Clone, Debug)]
pub struct Config {
    pub retention: u64,
    pub epoch_seconds: u64,
    /// Unix time of the start of epoch 0.
    pub genesis: u64,
    /// `maxShareBytes`, the set's largest blinded share, in bytes; a larger one is refused (413).
    pub max_share_bytes: usize,
    /// The manual clock and the `/test` routes.
    pub test_mode: bool,
    /// The manual clock's first value, in test mode.
    pub epoch: u64,
}

impl Default for Config {
    fn default() -> Self {
        Self { retention: 17, epoch_seconds: 86_400, genesis: 0, max_share_bytes: 64 * 1024, test_mode: false, epoch: 0 }
    }
}

#[derive(Clone, Debug)]
struct Share {
    del_hash: [u8; 32],
    epoch: u64,
    blob: Vec<u8>,
}

/// A server's whole state. Nothing here names who sent a request.
pub struct State {
    cfg: Config,
    manual_epoch: u64,
    store: HashMap<[u8; 16], Share>,
    /// Copies a retaining server kept of shares it should have deleted.
    kept: Vec<([u8; 16], Share)>,
    behaviour: Behaviour,
    counts: BTreeMap<String, u64>,
}

/// A response: status and an optional JSON body.
pub type Reply = (u16, Option<Value>);

fn parse_handle(s: &str) -> Option<[u8; 16]> {
    (s.len() == 32).then(|| hex::decode(s).ok()?.try_into().ok()).flatten()
}

fn hex32(v: &Value) -> Option<[u8; 32]> {
    hex::decode(v.as_str()?).ok()?.try_into().ok()
}

impl State {
    pub fn new(cfg: Config) -> Self {
        Self { manual_epoch: cfg.epoch, cfg, store: HashMap::new(), kept: vec![], behaviour: Behaviour::Honest, counts: BTreeMap::new() }
    }

    pub fn epoch(&self) -> u64 {
        if self.cfg.test_mode {
            return self.manual_epoch;
        }
        let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs();
        now.saturating_sub(self.cfg.genesis) / self.cfg.epoch_seconds
    }

    /// Drops every share whose epoch `e` has `e + retention < current`. A retaining server
    /// keeps a copy.
    fn expire(&mut self) {
        let now = self.epoch();
        let r = self.cfg.retention;
        let gone: Vec<[u8; 16]> = self.store.iter().filter(|(_, s)| s.epoch + r < now).map(|(k, _)| *k).collect();
        for k in gone {
            let s = self.store.remove(&k).unwrap();
            if self.behaviour == Behaviour::Retain {
                self.kept.push((k, s));
            }
        }
    }

    fn count(&mut self, kind: &str, status: u16) {
        *self.counts.entry(format!("{kind} {status}")).or_default() += 1;
    }

    /// Handles one request. `path` excludes any query string; `body` is the raw request body.
    pub fn handle(&mut self, method: &str, path: &str, body: &[u8]) -> Reply {
        self.expire();
        let parts: Vec<&str> = path.trim_matches('/').split('/').collect();
        let reply = match (method, parts.as_slice()) {
            ("PUT", ["v1", "share", hd]) => {
                let r = self.store_share(hd, body);
                self.count("store", r.0);
                r
            }
            ("GET", ["v1", "share", hd]) => {
                let r = self.fetch(hd);
                self.count("fetch", r.0);
                r
            }
            ("POST", ["v1", "delete", hd]) => {
                let r = self.delete(hd, body);
                self.count("delete", r.0);
                r
            }
            ("GET", ["v1", "epoch"]) => {
                self.count("epoch", 200);
                (200, Some(json!({"epoch": self.epoch(), "retention": self.cfg.retention, "max_share_bytes": self.cfg.max_share_bytes})))
            }
            (_, ["test", ..]) if self.cfg.test_mode => self.test(method, &parts[1..], body),
            _ => (404, None),
        };
        reply
    }

    fn store_share(&mut self, hd: &str, body: &[u8]) -> Reply {
        let Some(handle) = parse_handle(hd) else { return (400, None) };
        // The request can be no longer than the largest blob in hex and a little JSON.
        if body.len() > 2 * self.cfg.max_share_bytes + 1024 {
            return (413, None);
        }
        let Ok(v) = serde_json::from_slice::<Value>(body) else { return (400, None) };
        let (Some(del_hash), Some(epoch), Some(blob)) =
            (hex32(&v["del_hash"]), v["epoch"].as_u64(), v["blob"].as_str().and_then(|b| hex::decode(b).ok()))
        else {
            return (400, None);
        };
        if blob.is_empty() {
            return (400, None);
        }
        if blob.len() > self.cfg.max_share_bytes {
            return (413, None);
        }
        let now = self.epoch();
        if epoch != now && epoch + 1 != now {
            return (422, None);
        }
        if self.store.contains_key(&handle) {
            return (409, None);
        }
        self.store.insert(handle, Share { del_hash, epoch, blob });
        (201, None)
    }

    fn fetch(&mut self, hd: &str) -> Reply {
        let Some(handle) = parse_handle(hd) else { return (400, None) };
        let Some(s) = self.store.get(&handle) else { return (404, None) };
        let mut blob = s.blob.clone();
        match self.behaviour {
            Behaviour::Withhold => return (404, None),
            Behaviour::Corrupt => *blob.last_mut().unwrap() ^= 0x01,
            _ => {}
        }
        (200, Some(json!({"blob": hex::encode(blob)})))
    }

    fn delete(&mut self, hd: &str, body: &[u8]) -> Reply {
        let Some(handle) = parse_handle(hd) else { return (400, None) };
        let Some(d) = serde_json::from_slice::<Value>(body).ok().and_then(|v| hex32(&v["d"])) else { return (400, None) };
        let Some(s) = self.store.get(&handle) else { return (404, None) };
        if h(&[&d]) != s.del_hash {
            return (403, None);
        }
        let s = self.store.remove(&handle).unwrap();
        if self.behaviour == Behaviour::Retain {
            self.kept.push((handle, s));
        }
        (204, None)
    }

    fn test(&mut self, method: &str, rest: &[&str], body: &[u8]) -> Reply {
        let v: Value = serde_json::from_slice(body).unwrap_or(Value::Null);
        match (method, rest) {
            ("POST", ["epoch"]) => match v["epoch"].as_u64() {
                Some(e) => {
                    self.manual_epoch = e;
                    self.expire();
                    (200, Some(json!({"epoch": e})))
                }
                None => (400, None),
            },
            ("POST", ["behaviour"]) => match v["behaviour"].as_str().and_then(Behaviour::parse) {
                Some(b) => {
                    self.behaviour = b;
                    (200, Some(json!({"behaviour": b.name()})))
                }
                None => (400, None),
            },
            ("GET", ["dump"]) => {
                let row = |k: &[u8; 16], s: &Share| json!({"handle": hex::encode(k), "epoch": s.epoch, "blob": hex::encode(&s.blob)});
                let held: Vec<Value> = self.store.iter().map(|(k, s)| row(k, s)).collect();
                let kept: Vec<Value> = self.kept.iter().map(|(k, s)| row(k, s)).collect();
                (200, Some(json!({"behaviour": self.behaviour.name(), "held": held, "kept": kept})))
            }
            ("GET", ["counts"]) => (200, Some(json!({"counts": self.counts, "held": self.store.len(), "kept": self.kept.len()}))),
            _ => (404, None),
        }
    }
}

/// Serves `state` on `server` with `threads` workers until the process ends.
pub fn serve(server: tiny_http::Server, state: State, threads: usize) {
    let server = Arc::new(server);
    let state = Arc::new(Mutex::new(state));
    let workers: Vec<_> = (0..threads.max(1))
        .map(|_| {
            let (server, state) = (server.clone(), state.clone());
            std::thread::spawn(move || {
                while let Ok(mut req) = server.recv() {
                    let mut body = vec![];
                    let limit = {
                        let s = state.lock().unwrap();
                        2 * s.cfg.max_share_bytes as u64 + 1025
                    };
                    let _ = std::io::Read::read_to_end(&mut std::io::Read::take(req.as_reader(), limit), &mut body);
                    let path = req.url().split('?').next().unwrap_or("").to_string();
                    let method = req.method().as_str().to_string();
                    let (status, json) = state.lock().unwrap().handle(&method, &path, &body);
                    let resp = match json {
                        Some(v) => tiny_http::Response::from_string(v.to_string())
                            .with_header("Content-Type: application/json".parse::<tiny_http::Header>().unwrap()),
                        None => tiny_http::Response::from_string(String::new()),
                    };
                    let _ = req.respond(resp.with_status_code(status));
                }
            })
        })
        .collect();
    for w in workers {
        let _ = w.join();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn put(s: &mut State, hd: &[u8; 16], d: &[u8; 32], e: u64, blob: &[u8]) -> u16 {
        let body = json!({"del_hash": hex::encode(h(&[d])), "epoch": e, "blob": hex::encode(blob)}).to_string();
        s.handle("PUT", &format!("/v1/share/{}", hex::encode(hd)), body.as_bytes()).0
    }

    #[test]
    fn statuses() {
        let mut s = State::new(Config { retention: 2, max_share_bytes: 64, test_mode: true, epoch: 10, ..Config::default() });
        let (hd, d) = ([1u8; 16], [2u8; 32]);
        assert_eq!(put(&mut s, &hd, &d, 10, b"blob"), 201);
        assert_eq!(put(&mut s, &hd, &d, 10, b"blob"), 409);
        assert_eq!(put(&mut s, &[3; 16], &d, 9, b"blob"), 201);
        assert_eq!(put(&mut s, &[4; 16], &d, 8, b"blob"), 422);
        assert_eq!(put(&mut s, &[4; 16], &d, 11, b"blob"), 422);
        assert_eq!(put(&mut s, &[4; 16], &d, 10, &[0; 65]), 413);
        assert_eq!(s.handle("PUT", "/v1/share/00", b"{}").0, 400);
        assert_eq!(s.handle("PUT", &format!("/v1/share/{}", hex::encode([5u8; 16])), b"{\"epoch\":10}").0, 400);
        let path = format!("/v1/share/{}", hex::encode(hd));
        assert_eq!(s.handle("GET", &path, b"").1.unwrap()["blob"], hex::encode(b"blob"));
        let del = format!("/v1/delete/{}", hex::encode(hd));
        assert_eq!(s.handle("POST", &del, json!({"d": hex::encode([9u8; 32])}).to_string().as_bytes()).0, 403);
        assert_eq!(s.handle("POST", &del, json!({"d": hex::encode(d)}).to_string().as_bytes()).0, 204);
        assert_eq!(s.handle("POST", &del, json!({"d": hex::encode(d)}).to_string().as_bytes()).0, 404);
        assert_eq!(s.handle("GET", &path, b"").0, 404);
        // The share of epoch 9 lives through epoch 11 and is gone in epoch 12.
        let p3 = format!("/v1/share/{}", hex::encode([3u8; 16]));
        s.handle("POST", "/test/epoch", b"{\"epoch\":11}");
        assert_eq!(s.handle("GET", &p3, b"").0, 200);
        s.handle("POST", "/test/epoch", b"{\"epoch\":12}");
        assert_eq!(s.handle("GET", &p3, b"").0, 404);
    }

    #[test]
    fn behaviours() {
        let mut s = State::new(Config { test_mode: true, epoch: 5, ..Config::default() });
        let (hd, d) = ([1u8; 16], [2u8; 32]);
        put(&mut s, &hd, &d, 5, &[7, 7]);
        let path = format!("/v1/share/{}", hex::encode(hd));
        s.handle("POST", "/test/behaviour", b"{\"behaviour\":\"corrupt\"}");
        assert_eq!(s.handle("GET", &path, b"").1.unwrap()["blob"], "0706");
        s.handle("POST", "/test/behaviour", b"{\"behaviour\":\"withhold\"}");
        assert_eq!(s.handle("GET", &path, b"").0, 404);
        s.handle("POST", "/test/behaviour", b"{\"behaviour\":\"retain\"}");
        let del = format!("/v1/delete/{}", hex::encode(hd));
        assert_eq!(s.handle("POST", &del, json!({"d": hex::encode(d)}).to_string().as_bytes()).0, 204);
        assert_eq!(s.handle("GET", &path, b"").0, 404);
        let dump = s.handle("GET", "/test/dump", b"").1.unwrap();
        assert_eq!(dump["kept"][0]["blob"], "0707");
        // Without test mode there are no test routes.
        let mut plain = State::new(Config::default());
        assert_eq!(plain.handle("GET", "/test/dump", b"").0, 404);
    }
}
