//! The server set of Section 2, as a static file per epoch, which the draft allows ("another
//! might publish `S_e` off chain"): for every epoch `e`, the ordered list `S_e` of server ids,
//! each with its endpoint, and the set's `epochSeconds`, `retentionEpochs` and `maxShareBytes`,
//! the same for every party.
//!
//! ```json
//! { "epoch_seconds": 86400, "retention_epochs": 17, "max_share_bytes": 65536,
//!   "epochs": { "482120": [ { "id": 1, "endpoint": "http://127.0.0.1:4101" }, ... ] } }
//! ```
//!
//! Each epoch's list is ascending by id, as the informative contract's `activeServers` is. A
//! server that leaves keeps its endpoint in the lists of the epochs it was in, which is where
//! a receiver resolves it from, so it keeps serving the shares it accepted: its endpoint stays
//! readable until its exit epoch plus `retentionEpochs`, as the informative interface's
//! `endpoint(id)` must.

use serde_json::{json, Value};
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq)]
pub struct Server {
    pub id: u64,
    pub endpoint: String,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ServerSet {
    pub epoch_seconds: u64,
    pub retention_epochs: u64,
    /// The largest blinded share a server accepts and a sender makes (Sections 2, 4 and 7).
    pub max_share_bytes: u64,
    pub epochs: BTreeMap<u64, Vec<Server>>,
}

impl ServerSet {
    /// `S_e`, or `None` if the file does not fix it.
    pub fn active(&self, e: u64) -> Option<&[Server]> {
        self.epochs.get(&e).map(|v| v.as_slice())
    }
    /// The ids of `S_e`, the list `Select` indexes.
    pub fn ids(&self, e: u64) -> Option<Vec<u64>> {
        self.active(e).map(|s| s.iter().map(|x| x.id).collect())
    }
    pub fn endpoint(&self, e: u64, id: u64) -> Option<&str> {
        self.active(e)?.iter().find(|s| s.id == id).map(|s| s.endpoint.as_str())
    }
    pub fn to_json(&self) -> Value {
        let epochs: serde_json::Map<String, Value> = self
            .epochs
            .iter()
            .map(|(e, s)| (e.to_string(), json!(s.iter().map(|x| json!({"id": x.id, "endpoint": x.endpoint})).collect::<Vec<_>>())))
            .collect();
        json!({ "epoch_seconds": self.epoch_seconds, "retention_epochs": self.retention_epochs, "max_share_bytes": self.max_share_bytes, "epochs": epochs })
    }
    /// Parses the file; an epoch whose ids are not strictly ascending is refused.
    pub fn from_json(v: &Value) -> Result<Self, String> {
        let num = |k: &str| v[k].as_u64().ok_or(format!("missing {k}"));
        let mut epochs = BTreeMap::new();
        for (e, list) in v["epochs"].as_object().ok_or("missing epochs")? {
            let e: u64 = e.parse().map_err(|_| format!("bad epoch {e}"))?;
            let s: Vec<Server> = list
                .as_array()
                .ok_or("epoch is not a list")?
                .iter()
                .map(|x| Some(Server { id: x["id"].as_u64()?, endpoint: x["endpoint"].as_str()?.to_string() }))
                .collect::<Option<_>>()
                .ok_or(format!("bad server in epoch {e}"))?;
            if !s.windows(2).all(|w| w[0].id < w[1].id) {
                return Err(format!("epoch {e}: ids not ascending"));
            }
            epochs.insert(e, s);
        }
        Ok(Self { epoch_seconds: num("epoch_seconds")?, retention_epochs: num("retention_epochs")?, max_share_bytes: num("max_share_bytes")?, epochs })
    }
    pub fn load(path: &std::path::Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path).map_err(|e| e.to_string())?;
        Self::from_json(&serde_json::from_str(&text).map_err(|e| e.to_string())?)
    }
    pub fn save(&self, path: &std::path::Path) {
        std::fs::write(path, serde_json::to_string_pretty(&self.to_json()).unwrap() + "\n").unwrap();
    }
}
