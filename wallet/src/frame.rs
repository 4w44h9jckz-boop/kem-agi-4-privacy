//! EIP-8141 frame transactions and the frame account (scenarios 6 and 7).
//! Filled in once the frame format at the pinned execution-specs commit is
//! documented (chain/FRAMES.md).

use crate::demo::Run;
use crate::spend::Address;
use serde_json::Value;

/// Code the devnode puts in genesis for these scenarios.
pub fn genesis_alloc() -> Vec<(Address, Vec<u8>)> {
    vec![]
}

pub fn scenario6(_seed: &[u8; 32]) -> Value {
    let mut r = Run::new("6: a frame account rotates its key and replaces its registry entries in one frame transaction");
    r.notes.push("not yet implemented".into());
    r.check("implemented", false, Value::Null);
    r.done()
}

pub fn scenario7(_seed: &[u8; 32]) -> Value {
    let mut r = Run::new("7 (optional): the account's validation refuses a scheme whose canary was claimed");
    r.notes.push("not yet implemented".into());
    r.check("implemented", false, Value::Null);
    r.done()
}
