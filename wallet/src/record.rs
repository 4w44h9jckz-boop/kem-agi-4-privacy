//! Results as dated JSON files in bench/results, never overwritten, each carrying
//! the commit, the command and its inputs (the repository's rule for numbers).

use serde_json::{json, Value};
use std::path::{Path, PathBuf};
use std::process::Command;

fn sh(cmd: &str, args: &[&str]) -> String {
    Command::new(cmd).args(args).output().map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).unwrap_or_default()
}

/// The repository root (the directory holding `bench/`).
pub fn repo_root() -> PathBuf {
    PathBuf::from(sh("git", &["rev-parse", "--show-toplevel"]))
}

/// The machine the numbers come from.
pub fn machine() -> Value {
    let cpu = std::fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|s| s.lines().find(|l| l.starts_with("model name")).map(|l| l.split(':').nth(1).unwrap_or("").trim().to_string()))
        .unwrap_or_default();
    json!({ "cpu": cpu, "nproc": std::thread::available_parallelism().map(|n| n.get()).unwrap_or(0),
            "rustc": sh("rustc", &["--version"]), "os": sh("uname", &["-sr"]) })
}

/// Writes `bench/results/<date>-<name>.json` (or `-2`, `-3`, ... if taken).
pub fn write(name: &str, payload: Value) -> PathBuf {
    let root = repo_root();
    let now = sh("date", &["-u", "+%Y-%m-%dT%H:%M:%SZ"]);
    let day = &now[..10];
    let commit = sh("git", &["rev-parse", "HEAD"]);
    let dirty = !sh("git", &["status", "--porcelain", "--untracked-files=no"]).is_empty();
    let command: Vec<String> = std::env::args().collect();
    let mut out = json!({ "retrieved": now, "commit": commit, "worktree_dirty": dirty,
                          "command": command.join(" ") });
    if let (Value::Object(o), Value::Object(p)) = (&mut out, payload) {
        o.extend(p);
    }
    let dir = root.join("bench/results");
    let mut path = dir.join(format!("{day}-{name}.json"));
    let mut k = 1;
    while Path::new(&path).exists() {
        k += 1;
        path = dir.join(format!("{day}-{name}-{k}.json"));
    }
    std::fs::write(&path, serde_json::to_string_pretty(&out).unwrap() + "\n").unwrap();
    path
}

/// Summary statistics of durations in microseconds.
pub fn stats(mut us: Vec<f64>) -> Value {
    us.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let n = us.len();
    let mean = us.iter().sum::<f64>() / n as f64;
    let q = |p: f64| us[((n as f64 - 1.0) * p).round() as usize];
    let r = |x: f64| (x * 1000.0).round() / 1000.0;
    json!({ "n": n, "mean_us": r(mean), "median_us": r(q(0.5)), "p10_us": r(q(0.1)), "p90_us": r(q(0.9)) })
}
