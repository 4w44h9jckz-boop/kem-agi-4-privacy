//! A standalone share server (delivery draft, Section 7).
//!
//! ```text
//! share-server [--host 127.0.0.1] [--port 0] [--retention 17] [--epoch-seconds 86400]
//!              [--genesis <unix seconds>] [--max-share-bytes 65536] [--threads 4]
//!              [--test-mode --epoch <e>]
//! ```
//!
//! It prints one line, `listening http://<host>:<port>`, then serves until killed. It logs no
//! request. `--test-mode` replaces the clock by a manual one starting at `--epoch` and adds
//! the `/test` routes (see the crate's `server` module).

use pqsap_delivery::server::{serve, Config, State};
use std::io::Write;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let get = |k: &str| args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned();
    let num = |k: &str, d: u64| get(k).map(|v| v.parse::<u64>().unwrap_or_else(|_| panic!("{k}: not a number"))).unwrap_or(d);
    let d = Config::default();
    let cfg = Config {
        retention: num("--retention", d.retention),
        epoch_seconds: num("--epoch-seconds", d.epoch_seconds),
        genesis: num("--genesis", d.genesis),
        max_share_bytes: num("--max-share-bytes", d.max_share_bytes as u64) as usize,
        test_mode: args.iter().any(|a| a == "--test-mode"),
        epoch: num("--epoch", 0),
    };
    let host = get("--host").unwrap_or_else(|| "127.0.0.1".into());
    let server = tiny_http::Server::http(format!("{host}:{}", num("--port", 0))).expect("bind");
    let port = server.server_addr().to_ip().expect("ip address").port();
    println!("listening http://{host}:{port}");
    std::io::stdout().flush().unwrap();
    serve(server, State::new(cfg), num("--threads", 4) as usize);
}
