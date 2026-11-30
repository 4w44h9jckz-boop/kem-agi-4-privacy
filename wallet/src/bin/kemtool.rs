//! The wallet's KEMs for other programs (railgun/ calls it from Node): a JSON
//! array of requests on stdin, a JSON array of results on stdout. Secrets travel
//! only through the pipes.
//!
//! Requests: {"op":"keygen","kem":K,"seed":hex32} -> {"pk","sk"};
//! {"op":"encaps","kem":K,"pk":hex,"seed":hex32} -> {"ss","ct"};
//! {"op":"decaps","kem":K,"sk":hex,"ct":hex} -> {"ss"} (or {"error"});
//! {"op":"info","kem":K} -> sizes. K is "ML-KEM-768", "FrodoKEM-640" or "ML-KEM-1024".
//! With `--serve`, one request per line in, one result per line out, until stdin
//! closes (so a caller keeps one process for many operations). A decaps result
//! also carries "us", the time decapsulation itself took.

use pqsap_wallet::kem::KemBytes;
use pqsap_wallet::suites::{mlkem1024::MlKem1024, mlkem768_frodo640::{Frodo640, MlKem768}};
use serde_json::{json, Value};
use std::io::Read;

fn seed(v: &Value) -> Option<[u8; 32]> {
    hex::decode(v.as_str()?.trim_start_matches("0x")).ok()?.try_into().ok()
}

fn bytes(v: &Value) -> Option<Vec<u8>> {
    hex::decode(v.as_str()?.trim_start_matches("0x")).ok()
}

fn run<K: KemBytes>(r: &Value) -> Option<Value> {
    Some(match r["op"].as_str()? {
        "info" => {
            let (pk, sk) = K::keygen(&K::coins_from_seed(&[7u8; 32]));
            json!({ "pk_bytes": K::pk_to_bytes(&pk).len(), "sk_bytes": K::sk_to_bytes(&sk).len(), "ct_bytes": K::CT_LEN })
        }
        "keygen" => {
            let (pk, sk) = K::keygen(&K::coins_from_seed(&seed(&r["seed"])?));
            json!({ "pk": hex::encode(K::pk_to_bytes(&pk)), "sk": hex::encode(K::sk_to_bytes(&sk)) })
        }
        "encaps" => {
            let pk = K::pk_from_bytes(&bytes(&r["pk"])?)?;
            let (ss, ct) = K::encaps(&pk, &K::coins_from_seed(&seed(&r["seed"])?));
            json!({ "ss": hex::encode(K::ss_to_bytes(&ss)), "ct": hex::encode(K::ct_to_bytes(&ct)) })
        }
        "decaps" => {
            let sk = K::sk_from_bytes(&bytes(&r["sk"])?)?;
            let ct = K::ct_from_bytes(&bytes(&r["ct"])?)?;
            let t = std::time::Instant::now();
            let ss = K::decaps(&sk, &ct);
            let us = t.elapsed().as_secs_f64() * 1e6;
            json!({ "ss": hex::encode(K::ss_to_bytes(&ss)), "us": us })
        }
        _ => return None,
    })
}

fn answer(r: &Value) -> Value {
    let res = match r["kem"].as_str() {
        Some("ML-KEM-768") => run::<MlKem768>(r),
        Some("FrodoKEM-640") => run::<Frodo640>(r),
        Some("ML-KEM-1024") => run::<MlKem1024>(r),
        _ => None,
    };
    res.unwrap_or_else(|| json!({ "error": "bad request or input that does not parse" }))
}

fn main() {
    if std::env::args().any(|a| a == "--serve") {
        use std::io::{BufRead, Write};
        let stdout = std::io::stdout();
        for line in std::io::stdin().lock().lines() {
            let line = line.unwrap();
            if line.trim().is_empty() {
                continue;
            }
            let r: Value = serde_json::from_str(&line).unwrap_or(Value::Null);
            let mut o = stdout.lock();
            writeln!(o, "{}", answer(&r)).unwrap();
            o.flush().unwrap();
        }
        return;
    }
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    let reqs: Vec<Value> = serde_json::from_str(&input).expect("a JSON array of requests");
    let out: Vec<Value> = reqs.iter().map(answer).collect();
    println!("{}", serde_json::to_string(&out).unwrap());
}
