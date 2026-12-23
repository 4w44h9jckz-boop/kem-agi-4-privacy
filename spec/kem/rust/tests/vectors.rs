//! The crate against published vectors, read from the vector root that `spec/kem/record.py`
//! takes (its docstring lists what it holds): liboqs 0.16.0's ML-KEM vectors (`out/`), NIST's
//! ACVP-Server ML-KEM sets (`acvp/`) and X-Wing draft-06's Appendix C (`xwing-draft06.json`).
//! Every decapsulation is also run on a prepared key (`prepare`, then `decaps_prepared`), which
//! must give the same shared secret, and `prepare` must refuse the keys the key check refuses.
//! Every encapsulation is also run on a prepared encapsulation key (`prepare_ek`, then
//! `encaps_prepared_derand`), which must give the same ciphertext and shared secret, and
//! `prepare_ek` must refuse the keys the encapsulation-key check refuses.
//!
//! The tests are ignored unless asked for, because the vectors are not in the repository:
//! `KEM_VECTORS=<vector root> cargo test --release -- --include-ignored`.

use kem_ct::{mlkem1024, mlkem512, mlkem768, xwing, Error};
use serde_json::Value;

fn root() -> std::path::PathBuf {
    std::env::var_os("KEM_VECTORS")
        .expect("set KEM_VECTORS to the vector root (see spec/kem/record.py)")
        .into()
}

fn json(rel: &str) -> Value {
    let p = root().join(rel);
    serde_json::from_str(&std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{p:?}: {e}")))
        .unwrap()
}

fn hex(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn arr<const N: usize>(v: &Value) -> [u8; N] {
    hex(v).try_into().unwrap()
}

/// The functions of one parameter set, so the tests can loop over the three.
struct Set {
    name: &'static str,
    keygen: fn(&[u8; 32], &[u8; 32]) -> (Vec<u8>, Vec<u8>),
    encaps: fn(&[u8], &[u8; 32]) -> Result<(Vec<u8>, [u8; 32]), Error>,
    decaps: fn(&[u8], &[u8]) -> Result<[u8; 32], Error>,
    ek_check: fn(&[u8]) -> Result<(), Error>,
    dk_check: fn(&[u8]) -> Result<(), Error>,
    /// `prepare(dk)`, then `decaps_prepared` on each ciphertext with the one prepared key.
    prepared: fn(&[u8], &[&[u8]]) -> Result<Vec<[u8; 32]>, Error>,
    /// `prepare_ek(ek)`, then `encaps_prepared_derand` on each randomness with the one prepared
    /// key.
    encaps_prepared: fn(&[u8], &[[u8; 32]]) -> Result<Vec<(Vec<u8>, [u8; 32])>, Error>,
}

macro_rules! set {
    ($m:ident, $name:literal) => {
        Set {
            name: $name,
            keygen: |d, z| {
                let (ek, dk) = $m::keygen_derand(d, z);
                (ek.to_vec(), dk.to_vec())
            },
            encaps: |ek, m| $m::encaps_derand(ek, m).map(|(c, k)| (c.to_vec(), k)),
            decaps: $m::decaps,
            ek_check: $m::check_encapsulation_key,
            dk_check: $m::check_decapsulation_key,
            prepared: |dk, cs| {
                let key = $m::prepare(dk)?;
                cs.iter().map(|c| $m::decaps_prepared(&key, c)).collect()
            },
            encaps_prepared: |ek, ms| {
                let key = $m::prepare_ek(ek)?;
                Ok(ms
                    .iter()
                    .map(|m| {
                        let (c, k) = $m::encaps_prepared_derand(&key, m);
                        (c.to_vec(), k)
                    })
                    .collect())
            },
        }
    };
}

fn sets() -> [Set; 3] {
    [set!(mlkem512, "ML-KEM-512"), set!(mlkem768, "ML-KEM-768"), set!(mlkem1024, "ML-KEM-1024")]
}

#[test]
#[ignore = "needs KEM_VECTORS"]
fn liboqs() {
    for s in sets() {
        let j = json(&format!("out/{}.json", s.name));
        let vs = j["vectors"].as_array().unwrap();
        for v in vs {
            let r = hex(&v["keygen_rand"][0]);
            let (ek, dk) =
                (s.keygen)(&r[..32].try_into().unwrap(), &r[32..].try_into().unwrap());
            assert_eq!(ek, hex(&v["pk"]), "{} keygen ek", s.name);
            assert_eq!(dk, hex(&v["sk"]), "{} keygen dk", s.name);
            let (ct, ss) = (s.encaps)(&ek, &arr(&v["encaps_rand"][0])).unwrap();
            assert_eq!(ct, hex(&v["ct"]), "{} encaps ct", s.name);
            assert_eq!(ss.to_vec(), hex(&v["ss"]), "{} encaps ss", s.name);
            assert_eq!((s.decaps)(&dk, &ct).unwrap(), ss, "{} decaps", s.name);
            let bad = (s.decaps)(&dk, &hex(&v["ct_bad"])).unwrap();
            assert_eq!(bad.to_vec(), hex(&v["ss_bad"]), "{} decaps of a changed ciphertext", s.name);
            let p = (s.prepared)(&dk, &[&ct, &hex(&v["ct_bad"])]).unwrap();
            assert_eq!(p, [ss, bad], "{} decaps_prepared", s.name);
            let e = (s.encaps_prepared)(&ek, &[arr(&v["encaps_rand"][0])]).unwrap();
            assert_eq!(e, [(ct, ss)], "{} encaps_prepared_derand", s.name);
        }
        println!("PASS liboqs {}: {} vectors", s.name, vs.len());
        println!("PASS liboqs {} decaps_prepared: {} vectors", s.name, vs.len());
        println!("PASS liboqs {} encaps_prepared_derand: {} vectors", s.name, vs.len());
    }
}

#[test]
#[ignore = "needs KEM_VECTORS"]
fn acvp() {
    let kg = json("acvp/keyGen.internalProjection.json");
    let ed = json("acvp/encapDecap.internalProjection.json");
    for s in sets() {
        let (mut n, mut np, mut ne) = (0, 0, 0);
        for g in kg["testGroups"].as_array().unwrap() {
            if g["parameterSet"] != s.name {
                continue;
            }
            for t in g["tests"].as_array().unwrap() {
                let (ek, dk) = (s.keygen)(&arr(&t["d"]), &arr(&t["z"]));
                assert_eq!(ek, hex(&t["ek"]), "{} keyGen {}", s.name, t["tcId"]);
                assert_eq!(dk, hex(&t["dk"]), "{} keyGen {}", s.name, t["tcId"]);
                n += 1;
            }
        }
        for g in ed["testGroups"].as_array().unwrap() {
            if g["parameterSet"] != s.name {
                continue;
            }
            let f = g["function"].as_str().unwrap();
            for t in g["tests"].as_array().unwrap() {
                let id = &t["tcId"];
                match f {
                    "encapsulation" => {
                        let (c, k) = (s.encaps)(&hex(&t["ek"]), &arr(&t["m"])).unwrap();
                        assert_eq!(c, hex(&t["c"]), "{} {f} {id}", s.name);
                        assert_eq!(k.to_vec(), hex(&t["k"]), "{} {f} {id}", s.name);
                        let e = (s.encaps_prepared)(&hex(&t["ek"]), &[arr(&t["m"])]).unwrap();
                        assert_eq!(e, [(c, k)], "{} {f} {id} encaps_prepared_derand", s.name);
                        ne += 1;
                    }
                    // `k` is the encapsulated key, or the implicit-rejection key for a
                    // modified ciphertext (`testPassed` false)
                    "decapsulation" => {
                        let k = (s.decaps)(&hex(&t["dk"]), &hex(&t["c"])).unwrap();
                        assert_eq!(k.to_vec(), hex(&t["k"]), "{} {f} {id}", s.name);
                        let p = (s.prepared)(&hex(&t["dk"]), &[&hex(&t["c"])]).unwrap();
                        assert_eq!(p, [k], "{} {f} {id} decaps_prepared", s.name);
                        np += 1;
                    }
                    "encapsulationKeyCheck" => {
                        let ok = (s.ek_check)(&hex(&t["ek"])).is_ok();
                        assert_eq!(ok, t["testPassed"].as_bool().unwrap(), "{} {f} {id}", s.name);
                        // encapsulation refuses the keys the check refuses
                        if !ok {
                            assert_eq!((s.encaps)(&hex(&t["ek"]), &[0; 32]).unwrap_err(), Error::EncapsulationKey);
                        }
                        // prepare_ek refuses the keys the check refuses, with the same error
                        assert_eq!((s.encaps_prepared)(&hex(&t["ek"]), &[]).map(|_| ()), (s.ek_check)(&hex(&t["ek"])),
                                   "{} {f} {id} prepare_ek", s.name);
                        ne += 1;
                    }
                    "decapsulationKeyCheck" => {
                        let r = (s.dk_check)(&hex(&t["dk"]));
                        assert_eq!(r.is_ok(), t["testPassed"].as_bool().unwrap(), "{} {f} {id}", s.name);
                        // prepare refuses the keys the check refuses, with the same error
                        assert_eq!((s.prepared)(&hex(&t["dk"]), &[]).map(|_| ()), r, "{} {f} {id} prepare", s.name);
                        np += 1;
                    }
                    _ => panic!("unknown function {f}"),
                }
                n += 1;
            }
        }
        println!("PASS ACVP {}: {n} tests", s.name);
        println!("PASS ACVP {} prepare and decaps_prepared: {np} tests", s.name);
        println!("PASS ACVP {} prepare_ek and encaps_prepared_derand: {ne} tests", s.name);
    }
}

#[test]
#[ignore = "needs KEM_VECTORS"]
fn xwing_draft06() {
    let j = json("xwing-draft06.json");
    let vs = j["vectors"].as_array().unwrap();
    for v in vs {
        let sk: [u8; 32] = arr(&v["sk"]);
        let pk = xwing::public_key(&sk);
        assert_eq!(pk.to_vec(), hex(&v["pk"]));
        let (ct, ss) = xwing::encaps_derand(&pk, &arr(&v["eseed"])).unwrap();
        assert_eq!(ct.to_vec(), hex(&v["ct"]));
        assert_eq!(ss.to_vec(), hex(&v["ss"]));
        assert_eq!(xwing::decaps(&sk, &ct).unwrap(), ss);
        let key = xwing::prepare(&sk);
        assert_eq!(xwing::decaps_prepared(&key, &ct).unwrap(), ss);
        let ss_m = key.with_mlkem768_dk(|dk| mlkem768::decaps(dk, &ct[..mlkem768::CT_LEN]).unwrap());
        assert_eq!(xwing::combine_prepared(&key, &ct, &ss_m).unwrap(), ss);
        let pe = xwing::prepare_ek(&pk).unwrap();
        assert_eq!(xwing::encaps_prepared_derand(&pe, &arr(&v["eseed"])), (ct, ss));
    }
    println!("PASS X-Wing draft-06 Appendix C: {} vectors", vs.len());
    println!("PASS X-Wing draft-06 Appendix C decaps_prepared: {} vectors", vs.len());
    println!("PASS X-Wing draft-06 Appendix C combine_prepared: {} vectors", vs.len());
    println!("PASS X-Wing draft-06 Appendix C encaps_prepared_derand: {} vectors", vs.len());
}
