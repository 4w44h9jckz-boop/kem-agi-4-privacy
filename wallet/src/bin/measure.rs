//! Measures each registered suite: the specification's hypothesis on 10^4 random
//! cases, scan time per announcement entry, the decapsulation and viewing-key parse it
//! starts with, envelope bytes, and decapsulation of suites 0x01 and 0x03 on each X-Wing and
//! ML-KEM-1024 implementation the wallet has (`kem-ct`, which the suites run, and the ones they
//! ran before). For a suite with a prepared form (`kem::Prepare`: 0x01 and 0x03, on `kem-ct`),
//! it also times preparing the viewing key, and decapsulation and the scan on the prepared key,
//! which is how the wallet's receiver scans (`wallet::SuiteKeys`); the rows on the encoded key
//! stay as they were.
//! Writes bench/results/<date>-wallet-suites.json.
//!
//! Usage: cargo run --release --bin measure [cases] [seconds-per-timing]

use pqsap_wallet::record;
use pqsap_wallet::suite::{random_seed, spend_pub};
use pqsap_wallet::spend::scalar_from_seed;
use pqsap_wallet::suites::SUITES;
use pqsap_wallet::wallet::{Receiver, Wallet};
use serde_json::json;
use std::time::{Duration, Instant};

/// The note every envelope here seals: a token address (20) and an amount (32).
const NOTE_LEN: usize = 52;

fn time(budget: Duration, min: usize, mut f: impl FnMut()) -> Vec<f64> {
    let start = Instant::now();
    let mut v = Vec::new();
    while v.len() < min || start.elapsed() < budget {
        let t = Instant::now();
        f();
        v.push(t.elapsed().as_secs_f64() * 1e6);
    }
    v
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cases: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(10_000);
    let secs: u64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3);
    let budget = Duration::from_secs(secs);
    let mut rows = Vec::new();
    for s in SUITES {
        eprintln!("{}: correctness on {cases} cases", s.name());
        let t = Instant::now();
        let failures = s.correctness_failures(cases);
        let correctness_s = t.elapsed().as_secs_f64();

        let (pk, sk) = s.keygen(&random_seed());
        let ssk = scalar_from_seed(&random_seed());
        let spend = spend_pub(&ssk);
        let note = vec![0x42u8; NOTE_LEN];
        // Entries for this receiver, and entries for someone else.
        let mine: Vec<_> = (0..64).map(|_| s.send(&pk, &spend, &note, &random_seed()).unwrap()).collect();
        let (pk2, _) = s.keygen(&random_seed());
        let spend2 = spend_pub(&scalar_from_seed(&random_seed()));
        let others: Vec<_> = (0..64).map(|_| s.send(&pk2, &spend2, &note, &random_seed()).unwrap()).collect();

        eprintln!("{}: timing", s.name());
        let mut i = 0;
        let decaps = time(budget, 200, || {
            let (_, e) = &others[i % 64];
            std::hint::black_box(s.decaps_only(&sk, &e.ct));
            i += 1;
        });
        let parse = time(budget, 200, || {
            std::hint::black_box(s.view_sk_ok(&sk));
        });
        let mut i = 0;
        let mut found_other = 0usize;
        let scan_other = time(budget, 200, || {
            let (st, e) = &others[i % 64];
            found_other += s.scan(&sk, &spend, st, e).is_some() as usize;
            i += 1;
        });
        let mut i = 0;
        let mut found_mine = 0usize;
        let scan_mine = time(budget, 200, || {
            let (st, e) = &mine[i % 64];
            found_mine += s.scan(&sk, &spend, st, e).is_some() as usize;
            i += 1;
        });
        // The same on the prepared viewing key, for a suite with a prepared form.
        let prepared = s.prepare(&sk).map(|key| {
            eprintln!("{}: timing on the prepared key", s.name());
            let prepare = time(budget, 200, || {
                std::hint::black_box(s.prepare(&sk));
            });
            let mut i = 0;
            let decaps = time(budget, 200, || {
                let (_, e) = &others[i % 64];
                std::hint::black_box(s.decaps_prepared_only(&key, &e.ct));
                i += 1;
            });
            let mut i = 0;
            let mut found_other = 0usize;
            let scan_other = time(budget, 200, || {
                let (st, e) = &others[i % 64];
                found_other += s.scan_prepared(&key, &spend, st, e).is_some() as usize;
                i += 1;
            });
            let mut i = 0;
            let mut found_mine = 0usize;
            let scan_mine = time(budget, 200, || {
                let (st, e) = &mine[i % 64];
                found_mine += s.scan_prepared(&key, &spend, st, e).is_some() as usize;
                i += 1;
            });
            json!({
                "prepare": record::stats(prepare),
                "decaps_only": record::stats(decaps),
                "scan_entry_not_mine": record::stats(scan_other), "scan_entry_not_mine_found": found_other,
                "scan_entry_mine": record::stats(scan_mine), "scan_entry_mine_found_all": found_mine > 0,
            })
        });
        let env = &mine[0].1;
        rows.push(json!({
            "suite_id": s.id(), "suite": s.name(),
            "correctness": { "cases": cases, "failures": failures, "seconds": (correctness_s * 100.0).round() / 100.0,
                             "statement": "decaps(keygen(kc).sk, encaps(keygen(kc).pk, ec).ct) == encaps(keygen(kc).pk, ec).ss, on random coins, the suite's KEM before the KDF binding" },
            "bytes": { "view_pk": pk.len(), "view_sk": sk.len(), "kem_ct": env.ct.len(), "sealed_note": env.sealed.len(),
                       "note": NOTE_LEN, "envelope": env.to_bytes().len(),
                       "ephemeral_pub_key_field": env.ephemeral_pub_key().len(), "metadata_field": env.metadata().len() },
            "decaps_only": record::stats(decaps),
            "view_sk_parse": record::stats(parse),
            "scan_entry_not_mine": record::stats(scan_other), "scan_entry_not_mine_found": found_other,
            "scan_entry_mine": record::stats(scan_mine), "scan_entry_mine_found_all": found_mine > 0,
            "prepared_view_sk": prepared,
        }));
    }
    // Decapsulation on each X-Wing implementation, with the same keys and ciphertexts.
    let xwing_decaps = {
        use pqsap_wallet::suites::{jazzline, xwing};
        let seed = random_seed();
        let pk = xwing::keypair(&seed);
        let cts: Vec<_> = (0..64)
            .map(|_| {
                let eseed: [u8; 64] = [random_seed(), random_seed()].concat().try_into().unwrap();
                xwing::by_libcrux::enc(&pk, &eseed).unwrap().0
            })
            .collect();
        eprintln!("X-Wing: decapsulation by implementation");
        let mut i = 0;
        let by_libcrux = time(budget, 200, || {
            std::hint::black_box(xwing::by_libcrux::dec(&seed, &cts[i % 64]));
            i += 1;
        });
        let mut i = 0;
        let by_kem_ct = time(budget, 200, || {
            std::hint::black_box(kem_ct::xwing::decaps(&seed, &cts[i % 64]).unwrap());
            i += 1;
        });
        let mut i = 0;
        let by_jazzline = jazzline::available().then(|| {
            time(budget, 200, || {
                std::hint::black_box(jazzline::dec(&seed, &cts[i % 64]));
                i += 1;
            })
        });
        let lx_dk = xwing::by_libcrux::expanded_key(&seed);
        assert!(cts.iter().all(|c| xwing::by_libcrux::dec_expanded(&lx_dk, c) == xwing::by_libcrux::dec(&seed, c)));
        let mut i = 0;
        let by_libcrux_expanded = time(budget, 200, || {
            std::hint::black_box(xwing::by_libcrux::dec_expanded(&lx_dk, &cts[i % 64]));
            i += 1;
        });
        let kem_ct_prepare = time(budget, 200, || {
            std::hint::black_box(kem_ct::xwing::prepare(&seed));
        });
        let key = kem_ct::xwing::prepare(&seed);
        assert!(cts.iter().all(|c| kem_ct::xwing::decaps_prepared(&key, c) == kem_ct::xwing::decaps(&seed, c)));
        let mut i = 0;
        let by_kem_ct_prepared = time(budget, 200, || {
            std::hint::black_box(kem_ct::xwing::decaps_prepared(&key, &cts[i % 64]).unwrap());
            i += 1;
        });
        json!({
            "statement": "Decapsulate(sk, ct) with sk the 32-byte seed, so each call derives the ML-KEM-768 and X25519 keys again; the same 64 ciphertexts for each. kem-ct_prepare is kem_ct::xwing::prepare(seed) (the seed expanded and ML-KEM-768's matrix sampled, the key then dropped and overwritten), and kem-ct_prepared is decaps_prepared on that key, on the same ciphertexts. libcrux-kem_expanded_key is libcrux-kem's XWing::decaps on its 2,432-byte expanded key (ML-KEM-768's dk and the X25519 secret key), which saves the seed's expansion but samples the matrix and computes the X25519 public key on each call; libcrux-kem offers no form that keeps the matrix, and Jazzline's code takes only the seed. Before timing, kem-ct's prepared key and libcrux-kem's expanded key decapsulate the 64 ciphertexts to what the same implementation gives from the seed",
            "kem-ct": record::stats(by_kem_ct),
            "libcrux-kem": record::stats(by_libcrux),
            "jazzline": by_jazzline.map(record::stats),
            "kem-ct_prepare": record::stats(kem_ct_prepare),
            "kem-ct_prepared": record::stats(by_kem_ct_prepared),
            "libcrux-kem_expanded_key": record::stats(by_libcrux_expanded),
        })
    };
    // Decapsulation on each ML-KEM-1024 implementation, with the same keys and ciphertexts.
    let mlkem1024_decaps = {
        use libcrux_ml_kem::mlkem1024 as lx;
        use pqsap_wallet::suites::symcrypt as sc;
        let dz: [u8; 64] = [random_seed(), random_seed()].concat().try_into().unwrap();
        let (ek, dk) = kem_ct::mlkem1024::keygen_derand(dz[..32].try_into().unwrap(), dz[32..].try_into().unwrap());
        let cts: Vec<_> = (0..64).map(|_| kem_ct::mlkem1024::encaps_derand(&ek, &random_seed()).unwrap().0).collect();
        eprintln!("ML-KEM-1024: decapsulation by implementation");
        let mut i = 0;
        let by_kem_ct = time(budget, 200, || {
            std::hint::black_box(kem_ct::mlkem1024::decaps(&dk, &cts[i % 64]).unwrap());
            i += 1;
        });
        let mut i = 0;
        let by_symcrypt = time(budget, 200, || {
            std::hint::black_box(sc::decaps(&dk, &cts[i % 64]).unwrap());
            i += 1;
        });
        let lsk = lx::MlKem1024PrivateKey::from(dk);
        let lcts: Vec<_> = cts.iter().map(|c| lx::MlKem1024Ciphertext::from(*c)).collect();
        let mut i = 0;
        let by_libcrux = time(budget, 200, || {
            std::hint::black_box(lx::decapsulate(&lsk, &lcts[i % 64]));
            i += 1;
        });
        let symcrypt_import = time(budget, 200, || {
            std::hint::black_box(sc::import_dk(&dk).unwrap());
        });
        let skey = sc::import_dk(&dk).unwrap();
        assert!(cts.iter().all(|c| sc::decaps_imported(&skey, c) == sc::decaps(&dk, c)));
        let mut i = 0;
        let by_symcrypt_imported = time(budget, 200, || {
            std::hint::black_box(sc::decaps_imported(&skey, &cts[i % 64]).unwrap());
            i += 1;
        });
        // libcrux's unpacked key, on the code its decapsulate picks: libcrux-ml-kem's build turns on
        // its AVX2 code for every x86-64 build, and decapsulate runs it when the CPU has AVX2
        // (libcrux_platform::simd256_support); the unpacked API has no such switch.
        macro_rules! unpacked {
            ($u:path) => {{
                use $u as lu;
                let unpack = time(budget, 200, || {
                    let mut up = lu::init_key_pair();
                    lu::key_pair_from_private_mut(&lsk, &mut up);
                    std::hint::black_box(up);
                });
                let mut up = lu::init_key_pair();
                lu::key_pair_from_private_mut(&lsk, &mut up);
                assert!(lcts.iter().all(|c| lu::decapsulate(&up, c) == lx::decapsulate(&lsk, c)));
                let mut i = 0;
                let dec = time(budget, 200, || {
                    std::hint::black_box(lu::decapsulate(&up, &lcts[i % 64]));
                    i += 1;
                });
                (unpack, dec)
            }};
        }
        #[cfg(target_arch = "x86_64")]
        let (libcrux_code, (libcrux_unpack, by_libcrux_unpacked)) = if std::arch::is_x86_feature_detected!("avx2") {
            ("avx2", unpacked!(lx::avx2::unpacked))
        } else {
            ("portable", unpacked!(lx::portable::unpacked))
        };
        #[cfg(not(target_arch = "x86_64"))]
        let (libcrux_code, (libcrux_unpack, by_libcrux_unpacked)) = ("portable", unpacked!(lx::portable::unpacked));
        let kem_ct_prepare = time(budget, 200, || {
            std::hint::black_box(kem_ct::mlkem1024::prepare(&dk).unwrap());
        });
        let key = kem_ct::mlkem1024::prepare(&dk).unwrap();
        assert!(cts.iter().all(|c| kem_ct::mlkem1024::decaps_prepared(&key, c) == kem_ct::mlkem1024::decaps(&dk, c)));
        let mut i = 0;
        let by_kem_ct_prepared = time(budget, 200, || {
            std::hint::black_box(kem_ct::mlkem1024::decaps_prepared(&key, &cts[i % 64]).unwrap());
            i += 1;
        });
        json!({
            "statement": "ML-KEM.Decaps(dk, c) with the 3,168-byte dk, the same 64 ciphertexts for each; kem-ct and the SymCrypt wrapper (src/suites/symcrypt.rs, which imports dk each call) check dk's hash (FIPS 203 section 7.3) in the timed call; libcrux's decapsulate is timed without its separate validate_private_key. kem-ct_prepare is kem_ct::mlkem1024::prepare(dk) (the hash check and the matrix sampled, the key then dropped and overwritten), and kem-ct_prepared is decaps_prepared on that key, on the same ciphertexts, without the hash check. The other two keep the matrix too: symcrypt_import is src/suites/symcrypt.rs's import_dk (allocation and key_set_value, the hash check included) and symcrypt_imported_key is SymCrypt's decapsulate on that key; libcrux-ml-kem_unpack is unpacked::key_pair_from_private_mut (no hash check) and libcrux-ml-kem_unpacked is unpacked::decapsulate on that key, from libcrux's portable or avx2 module (libcrux-ml-kem_unpacked_code), the code its decapsulate picks on this CPU. Before timing, each prepared, imported or unpacked key decapsulates the 64 ciphertexts to what the same implementation's decapsulation without it gives",
            "kem-ct": record::stats(by_kem_ct),
            "symcrypt": record::stats(by_symcrypt),
            "libcrux-ml-kem": record::stats(by_libcrux),
            "kem-ct_prepare": record::stats(kem_ct_prepare),
            "kem-ct_prepared": record::stats(by_kem_ct_prepared),
            "symcrypt_import": record::stats(symcrypt_import),
            "symcrypt_imported_key": record::stats(by_symcrypt_imported),
            "libcrux-ml-kem_unpack": record::stats(libcrux_unpack),
            "libcrux-ml-kem_unpacked": record::stats(by_libcrux_unpacked),
            "libcrux-ml-kem_unpacked_code": libcrux_code,
        })
    };
    let r = Receiver::from_seed(&random_seed(), &SUITES.iter().map(|s| s.id()).collect::<Vec<_>>());
    let meta = r.meta_address().to_bytes();
    let _ = Wallet::default();
    let path = record::write("wallet-suites", json!({
        "inputs": { "cases": cases, "seconds_per_timing": secs, "note_bytes": NOTE_LEN, "suites": SUITES.iter().map(|s| s.name()).collect::<Vec<_>>() },
        "machine": record::machine(),
        "libraries": { "x-wing": format!("{} (spec/kem/rust, draft-connolly-cfrg-xwing-kem-06), with suite 0x01's input checks", pqsap_wallet::suites::xwing::implementation()),
                       "ml-kem-1024": "kem-ct (spec/kem/rust)",
                       "xwing_others": { "jazzline": format!("Jazzline's jkem.s, SHA-256 {} (ACM CCS 2025 artifact, Zenodo 10.5281/zenodo.16604164)", pqsap_wallet::suites::jazzline::JKEM_S_SHA256),
                                         "libcrux": "libcrux-kem 0.0.11 (draft-connolly-cfrg-xwing-kem-06), on libcrux-ml-kem 0.0.12" },
                       "ml-kem-1024_others": { "symcrypt": format!("symcrust, microsoft/SymCrypt {} (branch feature/verifiedcrypto)", pqsap_wallet::suites::symcrypt::SYMCRYPT_COMMIT),
                                               "libcrux": "libcrux-ml-kem 0.0.12" },
                       "liboqs": pqsap_wallet::oqs::version(), "liboqs_frodo": pqsap_wallet::oqs::frodo640().name() },
        "scan_entry_definition": "one ERC-5564 announcement entry: parse the envelope, decapsulate, KDF-bind, derive the view tag and, if it matches, the stealth address and open the sealed note",
        "prepared_view_sk_definition": "for a suite with a prepared form (kem::Prepare; null otherwise), on the same keys and envelopes as the row: prepare is DynSuite::prepare(view_sk), which parses the key as view_sk_parse does and then runs kem-ct's prepare (for ML-KEM-1024 FIPS 203's hash check runs in both), the prepared key then dropped and overwritten; decaps_only and scan_entry_* are the row's on that prepared key, which is how the wallet's receiver scans (wallet::SuiteKeys). The row's own decaps_only and scan_entry_* parse the encoded key and decapsulate from it each time",
        "registry_entry_bytes_all_suites": meta.len(),
        "rows": rows,
        "xwing_decaps_by_implementation": xwing_decaps,
        "mlkem1024_decaps_by_implementation": mlkem1024_decaps,
    }));
    println!("{}", path.display());
}
