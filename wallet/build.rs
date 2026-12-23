//! Builds FrodoKEM-640-AES from liboqs 0.16.0 (commit 5a1a854, fetched outside the
//! repository by scripts/fetch-liboqs.sh into $LIBOQS_SRC) and links it statically.
//! The key and ciphertext lengths are read from liboqs's own header into
//! $OUT_DIR/oqs_lengths.rs, so the Rust side cannot disagree with the library.
//!
//! On x86-64 it also assembles X-Wing from the Jazzline artifact (ACM CCS 2025, Zenodo
//! 10.5281/zenodo.16604164): jkem.s, fetched outside the repository by
//! scripts/fetch-jazzline.sh into $JAZZLINE_DIR, and checked against its SHA-256 here.
//!
//! Where scripts/fetch-fastpq.sh has fetched it into $FASTPQ_DIR, it builds the library of note
//! 000003 of anthropics/crypto-notes (commit a9d52cd, MIT or CC0) with that library's own
//! Makefile, links it statically, and sets `cfg(fastpq)` (src/suites/fastpq.rs). Without it the
//! wallet builds as before.

use std::path::Path;

/// SHA-256 of xwing/src/crypto_kem/xwing/amd64/avx2/jkem.s in the artifact's xwing.tar.gz.
const JKEM_S_SHA256: &str = "98562963a233c29bf8a824ebc193a534c85b0fba8c6c8c2f6a80ab4a3eeda558";

fn jazzline_xwing() {
    println!("cargo::rustc-check-cfg=cfg(jazzline)");
    println!("cargo:rerun-if-env-changed=JAZZLINE_DIR");
    if std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() != Ok("x86_64") {
        return;
    }
    let dir = std::env::var("JAZZLINE_DIR").unwrap_or_else(|_| "/root/deps/jazzline-artifact".into());
    let s = Path::new(&dir).join("jkem.s");
    println!("cargo:rerun-if-changed={}", s.display());
    let bytes = std::fs::read(&s)
        .unwrap_or_else(|_| panic!("{} not found: run wallet/scripts/fetch-jazzline.sh (or set JAZZLINE_DIR)", s.display()));
    use sha2::Digest;
    let got: String = sha2::Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(got, JKEM_S_SHA256, "{} is not the artifact's jkem.s", s.display());
    let mut b = cc::Build::new();
    b.file(&s);
    if std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("linux") {
        // jkem.s has no .note.GNU-stack section, which would make the whole stack executable.
        b.flag("-Wa,--noexecstack");
    }
    b.compile("jazzline_xwing");
    println!("cargo:rustc-cfg=jazzline");
}

/// The commit of anthropics/crypto-notes that scripts/fetch-fastpq.sh fetches, and the directory
/// of note 000003's library in it.
const FASTPQ_COMMIT: &str = "a9d52cd52f439085d5bcb306a8c318cd258878e9";
const FASTPQ_SUB: &str = "notes/000003-fast-mlkem-mldsa/code";
/// What the library's Makefile reads to build `libfastpq.a`.
const FASTPQ_INPUTS: [&str; 5] = ["Makefile", "include", "c", "asm", "tools/loads.awk"];

fn git(dir: &Path, args: &[&str]) -> String {
    let out = std::process::Command::new("git").arg("-C").arg(dir).args(args).output().expect("git");
    assert!(out.status.success(), "git {args:?} in {} failed", dir.display());
    String::from_utf8(out.stdout).unwrap()
}

/// Note 000003's library, if fetched: the checkout must be at `FASTPQ_COMMIT` with no change to
/// the files the build reads, and `make` builds `libfastpq.a` in `OUT_DIR` with the Makefile's
/// options (`-fwrapv`, `-fno-lto`, stack clash protection, and on x86-64 the rewriting of loads by
/// `tools/loads.awk`). On ELF targets the wallet's programs link with `-Wl,-z,now`, which the
/// library requires (its README, "Requirements"): lazy binding would run the dynamic loader inside
/// a call and leave registers, secrets among them, on the stack.
fn fastpq() {
    println!("cargo::rustc-check-cfg=cfg(fastpq)");
    println!("cargo:rerun-if-env-changed=FASTPQ_DIR");
    let dir = std::env::var("FASTPQ_DIR").unwrap_or_else(|_| "/dev/shm/kemagi-ext-fastscan/crypto-notes".into());
    let dir = Path::new(&dir);
    let code = dir.join(FASTPQ_SUB);
    if !code.join("Makefile").exists() {
        // Build again once the fetch script has made the checkout.
        if let Some(parent) = dir.parent().filter(|p| p.is_dir()) {
            println!("cargo:rerun-if-changed={}", parent.display());
        }
        return;
    }
    let (host, target) = (std::env::var("HOST").unwrap(), std::env::var("TARGET").unwrap());
    if host != target {
        println!("cargo:warning=note 000003's library is built for the host only; building without it");
        return;
    }
    for f in FASTPQ_INPUTS {
        println!("cargo:rerun-if-changed={}", code.join(f).display());
    }
    assert_eq!(git(dir, &["rev-parse", "HEAD"]).trim(), FASTPQ_COMMIT, "{} is not at {FASTPQ_COMMIT}: run wallet/scripts/fetch-fastpq.sh", dir.display());
    let changed = git(&code, &[&["status", "--porcelain", "--untracked-files=all", "--"][..], &FASTPQ_INPUTS[..]].concat());
    assert!(changed.is_empty(), "files the build reads differ from commit {FASTPQ_COMMIT}:\n{changed}");

    let header = std::fs::read_to_string(code.join("include/fastpq.h")).expect("fastpq.h");
    // The prepared decapsulation key's size, which src/suites/fastpq.rs computes by the same
    // formula, and the parameter sets.
    assert!(header.contains("typedef struct { FASTPQ_ALIGNED uint8_t bytes[576 * K * (K + 1) + 1024 * K + 128]; } fastpq_mlkem##N##_dk;"));
    assert!(header.contains("FASTPQ_MLKEM(768, 3, 1184, 2400, 1088)") && header.contains("FASTPQ_MLKEM(1024, 4, 1568, 3168, 1568)"));
    let out_dir = Path::new(&std::env::var("OUT_DIR").unwrap()).to_path_buf();

    let build = out_dir.join("fastpq");
    let jobs = std::env::var("NUM_JOBS").unwrap_or_else(|_| "1".into());
    let out = std::process::Command::new("make")
        .arg("-C")
        .arg(&code)
        .arg(format!("-j{jobs}"))
        .arg(format!("OUT={}", build.display()))
        .arg(build.join("libfastpq.a"))
        .output()
        .expect("make");
    let log = [out.stdout, out.stderr].concat();
    std::fs::write(build.with_extension("log"), &log).unwrap();
    assert!(out.status.success(), "building note 000003's library failed:\n{}", String::from_utf8_lossy(&log));
    println!("cargo:rustc-link-search=native={}", build.display());
    println!("cargo:rustc-link-lib=static=fastpq");
    let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap();
    if ["linux", "android", "freebsd", "netbsd", "openbsd", "dragonfly"].contains(&os.as_str()) {
        println!("cargo:rustc-link-arg=-Wl,-z,now");
    }
    println!("cargo:rustc-cfg=fastpq");
}

fn main() {
    jazzline_xwing();
    fastpq();
    println!("cargo:rerun-if-env-changed=LIBOQS_SRC");
    println!("cargo:rerun-if-changed=build.rs");
    let src = std::env::var("LIBOQS_SRC").unwrap_or_else(|_| "/root/deps/liboqs-0.16.0".into());
    if !Path::new(&src).join("CMakeLists.txt").exists() {
        panic!("liboqs source not found at {src}: run wallet/scripts/fetch-liboqs.sh (or set LIBOQS_SRC)");
    }
    let dst = cmake::Config::new(&src)
        .profile("Release")
        .define("OQS_BUILD_ONLY_LIB", "ON")
        .define("OQS_MINIMAL_BUILD", "KEM_frodokem_640_aes")
        .define("OQS_USE_OPENSSL", "OFF")
        .define("OQS_DIST_BUILD", "ON")
        .define("BUILD_SHARED_LIBS", "OFF")
        .build();
    for lib in ["lib", "lib64"] {
        println!("cargo:rustc-link-search=native={}", dst.join(lib).display());
    }
    println!("cargo:rustc-link-lib=static=oqs");

    let header = std::fs::read_to_string(dst.join("include/oqs/kem_frodokem.h")).expect("kem_frodokem.h");
    let get = |name: &str| -> usize {
        let key = format!("#define OQS_KEM_frodokem_640_aes_length_{name} ");
        header.lines().find_map(|l| l.strip_prefix(&key)).unwrap_or_else(|| panic!("{key} not in header")).trim().parse().unwrap()
    };
    let out = format!(
        "pub const FRODO640_PK: usize = {};\npub const FRODO640_SK: usize = {};\npub const FRODO640_CT: usize = {};\npub const FRODO640_SS: usize = {};\n",
        get("public_key"),
        get("secret_key"),
        get("ciphertext"),
        get("shared_secret")
    );
    std::fs::write(Path::new(&std::env::var("OUT_DIR").unwrap()).join("oqs_lengths.rs"), out).unwrap();
}
