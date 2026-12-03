//! Builds FrodoKEM-640-AES from liboqs 0.16.0 (commit 5a1a854, fetched outside the
//! repository by scripts/fetch-liboqs.sh into $LIBOQS_SRC) and links it statically.
//! The key and ciphertext lengths are read from liboqs's own header into
//! $OUT_DIR/oqs_lengths.rs, so the Rust side cannot disagree with the library.
//!
//! On x86-64 it also assembles X-Wing from the Jazzline artifact (ACM CCS 2025, Zenodo
//! 10.5281/zenodo.16604164): jkem.s, fetched outside the repository by
//! scripts/fetch-jazzline.sh into $JAZZLINE_DIR, and checked against its SHA-256 here.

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

fn main() {
    jazzline_xwing();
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
