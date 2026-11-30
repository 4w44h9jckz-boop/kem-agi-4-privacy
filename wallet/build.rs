//! Builds FrodoKEM-640-AES from liboqs 0.16.0 (commit 5a1a854, fetched outside the
//! repository by scripts/fetch-liboqs.sh into $LIBOQS_SRC) and links it statically.
//! The key and ciphertext lengths are read from liboqs's own header into
//! $OUT_DIR/oqs_lengths.rs, so the Rust side cannot disagree with the library.

use std::path::Path;

fn main() {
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
