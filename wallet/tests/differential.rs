//! The differential trace: the specification's toy suites, run through this
//! crate's generic SAP and pool code, print exactly what spec/lean/Trace.lean
//! prints. The fixture is Lean's output; `scripts/differential.py` regenerates it
//! from Lean and compares live.

#[test]
fn rust_trace_equals_lean_trace() {
    let lean = include_str!("fixtures/lean_trace.txt");
    let lean: Vec<&str> = lean.lines().collect();
    let rust = pqsap_wallet::toy::trace();
    assert_eq!(rust.len(), lean.len(), "line counts differ");
    for (i, (r, l)) in rust.iter().zip(lean.iter()).enumerate() {
        assert_eq!(r, l, "line {} differs", i + 1);
    }
}
