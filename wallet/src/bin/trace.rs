//! Prints the differential trace (see spec/lean/Trace.lean).
fn main() {
    for l in pqsap_wallet::toy::trace() {
        println!("{l}");
    }
}
