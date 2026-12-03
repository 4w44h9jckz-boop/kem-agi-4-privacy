//! Threshold delivery of a payment's ciphertext, following
//! erc/erc-threshold-envelope-delivery.md (at `c72564c`, body version 2):
//!
//! - [`scheme`]: the cryptography of Sections 3 to 5 and 8: padding, the wrap of `C` under a
//!   fresh key, Shamir's scheme over GF(2^8) for the key, the systematic Reed-Solomon fragments
//!   of the wrapped `C'`, the beacon chain's shuffle and `Select`, the derivations from the seed,
//!   both blinding modes, the pointer body, and the commitment;
//! - [`pointer`]: the pointer sealed to a receiver's suite list (Section 5, several suites),
//!   with the suites draft's suite choice and `ss`, from the wallet crate; its metadata
//!   length-prefixed in both placements, with `C'` after the sealed body in placement 1, and a
//!   body that does not match what follows it skipped (Section 6);
//! - [`set`]: the server set, a static file per epoch with `retentionEpochs` and
//!   `maxShareBytes` (Section 2);
//! - [`server`]: a share server (Section 7), with a manual clock and behaviours in test mode;
//! - [`client`]: the sender and the receiver over HTTP (Sections 4 and 6), every blinded share
//!   within `maxShareBytes`;
//! - [`payment`]: the payment's ciphertext `C`, the wallet's envelope under the suites
//!   draft's ERC-5564 profile, and the receiver's processing of it;
//! - [`conformance`]: the check against erc/assets/delivery-vectors/.

pub mod client;
pub mod conformance;
pub mod payment;
pub mod pointer;
pub mod scheme;
pub mod server;
pub mod set;
