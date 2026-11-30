//! The Rust frame-transaction encoder against the key-free test vector in
//! chain/FRAMES.md (computed there with EELS's own types).

use pqsap_wallet::frame::{Frame, FrameTx, Sig, SECP256K1, SENDER, VERIFY};

#[test]
fn encoder_matches_the_eels_test_vector() {
    let mut sender = [0u8; 20];
    sender[19] = 0xa1;
    let mut data = vec![0u8; 32];
    data[30] = 0x56;
    data[31] = 0x78;
    let tx = FrameTx {
        chain_id: 31337,
        nonce_seq: 0,
        sender,
        frames: vec![
            Frame { mode: VERIFY, flags: 3, target: None, execution_gas: 5000, state_gas: 0, value: 0, data: vec![], label: String::new() },
            Frame { mode: SENDER, flags: 0, target: Some([0x22; 20]), execution_gas: 100_000, state_gas: 200_000, value: 0, data, label: String::new() },
        ],
        signatures: vec![Sig { scheme: SECP256K1, signer: vec![], msg: vec![], signature: vec![] }],
        max_priority_fee: 1_000_000_000,
        max_fee: 2_000_000_000,
    };
    let raw = "06f87f827a69c180809400000000000000000000000000000000000000a1f84fca010380c4821388808080\
               f8420280942222222222222222222222222222222222222222c8830186a083030d4080a000000000000000\
               00000000000000000000000000000000000000000000005678c5c401808080cb843b9aca00847735940080c0";
    assert_eq!(hex::encode(tx.raw()), raw);
    assert_eq!(hex::encode(tx.sig_hash()), "a769885222a31bcf1e7a410f032392c18e8c58c5fa0b39a47ebc4bbc2f1171ba");
    // The hash does not depend on the bytes of an empty-msg signature.
    let mut signed = tx.clone();
    signed.signatures[0].signature = [vec![0x01], vec![0x33; 64]].concat();
    assert_eq!(signed.sig_hash(), tx.sig_hash());
}
