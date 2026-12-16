// SPDX-License-Identifier: Apache-2.0
// WotsValidator: a frame account's one-time-key validator, WOTS+ over keccak256.
// FrameAccount.yul delegates to it (the devnode puts its runtime in genesis at
// 0x...8141a1) when no secp256k1 signer matches in a VERIFY frame, and for every
// selector FrameAccount does not know. It runs in the account's storage.
//
// Storage: slot 0, FrameAccount's signer slot, holds the account's current key:
// a secp256k1 address, or a WOTS+ public key commitment. A commitment is a
// 256-bit word with a non-zero bit above bit 159, so it never equals a resolved
// secp256k1 signer and FrameAccount's own checks refuse every ECDSA signature.
//
// WOTS+ (RFC 8391 Section 3.1, in FIPS 205's form): n = 32 bytes, w = 16,
// len1 = 64, len2 = 3, len = 67. The tweakable hash is SPHINCS+'s "simple" F,
// the form FIPS 205 standardizes, with keccak256 in place of SHAKE256:
//   F(P, ADRS, X) = keccak256(P || ADRS || X)
// where P is the key's 32-byte public seed and ADRS is FIPS 205's 32-byte
// address (layer 4, tree 12, type 4, key pair 4, chain 4, hash 4 bytes), here
// with layer, tree and key pair 0: type 0 (WOTS_HASH) with chain i and hash j
// for a chain step, type 1 (WOTS_PK) for the public key, type 16 for the
// message digest.
//   commitment = keccak256(P || ADRS(type 1) || pk_0 || ... || pk_66)
//   digest     = keccak256(P || ADRS(type 16) || commitment || sigHash)
// The digest's 64 nibbles, most significant first, and the 3 nibbles of their
// checksum sum(15 - d_i) give the chain positions d_0 .. d_66, and
// pk_i = chain_i^(15 - d_i)(sigma_i), steps j = d_i .. 14.
//
// The signature is an ARBITRARY signature entry (scheme 0) with an empty msg,
// so the canonical signature hash elides its bytes: P || sigma_0 .. sigma_66,
// 2,176 bytes, read with SIGDATACOPY.
//
// A VERIFY frame approves its allowed scope only if
//   - the account is the transaction's sender and slot 0 holds a commitment
//   - the next frame is a SENDER frame to the account, with flags 0, value 0,
//     at least 20,000 execution gas and calldata wotsAdvance(next), next a
//     commitment other than the current one; the signature hash commits to it
//   - no frame of the transaction is POST_TX, whose failure would revert that
//     frame
//   - an ARBITRARY entry with an empty msg and 2,176 bytes verifies under the
//     current commitment over the canonical signature hash
// So every approved transaction replaces the commitment, and a spent key's
// commitment is gone. VERIFY frames are static, so the replacement happens in
// that next frame, outside the validation prefix.
//
// Called normally (SENDER frames call the account as itself):
//   wotsEnable(bytes32)    only from the account itself: slot 0 := a commitment,
//                          replacing the secp256k1 signer
//   wotsAdvance(bytes32)   only from the account itself, while slot 0 holds a
//                          commitment: slot 0 := the next commitment
//   wotsCommitment()       slot 0 if it holds a commitment, else 0
object "WotsValidator" {
    code {
        datacopy(0, dataoffset("runtime"), datasize("runtime"))
        return(0, datasize("runtime"))
    }
    object "runtime" {
        code {
            if eq(caller(), 0xaa) {
                verify()
            }
            if lt(calldatasize(), 4) { revert(0, 0) }
            switch shr(224, calldataload(0))
            case 0xf12cb542 { // wotsEnable(bytes32)
                if iszero(eq(caller(), address())) { revert(0, 0) }
                let c := calldataload(4)
                if iszero(isCommitment(c)) { revert(0, 0) }
                sstore(0, c)
                stop()
            }
            case 0x90661063 { // wotsAdvance(bytes32)
                if iszero(eq(caller(), address())) { revert(0, 0) }
                if iszero(isCommitment(sload(0))) { revert(0, 0) }
                let c := calldataload(4)
                if iszero(isCommitment(c)) { revert(0, 0) }
                sstore(0, c)
                stop()
            }
            case 0x886e49ce { // wotsCommitment()
                let c := sload(0)
                if iszero(isCommitment(c)) { c := 0 }
                mstore(0, c)
                return(0, 32)
            }
            default { revert(0, 0) }

            function isCommitment(c) -> ok {
                ok := iszero(iszero(shr(160, c)))
            }

            // Approves the VERIFY frame's allowed scope, or reverts.
            function verify() {
                let idx := verbatim_1i_1o(hex"b0", 0x0a)                  // TXPARAM: current frame
                if iszero(eq(verbatim_2i_1o(hex"b3", idx, 0x02), 1)) { revert(0, 0) } // mode VERIFY
                if iszero(eq(verbatim_1i_1o(hex"b0", 0x02), address())) { revert(0, 0) } // sender
                let c := sload(0)
                if iszero(isCommitment(c)) { revert(0, 0) }

                // The next frame advances the commitment.
                let nf := verbatim_1i_1o(hex"b0", 0x09)
                let k := add(idx, 1)
                if iszero(lt(k, nf)) { revert(0, 0) }
                if iszero(eq(verbatim_2i_1o(hex"b3", k, 0x02), 2)) { revert(0, 0) }       // SENDER
                if iszero(eq(verbatim_2i_1o(hex"b3", k, 0x00), address())) { revert(0, 0) } // target
                if verbatim_2i_1o(hex"b3", k, 0x03) { revert(0, 0) }                       // flags
                if verbatim_2i_1o(hex"b3", k, 0x08) { revert(0, 0) }                       // value
                if lt(verbatim_2i_1o(hex"b3", k, 0x01), 20000) { revert(0, 0) }            // execution gas
                if iszero(eq(verbatim_2i_1o(hex"b3", k, 0x04), 36)) { revert(0, 0) }       // data length
                if iszero(eq(shr(224, verbatim_2i_1o(hex"b1", 0, k)), 0x90661063)) { revert(0, 0) }
                let next := verbatim_2i_1o(hex"b1", 4, k)
                if or(iszero(isCommitment(next)), eq(next, c)) { revert(0, 0) }
                for { let i := 0 } lt(i, nf) { i := add(i, 1) } {
                    if eq(verbatim_2i_1o(hex"b3", i, 0x02), 3) { revert(0, 0) }            // POST_TX
                }

                // The first ARBITRARY entry with an empty msg and 2,176 bytes.
                let ns := verbatim_1i_1o(hex"b0", 0x0b)
                let s := ns
                for { let i := 0 } lt(i, ns) { i := add(i, 1) } {
                    if iszero(or(verbatim_2i_1o(hex"b4", i, 0x01), verbatim_2i_1o(hex"b4", i, 0x02))) {
                        if eq(verbatim_2i_1o(hex"b4", i, 0x03), 2176) {
                            s := i
                            break
                        }
                    }
                }
                if eq(s, ns) { revert(0, 0) }

                // Memory: 0x00 P, 0x20 ADRS, 0x40 chain value; 0x60 the signature's P,
                // 0x80 + 32 i sigma_i, replaced by pk_i.
                verbatim_4i_0o(hex"b5", 0x60, 0, 2176, s)                          // SIGDATACOPY
                mstore(0x00, mload(0x60))
                mstore(0x20, shl(96, 16))                                        // ADRS(type 16)
                mstore(0x40, c)
                mstore(0x60, verbatim_1i_1o(hex"b0", 0x08))                        // signature hash
                let m := keccak256(0x00, 0x80)

                let csum := 0
                for { let i := 0 } lt(i, 64) { i := add(i, 1) } {
                    let d := and(shr(sub(252, shl(2, i)), m), 15)
                    csum := add(csum, sub(15, d))
                    chain(i, d)
                }
                chain(64, shr(8, csum))
                chain(65, and(shr(4, csum), 15))
                chain(66, and(csum, 15))

                mstore(0x40, mload(0x00))
                mstore(0x60, shl(96, 1))                                         // ADRS(type 1)
                if iszero(eq(keccak256(0x40, 2208), c)) { revert(0, 0) }
                verbatim_3i_0o(hex"aa", 0, 0, verbatim_2i_1o(hex"b3", idx, 0x06)) // APPROVE
            }

            // pk_i from sigma_i at position d: steps j = d .. 14 under ADRS(chain i, hash j),
            // written out by the binary digits of the step count 15 - d (no loop counter).
            function chain(i, d) {
                let off := add(0x80, shl(5, i))
                mstore(0x40, mload(off))
                let a := or(shl(32, i), d)
                let s := sub(15, d)
                if and(s, 8) {
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                }
                if and(s, 4) {
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                }
                if and(s, 2) {
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                }
                if and(s, 1) {
                    mstore(0x20, a) mstore(0x40, keccak256(0x00, 0x60)) a := add(a, 1)
                }
                mstore(off, mload(0x40))
            }
        }
    }
}
