// SPDX-License-Identifier: Apache-2.0
// FrameAccount: an EIP-8141 account whose ECDSA signing key can rotate, to another
// secp256k1 key or to a chain of WOTS+ one-time keys (WotsValidator.yul).
// Written in Yul because Solidity has no syntax for the frame opcodes
// (execution-specs devnets/frames/1, commit 21f50fe, fork bogota):
//   APPROVE   0xaa  stack: offset, length, scope   (exits the call)
//   TXPARAM   0xb0  stack: param -> value          (0x0a current frame index, 0x0b signature count)
//   FRAMEPARAM 0xb3 stack: frame index, param -> value (0x02 mode, 0x06 allowed approval scope)
//   SIGPARAM  0xb4  stack: signature index, param -> value (0x00 resolved signer, 0x01 scheme, 0x02 msg)
//
// Storage: slot 0 the current signer (an address), slot 1 an optional canary
// contract, slot 2 the canary's id (scenario 7).
//
// In a VERIFY frame (caller = the entry point 0xaa, frame mode 1) the account
// approves the frame's allowed scope if the transaction carries a SECP256K1
// signature over the canonical signature hash (msg empty) whose resolved signer
// is the current signer. The protocol has already checked that signature.
// If a canary is set and has been claimed, it refuses instead. If no signer
// matches, the one-time-key validator decides (WotsValidator.yul, at 0x...8141a1
// in genesis, by DELEGATECALL): it approves only a WOTS+ signature under the
// commitment that wotsEnable put in slot 0 in place of the signer.
//
// Called normally (SENDER frames call it as itself):
//   rotate(address)                   only from the account itself
//   setCanary(address,uint256)        only from the account itself
//   signer()                          the current signer
//   isValidSignature(bytes32,bytes)   EIP-1271 against the current signer
//   empty calldata                    accepts ether
//   any other selector                WotsValidator.yul's (wotsEnable,
//                                     wotsAdvance, wotsCommitment), by DELEGATECALL
object "FrameAccount" {
    code {
        // The initial signer: the last 32 bytes of the init code.
        codecopy(0, sub(codesize(), 32), 32)
        sstore(0, mload(0))
        datacopy(0, dataoffset("runtime"), datasize("runtime"))
        return(0, datasize("runtime"))
    }
    object "runtime" {
        code {
            if eq(caller(), 0xaa) {
                let idx := verbatim_1i_1o(hex"b0", 0x0a)
                if eq(verbatim_2i_1o(hex"b3", idx, 0x02), 1) {
                    if canaryClaimed() { revert(0, 0) }
                    let scope := verbatim_2i_1o(hex"b3", idx, 0x06)
                    let n := verbatim_1i_1o(hex"b0", 0x0b)
                    let s := sload(0)
                    for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                        if and(eq(verbatim_2i_1o(hex"b4", i, 0x01), 1), iszero(verbatim_2i_1o(hex"b4", i, 0x02))) {
                            if eq(verbatim_2i_1o(hex"b4", i, 0x00), s) {
                                verbatim_3i_0o(hex"aa", 0, 0, scope)
                            }
                        }
                    }
                    if delegatecall(gas(), 0x00000000000000000000000000000000008141a1, 0, 0, 0, 0) { stop() }
                    revert(0, 0)
                }
                stop()
            }
            if iszero(calldatasize()) { stop() }
            switch shr(224, calldataload(0))
            case 0x3f0d861a { // rotate(address)
                if iszero(eq(caller(), address())) { revert(0, 0) }
                let next := and(calldataload(4), 0xffffffffffffffffffffffffffffffffffffffff)
                if iszero(next) { revert(0, 0) }
                let old := sload(0)
                sstore(0, next)
                log3(0, 0, 0x6296f2c03e939addc50f67bbb5731c01fd0fa8f5bb6e94466c4dc09428dbdf3b, old, next)
                stop()
            }
            case 0x9e94075d { // setCanary(address,uint256)
                if iszero(eq(caller(), address())) { revert(0, 0) }
                sstore(1, and(calldataload(4), 0xffffffffffffffffffffffffffffffffffffffff))
                sstore(2, calldataload(36))
                stop()
            }
            case 0x238ac933 { // signer()
                mstore(0, sload(0))
                return(0, 32)
            }
            case 0x1626ba7e { // isValidSignature(bytes32,bytes)
                let ok := 0
                let off := add(4, calldataload(36))
                if eq(calldataload(off), 65) {
                    let r := calldataload(add(off, 32))
                    let s := calldataload(add(off, 64))
                    let v := byte(0, calldataload(add(off, 96)))
                    // low-s only, so a signature has one encoding
                    if iszero(gt(s, 0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0)) {
                        mstore(0, calldataload(4))
                        mstore(32, v)
                        mstore(64, r)
                        mstore(96, s)
                        mstore(128, 0)
                        if staticcall(gas(), 1, 0, 128, 128, 32) {
                            let who := mload(128)
                            ok := and(iszero(iszero(who)), eq(who, sload(0)))
                        }
                    }
                }
                switch ok
                case 1 { mstore(0, shl(224, 0x1626ba7e)) }
                default { mstore(0, shl(224, 0xffffffff)) }
                return(0, 32)
            }
            default {
                calldatacopy(0, 0, calldatasize())
                let ok := delegatecall(gas(), 0x00000000000000000000000000000000008141a1, 0, calldatasize(), 0, 0)
                returndatacopy(0, 0, returndatasize())
                if iszero(ok) { revert(0, returndatasize()) }
                return(0, returndatasize())
            }

            // Whether the configured canary (slot 1, id in slot 2) has been claimed.
            function canaryClaimed() -> claimed {
                let c := sload(1)
                if c {
                    mstore(0, shl(224, 0x8875a4d3)) // canaries(uint256)
                    mstore(4, sload(2))
                    if iszero(staticcall(gas(), c, 0, 36, 0, 128)) { revert(0, 0) }
                    claimed := mload(96) // (uint8 suite, address poster, bytes32 secretHash, bool claimed)
                }
            }
        }
    }
}
