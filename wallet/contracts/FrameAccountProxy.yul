// SPDX-License-Identifier: Apache-2.0
// FrameAccountProxy: the init code each frame account is deployed with. It
// stores the initial signer (the last 32 bytes of the init code) in slot 0 and
// installs a 56-byte runtime that delegates every call to the shared
// FrameAccount implementation the devnode puts in genesis at 0x...8141a0.
// Keeping the per-account code small keeps a deploy frame under EIP-8141's
// public-mempool state-gas cap for the validation prefix (MAX_VERIFY_STATE_GAS).
object "FrameAccountProxy" {
    code {
        codecopy(0, sub(codesize(), 32), 32)
        sstore(0, mload(0))
        datacopy(0, dataoffset("runtime"), datasize("runtime"))
        return(0, datasize("runtime"))
    }
    object "runtime" {
        code {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), 0x00000000000000000000000000000000008141a0, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            if iszero(ok) { revert(0, returndatasize()) }
            return(0, returndatasize())
        }
    }
}
