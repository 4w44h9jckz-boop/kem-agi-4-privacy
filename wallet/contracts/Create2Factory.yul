// SPDX-License-Identifier: Apache-2.0
// Create2Factory: deploys its calldata as init code with CREATE2 and salt 0,
// returning the 20-byte address. The devnode puts its runtime code in genesis
// at a fixed address, so a frame account's address is a function of its init
// code alone (and so, for FrameAccount, of its initial signer).
object "Create2Factory" {
    code {
        datacopy(0, dataoffset("runtime"), datasize("runtime"))
        return(0, datasize("runtime"))
    }
    object "runtime" {
        code {
            calldatacopy(0, 0, calldatasize())
            let a := create2(callvalue(), 0, calldatasize(), 0)
            if iszero(a) { revert(0, 0) }
            mstore(0, a)
            return(12, 20)
        }
    }
}
