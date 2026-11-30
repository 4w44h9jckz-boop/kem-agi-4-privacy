// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.23;

interface IERC5564Announcer {
  function announce(uint256 schemeId, address stealthAddress, bytes memory ephemeralPubKey, bytes memory metadata) external;
}

/// @notice Pays a stealth address and announces it in one transaction.
contract StealthPay {
  error TransferFailed();

  function pay(
    IERC5564Announcer announcer,
    uint256 schemeId,
    address payable stealthAddress,
    bytes calldata ephemeralPubKey,
    bytes calldata metadata
  ) external payable {
    (bool ok,) = stealthAddress.call{value: msg.value}("");
    if (!ok) revert TransferFailed();
    announcer.announce(schemeId, stealthAddress, ephemeralPubKey, metadata);
  }
}
