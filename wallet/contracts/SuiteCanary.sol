// SPDX-License-Identifier: Apache-2.0
pragma solidity ^0.8.23;

/// @notice Canaries for KEM suites. A canary is a challenge ciphertext under a suite,
/// to a public key whose secret key is meant to be destroyed, with the hash of the
/// shared secret it encapsulates. Revealing a preimage of that hash shows the suite
/// can be broken (or that whoever posted it kept the secret), so wallets that
/// watch the poster's canaries put the suite on their deny lists.
/// @dev Anyone may post; a wallet trusts the canaries of posters it chooses.
contract SuiteCanary {
  struct Canary {
    uint8 suite;
    address poster;
    bytes32 secretHash;
    bool claimed;
  }

  Canary[] public canaries;

  event CanaryPosted(
    uint256 indexed id, uint8 indexed suite, address indexed poster, bytes32 secretHash, bytes publicKey, bytes ciphertext
  );
  event CanaryClaimed(uint256 indexed id, uint8 indexed suite, address indexed poster, address claimant, bytes secret);

  error AlreadyClaimed();
  error WrongSecret();

  function post(uint8 suite, bytes calldata publicKey, bytes calldata ciphertext, bytes32 secretHash)
    external
    returns (uint256 id)
  {
    id = canaries.length;
    canaries.push(Canary(suite, msg.sender, secretHash, false));
    emit CanaryPosted(id, suite, msg.sender, secretHash, publicKey, ciphertext);
  }

  function claim(uint256 id, bytes calldata secret) external {
    Canary storage c = canaries[id];
    if (c.claimed) revert AlreadyClaimed();
    if (keccak256(secret) != c.secretHash) revert WrongSecret();
    c.claimed = true;
    emit CanaryClaimed(id, c.suite, c.poster, msg.sender, secret);
  }

  function count() external view returns (uint256) {
    return canaries.length;
  }
}
