'use strict';
// Railgun's note cryptography and transaction building, from the MIT engine
// (@railgun-community/engine), used as it ships: keys (BIP32 nodes), shield notes,
// TransactNote.encryptV2/decrypt, the V2 Transaction builder, the Prover and the V2
// event formatting. The only code here is glue: a wallet object with the four methods
// the engine's Transaction asks of a wallet, an artifact getter for the checkout's
// circuit artifacts, and a scan loop that mirrors AbstractWallet.createScannedDBCommitments.

const { ethers } = require('ethers');
const { engine, circuitArtifacts, snarkjs } = require('./env');
const { CommitmentTree } = require('./merkle');

const E = require('@railgun-community/engine');

const { ByteUtils, ByteLength, TransactNote, ShieldNote, ShieldNoteERC20, Prover, TXIDVersion, OutputType } = E;
const { getTokenDataERC20 } = E;
const { Mnemonic } = engine('key-derivation/bip39');
const { deriveNodes, WalletNode } = engine('key-derivation/wallet-node');
const { encodeAddress } = engine('key-derivation/bech32');
const { getSharedSymmetricKey, signEDDSA } = engine('utils/keys-utils');
const { poseidon } = engine('utils/poseidon');
const { Transaction } = engine('transaction/transaction');
const { hashBoundParamsV2 } = engine('transaction/bound-params');
const { V2Events } = engine('contracts/railgun-smart-wallet/V2/V2-events');
const { TokenDataGetter } = engine('token/token-data-getter');
const WalletInfo = engine('wallet/wallet-info').default;

const TXID_V2 = TXIDVersion.V2_PoseidonMerkle;
WalletInfo.setWalletSource('kem agi');

/**
 * A Railgun user: keys from a mnemonic generated in memory, or derived from `seed` (hex) and
 * `label` when given (so separate processes of one run rebuild the same user). Never printed.
 */
async function newUser(chain, seed, label) {
  const mnemonic = seed
    ? Mnemonic.fromEntropy(require('crypto').createHash('sha256').update(Buffer.from(seed, 'hex')).update(`railgun user/${label}`).digest().subarray(0, 16).toString('hex'))
    : Mnemonic.generate(128);
  const nodes = deriveNodes(mnemonic, 0);
  const spendingKeyPair = nodes.spending.getSpendingKeyPair();
  const viewingKeyPair = await nodes.viewing.getViewingKeyPair();
  const nullifyingKey = await nodes.viewing.getNullifyingKey();
  const masterPublicKey = WalletNode.getMasterPublicKey(spendingKeyPair.pubkey, nullifyingKey);
  const addressData = { masterPublicKey, viewingPublicKey: viewingKeyPair.pubkey, chain };
  return {
    addressData,
    address: encodeAddress(addressData),
    // The four things the engine's Transaction asks of a wallet:
    getSpendingKeyPair: async () => spendingKeyPair,
    getNullifyingKey: () => nullifyingKey,
    getViewingKeyPair: () => viewingKeyPair,
    addressKeys: addressData,
    viewingKeyPair,
    spendingKeyPair,
    notes: [], // received and spendable: {note, tree, position, hash}
  };
}

/** Shield request built by the engine: random encrypted to the receiver under X25519/Ed25519 ECDH. */
async function shieldRequest(eoaSigner, receiver, tokenAddress, value) {
  // The wallet SDK derives the shield private key from a signature of this fixed message.
  const sig = await eoaSigner.signMessage(ShieldNote.getShieldPrivateKeySignatureMessage());
  const shieldPrivateKey = ethers.getBytes(ethers.keccak256(sig));
  const note = new ShieldNoteERC20(receiver.addressData.masterPublicKey, ByteUtils.randomHex(16), value, tokenAddress);
  return note.serialize(shieldPrivateKey, receiver.addressData.viewingPublicKey);
}

/** Reads Shield and Transact events into the engine's V2 commitment format. */
async function fetchCommitments(railgun, fromBlock = 0) {
  const shieldLogs = await railgun.queryFilter(railgun.filters.Shield(), fromBlock);
  const transactLogs = await railgun.queryFilter(railgun.filters.Transact(), fromBlock);
  const events = [];
  for (const log of shieldLogs) {
    const ev = V2Events.formatShieldEvent(log.args, log.transactionHash, log.blockNumber, log.args.fees, undefined);
    events.push({ ...ev, logIndex: log.index });
  }
  for (const log of transactLogs) {
    const ev = V2Events.formatTransactEvent(log.args, log.transactionHash, log.blockNumber, undefined);
    events.push({ ...ev, logIndex: log.index });
  }
  events.sort((a, b) => a.blockNumber - b.blockNumber || a.logIndex - b.logIndex);
  return events;
}

const tokenDataGetter = new TokenDataGetter(undefined); // ERC20 only: no database needed

/**
 * Trial-decrypts one commitment for a user, as AbstractWallet.createScannedDBCommitments does
 * (receive side only). Returns {note, ms} or {note: undefined, ms}.
 */
async function tryDecrypt(user, chain, commitment) {
  const t0 = process.hrtime.bigint();
  let note;
  const viewingPrivateKey = user.viewingKeyPair.privateKey;
  if (commitment.commitmentType === E.CommitmentType.TransactCommitmentV2) {
    const c = commitment.ciphertext;
    const blindedSenderViewingKey = ByteUtils.hexStringToBytes(c.blindedSenderViewingKey);
    const blindedReceiverViewingKey = ByteUtils.hexStringToBytes(c.blindedReceiverViewingKey);
    const sharedKey = await getSharedSymmetricKey(viewingPrivateKey, blindedSenderViewingKey);
    if (sharedKey) {
      try {
        note = await TransactNote.decrypt(
          TXID_V2, chain, user.addressData, c.ciphertext, sharedKey, c.memo, c.annotationData,
          viewingPrivateKey, blindedReceiverViewingKey, blindedSenderViewingKey,
          false, false, tokenDataGetter, commitment.blockNumber, undefined,
        );
      } catch {
        note = undefined; // not addressed to this user
      }
    }
  } else if (commitment.commitmentType === E.CommitmentType.ShieldCommitment) {
    const sharedKey = await getSharedSymmetricKey(viewingPrivateKey, ByteUtils.hexToBytes(commitment.shieldKey));
    try {
      const random = ShieldNote.decryptRandom(commitment.encryptedBundle, sharedKey);
      note = await TransactNote.deserialize(
        TXID_V2, chain,
        {
          npk: commitment.preImage.npk,
          random,
          tokenHash: E.getTokenDataHash(commitment.preImage.token),
          value: commitment.preImage.value,
          outputType: undefined,
          senderRandom: undefined,
          walletSource: undefined,
          recipientAddress: user.address,
          senderAddress: undefined,
          memoText: undefined,
          shieldFee: commitment.fee,
          blockNumber: commitment.blockNumber,
        },
        viewingPrivateKey, tokenDataGetter,
      );
    } catch {
      note = undefined;
    }
  }
  // A decrypted note must re-hash to the on-chain commitment (as the engine checks).
  if (note && ByteUtils.nToHex(note.hash, ByteLength.UINT_256) !== ByteUtils.formatToByteLength(commitment.hash, ByteLength.UINT_256)) {
    note = undefined;
  }
  const ms = Number(process.hrtime.bigint() - t0) / 1e6;
  return { note, ms };
}

/** Scans events: updates the tree and collects the user's notes. Returns per-commitment timings. */
async function scan(user, chain, events, tree) {
  const trials = [];
  user.notes = [];
  for (const ev of events) {
    if (tree) tree.insert(ev.startPosition, ev.commitments.map((c) => c.hash.startsWith('0x') ? c.hash : `0x${c.hash}`));
    for (const c of ev.commitments) {
      const { note, ms } = await tryDecrypt(user, chain, c);
      trials.push({ type: c.commitmentType, position: c.utxoIndex, found: !!note, ms });
      if (note) user.notes.push({ note, tree: c.utxoTree, position: c.utxoIndex, hash: c.hash });
    }
  }
  return trials;
}

/** Artifact getter over the checkout's circuit artifacts package. */
function artifactGetter() {
  const pkg = circuitArtifacts();
  return {
    getArtifacts: async (publicInputs) => {
      const a = pkg.getArtifact(publicInputs.nullifiers.length, publicInputs.commitmentsOut.length);
      return { wasm: a.wasm, zkey: a.zkey, vkey: a.vkey, dat: undefined };
    },
    assertArtifactExists: () => {},
    getArtifactsPOI: async () => {
      throw new Error('POI circuits are not used here');
    },
  };
}

/** Engine Prover with snarkjs (from the checkout), timing witness+prove and verify separately. */
function makeProver(timings) {
  const { groth16 } = snarkjs();
  const prover = new Prover(artifactGetter());
  prover.setSnarkJSGroth16({
    fullProve: async (...args) => {
      const t0 = process.hrtime.bigint();
      const r = await groth16.fullProve(...args);
      timings.fullProveMs = Number(process.hrtime.bigint() - t0) / 1e6;
      return r;
    },
    verify: async (...args) => {
      const t0 = process.hrtime.bigint();
      const r = await groth16.verify(...args);
      timings.verifyMs = Number(process.hrtime.bigint() - t0) / 1e6;
      return r;
    },
  });
  return prover;
}

/**
 * Builds and proves a private transfer of `value` from `sender`'s first note to `receiver`,
 * with the change back to the sender: the engine's 1x2 V2 transaction.
 */
async function buildTransfer({ chain, sender, receiver, tree, utxo, tokenAddress, value, prover, beforeSign }) {
  const tokenData = getTokenDataERC20(tokenAddress);
  const outputs = [
    TransactNote.createTransfer(receiver.addressData, sender.addressData, value, tokenData, false, OutputType.Transfer, undefined),
    TransactNote.createTransfer(sender.addressData, sender.addressData, utxo.note.value - value, tokenData, false, OutputType.Change, undefined),
  ];
  const adaptID = { contract: ethers.ZeroAddress, parameters: ethers.ZeroHash };
  const transaction = new Transaction(chain, tokenData, utxo.tree, [{ note: utxo.note, tree: utxo.tree, position: utxo.position }], outputs, adaptID);
  const walletShim = {
    ...sender,
    getUTXOMerkletree: () => ({
      getRoot: async () => ByteUtils.nToHex(tree.root, ByteLength.UINT_256),
      getMerkleProof: async (_t, position) => ({
        elements: tree.proof(position).elements.map((e) => ByteUtils.nToHex(e, ByteLength.UINT_256)),
      }),
    }),
  };
  const globalBoundParams = { minGasPrice: 0n, chainID: chain.id.toString(), senderCiphertext: '0x', to: ethers.ZeroAddress, data: '0x' };
  const request = await transaction.generateTransactionRequest(walletShim, TXID_V2, '', globalBoundParams);
  // A hook to change the request before it is signed and proved (railgun/src/pq.js replaces an
  // output's ciphertext and recomputes the bound parameters' hash there).
  if (beforeSign) await beforeSign(request, outputs);
  const { publicInputs } = request;
  const sighash = poseidon([publicInputs.merkleRoot, publicInputs.boundParamsHash, ...publicInputs.nullifiers, ...publicInputs.commitmentsOut]);
  const signature = signEDDSA(sender.spendingKeyPair.privateKey, sighash);
  const unproved = { ...request, signature: [signature.R8[0], signature.R8[1], signature.S] };
  const t0 = process.hrtime.bigint();
  const proved = await transaction.generateProvedTransaction(TXID_V2, prover, unproved, () => {});
  const proveRailgunMs = Number(process.hrtime.bigint() - t0) / 1e6;
  const { txidVersion, ...struct } = proved; // the contract's Transaction struct
  return { struct, request: unproved, outputs, proveRailgunMs };
}

module.exports = {
  E,
  TXID_V2,
  newUser,
  shieldRequest,
  fetchCommitments,
  tryDecrypt,
  scan,
  makeProver,
  buildTransfer,
  hashBoundParamsV2,
  CommitmentTree,
};
