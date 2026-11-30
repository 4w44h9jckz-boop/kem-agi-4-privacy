'use strict';
// Deploys Railgun's contracts from the fetched checkout's build output, as on mainnet:
// the RailgunSmartWallet logic behind a PausableUpgradableProxy owned by a ProxyAdmin,
// Poseidon libraries linked in, and the verifying keys set for the circuits used.
// Nothing here contains Railgun code: the ABI and bytecode are read from the checkout.

const { ethers } = require('ethers');
const { contractArtifact } = require('./env');

const SNARK_SCALAR_FIELD = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;

function linkBytecode(artifact, libraries) {
  let hex = artifact.bytecode.slice(2);
  for (const [file, libs] of Object.entries(artifact.linkReferences || {})) {
    for (const [name, refs] of Object.entries(libs)) {
      const address = libraries[`${file}:${name}`];
      if (!address) throw new Error(`no address for library ${file}:${name}`);
      for (const { start, length } of refs) {
        hex = hex.slice(0, start * 2) + address.slice(2).toLowerCase() + hex.slice((start + length) * 2);
      }
    }
  }
  if (hex.includes('__$')) throw new Error(`unlinked library left in ${artifact.contractName}`);
  return `0x${hex}`;
}

/** Formats a snarkjs verifying key the way the Verifier contract stores it. */
function solidityVKey(vkey, artifactsIPFSHash = '') {
  const g2 = (p) => ({ x: [BigInt(p[0][1]), BigInt(p[0][0])], y: [BigInt(p[1][1]), BigInt(p[1][0])] });
  return {
    artifactsIPFSHash,
    alpha1: { x: BigInt(vkey.vk_alpha_1[0]), y: BigInt(vkey.vk_alpha_1[1]) },
    beta2: g2(vkey.vk_beta_2),
    gamma2: g2(vkey.vk_gamma_2),
    delta2: g2(vkey.vk_delta_2),
    ic: vkey.IC.map((p) => ({ x: BigInt(p[0]), y: BigInt(p[1]) })),
  };
}

async function deployArtifact(signer, artifact, args = [], libraries = {}) {
  const factory = new ethers.ContractFactory(artifact.abi, linkBytecode(artifact, libraries), signer);
  const contract = await factory.deploy(...args);
  const receipt = await contract.deploymentTransaction().wait();
  return { contract, receipt };
}

/**
 * @param signer ethers signer (deployer, also owner and token holder)
 * @param circuits list of {nullifiers, commitments, vkey} to load
 */
async function deployRailgun(signer, circuits, { shieldFeeBP = 25n, unshieldFeeBP = 25n } = {}) {
  const gas = {};
  const note = (k, r) => {
    gas[k] = Number(r.gasUsed);
  };
  const owner = await signer.getAddress();
  const treasury = ethers.Wallet.createRandom().address;

  const t3 = await deployArtifact(signer, contractArtifact('contracts/logic/Poseidon.sol', 'PoseidonT3'));
  note('PoseidonT3', t3.receipt);
  const t4 = await deployArtifact(signer, contractArtifact('contracts/logic/Poseidon.sol', 'PoseidonT4'));
  note('PoseidonT4', t4.receipt);

  const walletArtifact = contractArtifact('contracts/logic/RailgunSmartWallet.sol', 'RailgunSmartWallet');
  const impl = await deployArtifact(signer, walletArtifact, [], {
    'contracts/logic/Poseidon.sol:PoseidonT3': await t3.contract.getAddress(),
    'contracts/logic/Poseidon.sol:PoseidonT4': await t4.contract.getAddress(),
  });
  note('RailgunSmartWallet', impl.receipt);

  const admin = await deployArtifact(signer, contractArtifact('contracts/proxy/ProxyAdmin.sol', 'ProxyAdmin'), [owner]);
  note('ProxyAdmin', admin.receipt);
  const proxy = await deployArtifact(
    signer,
    contractArtifact('contracts/proxy/Proxy.sol', 'PausableUpgradableProxy'),
    [await admin.contract.getAddress()],
  );
  note('PausableUpgradableProxy', proxy.receipt);
  const proxyAddress = await proxy.contract.getAddress();
  note('ProxyAdmin.upgrade', await (await admin.contract.upgrade(proxyAddress, await impl.contract.getAddress())).wait());
  note('ProxyAdmin.unpause', await (await admin.contract.unpause(proxyAddress)).wait());

  const railgun = new ethers.Contract(proxyAddress, walletArtifact.abi, signer);
  note(
    'initializeRailgunLogic',
    await (await railgun.initializeRailgunLogic(treasury, shieldFeeBP, unshieldFeeBP, 0n, owner)).wait(),
  );
  for (const c of circuits) {
    const r = await (await railgun.setVerificationKey(c.nullifiers, c.commitments, solidityVKey(c.vkey))).wait();
    note(`setVerificationKey(${c.nullifiers},${c.commitments})`, r);
  }

  const tokenArtifact = contractArtifact('contracts/teststubs/TokenStubs.sol', 'TestERC20');
  const token = await deployArtifact(signer, tokenArtifact);
  note('TestERC20', token.receipt);
  note('TestERC20.mint', await (await token.contract.mint(owner, 10n ** 30n)).wait());
  note('TestERC20.approve', await (await token.contract.approve(proxyAddress, ethers.MaxUint256)).wait());

  return {
    railgun,
    token: token.contract,
    addresses: {
      railgunProxy: proxyAddress,
      railgunLogic: await impl.contract.getAddress(),
      proxyAdmin: await admin.contract.getAddress(),
      poseidonT3: await t3.contract.getAddress(),
      poseidonT4: await t4.contract.getAddress(),
      token: await token.contract.getAddress(),
      treasury,
    },
    runtimeCodeBytes: {
      RailgunSmartWallet: (walletArtifact.deployedBytecode.length - 2) / 2,
    },
    gas,
    abi: walletArtifact.abi,
  };
}

module.exports = { deployRailgun, solidityVKey, SNARK_SCALAR_FIELD };
