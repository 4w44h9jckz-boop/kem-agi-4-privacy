'use strict';
// Paths to what fetch.sh puts outside this repository, and loaders for it.
// Railgun's contracts carry UNLICENSED: nothing from the checkout is copied
// here. This file only reads the checkout's own build output at runtime.

const fs = require('fs');
const path = require('path');
const { execFileSync } = require('child_process');

const RAILGUN_CONTRACT_URL = 'https://github.com/Railgun-Privacy/contract';
const RAILGUN_CONTRACT_COMMIT = '36bcf5ed7cf94bfafb6e1a303e1832c769c16780';
const CHECKOUT = process.env.RAILGUN_CONTRACT_DIR || '/root/deps/railgun-contract';
const REPO_ROOT = path.resolve(__dirname, '..', '..');
const ENGINE_DIST = path.dirname(require.resolve('@railgun-community/engine'));

function git(dir, ...args) {
  return execFileSync('git', ['-C', dir, ...args], { encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'] }).trim();
}

/** Refuses to run on anything but a clean checkout at the pinned commit. */
function checkCheckout() {
  if (!fs.existsSync(path.join(CHECKOUT, '.git'))) {
    throw new Error(`No checkout at ${CHECKOUT}: run railgun/fetch.sh first`);
  }
  const head = git(CHECKOUT, 'rev-parse', 'HEAD');
  if (head !== RAILGUN_CONTRACT_COMMIT) {
    throw new Error(`Checkout at ${head}, expected ${RAILGUN_CONTRACT_COMMIT}: run railgun/fetch.sh`);
  }
  const dirty = git(CHECKOUT, 'status', '--porcelain', '--untracked-files=no');
  if (dirty) throw new Error(`Checkout has local changes:\n${dirty}`);
  return head;
}

/** A Hardhat build artifact (abi, bytecode, linkReferences) from the checkout. */
function contractArtifact(sourceFile, name) {
  const p = path.join(CHECKOUT, 'artifacts', sourceFile, `${name}.json`);
  if (!fs.existsSync(p)) throw new Error(`Missing ${p}: run railgun/fetch.sh (it compiles)`);
  return JSON.parse(fs.readFileSync(p, 'utf8'));
}

/** The circuit artifacts package the checkout's own tests use (installed by its yarn.lock). */
function circuitArtifacts() {
  return require(path.join(CHECKOUT, 'node_modules', 'railgun-circuit-test-artifacts'));
}

/** snarkjs as pinned by the checkout's yarn.lock (loaded from there, not a dependency of ours). */
function snarkjs() {
  return require(path.join(CHECKOUT, 'node_modules', 'snarkjs'));
}

function packageVersion(dir) {
  return JSON.parse(fs.readFileSync(path.join(dir, 'package.json'), 'utf8')).version;
}

/** A module of the MIT engine that its package exports map does not expose. */
function engine(rel) {
  return require(path.join(ENGINE_DIST, rel));
}

function versions() {
  const nm = path.join(CHECKOUT, 'node_modules');
  let repoCommit = null;
  let uncommittedChangesInRailgunOrChain = null;
  try {
    repoCommit = git(REPO_ROOT, 'rev-parse', 'HEAD');
    uncommittedChangesInRailgunOrChain = git(REPO_ROOT, 'status', '--porcelain', '--', 'railgun', 'chain') !== '';
  } catch {
    /* not a git checkout */
  }
  return {
    repoCommit,
    uncommittedChangesInRailgunOrChain,
    railgunContract: { url: RAILGUN_CONTRACT_URL, commit: RAILGUN_CONTRACT_COMMIT, dir: '<railgun-contract-dir>' },
    node: process.version,
    engine: packageVersion(path.join(ENGINE_DIST, '..')),
    ethers: require('ethers').version,
    snarkjs: packageVersion(path.join(nm, 'snarkjs')),
    circuitArtifacts: packageVersion(path.join(nm, 'railgun-circuit-test-artifacts')),
    hardhat: packageVersion(path.join(nm, 'hardhat')),
    solc: '0.8.17 (optimizer 200 runs, from the checkout hardhat.config.ts)',
  };
}

module.exports = {
  RAILGUN_CONTRACT_URL,
  RAILGUN_CONTRACT_COMMIT,
  CHECKOUT,
  REPO_ROOT,
  ENGINE_DIST,
  checkCheckout,
  contractArtifact,
  circuitArtifacts,
  snarkjs,
  engine,
  versions,
};
