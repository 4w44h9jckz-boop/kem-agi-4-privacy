'use strict';
// Starts a local chain for one run and funds a key generated in memory.
//   devnode: chain/devnode.py (EELS, fork bogota), funded with --fund ADDRESS=WEI at start
//   hardhat: the checkout's own `hardhat node` (Hardhat's default hardfork), funded by hardhat_setBalance
//   rpc:     an already running node at RPC_URL, with the funded key in RAILGUN_PK
// The private key is never printed or written.

const net = require('net');
const path = require('path');
const { spawn } = require('child_process');
const { ethers } = require('ethers');
const { CHECKOUT, REPO_ROOT } = require('./env');

const FUND_WEI = 10n ** 24n; // 1e6 ETH

function freePort() {
  return new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.unref();
    srv.on('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const { port } = srv.address();
      srv.close(() => resolve(port));
    });
  });
}

async function rpc(url, method, params = []) {
  const res = await fetch(url, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
  });
  const body = await res.json();
  if (body.error) throw new Error(`${method}: ${JSON.stringify(body.error)}`);
  return body.result;
}

async function waitForRpc(url, child, logTail, timeoutMs = 180000) {
  const start = Date.now();
  for (;;) {
    if (child && child.exitCode !== null) {
      throw new Error(`node exited with ${child.exitCode}:\n${logTail()}`);
    }
    try {
      await rpc(url, 'eth_chainId');
      return;
    } catch {
      if (Date.now() - start > timeoutMs) throw new Error(`node did not answer at ${url}:\n${logTail()}`);
      await new Promise((r) => setTimeout(r, 300));
    }
  }
}

function spawnLogged(cmd, args, opts) {
  // stdout is dropped: `hardhat node` prints its well-known test accounts there.
  const child = spawn(cmd, args, { ...opts, stdio: ['ignore', 'ignore', 'pipe'] });
  const lines = [];
  child.stderr.on('data', (d) => {
    for (const l of d.toString().split('\n')) if (l) lines.push(l);
    if (lines.length > 400) lines.splice(0, lines.length - 400);
  });
  return { child, lines, logTail: () => lines.slice(-40).join('\n') };
}

/**
 * @param {'devnode'|'hardhat'|'rpc'} kind
 * @returns {Promise<{kind, url, provider, signer, info, stop, nodeLog}>}
 */
async function startChain(kind) {
  let signerKey;
  let url;
  let proc = null;
  if (kind === 'rpc') {
    url = process.env.RPC_URL;
    signerKey = process.env.RAILGUN_PK;
    if (!url || !signerKey) throw new Error('--network rpc needs RPC_URL and RAILGUN_PK in the environment');
  } else {
    signerKey = ethers.Wallet.createRandom().privateKey;
    const address = new ethers.Wallet(signerKey).address;
    const port = await freePort();
    url = `http://127.0.0.1:${port}`;
    if (kind === 'devnode') {
      const python = process.env.DEVNODE_PYTHON || '/root/deps/venv/bin/python';
      const devnode = path.join(REPO_ROOT, 'chain', 'devnode.py');
      proc = spawnLogged(python, [devnode, '--port', String(port), '--fund', `${address}=${FUND_WEI}`], {
        cwd: REPO_ROOT,
      });
    } else if (kind === 'hardhat') {
      const hardhatBin = path.join(CHECKOUT, 'node_modules', '.bin', 'hardhat');
      proc = spawnLogged(hardhatBin, ['node', '--hostname', '127.0.0.1', '--port', String(port)], { cwd: CHECKOUT });
    } else {
      throw new Error(`unknown network ${kind}`);
    }
    try {
      await waitForRpc(url, proc.child, proc.logTail);
      if (kind === 'hardhat') {
        await rpc(url, 'hardhat_setBalance', [address, ethers.toQuantity(FUND_WEI)]);
      }
    } catch (err) {
      if (proc.child.exitCode === null) proc.child.kill('SIGKILL');
      throw err;
    }
  }
  const provider = new ethers.JsonRpcProvider(url, undefined, { staticNetwork: true, polling: true, pollingInterval: 200 });
  provider.pollingInterval = 200;
  const signer = new ethers.NonceManager(new ethers.Wallet(signerKey, provider));
  signerKey = undefined;
  const chainId = BigInt(await rpc(url, 'eth_chainId'));
  const clientVersion = await rpc(url, 'web3_clientVersion').catch(() => null);
  const info = {
    kind,
    chainId: chainId.toString(),
    clientVersion,
    hardfork: kind === 'devnode' ? 'bogota (EELS)' : kind === 'hardhat' ? 'osaka (Hardhat 2.28 default)' : 'unknown',
  };
  const stop = async () => {
    provider.destroy();
    if (proc && proc.child.exitCode === null) {
      proc.child.kill('SIGTERM');
      await new Promise((r) => {
        const t = setTimeout(() => {
          proc.child.kill('SIGKILL');
          r();
        }, 5000);
        proc.child.on('exit', () => {
          clearTimeout(t);
          r();
        });
      });
    }
  };
  return { kind, url, provider, signer, info, stop, nodeLog: () => (proc ? proc.lines.slice() : []) };
}

module.exports = { startChain, rpc };
