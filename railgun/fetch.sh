#!/usr/bin/env bash
# Fetch Railgun's contracts by commit into a directory OUTSIDE this repository, install the
# dependencies its yarn.lock pins (including the circuit test artifacts and snarkjs) and
# compile it with its own Hardhat config. Railgun's contracts carry `UNLICENSED`: nothing
# fetched here is ever copied into this repository. Idempotent: each step is skipped when
# already done.
#
#   railgun/fetch.sh                      # into /root/deps/railgun-contract
#   RAILGUN_CONTRACT_DIR=/path railgun/fetch.sh
#
# Needs git, Node >= 18 with npm, network access to github.com, registry.npmjs.org,
# ipfs-lb.com (the circuit artifacts tarball, ~1 GB, sha512-pinned in yarn.lock) and
# binaries.soliditylang.org (solc 0.8.17, downloaded by Hardhat).
set -euo pipefail

URL=https://github.com/Railgun-Privacy/contract
COMMIT=36bcf5ed7cf94bfafb6e1a303e1832c769c16780
DIR="${RAILGUN_CONTRACT_DIR:-/root/deps/railgun-contract}"
YARN_VERSION=1.22.22

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
case "$(cd "$(dirname "$DIR")" 2>/dev/null && pwd)/" in
  "$(cd "$here/.." && pwd)/"*) echo "refusing to fetch inside this repository: $DIR" >&2; exit 1 ;;
esac

if [ ! -d "$DIR/.git" ]; then
  mkdir -p "$(dirname "$DIR")"
  git clone --quiet "$URL" "$DIR"
fi
if [ "$(git -C "$DIR" rev-parse HEAD)" != "$COMMIT" ]; then
  git -C "$DIR" fetch --quiet origin "$COMMIT" 2>/dev/null || git -C "$DIR" fetch --quiet origin
  git -C "$DIR" -c advice.detachedHead=false checkout --quiet --detach "$COMMIT"
fi
if [ -n "$(git -C "$DIR" status --porcelain --untracked-files=no)" ]; then
  echo "$DIR has local changes; refusing to use it" >&2
  exit 1
fi
echo "railgun-contract at $(git -C "$DIR" rev-parse HEAD)"

if command -v yarn >/dev/null 2>&1; then YARN=(yarn); else YARN=(npx --yes "yarn@$YARN_VERSION"); fi
stamp="$DIR/node_modules/.kem-agi-installed-$COMMIT"
if [ ! -f "$stamp" ]; then
  # --frozen-lockfile: exact versions and integrity hashes from the commit's yarn.lock.
  (cd "$DIR" && "${YARN[@]}" install --frozen-lockfile --non-interactive)
  touch "$stamp"
fi

wallet_artifact="$DIR/artifacts/contracts/logic/RailgunSmartWallet.sol/RailgunSmartWallet.json"
if [ ! -f "$wallet_artifact" ]; then
  # The checkout's compile task also writes the circomlibjs Poseidon bytecode into the
  # PoseidonT3/PoseidonT4 artifacts, which the deployment uses.
  (cd "$DIR" && npx hardhat compile)
fi
echo "compiled: $wallet_artifact"
