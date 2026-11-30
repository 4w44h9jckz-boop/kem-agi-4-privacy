#!/usr/bin/env bash
# Install the Ethereum execution specs (EELS) at the pinned commit into a
# virtual environment outside the repository, for chain/devnode.py,
# chain/frametool.py and chain/test_devnode.py. Idempotent: a venv that
# already holds EELS at this commit is left as it is.
#
#   chain/setup.sh            CPython 3.12 venv at /root/deps/venv
#   chain/setup.sh --pypy     PyPy 3.11 venv at /root/deps/venv-pypy (about 10x
#                             faster on EVM-heavy transactions)
#
# Override the location with DEVNODE_VENV=/path, the interpreter with
# DEVNODE_PYTHON=3.13 (any version uv accepts; EELS needs >= 3.11).
# Needs uv (https://docs.astral.sh/uv/), network access to PyPI and to
# github.com (git clone of the pinned commit; uv downloads PyPy builds from
# downloads.python.org).
set -euo pipefail

EELS_REPO="https://github.com/ethereum/execution-specs"
EELS_COMMIT="21f50fe041fa33442998c977469505ce35aad77c"   # branch devnets/frames/1

if [[ "${1:-}" == "--pypy" ]]; then
  PYTHON="${DEVNODE_PYTHON:-pypy3.11}"
  VENV="${DEVNODE_VENV:-/root/deps/venv-pypy}"
  uv python install "$PYTHON"
elif [[ -n "${1:-}" ]]; then
  echo "usage: $0 [--pypy]" >&2
  exit 2
else
  PYTHON="${DEVNODE_PYTHON:-3.12}"
  VENV="${DEVNODE_VENV:-/root/deps/venv}"
fi

installed_commit() {
  "$VENV/bin/python" - <<'EOF' 2>/dev/null || true
import json, importlib.metadata as m
d = json.loads(m.distribution("ethereum-execution").read_text("direct_url.json") or "{}")
print(d.get("vcs_info", {}).get("commit_id", ""))
EOF
}

if [[ -x "$VENV/bin/python" && "$(installed_commit)" == "$EELS_COMMIT" ]]; then
  echo "EELS $EELS_COMMIT already installed in $VENV"
else
  if [[ ! -x "$VENV/bin/python" ]]; then
    uv venv --python "$PYTHON" "$VENV"
  fi
  VIRTUAL_ENV="$VENV" uv pip install --reinstall-package ethereum-execution \
    "ethereum-execution @ git+${EELS_REPO}@${EELS_COMMIT}"
fi

"$VENV/bin/python" -c "import ethereum.forks.bogota.fork, ethereum.forks.bogota.transactions.frame_transaction; print('bogota fork importable')"
test "$(installed_commit)" == "$EELS_COMMIT"
echo "OK: $VENV/bin/python has EELS at $EELS_COMMIT"
echo "start the node:  $VENV/bin/python chain/devnode.py --port 8545 --fund <address>=<wei>"
echo "run the test:    $VENV/bin/python chain/test_devnode.py"
