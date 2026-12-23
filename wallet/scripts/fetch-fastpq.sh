#!/usr/bin/env bash
# Fetches the library of note 000003 of anthropics/crypto-notes (MIT or CC0, its README), the
# directory notes/000003-fast-mlkem-mldsa/code at commit a9d52cd, into $FASTPQ_DIR (default
# /dev/shm/kemagi-ext-fastscan/crypto-notes), outside the repository: an anonymous, shallow,
# sparse clone of that one commit, checked by its full id, with a clean working tree.
# wallet/build.rs builds the static library from it (`cfg(fastpq)`, src/suites/fastpq.rs).
# Nothing of it is copied into this repository. Idempotent.
set -euo pipefail
DIR="${FASTPQ_DIR:-/dev/shm/kemagi-ext-fastscan/crypto-notes}"
REPO=https://github.com/anthropics/crypto-notes
COMMIT=a9d52cd52f439085d5bcb306a8c318cd258878e9
SUB=notes/000003-fast-mlkem-mldsa/code
if [ ! -d "$DIR/.git" ]; then
  mkdir -p "$DIR"
  git -C "$DIR" init -q
  git -C "$DIR" remote add origin "$REPO"
fi
git -C "$DIR" sparse-checkout set --no-cone "/$SUB/"
if [ "$(git -C "$DIR" rev-parse -q --verify HEAD || true)" != "$COMMIT" ]; then
  GIT_TERMINAL_PROMPT=0 git -C "$DIR" -c credential.helper= fetch -q --depth 1 --filter=blob:none origin "$COMMIT"
  git -C "$DIR" checkout -q --force --detach "$COMMIT"
fi
test "$(git -C "$DIR" rev-parse HEAD)" = "$COMMIT" || { echo "$DIR is not at $COMMIT" >&2; exit 1; }
test -z "$(git -C "$DIR" status --porcelain --untracked-files=no)" || { echo "$DIR has changed files" >&2; exit 1; }
test -f "$DIR/$SUB/Makefile" || { echo "$DIR/$SUB/Makefile not found" >&2; exit 1; }
echo "note 000003's library ($COMMIT) at $DIR/$SUB"
