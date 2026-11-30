'use strict';
// The receiver's copy of one commitment tree: depth 16, Poseidon(left, right), zero leaf
// keccak256("Railgun") mod p (the engine's MERKLE_ZERO_VALUE_BIGINT and TREE_DEPTH).

const { engine } = require('./env');

const { poseidon } = engine('utils/poseidon');
const { MERKLE_ZERO_VALUE_BIGINT, TREE_DEPTH } = engine('models/merkletree-types');

class CommitmentTree {
  constructor() {
    this.leaves = [];
    this.zeros = [MERKLE_ZERO_VALUE_BIGINT];
    for (let i = 1; i <= TREE_DEPTH; i += 1) this.zeros.push(poseidon([this.zeros[i - 1], this.zeros[i - 1]]));
  }

  insert(startPosition, hashes) {
    if (startPosition !== this.leaves.length) {
      throw new Error(`leaves out of order: start ${startPosition}, have ${this.leaves.length}`);
    }
    for (const h of hashes) this.leaves.push(BigInt(h));
  }

  levels() {
    const levels = [this.leaves.slice()];
    for (let d = 0; d < TREE_DEPTH; d += 1) {
      const cur = levels[d];
      const next = [];
      for (let i = 0; i < cur.length; i += 2) {
        next.push(poseidon([cur[i], i + 1 < cur.length ? cur[i + 1] : this.zeros[d]]));
      }
      levels.push(next);
    }
    return levels;
  }

  get root() {
    const top = this.levels()[TREE_DEPTH];
    return top.length ? top[0] : this.zeros[TREE_DEPTH];
  }

  proof(position) {
    const levels = this.levels();
    const elements = [];
    let idx = position;
    for (let d = 0; d < TREE_DEPTH; d += 1) {
      const sib = idx ^ 1;
      elements.push(sib < levels[d].length ? levels[d][sib] : this.zeros[d]);
      idx >>= 1;
    }
    return { elements, indices: position, root: levels[TREE_DEPTH][0] };
  }
}

module.exports = { CommitmentTree };
