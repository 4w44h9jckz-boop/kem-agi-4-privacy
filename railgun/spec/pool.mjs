// The pool shape of spec/lean/PQSAP.lean (section 7), generic in the KEM and the
// AEAD, as the Railgun demonstration uses it. A KEM is
//   { keygen(coins) -> [pk, sk], encaps(pk, coins) -> [ss, ct], decaps(sk, ct) -> ss }
// and an AEAD is { enc(key, pt) -> ct, dec(key, ct) -> pt | null } (null is `none`).
// The Railgun receiver is `poolReceive` with the hybrid of Railgun's key agreement
// and a post-quantum KEM; the toy instances below are the specification's.

/** `poolSend`: the KEM ciphertext and the opening sealed under the shared secret. */
export async function poolSend(K, A, pk, coins, opening) {
  const [ss, ct] = await K.encaps(pk, coins);
  return { kemCt: ct, sealed: await A.enc(ss, opening) };
}

/** `poolReceive`: decapsulate, then open. */
export async function poolReceive(K, A, sk, note) {
  return A.dec(await K.decaps(sk, note.kemCt), note.sealed);
}

/** `hybrid`: both KEMs, a combiner over both secrets and both ciphertexts. */
export function hybrid(K1, K2, comb) {
  return {
    keygen: async ([c1, c2]) => {
      const [pk1, sk1] = await K1.keygen(c1);
      const [pk2, sk2] = await K2.keygen(c2);
      return [[pk1, pk2], [sk1, sk2]];
    },
    encaps: async ([pk1, pk2], [c1, c2]) => {
      const [ss1, ct1] = await K1.encaps(pk1, c1);
      const [ss2, ct2] = await K2.encaps(pk2, c2);
      return [await comb(ss1, ss2, ct1, ct2), [ct1, ct2]];
    },
    decaps: async ([sk1, sk2], [ct1, ct2]) => comb(await K1.decaps(sk1, ct1), await K2.decaps(sk2, ct2), ct1, ct2),
  };
}

// ---- The specification's toy instances (insecure by design), on BigInt.
const natSub = (a, b) => (a >= b ? a - b : 0n); // Lean's truncated Nat subtraction
const natAbs = (x) => (x < 0n ? -x : x);

export const toyA = { keygen: (c) => [c, c], encaps: (pk, e) => [e, e + pk], decaps: (sk, ct) => natSub(ct, sk) };
export const toyB = { keygen: (c) => [c, c], encaps: (pk, e) => [e, e - pk], decaps: (sk, ct) => ct + sk };
export const toyAB = hybrid(toyA, toyB, (a, b) => a + natAbs(b));
export const toyAeadNat = { enc: (k, m) => m + k, dec: (k, c) => (k <= c ? c - k : null) };
export const toyAeadInt = { enc: (k, m) => m + k, dec: (k, c) => c - k };
