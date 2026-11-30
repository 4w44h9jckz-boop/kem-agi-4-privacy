// The pool lines of the differential trace (see spec/lean/Trace.lean): the
// specification's toy suites through pool.mjs's generic code, printed in Lean's
// format. compare.mjs checks them against Lean's output.
import { poolSend, poolReceive, toyA, toyB, toyAB, toyAeadNat, toyAeadInt } from "./pool.mjs";

const NAT_KCS = [0n, 1n, 5n, 200n, 255n, 256n, 1000n];
const NAT_ECS = [0n, 7n, 250n, 300n];
const INT_KCS = [-1000n, -3n, 0n, 4n, 255n];
const INT_ECS = [-300n, -1n, 0n, 9n, 256n];
const AB_NAT = [0n, 5n, 300n];
const AB_INT = [-3n, 0n, 77n];
const OPENINGS = [0n, 42n];

const show = (x) => (Array.isArray(x) ? `(${x[0]}, ${x[1]})` : `${x}`);
const opt = (x) => (x === null ? "none" : `some ${x}`);

async function line(name, K, A, kc, wrongKc, ec, o) {
  const n = await poolSend(K, A, (await K.keygen(kc))[0], ec, o);
  const recv = await poolReceive(K, A, (await K.keygen(kc))[1], n);
  const wrong = await poolReceive(K, A, (await K.keygen(wrongKc))[1], n);
  return `pool ${name} kc=${show(kc)} ec=${show(ec)} o=${o} kemct=${show(n.kemCt)} sealed=${n.sealed} recv=${opt(recv)} wrong=${opt(wrong)}`;
}

export async function poolTrace() {
  const out = [];
  for (const kc of NAT_KCS) for (const ec of NAT_ECS) for (const o of OPENINGS) out.push(await line("a", toyA, toyAeadNat, kc, kc + 1n, ec, o));
  for (const kc of INT_KCS) for (const ec of INT_ECS) for (const o of OPENINGS) out.push(await line("b", toyB, toyAeadInt, kc, kc + 1n, ec, o));
  for (const ka of AB_NAT) for (const kb of AB_INT) for (const o of OPENINGS)
    out.push(await line("ab", toyAB, toyAeadNat, [ka, kb], [ka + 1n, kb + 1n], [7n, 9n], o));
  return out;
}

if (import.meta.url === `file://${process.argv[1]}`) console.log((await poolTrace()).join("\n"));
