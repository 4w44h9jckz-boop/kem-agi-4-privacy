/-!
# Classic McEliece: control bits of an in-place Beneš network

[spec] Section 6.2, "Field orderings", and its Figure 1: the functions `permutation` and
`controlbits`, transcribed from the Python of Figure 1. A permutation of `{0, …, 2^m − 1}` is
an array of `Nat`; control bits are an array of `Bool` of length `(2m − 1)·2^(m−1)`.
-/

namespace KemSpec.McEliece

/-- `permutation(c)` of Figure 1: apply the `2m − 1` stages of conditional swaps to the
identity. Stage `i` swaps positions `pos` and `pos + gap`, `gap = 2^min(i, 2m−2−i)`, for each
of the `2^(m−1)` control bits `j` of that stage that is set, `pos = (j mod gap) + 2·gap·⌊j/gap⌋`. -/
def permutation (m : Nat) (c : Array Bool) : Array Nat := Id.run do
  let n := 2 ^ m
  let mut pi := Array.range n
  for i in [0:2 * m - 1] do
    let gap := 2 ^ (min i (2 * m - 2 - i))
    for j in [0:n / 2] do
      if c[i * (n / 2) + j]! then
        let pos := (j % gap) + 2 * gap * (j / gap)
        let a := pi[pos]!
        pi := pi.set! pos pi[pos + gap]!
        pi := pi.set! (pos + gap) a
  return pi

/-- `composeinv(c, pi)` of Figure 1, `[y for x, y in sorted(zip(pi, c))]`. Every call below
passes a permutation `pi`, so the sorted pairs are `(k, c[x])` with `pi[x] = k` for
`k = 0, 1, …`: entry `pi[x]` of the result is `c[x]`. -/
def composeinv (c : Array Nat) (pi : Array Nat) : Array Nat := Id.run do
  let mut r := Array.replicate pi.size 0
  for x in [0:pi.size] do
    r := r.set! pi[x]! c[x]!
  return r

/-- `controlbits(pi)` of Figure 1, for a permutation `pi` of `{0, …, 2^m − 1}`. -/
def controlbits : Nat → Array Nat → Array Bool
  | 0, _ => #[]
  | 1, pi => #[pi[0]! == 1]
  | m + 2, pi =>
    let mm := m + 2
    let n := 2 ^ mm
    let p := (Array.range n).map fun x => pi[x ^^^ 1]!
    let q := (Array.range n).map fun x => pi[x]! ^^^ 1
    let piinv := composeinv (Array.range n) pi
    let (p, q) := (composeinv p q, composeinv q p)
    let c := (Array.range n).map fun x => min x p[x]!
    let (p, q) := (composeinv p q, composeinv q p)
    let (c, _, _) := (List.range (mm - 2)).foldl (fun (c, p, q) _ =>
      -- one iteration of `for i in range(1, m-1)`
      let cp := composeinv c q
      let p' := composeinv p q
      let q' := composeinv q p
      ((Array.range n).map fun x => min c[x]! cp[x]!, p', q')) (c, p, q)
    let f := (Array.range (n / 2)).map fun j => c[2 * j]! % 2
    let F := (Array.range n).map fun x => x ^^^ f[x / 2]!
    let Fpi := composeinv F piinv
    let l := (Array.range (n / 2)).map fun k => Fpi[2 * k]! % 2
    let L := (Array.range n).map fun y => y ^^^ l[y / 2]!
    let M := composeinv Fpi L
    let sub := fun (e : Nat) => (Array.range (n / 2)).map fun j => M[2 * j + e]! / 2
    let z0 := controlbits (m + 1) (sub 0)
    let z1 := controlbits (m + 1) (sub 1)
    -- z = [s for s0s1 in zip(*subz) for s in s0s1]
    let z := (Array.range (2 * z0.size)).map fun i => if i % 2 = 0 then z0[i / 2]! else z1[i / 2]!
    f.map (· == 1) ++ z ++ l.map (· == 1)

end KemSpec.McEliece
