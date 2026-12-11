import KemCheck.Progs
import CT.Infer

/-!
# Does the trace depend on the recipient's public key?

Every encapsulation policy calls the recipient's public key public, so its theorem allows the
trace to depend on that key. Someone timing the sender's machine could then learn something
about whom the sender is paying. This program asks, for each encapsulation (and for the
decapsulations that read the recipient's own public key), whether the trace would still pass
`check` with that key secret.

The policy is inferred: start from the program's own policy, drop the key, and then drop every
public variable or array that receives data from something no longer public, until nothing
changes. Declassified variables stay public. If `check` accepts the result, the trace depends
on no input at all, apart from declassified values (the program reads no other public input).
If it rejects, the first statement that fails is printed. The inference does not follow the
order of statements, so a rejection can be too strict; each one has to be read.

A program with an entry in `witnesses` is also run on two inputs that differ only in part of
the key, and the two traces are compared; that part does not rely on the inference. For a
program expected to depend on the key, the first observation where they differ is printed; for
one expected not to, the traces must be equal.

This is a compiled check, not a theorem (`KemImpl.RecipientKey` has the theorems). Each target
says whether its trace is expected to be independent of the key: `PASS` when it is and `check`
accepts, `NOTE` when it is expected to depend on the key, `check` rejects and the two runs'
traces differ (the lines say where), `FAIL` otherwise.
-/

open CT CT.Infer

namespace KemCheck.Recipient

def secretOf (p : Policy) (e : Exp) : List Var := (varsE e).filter (!p.pv ·) |>.eraseDups

def names (l : List Var) : String := ", ".intercalate (l.take 4) ++ (if l.length > 4 then ", ..." else "")

/-- The first statement `check` rejects, described. -/
def why (lk : LeakModel) (p : Policy) : Stmt → Option String
  | .skip => none
  | .assign x e =>
    if !expOK lk p e then some s!"variable-time operation on secret data, assigning {x}" else
    if p.pv x && !expPub p e then some s!"public {x} assigned from {names (secretOf p e)}" else none
  | .load x a i =>
    if !(expOK lk p i && expPub p i) then some s!"load from {a} at an index computed from {names (secretOf p i)}"
    else if p.pv x && !p.pa a then some s!"public {x} loaded from secret {a}" else none
  | .store a i e =>
    if !(expOK lk p i && expPub p i) then some s!"store to {a} at an index computed from {names (secretOf p i)}"
    else if !expOK lk p e then some s!"variable-time operation on secret data, storing to {a}"
    else if p.pa a && !expPub p e then some s!"public {a} stored from {names (secretOf p e)}" else none
  | .seq s t => (why lk p s).orElse fun _ => why lk p t
  | .ite c s t =>
    if !(expOK lk p c && expPub p c) then some s!"branch on {names (secretOf p c)}"
    else (why lk p s).orElse fun _ => why lk p t
  | .loop i lo hi b =>
    if !p.pv i then some s!"loop counter {i} depends on secret data"
    else if !(expOK lk p lo && expPub p lo && expOK lk p hi && expPub p hi) then
      some s!"loop bounds of {i} computed from {names (secretOf p lo ++ secretOf p hi)}"
    else why lk p b
  | .whl c _ b =>
    if !(expOK lk p c && expPub p c) then some s!"while test on {names (secretOf p c)}"
    else why lk p b
  | .declassify x e => if !expOK lk p e then some s!"variable-time operation on secret data, declassifying {x}" else none

/-- Programs not in `progs`: FrodoKEM with AES, whose encapsulation and decapsulation expand
`A` with AES under `seedA` from the public key. -/
def extra : List (String × Policy × Stmt) :=
  let fa := KemSpec.Frodo.frodo640 false .aes
  [("FrodoKEM-640-AES encaps", KemImpl.Frodo.encapsPolicy fa, KemImpl.Frodo.encaps fa),
   ("FrodoKEM-640-AES decaps", KemImpl.Frodo.decapsPolicy fa, KemImpl.Frodo.decaps fa)]

/-- Program name, the arrays that hold the recipient's public key, and whether the trace is
expected to be independent of them. -/
def targets : List (String × List Arr × Bool) :=
  [("ML-KEM-768 encaps", ["ek"], true), ("ML-KEM-768 decaps", ["ek"], true),
   ("X-Wing encaps", ["pk"], true),
   ("NTRU-HPS-2048-509 encaps", ["pk"], true), ("sntrup761 encaps", ["pk"], true),
   ("Kopis-768 encaps", ["pk"], true), ("Xiphos-768 encaps", ["pk"], true),
   ("CSIDH-512 action", ["inA"], true),
   ("FrodoKEM-640-SHAKE encaps", ["pk"], true), ("FrodoKEM-640-SHAKE decaps", ["pk", "pkh"], true),
   ("FrodoKEM-640-AES encaps", ["pk"], false), ("FrodoKEM-640-AES decaps", ["pk", "pkh"], false),
   ("HQC-1 encaps", [], true),
   ("Classic-McEliece-348864 encaps", ["pk"], true),
   ("BIKE-L1 encaps", ["pk"], true)]

/-- Bytes from a fixed formula (not random; enough to tell two runs apart). -/
def bytes (seed n : Nat) : Array Word :=
  (Array.range n).map fun i => ((i * 131 + seed * 7919 + i * i * 17) % 256).toUInt64

/-- Inputs for running a program twice with only part of the key changed: the input arrays
and sizes, and the key bytes `[off, off + len)` of `key` that differ between the runs. -/
structure Witness where
  ins : List (Arr × Nat)
  key : Arr
  off : Nat
  len : Nat

/-- The part of the key that differs: ML-KEM's `ρ` (the last 32 bytes of `ek`, bytes
1152–1183 of X-Wing's `pk`), on which SampleNTT's trace depended before it was made constant
time, or FrodoKEM's `seedA`. -/
def witnesses : List (String × Witness) :=
  let mk := KemSpec.MLKEM.mlkem768
  let fa := KemSpec.Frodo.frodo640 false .aes
  [("ML-KEM-768 encaps", ⟨[("ek", mk.ekLen), ("m", 32)], "ek", 384 * mk.k, 32⟩),
   ("ML-KEM-768 decaps", ⟨[("dk", mk.dkLen), ("ek", mk.ekLen), ("ct", mk.ctLen)], "ek", 384 * mk.k, 32⟩),
   ("X-Wing encaps", ⟨[("pk", 1216), ("eseed", 64)], "pk", 1152, 32⟩),
   ("FrodoKEM-640-AES encaps", ⟨[("pk", fa.pkBytes), ("rand", fa.lenSec + fa.lenSalt)], "pk", 0, fa.lenA⟩),
   ("FrodoKEM-640-AES decaps", ⟨[("ct", fa.ctBytes), ("sk_s", fa.lenSec), ("pk", fa.pkBytes),
      ("sk_ST", 2 * fa.n * fa.nbar), ("pkh", fa.lenSec)], "pk", 0, fa.lenA⟩)]

def Witness.inputs (w : Witness) (variant : Nat) : List (Arr × Array Word) :=
  (w.ins.zip (List.range w.ins.length)).map fun ((a, n), j) =>
    let xs := bytes (100 + j) n
    if a != w.key then (a, xs) else
      (a, (List.range w.len).foldl (fun xs k => xs.set! (w.off + k) (bytes (200 + variant) w.len)[k]!) xs)

/-- The index of the first observation where two traces differ, the two observations, and
the (common) observations just before them, most recent last. -/
def firstDiff : List Obs → List Obs → Nat → List Obs → Option (Nat × String × String × List Obs)
  | [], [], _, _ => none
  | x :: xs, y :: ys, i, pre =>
    if x = y then firstDiff xs ys (i + 1) ((pre ++ [x]).drop (pre.length + 1 - 4))
    else some (i, reprStr x, reprStr y, pre)
  | x :: _, [], i, pre => some (i, reprStr x, "end of trace", pre)
  | [], y :: _, i, pre => some (i, "end of trace", reprStr y, pre)

/-- The variables a program declassifies. -/
def declassified : Stmt → List Var
  | .declassify x _ => [x]
  | .seq s t | .ite _ s t => declassified s ++ declassified t
  | .loop _ _ _ b | .whl _ _ b => declassified b
  | _ => []

def main : IO UInt32 := do
  let mut ok := true
  for (name, keys, indep) in targets do
    match (progs ++ extra).find? (·.1 == name) with
    | none => IO.println s!"FAIL {name}: not in progs"; ok := false
    | some (_, pol, s) =>
      let p0 : Policy := ⟨pol.pubVars, pol.pubArrs.filter (!keys.contains ·)⟩
      let p := infer p0 s
      let left := pol.pubArrs.filter (fun a => !keys.contains a && p.pa a)
      let dec := (declassified s).eraseDups
      let decl := if dec.isEmpty then "" else s!"; declassified: {names dec}"
      let pass := check .std p s
      if pass && indep then
        IO.println s!"PASS {name}: with {names keys} secret, check .std accepts (public arrays left: {names left}{decl})"
        match witnesses.find? (·.1 == name) with
        | none => pure ()
        | some (_, w) =>
          let t₁ := (exec .std s (State.ofInputs [] (w.inputs 1))).2
          let t₂ := (exec .std s (State.ofInputs [] (w.inputs 2))).2
          match firstDiff t₁ t₂ 0 [] with
          | none =>
            IO.println s!"PASS {name}: two inputs that differ only in {w.key}[{w.off}..{w.off + w.len}) give the same trace of {t₁.length} observations"
          | some (i, o₁, o₂, _) =>
            IO.println s!"FAIL {name}: two inputs that differ only in {w.key}[{w.off}..{w.off + w.len}) give traces first different at {i}: {o₁} vs {o₂}"
            ok := false
      else if !pass && !indep then
        IO.println s!"NOTE {name}: depends on {names keys}, as expected: {(why .std p s).getD "?"}"
        match witnesses.find? (·.1 == name) with
        | none => pure ()
        | some (_, w) =>
          let t₁ := (exec .std s (State.ofInputs [] (w.inputs 1))).2
          let t₂ := (exec .std s (State.ofInputs [] (w.inputs 2))).2
          match firstDiff t₁ t₂ 0 [] with
          | some (i, o₁, o₂, pre) =>
            IO.println s!"NOTE {name}: two inputs that differ only in {w.key}[{w.off}..{w.off + w.len}) give traces of {t₁.length} and {t₂.length} observations, first different at {i}: {o₁} vs {o₂}, after {", ".intercalate (pre.map reprStr)}"
          | none =>
            IO.println s!"FAIL {name}: two inputs that differ only in {w.key}[{w.off}..{w.off + w.len}) give the same trace"
            ok := false
      else if pass then
        IO.println s!"FAIL {name}: expected to depend on {names keys}, but check .std accepts it with them secret"
        ok := false
      else
        IO.println s!"FAIL {name}: with {names keys} secret, check .std rejects: {(why .std p s).getD "?"}"
        ok := false
      (← IO.getStdout).flush
  return if ok then 0 else 1

end KemCheck.Recipient

def main : IO UInt32 := KemCheck.Recipient.main
