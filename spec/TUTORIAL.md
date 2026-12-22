# The Lean specification: a tutorial

## TLDR;

In this tutorial we walk through `spec/lean` and `spec/vcvio` for a reader who knows some
programming and what a key encapsulation mechanism (KEM) is, but has not used Lean, a language
whose type checker also checks proofs. We introduce each Lean idea where the files first use it,
and end with commands, exercises and the security proofs. Reading takes about two hours.

We TL;DR:
- read a KEM, a stealth-address protocol (SAP) written once for any KEM, and their correctness
  proofs in `PQSAP.lean` (section 2)
- read the ERC's lists in `Lists.lean`: the meta-address, the sender's choice, the scanner, the
  pause rule and the spending schemes (section 3)
- check the measured swap (section 4) and what the proofs trust (section 5)
- state the ERC's security requirements as games in VCVio (section 6), and list what is proved,
  assumed and stated (section 7)
- run the commands and the exercises (section 8, and exercise 4 in section 10.10), with a syntax
  reference in section 9
- walk through the hybrid IND-CCA proofs and X-Wing's two sides with a random oracle (sections 10
  to 13)

Note that the tutorial does not cover `spec/kem`, a separate package with its own `README.md` and
`REVIEW.md`, which holds the KEM specifications, the constant-time programs, and the proofs that
the ML-KEM and X-Wing programs compute their specifications on every input where each matrix entry
samples within 1,029 SHAKE128 blocks (`mlkem_refines` and `xwing_refines` in
`spec/kem/KemImpl/Correct/Main.lean`). `spec/vcvio` imports it by path, and `Privacy/Link.lean`,
`Privacy/LinkMLKEM.lean` and `Privacy/LinkXWing.lean` use those two theorems to carry the privacy
bounds from the specifications to the programs (section 7).

## 0. The map

| File | What it holds | Built on |
|---|---|---|
| `spec/lean/PQSAP.lean` | the KEM interface, a stealth-address protocol (SAP) written once for any KEM, hybrids, suite agility, toy suites, a pool-shaped receiver | core Lean only |
| `spec/lean/Lists.lean` | the ERC's lists: meta-address, sender's choice, scanner, pause rule, spending schemes | `PQSAP.lean` |
| `spec/lean/Swap.lean` | the check of a measured swap (commit `75ec0de`) | both |
| `spec/lean/Trace.lean` | a fixed trace that the Rust crate in `wallet/` must reproduce | `PQSAP.lean` |
| `spec/lean/Axioms.lean`, `spec/check_spec.py` | which axioms each theorem rests on; a script that runs everything | |
| `spec/vcvio/Privacy/Suite.lean` | a core KEM as a probabilistic KEM in VCVio; the security model `SecModel`; the ERC's suite type `ERCSuite` | VCVio, Mathlib |
| `spec/vcvio/Privacy/XWing.lean` | X25519 as a Diffie-Hellman KEM; the random-oracle hybrid and the same hybrid with a function combiner; ML-KEM-1024 as a suite | |
| `spec/vcvio/Privacy/HybridINDCCA.lean` | a hybrid in X-Wing's shape, and its IND-CCA from its first half's, proved | |
| `spec/vcvio/Privacy/HybridINDCCASecond.lean` | its IND-CCA from its second half's and the first half's C2PRI, proved | |
| `spec/vcvio/Privacy/XWingROM.lean` | X-Wing's X25519 side with a random oracle: IND-CCA from strong Diffie-Hellman and the first half's C2PRI, and the guessing term at most `q / \|F\|`, proved | |
| `spec/vcvio/Privacy/XWingMLKEM.lean` | X-Wing's ML-KEM side with a random oracle: IND-CCA from the first half's IND-CCA alone, and the guessing term at most `q / \|SS\|`, proved | |
| `spec/vcvio/Privacy/XWingSuite.lean` | X-Wing as a suite in the random oracle model, its IND-CCA field proved from either half and its ANO-CCA field from `XWingANO.lean` | |
| `spec/vcvio/Privacy/XWingErr.lean` | a core KEM's correctness error `KEM.corrErr`; the hybrid's IND-CCA from its first half's with a random oracle, for any second KEM and a first KEM with a correctness error, which enters once, proved | |
| `spec/vcvio/Privacy/XWingANOErr.lean` | the hybrid's ANO-CCA with a random oracle, for a second KEM whose ciphertext does not depend on the public key (`KEM.CtIndep`) and a first KEM with a correctness error, proved | |
| `spec/vcvio/Privacy/SuiteErr.lean` | `ERCSuiteErr`, the suite type with a bound on the correctness error in place of perfect correctness; ML-KEM-1024 and X-Wing's suite on it, for any such second KEM, proved | |
| `spec/vcvio/Privacy/SeedPRG.lean` | key generation from a seed expanded by a pseudorandom generator, as X-Wing expands its 32-byte seed with SHAKE256: the IND-CCA and ANO-CCA hops to uniform coins, for any KEM and for the hybrid, proved | |
| `spec/vcvio/Privacy/HybridANOCCA.lean` | key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, for any KEM and for the hybrid, proved | |
| `spec/vcvio/Privacy/AnoROM.lean` | the same split for any KEM that queries a random oracle, proved | |
| `spec/vcvio/Privacy/XWingANO.lean` | X-Wing's ANO-CCA in the random oracle model, from its IND-CCA and its first half's anonymity, proved | |
| `spec/vcvio/Privacy/XWingPCA.lean` | the same from its IND-CCA, its first half's anonymity with a plaintext-checking oracle and a decapsulation-collision term, proved | |
| `spec/vcvio/Privacy/MLKEMCollision.lean` | that collision term for ML-KEM, on VCVio's model of FIPS 203's internal algorithms, from the collision resistance of ML-KEM's shared-secret derivation, proved | |
| `spec/vcvio/Privacy/OpenAno.lean` | a KEM's anonymity with the challenge also decapsulated under both keys, from its IND-CCA, ANO-CCA and rejection pseudorandomness, proved; X-Wing's ANO-CCA with that bound in place | |
| `spec/vcvio/Privacy/Unlinkability.lean` | SAP receiver unlinkability for one payment, proved for a suite's KEM in the standard model | |
| `spec/vcvio/Privacy/UnlinkabilityROM.lean` | the same for a KEM that queries a random oracle, and for X-Wing's suite, proved | |
| `spec/vcvio/Privacy/UnlinkabilityMulti.lean` | unlinkability for `n` payments to one of two receivers, by a hybrid over the payments, at `n` times the one-payment bound, in both models, proved | |
| `spec/vcvio/Privacy/UnlinkabilityScan.lean` | unlinkability for one payment against an adversary that may also query either receiver's scan, proved for a suite's KEM in the standard model | |
| `spec/vcvio/Privacy/UnlinkabilityScanROM.lean` | the same for a KEM that queries a random oracle, and for X-Wing's suite, proved | |
| `spec/vcvio/Privacy/UnlinkabilityErr.lean` | unlinkability for one payment and for `n` payments under an `ERCSuiteErr`, standard model, proved; the correctness error does not enter the bound | |
| `spec/vcvio/Privacy/UnlinkabilityScanErr.lean` | unlinkability for one payment with a scan oracle under an `ERCSuiteErr`, standard model, proved | |
| `spec/vcvio/Privacy/UnlinkabilitySpec.lean` | unlinkability for one payment, for `n` payments and with a scan oracle for the suites of `SpecSuites.lean`: X-Wing's specification in the random oracle model, and ML-KEM-1024's specification and programs in the standard model, proved | |
| `spec/vcvio/Privacy/UnlinkabilityChannel.lean` | unlinkability for `n` payments on a pairwise channel whose key is established, from a PRF and `TweakHides`, with no KEM term, standard model, proved | |
| `spec/vcvio/Privacy/UnlinkabilityChannelOpen.lean` | unlinkability for an opening payment and the `n` payments on the channel whose key it derives, from the suite's KEM's IND-CCA and ANO-CCA, a PRF and `TweakHides`, standard model, proved | |
| `spec/vcvio/Privacy/SaltedFO.lean` | salted FrodoKEM's transform in the random oracle model; its key-revealing ANO-CCA from its IND-CCA and ciphertext-only anonymity, proved | |
| `spec/vcvio/Privacy/FOTools.lean` | tools for those proofs: swapping independent draws, simulating one stateful handler by another, and a potential bound on a bad state | |
| `spec/vcvio/Privacy/SaltedFOSim.lean`, `spec/vcvio/Privacy/SaltedFODecaps.lean` | salted FrodoKEM's decapsulation answered from the random oracle's table without the secret key, classical random oracle model, proved | |
| `spec/vcvio/Privacy/SaltedFOCCA.lean` | salted FrodoKEM's IND-CCA from its encryption's IND-CPA, correctness error and spread, classical random oracle model, proved | |
| `spec/vcvio/Privacy/SaltedFOANO.lean` | salted FrodoKEM's ciphertext-only and key-revealing anonymity from its encryption's pseudorandom ciphertexts, IND-CPA, correctness error and spread, classical random oracle model, proved | |
| `spec/vcvio/Privacy/FrodoPKE.lean` | FrodoPKE over `ZMod q`, with `A` uniform and the errors the image of uniform 16-bit strings under a sampler; the decision-LWE game; the spread of encryption, at most `chiMax ^ (mbar * n)`, proved | |
| `spec/vcvio/Privacy/FrodoLWE.lean` | FrodoPKE's IND-CPA and pseudorandom ciphertexts from decision LWE, and salted FrodoKEM's IND-CCA and ANO-CCA from decision LWE and the correctness error, classical random oracle model, proved | |
| `spec/vcvio/Privacy/Link.lean` | two KEMs that agree on all but a set of key-generation coins: IND-CCA, ANO-CCA and correctness error within that set's probability (twice and four times it for the advantages), proved; the core KEM of a byte-level KEM of `spec/kem`, and the bounds for a program that refines its specification | `spec/kem`, by path |
| `spec/vcvio/Privacy/LinkMLKEM.lean` | ML-KEM-512, -768 and -1024: FIPS 203's internal algorithms and `spec/kem`'s programs as core KEMs, the programs within `2`, `4` and `1` times `mlkemEpsDom p` of the specification for IND-CCA, ANO-CCA and the correctness error, from `mlkem_refines`, proved | |
| `spec/vcvio/Privacy/LinkXWing.lean` | the same for X-Wing from `xwing_refines` (`xwingEpsDom`), and X-Wing's specification as the hybrid `hybridFn` over ML-KEM-768, X25519 on byte strings and SHA3-256, proved | |
| `spec/vcvio/Privacy/SpecSuites.lean` | the ERC's suites on the specifications and the programs as `ERCSuiteErr`s: X-Wing's specification with key generation from its seed, ML-KEM-1024's specification and programs, X25519 on byte strings as a second half, and the hybrid on ML-KEM-768's programs, proved | |
| `spec/vcvio/Privacy/Toy.lean`, `spec/vcvio/SwapERC.lean` | toy suites of the ERC's type, and a measured swap into them (commit `346722b`) | |

Everything in `spec/lean` is proved, for functional correctness only. The VCVio layer proves:
- a hybrid in X-Wing's shape IND-CCA from its first half (section 10) and from its second half
  given the first half's ciphertext second-preimage resistance (section 11), in the standard model
- X-Wing IND-CCA from X25519's strong Diffie-Hellman (section 12) or from ML-KEM-768 alone
  (section 13), with its combiner a classical random oracle
- key-revealing ANO-CCA from IND-CCA and ciphertext-only anonymity, and X-Wing's ANO-CCA in the
  random oracle model (section 6.7)
- receiver unlinkability for a suite in the standard model (section 6.8)

Section 7 lists what else it proves: X-Wing's route through ML-KEM-768 for any second KEM and a
first KEM with a correctness error, and key generation from a seed (`XWingErr.lean`,
`XWingANOErr.lean`, `SuiteErr.lean`, `SeedPRG.lean`); the privacy bounds carried from
`spec/kem`'s specifications to its programs within a term `eps_dom` cited from FIPS 203, and the
suites on those specifications and programs (`Link*.lean`, `SpecSuites.lean`); unlinkability with
a scan oracle, under a correctness error, for those suites and on a pairwise channel, also with
the channel key derived from an opening payment; and salted
FrodoKEM's IND-CCA and ANO-CCA from decision LWE (`FrodoPKE.lean`, `FrodoLWE.lean`).

It cites published proofs for the rest. It bounds ML-KEM-768's anonymity with the challenge also
decapsulated under both keys by its IND-CCA, its ANO-CCA and its rejection pseudorandomness, the
last assumed (`Privacy/OpenAno.lean`), bounds ML-KEM's decapsulation collisions by the collision
resistance of its shared-secret derivation (`Privacy/MLKEMCollision.lean`), and proves
unlinkability for X-Wing's suite in the random oracle model (`Privacy/UnlinkabilityROM.lean`). It
does not prove the hybrid's ciphertext-only anonymity in the standard model, and the quantum random
oracle model is not modeled. Section 7 has the table.

## 1. Getting set up

We first install elan, Lean's toolchain manager. It fetches the version that each package's
`lean-toolchain` names, `leanprover/lean4:v4.36.0`, the first time we run `lake`, Lean's build
tool. If `lake` is not on the `PATH`, we use its full path, e.g. `/root/.elan/bin/lake`.

```bash
cd spec/lean
lake build
lake env lean Axioms.lean
```

`lake build` compiles `PQSAP.lean` and `Lists.lean` and prints every `#eval` result
(`info: PQSAP.lean:270:0: true`). `lake env lean <file>` runs one file with the package in scope,
which is how `Axioms.lean`, `Swap.lean` and `Trace.lean` run. To experiment, we open the folder in
VS Code with the Lean 4 extension, where the side panel shows the goal at the cursor, or run a
scratch file that starts with `import PQSAP` and `open PQSAP` the same way. In it, `#check e`
prints the type of `e`, `#print d` the definition `d`, and `#eval e` runs `e`.

## 2. Part one: a KEM and a stealth-address protocol (`PQSAP.lean`)

### 2.1 Reading a Lean file

`/- ... -/` is a comment, `--` a line comment, `/-- ... -/` a docstring and `/-! ... -/` a section
heading. `namespace PQSAP` prefixes every name, so `scan_correct` is `PQSAP.scan_correct`, and
`open PQSAP` allows the short names. `PQSAP.lean` uses ASCII syntax (`->`, `forall`, `Prod A B`),
the other files Unicode (`→`, `∀`, `A × B`); section 9 has a table.

### 2.2 A KEM is a `structure`

```lean
/-- A KEM with explicit randomness, so every algorithm is a function. -/
structure KEM where
  PK : Type
  SK : Type
  CT : Type
  SS : Type
  Coins : Type
  keygen : Coins -> Prod PK SK
  encaps : PK -> Coins -> Prod SS CT
  decaps : SK -> CT -> SS
```

A `structure` is a record with named fields. Types are values here: `PK : Type` is filled in by
each KEM, `Nat` for a toy or a group for X25519. A field's type can mention earlier fields, so for
`K : KEM`, `K.keygen` has type `K.Coins -> Prod K.PK K.SK`. `Prod PK SK`, also `PK × SK`, is a
pair: `(a, b)` builds one and `.1`, `.2` take it apart. Note that `encaps` returns the secret
first.

A Lean function gives the same output for the same input, so a randomized algorithm is a function
of its coins, and part three samples them uniformly. `decaps` never fails in this model.

### 2.3 Correctness is a `Prop`

```lean
/-- Perfect correctness: decapsulating an honest encapsulation under an honest
key pair returns the encapsulated shared secret. -/
@[reducible] def KEM.Correct (K : KEM) : Prop :=
  forall (kc ec : K.Coins),
    K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
      = (K.encaps (K.keygen kc).1 ec).1
```

`Prop` is the type of statements. `K.Correct` (dot notation, since the name starts with `KEM.`) says
that for all coins, decapsulating an honest ciphertext under an honest key gives the encapsulated
secret. Defining it only names the statement, and a proof is a separate object. It ranges over
infinitely many coins, so no test covers it and it has to be proved. `@[reducible]` lets Lean unfold
the definition when it needs to. The toys below carry it too, which is how Lean sees that
`toyA.Coins` is `Nat` and accepts `5` as coins; under a plain `def`, `#eval` fails with "failed to
synthesize instance of type class `OfNat ... 5`".

Perfect correctness is the KEM's only property in parts one and two. Note that ML-KEM has a small
decryption-failure probability, as the file's header notes.

### 2.4 Laws inside structures, and type classes

The spend scheme, ERC-5564's scheme 1 (`P_stealth = P_spend + s_h * G`):

```lean
structure SpendScheme where
  Pub : Type
  Priv : Type
  Tweak : Type
  pub : Priv -> Pub
  tweakPub : Pub -> Tweak -> Pub
  tweakPriv : Priv -> Tweak -> Priv
  homomorphic : forall (k : Priv) (t : Tweak), pub (tweakPriv k t) = tweakPub (pub k) t
  decEq : DecidableEq Pub

attribute [instance] SpendScheme.decEq
```

`homomorphic` has a `Prop` as its type, so its value is a proof, i.e. a `SpendScheme` cannot be
built without proving the law, and theorems use it by name (`S.homomorphic`). `decEq` decides
equality of public keys, and `attribute [instance]` registers it as a type class instance, so Lean
uses it whenever code compares two `S.Pub` values.

### 2.5 The protocol, once for any KEM: `section`, `variable`, and `Bool`

```lean
section SAP

variable (K : KEM) (S : SpendScheme) (D : Derive K.SS S.Tweak)
```

`variable` declares names that the declarations up to `end SAP` may use; Lean adds the ones each
uses as its first arguments. `D` holds the two derivations from `K`'s shared secret, the tweak and
the 1-byte view tag. Round brackets make these explicit arguments:

```text
#check @send
send : (K : KEM) → (S : SpendScheme) → Derive K.SS S.Tweak → MetaAddress K S → K.Coins → Announcement K S
```

```lean
/-- Sender: encapsulate to the viewing key, tweak the spending key. -/
def send (m : MetaAddress K S) (c : K.Coins) : Announcement K S :=
  { ct := (K.encaps m.view c).2
    tag := D.tag (K.encaps m.view c).1
    stealth := S.tweakPub m.spend (D.tweak (K.encaps m.view c).1) }
```

`{ field := value, ... }` builds a structure value. Lean functions are pure, so the three uses of
`K.encaps m.view c` are one value.

```lean
/-- Scanner: decapsulate, check the view tag, then the stealth address. -/
def scan (vsk : K.SK) (spendPub : S.Pub) (a : Announcement K S) : Bool :=
  D.tag (K.decaps vsk a.ct) == a.tag
    && decide (S.tweakPub spendPub (D.tweak (K.decaps vsk a.ct)) = a.stealth)
```

A `Bool` is computed by running code; a `Prop` is established by proof. `decide (x = y)` turns the
`Prop` `x = y` into a `Bool` with `S.decEq`. Thus code returns `Bool`, and a theorem about code
says something like `scan ... = true`.

### 2.6 The first theorem

```lean
/-- Correctness of scanning, from the KEM's correctness alone. -/
theorem scan_correct (hK : K.Correct) (kc ec : K.Coins) (ssk : S.Priv) :
    scan K S D (K.keygen kc).2 (S.pub ssk) (send K S D (metaOf K S kc ssk) ec) = true := by
  have h := hK kc ec
  simp [scan, send, metaOf, h]
```

We read the arguments as "for every": for every KEM `K`, spend scheme `S` and derivation `D`, if `K`
is correct (`hK`), then for all coins and spending keys, scanning an honest announcement with the
honest viewing key returns `true`. A hypothesis is an argument whose type is a `Prop`, and a proof
of a `forall` is a function, so `hK kc ec` proves the equation for those coins.

`by` starts tactic mode, commands that build the proof. `have` adds a fact to the context. `simp`
unfolds the listed definitions, rewrites with `h` and applies Lean's simplification lemmas, until
both checks compare a value with itself and the goal is `true = true`. `spend_correct`, below it,
adds `S.homomorphic` to the `simp` list.

### 2.7 What "the kernel checks it" means

Tactics produce a proof term, an expression whose type is the statement, and a small separate
program, the kernel, type-checks it from scratch. Tactics such as `simp` are large and untrusted,
and a wrong term would be rejected. We trust the kernel, the axioms a proof uses (section 5), and
that the definitions say what the ERC means, which no checker can tell us.

### 2.8 Hybrids, and `intro`

```lean
@[reducible] def hybrid (K1 K2 : KEM) (Out : Type)
    (comb : K1.SS -> K2.SS -> K1.CT -> K2.CT -> Out) : KEM where
  PK := Prod K1.PK K2.PK
  SK := Prod K1.SK K2.SK
  CT := Prod K1.CT K2.CT
  SS := Out
  Coins := Prod K1.Coins K2.Coins
  keygen c := (((K1.keygen c.1).1, (K2.keygen c.2).1), ((K1.keygen c.1).2, (K2.keygen c.2).2))
  encaps pk c :=
    (comb (K1.encaps pk.1 c.1).1 (K2.encaps pk.2 c.2).1 (K1.encaps pk.1 c.1).2 (K2.encaps pk.2 c.2).2,
     ((K1.encaps pk.1 c.1).2, (K2.encaps pk.2 c.2).2))
  decaps sk ct := comb (K1.decaps sk.1 ct.1) (K2.decaps sk.2 ct.2) ct.1 ct.2
```

Keys, ciphertexts and coins are pairs, one half per KEM, and the secret is `comb` of both secrets
and both ciphertexts. Note that X-Wing's combiner also binds the X25519 public key, which this
`hybrid` omits.

```lean
theorem hybrid_correct (K1 K2 : KEM) (Out : Type)
    (comb : K1.SS -> K2.SS -> K1.CT -> K2.CT -> Out)
    (h1 : K1.Correct) (h2 : K2.Correct) : (hybrid K1 K2 Out comb).Correct := by
  intro kc ec
  simp only [hybrid, h1 kc.1 ec.1, h2 kc.2 ec.2]
```

The goal unfolds to `forall kc ec, ...`, and `intro kc ec` takes arbitrary coins into the context.
`simp only [...]` uses only the listed facts: it unfolds `hybrid` and rewrites each half with its
correctness. Thus a hybrid is correct whenever both halves are, for any combiner. Its security is
left to part three.

### 2.9 Agility: types that depend on values, and implicit arguments

```lean
structure Agile (Suite : Type) (S : SpendScheme) where
  kem : Suite -> KEM
  derive : (s : Suite) -> Derive (kem s).SS S.Tweak
```

`(s : Suite) -> Derive (kem s).SS S.Tweak` is a dependent function type: the result's type depends
on the argument. A ciphertext's type depends on its suite, so one suite's ciphertext cannot be
passed to another's decapsulation. On bytes, binding `suite_id` in the KDF plays that role.

```lean
structure Envelope {Suite : Type} {S : SpendScheme} (A : Agile Suite S) where
  suite : Suite
  body : Announcement (A.kem suite) S
```

Curly braces mark implicit arguments, which Lean infers, so we write `Envelope A`, and
`#check @Envelope` shows them all.

```lean
theorem agile_scan_correct {Suite : Type} {S : SpendScheme} (A : Agile Suite S)
    (s : Suite) (hs : (A.kem s).Correct) (kc ec : (A.kem s).Coins) (ssk : S.Priv) :
    scan (A.kem s) S (A.derive s) ((A.kem s).keygen kc).2 (S.pub ssk)
      (agileSend A s (metaOf (A.kem s) S kc ssk) ec).body = true :=
  scan_correct (A.kem s) S (A.derive s) hs kc ec ssk
```

This proof is a term, `scan_correct` applied like a function, so the SAP's proof is reused for
every suite whose KEM is correct.

### 2.10 Toy KEMs, `exact`, and definitional unfolding

The toys are insecure on purpose (public key equals secret key), so the generic code can run.

```lean
/-- Toy KEM A, over `Nat` (insecure: pk = sk). -/
@[reducible] def toyA : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e + pk)
  decaps sk ct := ct - sk

theorem toyA_correct : toyA.Correct := by
  intro kc ec
  exact Nat.add_sub_cancel ec kc
```

After `intro kc ec` the goal is

```text
kc ec : toyA.Coins
⊢ toyA.decaps (toyA.keygen kc).snd (toyA.encaps (toyA.keygen kc).fst ec).snd = (toyA.encaps (toyA.keygen kc).fst ec).fst
```

which unfolds to `ec + kc - kc = ec`. `exact e` closes a goal with a term whose type matches it up
to unfolding, here the library's `Nat.add_sub_cancel : ∀ (n m : Nat), n + m - m = n`. `show`
restates the goal in a form Lean must accept as the same:

```lean
example : toyA.Correct := by
  intro kc ec
  show ec + kc - kc = ec
  exact Nat.add_sub_cancel ec kc
```

`Nat` subtraction stops at zero, and division by zero gives zero. The third toy avoids the second:

```lean
/-- Toy KEM C, over `Nat`, by multiplication (insecure: pk = sk). -/
@[reducible] def toyC : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e * (pk + 1))
  decaps sk ct := ct / (sk + 1)

theorem toyC_correct : toyC.Correct := by
  intro kc ec
  exact Nat.mul_div_cancel ec (Nat.succ_pos kc)
```

`Nat.succ_pos kc` proves `0 < kc + 1`, the positive divisor `Nat.mul_div_cancel` needs; exercise 1
removes the `+ 1`. `toyB` is the same idea over `Int`. The hybrid toy reuses `hybrid_correct`, with
`_` for an argument Lean fills in:

```lean
theorem toyAB_correct : toyAB.Correct :=
  hybrid_correct toyA toyB Nat _ toyA_correct toyB_correct
```

### 2.11 Suites as an `inductive` type; pattern matching

```lean
inductive Suite where
  | a | b | ab
  | c
  deriving DecidableEq, Repr
```

`inductive` declares a type by its constructors, here an enumeration; `.a` means `Suite.a` where
the type is known, and `deriving` generates an equality test and a printer.

```lean
@[reducible] def suites : Agile Suite toySpend where
  kem
    | .a => toyA
    | .b => toyB
    | .ab => toyAB
    | .c => toyC
  derive
    | .a => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }
    | .b => { tweak := fun (ss : Int) => ss.natAbs, tag := fun (ss : Int) => ss.natAbs.toUInt8 }
    | .ab => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }
    | .c => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }

theorem suites_correct : forall s : Suite, (suites.kem s).Correct
  | .a => toyA_correct
  | .b => toyB_correct
  | .ab => toyAB_correct
  | .c => toyC_correct
```

The fields and `suites_correct` are defined by pattern matching, one case per constructor, and
Lean rejects a missing case. An `example` is an unnamed declaration that Lean checks and discards.
This one shows the SAP theorem for every suite, with no per-suite proof:

```lean
example (s : Suite) (kc ec : (suites.kem s).Coins) (ssk : Nat) :=
  agile_scan_correct suites s (suites_correct s) kc ec ssk
```

### 2.12 Running the model: `#eval` and the differential trace

```lean
-- Executable checks once compiled (expected: true, true, true).
#eval scan toyA toySpend (suites.derive .a) (toyA.keygen 5).2 (toySpend.pub 11)
  (send toyA toySpend (suites.derive .a) (metaOf toyA toySpend 5 11) 7)
```

`#eval` lines are tests: each runs the code on one input, outside the kernel. `spec/lean/Trace.lean`
prints 364 lines such as

```text
sap a kc=0 ec=0 ssk=11 ct=0 tag=0 stealth=11 scan=true key=11 wrong=true
```

`wallet/src/toy.rs` ports the toys to Rust and runs them through the crate's generic SAP and pool
code. `wallet/tests/differential.rs` compares the lines with Lean's recorded output
(`wallet/tests/fixtures/lean_trace.txt`), and `wallet/scripts/differential.py` reruns both. Its
latest record, `bench/results/2026-12-16-differential-trace.json` at `c3eeb13`, has 364 lines
from each and none different. Note that a match shows the crate computes what the specification
computes on those inputs, and proves nothing about the Rust code. The `wrong=` column, a scan with a
wrong key, is `true` on 57 lines because the toys are insecure: with `ec = 0`, the wrong key
`kc + 1` decapsulates toy A's ciphertext `kc` to `kc - (kc + 1) = 0`, the right secret.
Correctness says nothing about wrong keys.

### 2.13 A second protocol shape: `Option` and the pool

Section 7 of the file reuses the KEM for a pool that seals a note's opening, in Railgun's shape:

```lean
structure AEAD (Key : Type) where
  PT : Type
  CT : Type
  enc : Key -> PT -> CT
  dec : Key -> CT -> Option PT
```

`Option PT` is `some m` or `none`; decryption returns `none` on failure, and `AEAD.Correct` says
`A.dec k (A.enc k m) = some m`. In `section Pool`, the AEAD is keyed by the KEM's shared secret:

```lean
def poolReceive (sk : K.SK) (n : NoteCiphertext K A) : Option A.PT :=
  A.dec (K.decaps sk n.kemCt) n.sealed

/-- The receiver opens an honest note, from the KEM's and the AEAD's correctness. -/
theorem pool_receive_correct (hK : K.Correct) (hA : A.Correct) (kc ec : K.Coins)
    (opening : A.PT) :
    poolReceive K A (K.keygen kc).2 (poolSend K A (K.keygen kc).1 ec opening) = some opening := by
  have h := hK kc ec
  simp [poolReceive, poolSend, h, hA]
```

The proof is `scan_correct`'s, with the AEAD's correctness added. The last two `#eval` lines print
`some 42`.

## 3. Part two: the ERC's lists (`Lists.lean`)

`Lists.lean` models the ERC draft's lists (`erc/erc-agile-kem-suites.md`, cited by section in its
comments) on the agile SAP. Its header lists what is modeled and proved. It is still functional
correctness, with no probability.

### 3.1 The data: lists and dependent pairs

```lean
structure Meta {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  spends : List (Prod P.Id S.Pub)
  suites : List (Sigma fun s => (A.kem s).PK)
```

`List T` is an ordered list: `[x, y]`, `x :: l` (prepend), `l1 ++ l2` (append). A meta-address is
two lists in the receiver's order of preference. `Sigma fun s => (A.kem s).PK` is a dependent
pair, a suite with a key of that suite's type, written `⟨.ab, pk⟩`. A sender's policy is data, and
the theorems quantify over all of them, i.e. every deny list:

```lean
structure Sender {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  supports : Suite -> Bool
  deny : List Suite
  keyOk : (s : Suite) -> (A.kem s).PK -> Bool
  supportsSpend : P.Id -> Bool
  denySpend : List P.Id
```

### 3.2 The sender: `find?` and `match`

```lean
variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}
  (A : Agile Suite S) (P : Spending S) {Key : Type} (N : AEAD Key)
  (noteKey : (s : Suite) -> (A.kem s).SS -> Key)
```

Round brackets are explicit, curly implicit, and square ones instance arguments found by type
class search. Here `[DecidableEq Suite]` decides membership in a deny list.

```lean
def Sender.acceptsEntry (w : Sender A P) (e : Sigma fun s => (A.kem s).PK) : Bool :=
  w.supports e.1 && !decide (e.1 ∈ w.deny) && w.keyOk e.1 e.2
```

```lean
/-- Section 5: the first suite entry the sender accepts. -/
def chooseSuite (w : Sender A P) (l : List (Sigma fun s => (A.kem s).PK)) :
    Option (Sigma fun s => (A.kem s).PK) :=
  l.find? (Sender.acceptsEntry A P w)
```

`l.find? p` returns the first `x` with `p x = true`, or `none`:

```lean
#eval [3, 8, 5].find? (fun n => n > 4)   -- some 8
#eval [3, 1, 2].find? (fun n => n > 4)   -- none
```

```lean
def pay (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) : Option (Payment A P N) :=
  match chooseSuite A P w m.suites, chooseSpend A P w m.spends with
  | some e, some sp => some (payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1))
  | _, _ => none
```

`match` matches both choices at once, and `_` anything. If either is `none` there is no payment,
i.e. the ERC's "no fallback". `coins` gives fresh randomness for whichever suite is chosen.
`payUnder` is part one's `send`, the chosen scheme's address and the sealed note.

### 3.3 The scanner

`scanKey` tries one viewing key: decapsulate, check the view tag, then each spending scheme's
address. `scanAll` tries every key held for the payment's suite, and `findSome?` returns the first
`some`:

```lean
def scanAll (r : Receiver A P) (p : Payment A P N) : Option (Found P N) :=
  (r.keys p.suite).findSome? (scanKey A P N noteKey r p)
```

### 3.4 Small proofs: `cases`, `obtain`, `rw`

`pay_eq`: a payment, if made, is `payUnder` of the two choices.

```lean
theorem pay_eq (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) (p : Payment A P N) (h : pay A P N noteKey w m coins note = some p) :
    exists e sp, chooseSuite A P w m.suites = some e /\ chooseSpend A P w m.spends = some sp /\
      p = payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1) := by
  unfold pay at h
  cases he : chooseSuite A P w m.suites with
  | none => simp [he] at h
  | some e =>
    cases hs : chooseSpend A P w m.spends with
    | none => simp [he, hs] at h
    | some sp =>
      simp [he, hs] at h
      exact ⟨e, sp, rfl, rfl, h.symm⟩
```

`exists e sp, X /\ Y /\ Z` reads "there are `e` and `sp` with X, Y and Z". `unfold pay at h`
unfolds `pay` in `h`. `cases he : x with` splits on the `Option`'s constructor, with `he` recording
which holds. In the `none` cases `simp ... at h` turns `none = some p` into `False`, which closes
the goal. `⟨e, sp, rfl, rfl, h.symm⟩` builds the existential and conjunctions at once; `rfl` proves
`a = a`, and `h.symm` flips `h`. `pay_not_denied` uses it:

```lean
  obtain ⟨e, sp, he, hs, rfl⟩ := pay_eq A P N noteKey w m coins note p h
  have h1 := chooseSuite_accepts A P w _ e he
  have h2 := chooseSpend_accepts A P w _ sp hs
  exact ⟨h1.1, h1.2.1, sp, hs, h2⟩
```

`obtain ⟨...⟩ := proof` takes an existential or conjunction apart; the pattern `rfl` substitutes
`p` everywhere. `h1.2.1` is the middle of `X /\ (Y /\ Z)`. `no_payment_if_all_denied` shows `rw`:

```lean
theorem no_payment_if_all_denied (w : Sender A P) (m : Meta A P)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT)
    (h : forall e, e ∈ m.suites -> e.1 ∈ w.deny) :
    pay A P N noteKey w m coins note = none := by
  have hn : chooseSuite A P w m.suites = none := by
    unfold chooseSuite
    rw [List.find?_eq_none]
    intro x hx
    simp [Sender.acceptsEntry, h x hx]
  unfold pay
  simp [hn]
```

`List.find?_eq_none` is `List.find? p l = none ↔ ∀ (x : α), x ∈ l → ¬p x = true`. `rw` rewrites
the goal with it once, so "the search finds nothing" becomes "no element passes", and `simp` uses
`h x hx` (the entry is denied) to finish. `simp` rewrites as far as it can, while `rw` makes the
one rewrite we chose.

### 3.5 The main theorem: `pay_found`, and `refine`

```lean
theorem pay_found (suites : List Suite) (hA : forall s, s ∈ suites -> (A.kem s).Correct)
    (hN : N.Correct) (w : Sender A P) (kc : (s : Suite) -> (A.kem s).Coins)
    (older : (s : Suite) -> List (A.kem s).SK) (spends retired : List (Prod P.Id S.Priv))
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (p : Payment A P N)
    (h : pay A P N noteKey w (listMeta A P suites kc spends) coins note = some p) :
    exists f, scanAll A P N noteKey (listReceiver A P kc older (spends ++ retired)) p = some f /\
      P.addr f.spend (S.pub f.key) = p.stealth /\ f.note = some note := by
```

In words, if every listed suite's KEM and the AEAD are correct, then for any sender, any receiver
whose keys come from `kc` and who also keeps older viewing keys and retired spending keys, and any
payment the sender made to that receiver, the scanner finds some `f`, `f`'s one-time key opens the
address paid, and the note opens to the note sent. The proof first takes the payment apart:

```lean
  obtain ⟨e, sp, he, hsp, rfl⟩ := pay_eq A P N noteKey w _ coins note p h
  have hem := List.mem_of_find?_eq_some he
  have hspm := List.mem_of_find?_eq_some hsp
  simp only [listMeta, List.mem_map] at hem hspm
  obtain ⟨s, hs, rfl⟩ := hem
  obtain ⟨x, hx, rfl⟩ := hspm
  have hK := hA s hs (kc s) (coins s)
```

The chosen entries are members of the meta-address's lists, which are `map`s of the receiver's
suites and spending keys, so they come from some listed suite `s` and some `x` in `spends`; `hK` is
`s`'s correctness. The core step shows that the advertised key's `scanKey` finds a good result:

```lean
    simp only [scanKey, listReceiver, payUnder, send, hK, beq_self_eq_true, ite_true]
    refine findSome_spec _ _ _ ⟨x, List.mem_append_left _ hx, ?_⟩ ?_
    · simp
    · intro y f hy
      split at hy
      · cases hy
        refine ⟨?_, ?_⟩
        · rw [S.homomorphic]
          assumption
        · exact hN _ _
      · cases hy
```

`simp only` rewrites decapsulation with `hK`, so the tag check compares a tag with itself and the
`if` takes its `then` branch. `refine e` is `exact` with holes: each `?_` becomes a goal, here the
two obligations of `findSome_spec`. `·` focuses on one goal. `split at hy` splits on the `if` in
`hy`, and `cases hy` makes `f` the record found or closes the impossible case. `rw [S.homomorphic]`
uses the spend scheme's law, `assumption` finds the goal among the hypotheses, and `hN _ _` is the
AEAD's correctness. The last lines use `findSome_head`: the advertised key is first in the list.

### 3.6 Spending schemes and separation

`ercSpending` models spending schemes `0x01`, the stealth key's own address, and `0x02`, the
account whose initial signer is that address. `Separated` says two schemes never give the same
address. For the ERC's two, given that no key address is an account address:

```lean
  intro i j p q hij
  cases i <;> cases j
  · rfl
  · exact absurd hij (h p q)
  · exact absurd hij.symm (h q p)
  · rfl
```

`t1 <;> t2` runs `t2` on every goal `t1` leaves, so this gives four goals. Equal schemes close by
`rfl`; for different ones `hij` contradicts `h`, and `absurd : a → ¬a → b` concludes.
`pay_found_under_chosen` uses separation to show the scanner reports the scheme the sender chose.

### 3.7 Non-interference and the pause rule

`pay_noninterference`: a payment under the first accepted suite depends only on that suite's entry.
`scan_noninterference`: the scanner's answer depends only on the payment's suite's keys and the
spending keys.

```lean
theorem scan_noninterference (r1 r2 : Receiver A P) (p : Payment A P N)
    (hk : r1.keys p.suite = r2.keys p.suite) (hs : r1.spends = r2.spends) :
    scanAll A P N noteKey r1 p = scanAll A P N noteKey r2 p := by
  have hkey : scanKey A P N noteKey r1 p = scanKey A P N noteKey r2 p := by
    funext vsk
    simp only [scanKey, hs]
  simp only [scanAll, hk, hkey]
```

`funext vsk` proves two functions equal at an arbitrary argument, and `omit ... in` drops a section
variable the theorem does not use. These are the functional halves of the ERC's argument that
adding a suite does not weaken the others. Note that the probabilistic half, a reduction against
one suite that simulates the others, is not stated here.

The pause rule after a signature-break notice:

```lean
def entryToPay (notice authenticated : Bool) (trusted : Option E) (fresh : E) : Option E :=
  if notice && !authenticated then
    (if trusted = some fresh then some fresh else none)
  else some fresh
```

```lean
theorem pause (w : Sender A P) (trusted : Option E) (fresh : E)
    (coins : (s : Suite) -> (A.kem s).Coins) (note : N.PT) (h : Not (trusted = some fresh)) :
    payRegistered A P N noteKey decode w true false trusted fresh coins note = none := by
  simp [payRegistered, entryToPay, h]
```

After a notice with no authenticated change, any entry other than the trusted one gives no
payment, removals and reorderings included.

The registry may instead hold a commitment to the meta-address, delivered off chain (ERC Section
4.1), and `resolve` is the sender's check:

```lean
def resolve : Registered E C -> Option E -> Option E
  | .plain e, _ => some e
  | .commitment c, some d => if commit d = c then some d else none
  | .commitment _, none => none
```

`payCommitted_matches` shows a payment under a commitment comes from a matching meta-address,
`pay_found_committed` that `pay_found` still holds, and `pause_committed` that the pause rule
applies unchanged. `commit` is abstract, so collisions are not modeled. The file ends with
`#eval` checks on toy data.

## 4. The measured swap (`Swap.lean`, commit `75ec0de`)

The claim is that adding a suite is a new KEM, its correctness proof and one case in each table,
and nothing else. Commit `75ec0de` added the fourth toy suite `.c` with 19 lines, all in
`spec/lean/PQSAP.lean`: `toyC`, `toyC_correct`, `| c`, and one case in each of `suites.kem`,
`suites.derive` and `suites_correct` (`git show 75ec0de`). `Lists.lean` did not change: its
statements quantify over any suite type, and its demo receiver answers `[]` for suites it does not
name. `Swap.lean` checks that the list theorems apply to `.c` as they stand:

```lean
/-- The new suite's correctness is the only proof it brings. -/
example : (suites.kem .c).Correct := suites_correct .c

/-- Every payment to a receiver listing `.c` first is found and spendable, and found under
the spending scheme the sender chose: the theorems of Lists.lean, unchanged. -/
example := toy_pay_found [Suite.c, Suite.a]
example := toy_pay_found_under_chosen [Suite.c, Suite.a]
```

`example := toy_pay_found [Suite.c, Suite.a]` checks that the theorem applies to that list.
`lake env lean Swap.lean` prints:

```text
some (PQSAP.Suite.c)
some (PQSAP.Suite.a)
some (PQSAP.SpendId.eoa, 17, some 42)
```

`python3 spec/check_spec.py <lake> --swap 75ec0de` records the diff and checks that it touches only
`PQSAP.lean`, deletes no line, and that `Swap.lean` prints these lines.

## 5. What is trusted: `Axioms.lean` and `check_spec.py`

Lean's three standard axioms, which Mathlib uses, are `propext`, `Classical.choice` and
`Quot.sound`. Any other is a reason to look closer. `Axioms.lean` asks for each theorem:

```lean
#print axioms PQSAP.scan_correct
#print axioms PQSAP.spend_correct
#print axioms PQSAP.hybrid_correct
```

```text
'PQSAP.scan_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PQSAP.ercSpending_separated' does not depend on any axioms
```

A `sorry`, a placeholder that makes Lean accept any statement with a warning, or an `axiom`, a
statement added without proof, would show up here. In a scratch file:

```lean
theorem cheat : toyA.Correct := by
  sorry

axiom everything_is_correct : forall K : KEM, K.Correct

theorem cheat2 : toyA.Correct := everything_is_correct toyA

#print axioms cheat
#print axioms cheat2
```

```text
<position>: warning: declaration uses `sorry`
'cheat' depends on axioms: [sorryAx]
'cheat2' depends on axioms: [everything_is_correct]
```

That axiom is false: section 8 proves `Not toyC'.Correct`, so
`toyC'_not_correct (everything_is_correct toyC')` proves `False`, and from it anything. The
specification has no `sorry` and no `axiom`.

`Axioms.lean` covers the theorems it names. `Checks/Axioms.lean`, which `lake build` builds,
covers every declaration: it goes through each declaration of `PQSAP.lean` and `Lists.lean` and
fails the build if one rests on any other axiom, or if the kernel's checking is turned off
(`debug.skipKernelTC`). `spec/vcvio/PrivacyChecks/Axioms.lean` does the same for the privacy
layer. The package also turns `autoImplicit` off, since with it on, a misspelled name in a
statement becomes a new variable that the statement quantifies over, and raises no error.

`spec/check_spec.py` deletes `spec/lean/.lake/build` so the `#eval` output prints again, runs
`lake build` (with `Checks/Axioms.lean`) and `lake env lean Axioms.lean`, checks that the build
has no warnings, that every `#eval` prints what it should and that every required theorem rests
only on the standard axioms, and writes `bench/results/<date>-lean-spec-check.json`. It cannot
check that the definitions model the ERC, or the modeling choices: perfect correctness, no bytes,
encodings or curves, toy KEMs.

## 6. Part three: probability and security games (`spec/vcvio`)

Security is a property of probabilities: an adversary's chance of winning a game. `spec/vcvio`
states the ERC's security requirements in VCVio, a Lean framework for cryptographic proofs built
on Mathlib. Read `spec/vcvio/README.md` first.

### 6.1 The package

```lean
package pqsapPrivacy where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require VCVio from git
  "https://github.com/Verified-zkEVM/VCV-io" @ "0ac1b41eba007fea9536ebe4818fab228f9b0869"

require pqsap from ".." / "lean"

require kem from ".." / "kem"
```

VCVio is pinned to a commit and pins Mathlib. The core model and `spec/kem` are imported by path,
so `PQSAP.KEM` is part one's type and `Privacy/Link.lean` can use `spec/kem`'s specifications and
refinement theorems. `autoImplicit false` rejects undeclared names. `ℝ≥0∞`, the non-negative reals
with infinity, holds probabilities and advantages, and `•` is scalar multiplication.

### 6.2 Programs that flip coins: `OracleComp`, `ProbComp`, `$ᵗ`

`OracleComp spec α` is a program that returns an `α` and may query the oracles of `spec`: a tree
of queries, with how they are answered left for later. `ProbComp α` has only uniform choice as its
oracle, i.e. it is a randomized program, and `$ᵗ T` samples uniformly from `T`. VCVio's KEM
interface (`VCVio/CryptoFoundations/KeyEncapMech.lean`) returns its outputs inside a monad `m` such
programs form; `K` is the shared-key type:

```lean
structure KEMScheme (m : Type → Type u) [Monad m] (K PK SK C : Type) where
  /-- Sample a public/secret key pair. -/
  keygen : m (PK × SK)
  /-- Encapsulate under a public key, producing a ciphertext and the shared key it carries. -/
  encaps : PK → m (C × K)
  /-- Decapsulate a ciphertext under a secret key, returning `none` on rejection. -/
  decaps : SK → C → m (Option K)
```

`Privacy/Suite.lean` turns a core KEM into one:

```lean
@[reducible] noncomputable def KEM.toScheme (K : KEM) [SampleableType K.Coins] :
    KEMScheme ProbComp K.SS K.PK K.SK K.CT where
  keygen := do
    let c ← $ᵗ K.Coins
    return K.keygen c
  encaps pk := do
    let c ← $ᵗ K.Coins
    return ((K.encaps pk c).2, (K.encaps pk c).1)
  decaps sk ct := return some (K.decaps sk ct)
```

`do` sequences steps, `let c ← $ᵗ K.Coins` draws `c`, and `return` ends. `encaps` swaps the pair to
VCVio's order, and `decaps` wraps its result in `some` since the core KEM never rejects.
`noncomputable` means no executable code is generated, which anything containing a real number
needs.

### 6.3 `evalDist` and perfect correctness

`evalDist` gives the distribution of a program's output. A runtime packages a semantics:
`ProbCompRuntime.probComp` for randomized programs, and `ProbCompRuntime.rom spec` for programs that
also query a random oracle, answered by a lazily sampled table. Correctness is an experiment that
returns `true` with probability 1:

```lean
def correctnessExperiment : m Bool :=
  do
    let (pk, sk) ← kem.keygen
    let (c, k) ← kem.encaps pk
    let k' ← kem.decaps sk c
    return decide (k' = some k)

/-- Perfect correctness of a KEM. -/
def PerfectlyCorrect (runtime : ProbCompRuntime m) : Prop :=
  runtime.evalDist kem.correctnessExperiment {true} = 1
```

```lean
/-- Functional correctness gives VCVio's perfect correctness of the bridged KEM. -/
theorem KEM.toScheme_perfectlyCorrect (K : KEM) [SampleableType K.Coins] [DecidableEq K.SS]
    (h : K.Correct) : K.toScheme.PerfectlyCorrect ProbCompRuntime.probComp := by
  unfold KEMScheme.PerfectlyCorrect
  rw [ProbCompRuntime.probComp_evalDist, K.toScheme_correctnessExperiment h,
    OracleComp.evalDist_map_const]
  simp
```

`KEM.toScheme_correctnessExperiment` shows that with `h` the experiment is
`(fun _ => true) <$> (two uniform draws)`, where `<$>` maps a function over a result; the `rw` line
computes the probability of `{true}`, and `simp` finishes.

### 6.4 Security games and advantages

A security game runs an adversary and returns `true` when it wins. VCVio's IND-CCA game:

```lean
noncomputable def IND_CCA_Game {kem : KEMScheme (OracleComp spec) K PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : kem.IND_CCA_Adversary) : OracleComp spec Bool := do
  let (pk, sk) ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl sk) (adversary.preChallenge pk)
  let b ← runtime.liftProbComp ($ᵗ Bool)
  let (cStar, kReal) ← kem.encaps pk
  let kRand ← runtime.liftProbComp ($ᵗ K)
  let b' ← simulateQ (kem.IND_CCA_postChallengeImpl sk cStar)
    (adversary.postChallenge st cStar (if b then kReal else kRand))
  return (b == b')
```

The game generates keys, runs the adversary's first phase, flips `b`, encapsulates the challenge and
draws a random key. It then runs the second phase on the challenge and the real or random key, and
the adversary wins if `b' = b`. Each phase is an `OracleComp` that may query decapsulation.
`simulateQ impl prog` answers `prog`'s queries with `impl`, here decapsulation under the real key,
refusing the challenge after it is made.

```lean
noncomputable def IND_CCA_Advantage {kem : KEMScheme (OracleComp spec) K PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : kem.IND_CCA_Adversary) : ℝ≥0∞ :=
  (runtime.evalDist (IND_CCA_Game runtime adversary)).boolBias
```

`boolBias` is `|Pr[true] - Pr[false]|`, which for a game that always finishes is
`2 * |Pr[true] - 1/2|` (`boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure`). VCVio's ANO-CCA
game (`VCVio/CryptoFoundations/KeyEncapMech/ANO.lean`) has the same shape for anonymity: two key
pairs, a hidden bit choosing the challenge's public key, decapsulation under either key, and the
adversary given the challenge ciphertext and the encapsulated key (key-revealing).

### 6.5 The suite type: assumptions as hypotheses, reductions by name

The ERC requires each suite's KEM to be IND-CCA and ANO-CCA. `ERCSuite` makes that a type:

```lean
structure ERCSuite where
  kem : KEM
  [coins : SampleableType kem.Coins]
  [keys : SampleableType kem.SS]
  [ctEq : DecidableEq kem.CT]
  /-- Correctness, machine-checked. -/
  correct : kem.Correct
  /-- The model the two games below run in: the standard model, or the random oracle model. -/
  model : SecModel kem
  /-- The IND-CCA assumption: its adversaries and their advantage. -/
  IndAssumption : Type 1
  indAdvantage : IndAssumption → ℝ≥0∞
  /-- The named reduction from an IND-CCA adversary against the suite's KEM. -/
  indReduction : model.scheme.IND_CCA_Adversary → IndAssumption
  indSlack : model.scheme.IND_CCA_Adversary → ℝ≥0∞
  ind_cca : ∀ A, model.scheme.IND_CCA_Advantage model.runtime A
    ≤ indAdvantage (indReduction A) + indSlack A
```

The ANO-CCA fields and the citation strings `indCited` and `anoCited` follow. `correct` is part
one's correctness. `model` says where the games run: on the KEM itself in the standard model, or,
in the random oracle model, on a version whose hash is an oracle query (section 12):

```lean
structure SecModel (K : KEM) [SampleableType K.Coins] where
  ι : Type
  spec : OracleSpec ι
  scheme : KEMScheme (OracleComp spec) K.SS K.PK K.SK K.CT
  runtime : ProbCompRuntime (OracleComp spec)
  real : QueryImpl spec ProbComp
  keygen_real : simulateQ real scheme.keygen = K.toScheme.keygen
  encaps_real : ∀ pk, simulateQ real (scheme.encaps pk) = K.toScheme.encaps pk
  decaps_real : ∀ sk c, simulateQ real (scheme.decaps sk c) = K.toScheme.decaps sk c
```

`real` answers the oracles as the suite does, with the hash function, and the three equations
prove that the scheme so answered is the suite's KEM, so a model cannot pair the suite with a game
about another KEM. `SecModel.standard K` has no oracle but coins, and its equations hold by
`simulateQ_id'`.

`IndAssumption` is the type of the assumption's adversaries, `Type 1` because adversaries contain a
type (`State`). `ind_cca` proves that every IND-CCA adversary's advantage is at most the
assumption's advantage on the named reduction `indReduction A`, plus a slack. The reduction is
named because an adversary type says nothing about running time, so "there is some `B` with
`Adv(A) ≤ Adv(B)`" says little. The assumption is a field instead of an `axiom` because an axiom
is unconditional, and "every adversary has small advantage" is false without resource bounds, so
it would let the logic prove `False` (section 5). As a field it appears in every statement that
relies on it, and `#print axioms` stays clean. The rule in `spec/vcvio/README.md` is that no
assumption is an `axiom` or a `sorry`.

### 6.6 Citing is assuming: `ERCSuite.ofCited`

The real suites' IND-CCA and ANO-CCA are cited. `ofCited` makes the KEM's own security the
assumption:

```lean
noncomputable def ERCSuite.ofCited (K : KEM) [SampleableType K.Coins] [SampleableType K.SS]
    [DecidableEq K.CT] (h : K.Correct) (indCited anoCited : String) : ERCSuite where
  kem := K
  correct := h
  model := SecModel.standard K
  IndAssumption := K.toScheme.IND_CCA_Adversary
  indAdvantage := K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp
  indReduction := id
  indSlack := fun _ => 0
  ind_cca := fun _ => le_of_eq (add_zero _).symm
```

With the identity reduction and zero slack, `ind_cca` says `Adv(A) ≤ Adv(A) + 0`. This proves
nothing about security, on purpose, since every bound built on the suite names the KEM's advantage,
next to a citation Lean does not check. A scratch file run from `spec/vcvio` (`import Privacy`,
`open PQSAP`) confirms the identity:

```lean
example (K : KEM) [SampleableType K.Coins] [SampleableType K.SS] [DecidableEq K.CT]
    (h : K.Correct) (i a : String) (A : K.toScheme.IND_CCA_Adversary) :
    (ERCSuite.ofCited K h i a).indAdvantage ((ERCSuite.ofCited K h i a).indReduction A)
        + (ERCSuite.ofCited K h i a).indSlack A
      = K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A := by
  exact add_zero _
```

Thus the type forces the security terms to be named, and they need not be true, e.g. the insecure
toys of section 6.9 are `ERCSuite`s too. Part two's theorems carry over: `ercAgile F D` turns a
family of `ERCSuite`s into an `Agile` family, and `erc_pay_found` is `pay_found` with each suite's
`correct` field:

```lean
  pay_found (ercAgile F D) P N noteKey suites (fun s _ => (F s).correct) hN w kc older spends
    retired coins note p h
```

`ERCSuite.perfectlyCorrect` gives every suite VCVio's perfect correctness the same way.

### 6.7 X25519 and X-Wing (`XWing.lean`)

X25519 is modeled as a Diffie-Hellman KEM over a group `G` with scalars `F` and generator `g`. The
curve, clamping and encodings are not modeled.

```lean
@[reducible] def dhKEM : KEM where
  PK := G
  SK := F
  CT := G
  SS := G
  Coins := F
  keygen c := (c • g, c)
  encaps pk r := (r • pk, r • g)
  decaps sk ct := sk • ct

theorem dhKEM_correct : (dhKEM F g).Correct := by
  intro kc ec
  show kc • (ec • g) = ec • (kc • g)
  rw [smul_smul, smul_smul, mul_comm]
```

`[Module F G]` lets scalars act on the group. The goal after `show` is the Diffie-Hellman equation,
which `smul_smul` and `mul_comm` prove, with no axioms at all. The next theorem is about
anonymity, with no hardness assumption:

```lean
/-- The DH half's ciphertext is `r • g` for a uniform `r`, whatever the public key. -/
theorem dhKEM_ciphertext_eq (pk : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = (fun r : F => r • g) <$> ($ᵗ F) := by
  simp
```

The ciphertext is computed without `pk`, an equality of programs.
`dhKEM_ano_experiment_ciphertextOnly` lifts it (through `dhKEM_ciphertext_indep`) to VCVio's
ANO-CPA experiment for adversaries that see only the ciphertext, i.e. weak anonymity. The
key-revealing ANO-CCA the ERC requires is not proved for X25519.

`hybridRO` is X-Wing's hybrid with the combiner a random oracle on both secrets and the second
half's ciphertext and public key; `A →ₒ B` is an oracle from `A` to `B`:

```lean
abbrev combinerSpec (K₁ K₂ C₂ PK₂ Key : Type) : OracleSpec (K₁ × K₂ × C₂ × PK₂) :=
  (K₁ × K₂ × C₂ × PK₂) →ₒ Key
```

```lean
  encaps pk := do
    let e₁ ← liftM (A.encaps pk.1)
    let e₂ ← liftM (B.encaps pk.2)
    let k ← (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
      (.inr (e₁.2, e₂.2, e₂.1, pk.2)) : OracleComp _ Key)
    return ((e₁.1, e₂.1), k)
```

`liftM` lifts each half's `ProbComp`, and `query (.inr x)` asks the combiner. The secret key also
stores the second half's public key, which the combiner needs. ML-KEM-1024's suite is cited:

```lean
noncomputable def mlkem1024Suite (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (hM : M.Correct) : ERCSuite :=
  ERCSuite.ofCited M hM mlkemIndCited mlkemAnoCited
```

ML-KEM is a parameter `M : KEM` with its correctness a hypothesis `hM`. X-Wing's suite is built
differently: `hybridFn` is a part-one KEM with the key `H (ss₁, ss₂, c₂, pk₂)` for a function `H`
standing for SHA3-256, `fn_keygen`, `fn_encaps` and `fn_decaps` prove that `hybridRO` answered by
`H` is `hybridFn`, and `xwingSuite` (`XWingSuite.lean`, section 13.5) runs its games in the random
oracle model.

Four hybrid IND-CCA theorems are proved:
- from the first half (section 10) and from the second half with the first half's ciphertext
  second-preimage resistance (section 11), in the standard model
- X-Wing's X25519 side (section 12) and ML-KEM side (section 13), with a random oracle

Sections 12 and 13 fill `xwingSuite`'s IND-CCA field. Section 10 is about `hybridKEM`, whose
combiner is keyed by ML-KEM-768's secret, and section 13 proves its direction for the suite's
combiner.

For anonymity, `Privacy/HybridANOCCA.lean` proves for any KEM that the key-revealing ANO-CCA
advantage is at most the IND-CCA advantages of `redANO true A` and `redANO false A` plus
`wanoAdvantage A`, the same game with a uniform key in place of the encapsulated one
(`ano_of_ind_wano`). For `hybridKEM`, `hybrid_anocca_of_first` bounds both IND-CCA terms by section
10. `AnoROM.lean` proves the same split for a KEM that queries a random oracle
(`AnoROM.ano_of_ind_wanoR`), and `XWingANO.lean` bounds X-Wing's ciphertext-only term:

```
ANO-CCA(A) ≤ IND-CCA(redANOR true A) + openAnoAdvantage (redOpen A) + IND-CCA(redANOR false A)
```

X-Wing's ciphertext is `(c₁, r • g)`, and `r • g` does not depend on the receiver, so `redOpen`
plays the first half's anonymity game. A decapsulation query `(j, (c₁*, c₂))` with the challenge's
`c₁*` needs the first half's decapsulation of `c₁*` under both keys, which VCVio's anonymity game
refuses. Thus the first half's assumption is `openAnoAdvantage`, its anonymity with the challenge
ciphertext also decapsulated under both keys. Note that plain anonymity does not suffice: with a
first half that rejects with one fixed secret, the adversary can tell the keys apart through the
oracle (`XWingANO.lean`'s header).

`XWingPCA.lean` replaces `openAnoAdvantage` by the first half's anonymity with a
plaintext-checking oracle under either key (`pcaAdvantage`, Bao and Pan's wANO-PCA) and a
decapsulation-collision term (`XWingROM.xwing_anocca_pca`). Its reduction `redPCA` links a new
decapsulation query to an earlier one only when they are the same query, so two different queries
with one oracle point get independent answers; such a pair is two first-half ciphertexts that
decapsulate to one secret, and `dcAdvantage (redDC A b)` bounds the chance of one.

`MLKEMCollision.lean` bounds that term for ML-KEM, on VCVio's model of FIPS 203's internal
algorithms (`LatticeCrypto/MLKEM/Internal.lean`) with the hash functions abstract. ML-KEM's
decapsulation returns the first half of `G(m', H(ek))` when re-encryption gives the ciphertext
back and `J(z, c)` otherwise, so it is one fixed function, `keyFn`, of an input that differs for
different ciphertexts under one key (`MLKEMColl.decaps_eq`, `MLKEMColl.kin_inj`). Two ciphertexts
with one secret are then a collision of `keyFn`, or come from two keys that share `H(ek)` or `z`:

```
dcAdvantage B ≤ crAdvantage keyFn (redCR B) + crAdvantage hk redKey + 2 / 2^256
```

(`MLKEMColl.dc_bound`), with `redCR B` and `redKey` named VCVio programs, and
`MLKEMColl.xwing_anocca_mlkem` puts it into `xwing_anocca_pca`. The two routes ask different
things of ML-KEM:
- open anonymity, or its IND-CCA, ANO-CCA and rejection pseudorandomness with perfect correctness
- wANO-PCA and the collision resistance of `keyFn` and `hk`, with no correctness assumption

In the standard model, with a PRF combiner, the hybrid's ciphertext-only anonymity is stated in
`XWing.lean`'s header and has no proof yet.

### 6.8 Unlinkability: the game and the bound

`Unlinkability.lean` proves that a payment does not reveal which of two receivers it is for, with
the derivations a random oracle `deriveSpec`:

```lean
noncomputable def unlinkGame (A : UnlinkAdversary s S Tag) :
    OracleComp (unifSpec + deriveSpec s S Tag) Bool := do
  let kp₀ ← liftM s.kem.toScheme.keygen
  let kp₁ ← liftM s.kem.toScheme.keygen
  let sp₀ ← liftM ($ᵗ S.Priv)
  let sp₁ ← liftM ($ᵗ S.Priv)
  let st ← A.pre (kp₀.1, S.pub sp₀) (kp₁.1, S.pub sp₁)
  let b ← liftM ($ᵗ Bool)
  let e ← liftM (s.kem.toScheme.encaps (if b then kp₁.1 else kp₀.1))
  let d ← (query (spec := unifSpec + deriveSpec s S Tag) (.inr e.2) : OracleComp _ (S.Tweak × Tag))
  let b' ← A.post st e.1 d.2 (S.tweakPub (S.pub (if b then sp₁ else sp₀)) d.1)
  return (b == b')
```

The adversary sees both meta-addresses, then the ciphertext, tag and stealth key for the receiver a
hidden bit picks. It may query the derivation oracle, and has no scanning or decapsulation oracle.
`Privacy/UnlinkabilityScan.lean` adds a scan oracle for one payment (section 7).
The advantage is the game's bias under VCVio's random-oracle runtime:

```lean
noncomputable def unlinkAdvantage (A : UnlinkAdversary s S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (unlinkGame s S Tag A)).boolBias
```

The theorem, for an adversary whose phases make at most `q₁` and `q₂` derivation queries:

```lean
theorem unlinkability [Fintype s.kem.SS] (hT : TweakHides S Tag) (A : UnlinkAdversary s S Tag)
    (q₁ q₂ : ℕ)
    (hpre : ∀ P0 P1, IsQueryBoundP (A.pre P0 P1) (fun t => isDerive t = true) q₁)
    (hpost : ∀ st c tag P, IsQueryBoundP (A.post st c tag P) (fun t => isDerive t = true) q₂) :
    unlinkAdvantage s S Tag A
      ≤ s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag true A)
        + s.kem.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redInd s S Tag false A)
        + 2 * ((q₁ + q₂ : ℕ) * (Fintype.card s.kem.SS : ℝ≥0∞)⁻¹)
        + s.kem.toScheme.ANO_CCA_Advantage ProbCompRuntime.probComp (redAno s S Tag A)
```

For each receiver `b` the proof goes through four experiments:
1. `realExp b` is the game with the receiver fixed
2. `randExp b` reads the derivations at a uniform secret instead of the encapsulated one. The
   distance is the IND-CCA advantage of `redInd b`, which takes receiver `b`'s key as its challenge
   key (`hop_ind`)
3. `idealExp b` makes the derivations fresh. It differs only if the adversary queries the uniform
   secret, at most `(q₁ + q₂) / |SS|` by VCVio's hidden-seed lemma (`hop_hit`)
4. `anoTExp b` builds the stealth key from receiver 0's spending key, the same distribution under
   `TweakHides` (`hop_tweak`), so only the ciphertext depends on `b`, and the distance between the
   receivers is the ANO-CCA advantage of `redAno` (`hop_ano`)

The reductions make no decapsulation query.

`TweakHides` says that with a uniform tweak and tag, the tag and the tweaked key have one
distribution whatever the spending key. `tweakHides_of_transitive` derives it from a bijection of
the tweaks for any two spending keys, which a finite group acting transitively gives: for
secp256k1, `t ↦ t + p - p'`.

On the suite's own terms, `UnlinkabilityBound` holds for every suite built with `ERCSuite.ofCited`
(`unlinkabilityBound_ofCited`), i.e. ML-KEM-1024's and the toys'. The game runs the suite's KEM with
its combiner as a function, so for X-Wing, whose terms are in the random oracle model, the bound
needs the game run beside X-Wing's own oracle. This file does not do that, and
`Privacy/UnlinkabilityROM.lean` does (`UnlinkROM.xwingSuite_unlinkability`, section 7).

### 6.9 The toy family and the ERC-level swap

`Toy.lean` builds toy suites from the Diffie-Hellman KEM over `ZMod p` with generator 1, so the
public key equals the secret key:

```lean
noncomputable def toyERC : ToySuite → ERCSuite
  | .a => ERCSuite.ofCited (dhKEM (ZMod 5) (1 : ZMod 5)) (dhKEM_correct (ZMod 5) 1) toyCited toyCited
  | .b => ERCSuite.ofCited (dhKEM (ZMod 7) (1 : ZMod 7)) (dhKEM_correct (ZMod 7) 1) toyCited toyCited
  | .c => ERCSuite.ofCited (dhKEM (ZMod 11) (1 : ZMod 11)) (dhKEM_correct (ZMod 11) 1) toyCited toyCited
```

`toyCited` says the toys have no IND-CCA or ANO-CCA. Commit `346722b` added `.c` with three lines
in `Toy.lean`, and `SwapERC.lean` checks that the theorems cover it unchanged:

```lean
example := @ERCSuite.perfectlyCorrect (toyERC .c) (inferInstanceAs (DecidableEq (ZMod 11)))
```

`@` makes implicit and instance arguments explicit; `inferInstanceAs` says where to find
`DecidableEq` for `ZMod 11`. `spec/vcvio/Axioms.lean` runs `#print axioms` on the layer, which shows
only the standard axioms, and none for `dhKEM_correct`.

## 7. Status: proved, assumed, stated

The table comes from `spec/vcvio/README.md`, with the Lean names that `spec/check_spec.py`
records. The latest record is `bench/results/2026-12-22-lean-spec-check.json`, at `aabf96e`, with
62 terms: 51 proved, 9 assumed and 2 defined.

| Term | Status | Lean |
|---|---|---|
| A suite's correctness gives VCVio's perfect correctness of its KEM | proved | `KEM.toScheme_correctnessExperiment`, `KEM.toScheme_perfectlyCorrect`, `ERCSuite.perfectlyCorrect` |
| On lists of `ERCSuite`s, every payment under any deny lists is found, under the spending scheme chosen, and its key and note open | proved | `erc_pay_found`, `erc_pay_found_under_chosen`, `toy_erc_*` |
| X25519 (a DH KEM over a module) is correct | proved | `dhKEM_correct` |
| X25519's ciphertext does not depend on the receiver's key; the ciphertext-only ANO-CPA experiment is the same computation for both keys | proved, no hardness assumption | `dhKEM_ciphertext_eq`, `dhKEM_ciphertext_indep`, `dhKEM_ano_experiment_ciphertextOnly` |
| X-Wing is correct if ML-KEM-768 is | proved | `xwingSuite` (by `hybridFn_correct`) |
| ML-KEM's correctness | assumed (a hypothesis); `spec/kem` proves that its ML-KEM programs compute FIPS 203's algorithms, which does not give this perfect correctness | `hM` in `xwingSuite`, `mlkem1024Suite` |
| The correctness errors of ML-KEM-768 and ML-KEM-1024 at most `delta1` and `delta`, and of X25519 on byte strings at most `delta2` | assumed (hypotheses); FIPS 203 (Table 1) lists `2^-164.8` and `2^-174.8`, and that these bound `KEM.corrErr` is not proved; `delta2 = 0` follows from `x25519KEM.Correct` (RFC 7748), which is not proved | `h1` in `xwingSuiteErr` and `xwingSpecSuite`, `h2` in `xwingSpecSuite`, `hdelta` in `mlkem1024SuiteErr`, `mlkem1024SpecSuite` and `mlkem1024ProgSuite` |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | assumed, cited (FIPS 203 and HHK17; ePrint 2022/1696 and the FIPS 203 conditions of CRYPTREC-EX-3502-2025) | `mlkem1024Suite` through `ERCSuite.ofCited` |
| X-Wing's IND-CCA, the suite's field, in the random oracle model, from either half: ML-KEM-768's IND-CCA alone, or X25519's strong Diffie-Hellman with ML-KEM-768's C2PRI | proved; the oracle classical | `xwingSuite`, `xwingSuite_ind_bound`, from `XWingROM.xwing_indcca_of_x25519` and `XWingROM.xwing_indcca_of_mlkem` with `min_add_le_add_max`; the model's equations `fn_keygen`, `fn_encaps`, `fn_decaps` |
| X-Wing's ANO-CCA, the suite's field, in the random oracle model, from X-Wing's IND-CCA and ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys | proved; the oracle classical | `xwingSuite`'s `ano_cca`, from `xwing_ano_cca` and `XWingROM.xwing_anocca` |
| X-Wing's ANO-CCA in the random oracle model from X-Wing's IND-CCA, ML-KEM-768's anonymity with a plaintext-checking oracle and a decapsulation-collision term | proved; the oracle classical; the collision term bounded for ML-KEM in the next row | `XWingROM.xwing_anocca_pca`, from `XWingROM.hop_pca` (`pcaAdvantage`, `dcAdvantage`) |
| ML-KEM's decapsulation-collision term, for FIPS 203's internal algorithms with the primitives abstract, and with it X-Wing's ANO-CCA from X-Wing's IND-CCA and ML-KEM's wANO-PCA | proved, from the collision resistance of ML-KEM's shared-secret derivation `keyFn` and of `H` on honest keys `hk`, both assumed against named programs; ML-KEM's correctness not used | `MLKEMColl.dc_bound`, from `MLKEMColl.decaps_eq`, `MLKEMColl.collides_imp`, `MLKEMColl.dc_le`, `MLKEMColl.key_le`; `MLKEMColl.xwing_anocca_mlkem` |
| ML-KEM-768's anonymity with the challenge ciphertext also decapsulated under both keys | proved from ML-KEM-768's IND-CCA, ANO-CCA and rejection pseudorandomness, for a perfectly correct KEM, standard model | `OpenAno.openAno_le` (`openAnoAdvantage`); with X-Wing's terms, `OpenAno.xwing_anocca_std`, `OpenAno.xwingSuite_ano_bound` |
| ML-KEM-768's rejection pseudorandomness: an encapsulation under one key, decapsulated under another, looks uniform | assumed in Lean; Bao and Pan prove a one-stage variant on paper (WCPR-CCA, their Theorem 6) | `OpenAno.rpAdvantage` |
| A hybrid in X-Wing's shape is IND-CCA if its first half is correct and IND-CCA and the combiner is a PRF keyed by the first half's secret, standard model | proved | `hybrid_indcca_of_first`, from `hop_real`, `hop_prf_real`, `hop_prf_rand`, `hop_rand` |
| The same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and C2PRI, and the combiner keyed by the second half's secret is a PRF, standard model | proved | `hybrid_indcca_of_second`, from `hopSecond_real`, `hopSecond_prf_real`, `prf_false_boolDist_le`, `hopSecond_rand` |
| X-Wing's X25519 side: IND-CCA from X25519's strong Diffie-Hellman and the first half's correctness and C2PRI, the combiner a random oracle, up to a guessing term `preHit` | proved | `XWingROM.xwing_indcca_of_x25519`, from `hop`, `mid_le_flag`, `flag_pre_eq`, `flag_ro_le`, `flag_dec_le` |
| The guessing term is at most `q / \|F\|` for `q` oracle and decapsulation queries before the challenge and a generator of order `\|F\|` | proved | `XWingROM.preHit_le`, from `pre_step`, `pre_keys`, `hit_le`; with the theorem above, `XWingROM.xwing_indcca_of_x25519_bound` |
| X-Wing's ML-KEM side: IND-CCA from the first half's correctness and IND-CCA alone, the combiner a random oracle, up to a guessing term `mlHit` | proved | `XWingROM.xwing_indcca_of_mlkem`, from `hop`, `indccaExp_ml`, `ml_real`, `pr_le_add_boolDist` |
| That guessing term is at most `(q₁ + q₂) / \|SS\|` for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge | proved | `XWingROM.mlHit_le`, from `ml_rand_eq`, `hsGame_bound`, `hs_ideal` and VCVio's `SecretEncoding.prEvent_realImpl_le_add_mul`; with the theorem above, `XWingROM.xwing_indcca_of_mlkem_bound` |
| A core KEM's correctness error: the probability, over uniform coins, that decapsulation of an honest encapsulation does not return its secret; `0` for a correct KEM | defined and proved | `KEM.corrErr`, `KEM.corrErr_eq`, `KEM.corrErr_eq_zero` |
| The hybrid with any second KEM, the combiner a random oracle, is IND-CCA if its first half is, for a first half with correctness error `corrErr`: at most `Adv1(redFirst A) + mlHit A + corrErr` | proved; the oracle classical; `corrErr` enters once, and nothing is assumed of the second KEM | `XWingErr.hyb_indcca_of_first`, `XWingErr.hyb_indcca_of_first_bound`, `XWingErr.xwing_indcca_of_mlkem_err`, from `XWingErr.ml_real_le` |
| The same hybrid's ANO-CCA, for a second KEM whose ciphertext does not depend on the public key (`KEM.CtIndep`): two such IND-CCA terms, each with `corrErr`, and the first half's open anonymity | proved; the oracle classical; false without `CtIndep` | `XWingErr.hyb_anocca`, `XWingErr.hyb_anocca_of_first`, `XWingErr.xwing_anocca_err`, `dhKEM_ctIndep` |
| The suite type with a bound on the correctness error, and X-Wing's suite on it for any such second KEM, with correctness bound `delta1 + delta2` | proved; its IND-CCA field has only the route through the first half | `ERCSuiteErr`, `xwingSuiteErr`, `corrErr_hybridFn_le`, `xwingSuiteErr_ind_bound`, `mlkem1024SuiteErr` |
| Key generation from a uniform seed expanded by a generator: IND-CCA at most that with uniform coins plus twice one generator term, ANO-CCA plus twice two, for any KEM and for the hybrid | proved, in the random oracle model or the standard model; the generator's security (SHAKE256's for X-Wing) assumed | `SeedPRG.seeded_indcca`, `SeedPRG.seeded_anocca`, `SeedPRG.hybSeeded_indcca`, `SeedPRG.hybSeeded_anocca`; the term `SeedPRG.prgAdvantage` |
| For any KEM, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved | `ano_of_ind_wano`, with the reduction `redANO`, from `hopANO_real`, `hopANO_rand` |
| The hybrid's key-revealing ANO-CCA from its first half's IND-CCA, the combiner's PRF assumption and the hybrid's ciphertext-only anonymity | proved | `hybrid_anocca_of_first`, from `ano_of_ind_wano` and `hybrid_indcca_of_first` |
| For any KEM that queries a random oracle, key-revealing ANO-CCA is at most twice IND-CCA plus ciphertext-only anonymity | proved | `AnoROM.ano_of_ind_wanoR`, with the reduction `AnoROM.redANOR` |
| The hybrid's ciphertext-only anonymity from its halves' (Bao and Pan's structure) | proved for X-Wing in the random oracle model, with the first half's anonymity strengthened; in the standard model, stated, not proved | `XWingROM.wano_eq`, `XWingROM.xwing_wano_pca`; `XWing.lean`'s header |
| SAP receiver unlinkability for one payment, the derivations a random oracle | proved for a suite's KEM in the standard model, when the tweak hides the spending key | `unlinkability`, `tweakHides_of_transitive`, `unlinkabilityBound_ofCited`, from `hop_ind`, `hop_hit`, `hop_tweak`, `hop_ano` |
| The same for a KEM in the random oracle model, and for X-Wing's suite with its combiner as the oracle | proved; the oracle classical | `UnlinkROM.unlinkabilityR`, `UnlinkROM.xwing_unlinkability`, `UnlinkROM.xwingSuite_unlinkability`, from `nest_swap`, `hs_leR`, `hop_indR`, `hop_hitR`, `hop_tweakR`, `hop_anoR` |
| Unlinkability for `n` payments to one of two receivers: at most the sum of `n` one-payment advantages, each with `Q + n - 1` derivation queries | proved, in both models | `UnlinkMulti.multi_le_sum`, `UnlinkMulti.multi_unlinkability`, `UnlinkMulti.multi_le_mul`, `UnlinkMulti.multi_unlinkabilityR`, `UnlinkMulti.xwingSuite_multi_unlinkability`, from `oneFixed_red` and `budget_sum` |
| Unlinkability for one payment with a scan oracle for either receiver, scans of the challenge ciphertext refused after the challenge: at most `IND-CCA(redIndS true) + IND-CCA(redIndS false) + 2 (q1 + q2 + qs1 + qs2) / \|SS\| + ANO-CCA(redAnoS)` for `qs1` and `qs2` scan queries | proved for a suite's KEM in the standard model, in the random oracle model, and for X-Wing's suite; one payment, the oracle classical | `UnlinkScan.scan_unlinkability`, `UnlinkScan.scanUnlinkabilityBound_ofCited`, `UnlinkScan.scan_unlinkabilityR`, `UnlinkScan.xwingSuite_scan_unlinkability`, from `hop_indS`, `hop_hitS`, `hop_tweakS`, `hop_anoS` |
| Unlinkability for one payment, for `n` payments and with a scan oracle, for a suite with a correctness error (`ERCSuiteErr`), standard model | proved; the correctness error does not enter the bounds | `UnlinkErr.unlinkability`, `UnlinkErr.multi_unlinkability`, `UnlinkErr.scan_unlinkability` |
| The same for X-Wing's suite on its specification, in the random oracle model, and for ML-KEM-1024's suites on its specification and programs, in the standard model | proved on the suites' own terms; for the programs also on the specification's advantages plus the `eps_dom` terms | `SpecSuites.xwingSpecSuite_unlinkability`, `SpecSuites.xwingSpecSuite_multi_unlinkability`, `SpecSuites.xwingSpecSuite_scan_unlinkability`, `SpecSuites.mlkem1024ProgSuite_unlinkability_spec` |
| Unlinkability for `n` payments on a pairwise channel with an established key, uniform and independent: at most `PRF(redPRF true) + PRF(redPRF false) + (2 n Q + n (n - 1)) / \|SS\|` for `Q` derivation queries | proved for an abstract PRF in the standard model, under `TweakHides`, the PRF term once for the channel and no KEM term; with the hash a random oracle the PRF term is at most `qH / \|K\|`. Not proved: the game with the adversary given the hash, and the tweak range `[1, N - 1]`. The key derived from the opening payment is the next row | `UnlinkChannel.chan_unlinkability`, `UnlinkChannel.chan_unlinkability_le`, `UnlinkChannel.chan_real_or_random`, `UnlinkChannel.romPrf_le`, from `hop_prf`, `hs_le`, `hop_tweak` |
| Unlinkability for an opening payment, a ciphertext of the suite's KEM whose shared secret gives the opening's tweak, view tag and the channel key `k` through one random oracle, and the `n` payments on the channel with key `k`: at most `IND-CCA(redIndO true) + IND-CCA(redIndO false) + 2 q_O / \|SS_kem\| + PRF(redPRF (chanOf A true true)) + PRF(redPRF (chanOf A false false)) + (2 n Q + n (n - 1)) / \|SS\| + ANO-CCA(redAnoO)` for `q_O` queries to the opening's oracle and `Q` channel derivation queries | proved for the suite's KEM in the standard model and an abstract PRF, under `TweakHides`, the KEM terms once whatever `n` is; the opening's and the channel's derivations are two random oracles, where the drafts use one hash. Not proved: the KEM with the combiner as a random oracle, one oracle for both derivations, the tweak range, and the adversary given the hash | `UnlinkChannelOpen.open_chan_unlinkability`, `UnlinkChannelOpen.open_real_or_fresh`, from `hop_indO`, `hop_hitO`, `ideal_chan`, `hop_tweakO`, `hop_anoO` |
| Salted FrodoKEM's transform (FO with implicit rejection, random oracle model): key-revealing ANO-CCA from its IND-CCA and ciphertext-only anonymity | proved; its IND-CCA and ciphertext-only anonymity proved (below); its correctness not stated | `SaltedFO.saltedFO_ano` |
| Salted FrodoKEM's decapsulation answered from the random oracle's table without the secret key: within `delta * (qG + qD) + gamma * qD` in total variation, for `delta` the expected correctness error and `gamma` the spread | proved; the oracle classical | `SaltedFO.decaps_sim`, `SaltedFO.decaps_sim_kg`, from `x_agree`, `kernel_step`, `x_sim_fill`, `d_run`, `d_bad_le` |
| Salted FrodoKEM's IND-CCA for an encryption that is delta-correct and gamma-spread: at most `2 * (delta * (qG1 + 1 + qG2 + qD1 + qD2) + gamma * (qD1 + qD2)) + 2 * (IND-CPA(cpaRed B) + (qG1 + qG2) / \|Msg\| + (qH1 + qD1 + qH2 + qD2) / \|Seed\|)` | proved; the oracle classical, the reduction to the encryption's one-time IND-CPA a VCVio program that never uses the secret key | `SaltedFO.saltedFO_indcca`, from `indExp_run`, `chal_hop`, `sf_hop`, `adv_le_bad`, `badG_eq`, `cpa_false_le`, `badH_le`, `badF_le` |
| Salted FrodoKEM's ciphertext-only anonymity over the same encryption, for an adversary whose phases make `qG1`, `qH1`, `qD1` and `qG2`, `qH2`, `qD2` queries under either key: with `qG = qG1 + qD1 + qG2 + qD2`, `qD = qD1 + qD2` and `qH = qH1 + 2 * qD1 + qH2 + 2 * qD2`, at most `2 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 2 * (qG / \|Msg\| + qH / \|Seed\|)` plus, for each bit `b`, `IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A))` | proved; the oracle classical; IND-CPA at most two pseudorandom-ciphertext advantages | `SaltedFO.saltedFO_wano`, from `rnd_hop`, `prct_real`, `prct_rnd`, `anoExp_rnd`, `red_boundG`, `red_boundH`, `red_boundD`; `SaltedFO.cpa_le_prct` |
| Salted FrodoKEM's key-revealing ANO-CCA under the same hypotheses: at most `6 * (delta * (qG + 1 + qD) + gamma * qD) + 2 * (delta * (qG + qD) + gamma * qD) + 6 * (qG / \|Msg\| + qH / \|Seed\|)` plus, for each bit `b`, `3 * IND-CPA(cpaRed (redANOR b A)) + PRCT(prctRed (redANOR b A))` | proved; the oracle classical | `SaltedFO.saltedFO_ano_bound`, from `saltedFO_ano`, `saltedFO_indcca` and `saltedFO_wano` |
| FrodoPKE over `ZMod q`, with `A` uniform and the errors from a sampler: gamma-spread with `gamma = chiMax ^ (mbar * n)` | proved; `chiMax` is counted outside Lean over the 65536 inputs of `Sample`: `9288/65536`, `11278/65536` and `18286/65536` for FrodoKEM-640, -976 and -1344, so `gamma` is below `2^-14432`, `2^-19822` and `2^-19800` | `FrodoPKE.enc_spread`, from `FrodoPKE.entries_le` |
| FrodoPKE's pseudorandom ciphertexts from three decision-LWE terms and its one-time IND-CPA from four, each LWE instance with a uniform matrix | proved | `FrodoPKE.prct_le_lwe`, `FrodoPKE.cpa_le_lwe`, from `key_real`, `key_rand`, `ct_real`, `ct_rand` |
| Salted FrodoKEM's IND-CCA and key-revealing ANO-CCA from decision LWE and a correctness error at most `delta` | proved; the oracle classical | `FrodoPKE.saltedFrodo_indcca`, `FrodoPKE.saltedFrodo_ano` |
| FrodoPKE's correctness error `delta`, the hardness of decision LWE, the expansion of `A` from `seedA`, and the transform's correctness | `delta` assumed (a hypothesis) and cited: the FrodoKEM specification reports `2^-138.7`, `2^-199.6` and `2^-252.5`; LWE's advantages are terms of the bounds; `A` is taken as uniform; the transform's correctness is not stated | hypotheses and named terms of the rows above |
| Two core KEMs that agree on a set `Good` of key-generation coins, `eps` the probability of coins outside it: the IND-CCA and ANO-CCA games within `eps` and `2 eps` in total variation, VCVio's advantages within `2 eps` and `4 eps`, correctness errors within `eps` | proved; the factor 2 on the advantages comes from VCVio's advantage being a bias, and cannot be removed in general | `Link.ind_etv`, `Link.ano_etv`, `Link.ind_transfer`, `Link.ano_transfer`, `Link.corr_transfer` |
| A program that refines its specification (`RefinesOn`) on a domain that key generation keeps: the same bounds with `eps = epsDom` | proved | `Link.refines_ind`, `Link.refines_ano`, `Link.refines_corr`, from `Link.agreeAt_of_refines` |
| `spec/kem`'s ML-KEM-512, -768 and -1024 and X-Wing programs against their specifications: within `2`, `4` and `1` times `eps_dom` for IND-CCA, ANO-CCA and the correctness error | proved from `mlkem_refines` and `xwing_refines`, with the output lengths and the domain's closure | `Link.mlkem_ind`, `Link.mlkem_ano`, `Link.mlkem_corr`, `Link.xwing_ind`, `Link.xwing_ano`, `Link.xwing_corr`, from `Link.specLengths`, `Link.mlkemClosed`, `Link.xwingClosed` |
| `eps_dom`: the probability that the coins give a matrix seed for which SampleNTT needs more than 1029 SHAKE128 blocks for some entry | assumed and cited: FIPS 203, Appendix B (Table 4) bounds by `2^-261` the probability that one entry needs more than 5 blocks | `Link.mlkemEpsDom`, `Link.xwingEpsDom` |
| X-Wing's specification `XWing.det` is `hybridFn` over ML-KEM-768's specification, X25519 on byte strings and SHA3-256 with X-Wing's input order and label, the seed's SHAKE256 expansion giving the halves' coins | proved, on all inputs of the right lengths | `Link.xwing_keyGen_eq_hybrid`, `Link.xwing_encaps_eq_hybrid`, `Link.xwing_decaps_eq_hybrid`, `Link.append_extract` |
| X25519 on byte strings: its ciphertext does not depend on the receiver's key | proved; its correctness enters only the correctness bound, as `delta2` | `SpecSuites.x25519KEM_ctIndep`, `SpecSuites.x25519KEM_corrErr_eq_zero` |
| X-Wing's specification as a suite (`0x01`), with key generation from the 32-byte seed by SHAKE256 and SHA3-256 as the random oracle: its algorithms are `XWing.det`'s, and its correctness bound is `delta1 + delta2` plus SHAKE256's generator term | proved; the oracle classical | `SpecSuites.xwingSpecSuite`, `SpecSuites.xwingSeeded_keyGen_spec`, `SpecSuites.xwingSeeded_encaps_spec`, `SpecSuites.xwingSeeded_decaps_spec`, `SpecSuites.prgAdvantage_xwingSeedG`, `SpecSuites.corrErr_hybridSeedFn_le` |
| ML-KEM-1024 on FIPS 203's specification and on the programs as suites (`0x03`): the programs' fields are the specification's advantages plus `2 eps_dom` and `4 eps_dom`, and their correctness bound `delta + eps_dom` | proved; the specification's IND-CCA and ANO-CCA cited | `SpecSuites.mlkem1024SpecSuite`, `SpecSuites.mlkem1024ProgSuite`, `SpecSuites.mlkem_open_le` |
| The hybrid on ML-KEM-768's programs and X25519 on byte strings, the combiner a random oracle | proved: the specification's terms plus `2 eps_dom` for IND-CCA and `4 eps_dom` for open anonymity, and `delta1 + eps_dom` for the correctness error. The halves' coins are independent, so X-Wing's programs as one suite, with the seed's expansion, are not covered | `SpecSuites.xwingProg_indcca`, `SpecSuites.xwingProg_anocca` |
| SHAKE256 as a pseudorandom generator from X-Wing's 32-byte seed to its 96 bytes of key coins | assumed | `SeedPRG.prgAdvantage` |

Everything in `spec/lean` is proved, from each KEM's and the AEAD's correctness, for functional
correctness only.

## 8. Try it yourself

### 8.1 Commands

From the repository root:

```bash
# The core model: build (prints the #eval results), then the axioms of each theorem.
cd spec/lean && lake build && lake env lean Axioms.lean
# The measured swap's check, and the differential trace (364 lines).
lake env lean Swap.lean
lake env lean Trace.lean
cd ../..

# The privacy layer: fetch VCVio and Mathlib's prebuilt cache, then build.
cd spec/vcvio && lake update && lake build
lake env lean Axioms.lean
lake env lean SwapERC.lean    # prints nothing when the check passes
cd ../..

# Everything at once, recorded in bench/results/<date>-lean-spec-check.json.
python3 spec/check_spec.py "$(command -v lake)" --swap 75ec0de --privacy --erc-swap 346722b
```

The first `lake build` in `spec/vcvio` compiles VCVio and takes a while, and VCVio and Mathlib take
about 8 GB under `spec/vcvio/.lake/`. The differential trace against the Rust crate is
`python3 wallet/scripts/differential.py [path-to-lake]`, which needs Rust (`wallet/README.md`).

### 8.2 Exercise 1: break a toy KEM and read the error

In a scratch file outside the repository, say `/tmp/Break.lean`, we write `toyC` without its
`+ 1`:

```lean
import PQSAP

open PQSAP

/-- toyC without the `+ 1`. -/
@[reducible] def toyC' : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e * pk)
  decaps sk ct := ct / sk

theorem toyC'_correct : toyC'.Correct := by
  intro kc ec
  exact Nat.mul_div_cancel ec (Nat.succ_pos kc)
```

`lake env lean /tmp/Break.lean`, from `spec/lean`, reports:

```text
/tmp/Break.lean:18:30: error: Application type mismatch: The argument
  Nat.succ_pos kc
has type
  0 < Nat.succ kc
but is expected to have type
  0 < (toyC'.keygen kc).fst
in the application
  Nat.mul_div_cancel ec (Nat.succ_pos kc)
```

The lemma needs the public key `kc` to be positive, and `Nat.succ_pos` proves only `0 < kc + 1`.
To see whether the theorem is false or only hard to prove, we replace it with a counterexample and
a disproof:

```lean
-- The receiver with coins 0 gets 0 back instead of the sender's 7.
#eval toyC'.decaps (toyC'.keygen 0).2 (toyC'.encaps (toyC'.keygen 0).1 7).2

theorem toyC'_not_correct : Not toyC'.Correct := by
  intro h
  have h0 := h 0 7
  simp at h0
```

`#eval` prints `0`. `Not P` is `P -> False`, so `intro h` assumes correctness, `h 0 7` unfolds to
`7 * 0 / 0 = 7`, and `simp` reduces it to `False`. Section 5's axiom now proves `False`:
`theorem oops : False := toyC'_not_correct (everything_is_correct toyC')`.

### 8.3 Exercise 2: swap in a fifth toy suite

We follow commit `75ec0de`. In `spec/lean/PQSAP.lean`, after `toyC_correct`, we add:

```lean
/-- Toy KEM D, over `Nat`, by an affine shift (insecure: pk = sk). -/
@[reducible] def toyD : KEM where
  PK := Nat
  SK := Nat
  CT := Nat
  SS := Nat
  Coins := Nat
  keygen c := (c, c)
  encaps pk e := (e, e + 2 * pk + 3)
  decaps sk ct := ct - 2 * sk - 3

theorem toyD_correct : toyD.Correct := by
  intro kc ec
  simp only [toyD]
  omega
```

`omega` decides linear arithmetic over `Nat` and `Int`, and needs to see `Nat`: without
`simp only [toyD]` it reports "No usable constraints found. You may need to unfold definitions
...". Then we add `| d` to `inductive Suite`, `| .d => toyD` to `suites.kem`,
`| .d => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }` to
`suites.derive`, and `| .d => toyD_correct` to `suites_correct`. A missing one fails with
`Missing cases:`. We check with `lake build` (no warnings, the same `#eval` output) and a scratch
file run from `spec/lean`:

```lean
import PQSAP
import Lists

open PQSAP

example : (suites.kem .d).Correct := suites_correct .d
example := toy_pay_found [Suite.d, Suite.a]
example := toy_pay_found_under_chosen [Suite.d, Suite.a]

def metaD : Meta suites toySpending :=
  { spends := [(.eoa, toySpend.pub 11)]
    suites := [⟨.d, (toyD.keygen 4).1⟩, ⟨.a, (toyA.keygen 5).1⟩] }

-- Expected: some PQSAP.Suite.d, then some PQSAP.Suite.a for a sender that denies `.d`.
#eval (chooseSuite suites toySpending (demoSender [] []) metaD.suites).map (·.1)
#eval (chooseSuite suites toySpending (demoSender [.d] []) metaD.suites).map (·.1)
```

`(·.1)` is `fun x => x.1`. `git diff --numstat` should show 20 added lines in one file. We undo it
with `git checkout -- spec/lean/PQSAP.lean`.

### 8.4 Exercise 3: a fourth toy suite of the ERC's type

We follow commit `346722b` in `spec/vcvio/Privacy/Toy.lean`, and add `| d` to `ToySuite`,

```lean
  | .d => ERCSuite.ofCited (dhKEM (ZMod 13) (1 : ZMod 13)) (dhKEM_correct (ZMod 13) 1) toyCited toyCited
```

to `toyERC`, and

```lean
  | .d => { tweak := fun (ss : ZMod 13) => ss.val, tag := fun (ss : ZMod 13) => ss.val.toUInt8 }
```

to `toyERCDerive`. We then run `lake build` in `spec/vcvio`, and the lines of `SwapERC.lean` with
`.d` and `ZMod 13` in a scratch file that imports `Privacy`, which prints nothing when it passes.
Note that this insecure suite is an `ERCSuite` because `ofCited` names its security terms without
proving them (section 6.6). We undo it with `git checkout -- spec/vcvio/Privacy/Toy.lean`.

## 9. Quick reference: syntax

| Lean | Meaning |
|---|---|
| `A -> B`, `A → B` | functions from `A` to `B`; for statements, "A implies B" |
| `forall x, P x`, `∀ x, P x` | for all `x` |
| `exists x, P x`, `∃ x, P x` | there is an `x` |
| `P /\ Q`, `P ∧ Q`; `Not P`, `¬P` | and; not (`Not P` is `P -> False`) |
| `Prod A B`, `A × B`; `(a, b)`; `.1`, `.2` | pairs |
| `Sigma fun s => T s`; `⟨s, t⟩` | dependent pairs |
| `(x : T)`, `{x : T}`, `[C T]` | explicit, implicit, instance argument |
| `f.field`, `K.Correct` | dot notation: field access, or a function in `K`'s namespace |
| `fun x => e`, `(·.1)` | anonymous functions |
| `@f` | `f` with every argument explicit |
| `_` | "Lean, fill this in" (in terms); "anything" (in patterns) |
| `def`, `theorem`, `example` | a definition; a proof with a name; a checked, unnamed declaration |
| `:= by tac` | prove with tactics |
| `·` before a tactic; `t1 <;> t2` | focus on the next goal; run `t2` on every goal `t1` leaves |
| `x ← prog` in `do` | run `prog` and call its result `x` |
| `f <$> prog` | apply `f` to `prog`'s result |

The specification uses the tactics `intro`, `exact`, `simp`, `simp only`, `rw`, `unfold`, `have`,
`show`, `cases`, `obtain`, `refine`, `split`, `funext`, `assumption`, `rfl`, `omega` and `congr`,
and sections 10 to 13 also use `apply`, `rintro`, `rcases`, `dsimp only`, `by_cases`, `split_ifs`,
`erw`, `set`, `calc`, `gcongr`, `change` and `subst`.

## 10. The hybrid IND-CCA proof (`Privacy/HybridINDCCA.lean`)

Let us now walk through `Privacy/HybridINDCCA.lean` in order. Sections 11 to 13 build on it.

### 10.1 The statement

A hybrid of two KEMs in X-Wing's shape is IND-CCA if its first half is, in the standard model,
given that the first half is perfectly correct and the combiner is pseudorandom when keyed by the
first half's secret. Nothing is assumed of the second half. With ML-KEM-768 first and SHA3-256 as
the combiner, it reads as IND-CCA if ML-KEM-768 is and SHA3-256 is a PRF, whatever happens to
X25519. For an adversary `A`:

```text
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

`Adv₁` is the first half's IND-CCA advantage, and `redFirst true A`, `redFirst false A` and
`redPRF A` are reductions, programs defined in the file.

### 10.2 The hybrid

```lean
@[reducible] noncomputable def hybridKEM :
    KEMScheme ProbComp Key (K₁.PK × K₂.PK) (K₁.SK × K₂.SK × K₂.PK) (K₁.CT × K₂.CT) where
  keygen := do
    let c₁ ← $ᵗ K₁.Coins
    let c₂ ← $ᵗ K₂.Coins
    return (((K₁.keygen c₁).1, (K₂.keygen c₂).1),
      ((K₁.keygen c₁).2, (K₂.keygen c₂).2, (K₂.keygen c₂).1))
  encaps pk := do
    let e₁ ← $ᵗ K₁.Coins
    let e₂ ← $ᵗ K₂.Coins
    return (((K₁.encaps pk.1 e₁).2, (K₂.encaps pk.2 e₂).2),
      F (K₁.encaps pk.1 e₁).1 ((K₂.encaps pk.2 e₂).1, (K₂.encaps pk.2 e₂).2, pk.2))
  decaps sk c := return some (F (K₁.decaps sk.1 c.1) (K₂.decaps sk.2.1 c.2, c.2, sk.2.2))
```

It is a VCVio `KEMScheme` over `ProbComp`. The key is `F` of the first half's secret and the
second half's secret, ciphertext and public key. Note that the first half's ciphertext is not an
input, which matters in section 10.9. The secret key stores the second half's public key for `F`.

### 10.3 Two experiments instead of one game

Game hops are easier with the hidden bit fixed, so the file defines one experiment per bit:

```lean
noncomputable def indccaExp (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary)
    (b : Bool) : ProbComp Bool := do
  let kp ← kem.keygen
  let st ← simulateQ (kem.IND_CCA_preChallengeImpl kp.2) (A.preChallenge kp.1)
  let e ← kem.encaps kp.1
  let kRand ← $ᵗ K
  simulateQ (kem.IND_CCA_postChallengeImpl kp.2 e.1)
    (A.postChallenge st e.1 (if b then e.2 else kRand))
```

```lean
theorem indcca_advantage_eq (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Advantage ProbCompRuntime.probComp A
      = 𝒟[indccaExp kem A true].boolDist 𝒟[indccaExp kem A false] := by
  ...
```

`𝒟[p]` is `evalDist p`, and `μ.boolDist ν` is `|μ {true} - ν {true}|` (`Measure.boolDist`). The
proof moves the coin flip to the front, swapping independent steps with
`evalDist_bind_bind_swap_of_uniform`, and `evalDist_boolBias_bind_coin` gives the distance.
`indccaExp_true` and `prfExp_true` drop the uniform key a `true` experiment never uses.

### 10.4 The assumption on the combiner

```lean
structure PRFAdversary (Kf X Key : Type) where
  State : Type
  choose : ProbComp (State × X)
  guess : State → Key → OracleComp (unifSpec + (X →ₒ Option Key)) Bool
```

```lean
/-- The oracle for `f k` at every point but `x*`, where it answers `none`. -/
def prfOracle (f : Kf → X → Key) (k : Kf) (xStar : X) :
    QueryImpl (unifSpec + (X →ₒ Option Key)) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun x => if x = xStar then pure none else pure (some (f k x))

/-- The one-point experiment with the bit fixed: `f k x*` if `b`, a uniform value otherwise. -/
noncomputable def prfExp (f : Kf → X → Key) (D : PRFAdversary Kf X Key) (b : Bool) :
    ProbComp Bool := do
  let cx ← D.choose
  let k ← $ᵗ Kf
  let y ← $ᵗ Key
  simulateQ (prfOracle f k cx.2) (D.guess cx.1 (if b then f k cx.2 else y))

/-- The assumption on the combiner: the distance between the two experiments. Standard PRF
security of `f` implies it (the value of a random function at an unqueried point is uniform). -/
noncomputable def prfAdvantage (f : Kf → X → Key) (D : PRFAdversary Kf X Key) : ℝ≥0∞ :=
  𝒟[prfExp f D true].boolDist 𝒟[prfExp f D false]
```

The adversary picks a point `x*`, then gets `f k x*` or a uniform value and may query `f k` at
every other point. A `QueryImpl spec ProbComp` answers each query of `spec` with a randomized
program, and `QueryImpl.add` joins two for a sum of oracles. `prfAdvantage` is a definition on the
right of the theorem's `≤`, which is section 6.5's pattern for a new assumption.

### 10.5 Reductions are programs

```lean
noncomputable def redFirst (real : Bool) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    K₁.toScheme.IND_CCA_Adversary where
  State := A.State × K₂.Coins
  preChallenge pk₁ := do
    let kc₂ ← (liftM ($ᵗ K₂.Coins : ProbComp K₂.Coins) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) K₂.Coins)
    let st ← simulateQ (redPreImpl K₁ K₂ F (K₂.keygen kc₂).2 (K₂.keygen kc₂).1)
      (A.preChallenge (pk₁, (K₂.keygen kc₂).1))
    return (st, kc₂)
  postChallenge s c₁ kb := do
    let e₂ ← (liftM ($ᵗ K₂.Coins : ProbComp K₂.Coins) :
      OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) K₂.Coins)
    let k ← if real then pure (F kb ((K₂.encaps (K₂.keygen s.2).1 e₂).1,
          (K₂.encaps (K₂.keygen s.2).1 e₂).2, (K₂.keygen s.2).1))
      else (liftM ($ᵗ Key : ProbComp Key) : OracleComp (unifSpec + (K₁.CT →ₒ Option K₁.SS)) Key)
    simulateQ (redPostImpl K₁ K₂ F (K₂.keygen s.2).2 (K₂.keygen s.2).1
        (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) kb)
      (A.postChallenge s.1 (c₁, (K₂.encaps (K₂.keygen s.2).1 e₂).2) k)
```

`redFirst` is an adversary against the first half that runs `A` inside. It draws the second
half's key coins itself and runs `A` on both public keys, answering decapsulation with
`redPreImpl`: the first ciphertext goes to its own oracle, and it decapsulates the second itself.
On the challenge `c₁` and key `kb` it encapsulates the second half and gives `A` both ciphertexts
and `F kb (...)` if `real`, a uniform key if not. The long type ascriptions help instance search,
which does not unfold `IND_CCA_oracleSpec`. After the challenge it answers with `redPostImpl`, and
every hop comes down to one oracle:

```lean
def postWith (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₁.SS) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun c =>
    if c = cStar then pure none
    else if c.1 = cStar.1 then pure (some (F kb (K₂.decaps sk₂ c.2, c.2, pk₂)))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))
```

It refuses the challenge, answers a query reusing the challenge's first ciphertext with
`F kb (...)`, and decapsulates the rest. The hybrid's own game is `postWith` with `kb` the first
half's decapsulation of the challenge (`hybPost_eq`). The third reduction, `redPRF A`, plays the
whole hybrid game with keys it generates, chooses `x* = (ss₂*, c₂*, pk₂)`, and sends queries that
reuse the challenge's first ciphertext to its PRF oracle.

### 10.6 Two layers of oracles

Inside the first half's game, the reduction's `QueryImpl` turns each of `A`'s queries into a query
to the first half's oracle, which the game answers. The lemmas under "The oracles each hop reaches"
compose the two layers:

```lean
theorem redPost_compose (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (c₁ : K₁.CT) (c₂ : K₂.CT)
    (kb : K₁.SS) {α : Type} (oa : OracleComp (hybridKEM K₁ K₂ F).IND_CCA_oracleSpec α) :
    simulateQ (K₁.toScheme.IND_CCA_postChallengeImpl sk₁ c₁)
        (simulateQ (redPostImpl K₁ K₂ F sk₂ pk₂ (c₁, c₂) kb) oa)
      = simulateQ (postWith K₁ K₂ F sk₁ sk₂ pk₂ (c₁, c₂) kb) oa := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  rintro (n | c)
  · dsimp only [redPostImpl, postWith, QueryImpl.add]
    erw [simulateQ_spec_query]
    rfl
  · dsimp only [redPostImpl, postWith, QueryImpl.add]
    by_cases h : c = (c₁, c₂)
    · simp only [h, ↓reduceIte]
      rfl
    · by_cases h1 : c.1 = c₁
      · simp only [h, h1, ↓reduceIte]
        rfl
      · simp only [h, h1, ↓reduceIte]
        erw [simulateQ_map, simulateQ_spec_query]
        dsimp only [KEMScheme.IND_CCA_postChallengeImpl, QueryImpl.add]
        simp only [h1, ↓reduceIte]
        rfl
```

`QueryImpl.simulateQ_simulateQ_eq_of_apply` reduces whole programs to single queries.
`rintro (n | c)` splits a randomness query from a decapsulation query. `dsimp only` unfolds
definitions, `by_cases` splits on a condition, and `simp only [h, ↓reduceIte]` keeps the `if`
branch taken. `erw` is `rw` up to unfolding, needed because `IND_CCA_oracleSpec` must be unfolded
first. `redFirst_pre` and `redFirst_post` use these lemmas for each phase of `redFirst`.

### 10.7 The hops

Each hop is an equality of distributions. Hop 1:

```lean
theorem hop_real (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp (hybridKEM K₁ K₂ F) A true]
      = 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) true] := by
  rw [indccaExp_true, indccaExp_true]
  simp only [redFirst_pre, redFirst_post, ↓reduceIte, bind_assoc, pure_bind]
  simp only [hybridKEM, KEM.toScheme, hybPost_eq, hK₁]
  rfl
```

`simp only` unfolds the reduction's phases, the hybrid and its oracle, and `↓reduceIte` reduces
`if true then ...`. `hK₁` does the work: the hybrid answers queries reusing the challenge's first
ciphertext with the first half's decapsulation of it, the reduction with the key it was given, and
by correctness these are equal. Then both sides are the same program, and `rfl` closes the goal.
Hop 2, `hop_prf_real`, ends with:

```lean
  refine evalDist_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  exact evalDist_bind_bind_swap_of_uniform _ _ _
```

`evalDist_bind_congr_of_support` steps inside one `let x ← ...`, here four times, after which the
programs differ only in the order of two independent draws, which
`evalDist_bind_bind_swap_of_uniform` swaps. Hops 3 and 4 have the same shape:

| Hop | Experiment | Equals |
|---|---|---|
| 1, `hop_real` | the hybrid's, real key | the first half's real one, against `redFirst true` |
| 2, `hop_prf_real` | the first half's random one, against `redFirst true` | the PRF's real one, against `redPRF` |
| 3, `hop_prf_rand` | the PRF's random one, against `redPRF` | the first half's random one, against `redFirst false` |
| 4, `hop_rand` | the first half's real one, against `redFirst false` | the hybrid's, random key |

### 10.8 The theorem

```lean
theorem hybrid_indcca_of_first (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    (hybridKEM K₁ K₂ F).IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ F true A)
        + prfAdvantage F (redPRF K₁ K₂ F A)
        + K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redFirst K₁ K₂ F false A) := by
  rw [indcca_advantage_eq, indcca_advantage_eq, indcca_advantage_eq]
  unfold prfAdvantage
  rw [hop_real K₁ K₂ F hK₁, ← hop_rand K₁ K₂ F hK₁, hop_prf_real, ← hop_prf_rand,
    Measure.boolDist_comm 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) true]]
  set a := 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) true]
  set pt := 𝒟[prfExp F (redPRF K₁ K₂ F A) true]
  set pf := 𝒟[prfExp F (redPRF K₁ K₂ F A) false]
  set d := 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F false A) true]
  calc a.boolDist d ≤ a.boolDist pt + pt.boolDist d := Measure.boolDist_triangle a pt d
    _ ≤ a.boolDist pt + (pt.boolDist pf + pf.boolDist d) := by
        gcongr
        exact Measure.boolDist_triangle pt pf d
    _ = a.boolDist pt + pt.boolDist pf + pf.boolDist d := (add_assoc _ _ _).symm
```

The first `rw` turns each advantage into a distance between experiments, and the second applies
the four hops (`←` rewrites right to left). `set` names long expressions, so the goal reads
`a.boolDist d ≤ a.boolDist pt + pt.boolDist pf + pf.boolDist d`. `calc` proves it as a chain, with
`_` for the previous right-hand side: the triangle inequality through `pt`, then through `pf`, with
`gcongr` reducing `u + v ≤ u + w` to `v ≤ w`. `spec/vcvio/Axioms.lean` checks it:

```lean
#print axioms PQSAP.hybrid_indcca_of_first
```

prints `[propext, Classical.choice, Quot.sound]`. Every assumption sits on the right of the `≤`.

### 10.9 What the theorem does not say

- it does not say the hybrid is IND-CCA if the second half is. That is false for this shape without
  more, because `F` does not read the first ciphertext: if two first-half ciphertexts
  `c₁* ≠ c₁'` decapsulate to the same secret, the query `(c₁', c₂*)` returns the challenge key.
  Section 11 repairs it with the first half's ciphertext second-preimage resistance (C2PRI)
- `K₁.Correct` is perfect correctness. ML-KEM's small failure probability would add a term
- `xwingSuite` is not built on `hybridKEM`: its combiner is a random oracle on X-Wing's input, so
  this theorem does not reach it. Section 13 proves the same direction for it

### 10.10 Exercise 4: find where correctness is used

We copy `spec/vcvio/Privacy/HybridINDCCA.lean` outside the repository and, in `hop_real`, delete
`hK₁` from the second `simp only`:

```lean
  simp only [hybridKEM, KEM.toScheme, hybPost_eq]
  rfl
```

`lake env lean <scratch file>`, from `spec/vcvio`, reports ``Tactic `rfl` failed`` with both sides.
The last argument of `postWith` is, on the left, the first half's decapsulation of the challenge,

```text
(K₁.decaps (K₁.keygen x).2 (K₁.encaps (K₁.keygen x).1 x_2).2)
```

and on the right the encapsulated key the reduction was given,

```text
(K₁.encaps (K₁.keygen x).1 x_3).1
```

and `hK₁` is the equation between them. `x_2` and `x_3` are the same draw, numbered by position.

## 11. The other half: identical until bad (`Privacy/HybridINDCCASecond.lean`)

This file proves the repaired statement of section 10.9, with one new idea, which is to bound two
games that agree until something bad happens.

### 11.1 The statement

```lean
theorem hybrid_indcca_of_second (hK₁ : K₁.Correct) (hK₂ : K₂.Correct) [DecidableEq K₂.PK]
    (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    (hybridKEM K₁ K₂ F).IND_CCA_Advantage ProbCompRuntime.probComp A
      ≤ K₂.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redSecond K₁ K₂ F true A)
        + prfAdvantage (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A)
        + c2priAdvantage K₁ (redC2PRI K₁ K₂ F A)
        + K₂.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redSecond K₁ K₂ F false A) := by
  ...
```

`redSecond` mirrors `redFirst` with the halves swapped, `redPRFSecond` attacks the combiner keyed
by the second half's secret, and `redC2PRI` attacks the first half's C2PRI, a game that gives the
adversary both keys and an honest `c₁*` and asks for another ciphertext with the same secret:

```lean
noncomputable def c2priExp (C : C2PRIAdversary K) : ProbComp Bool := do
  let kc ← $ᵗ K.Coins
  let ec ← $ᵗ K.Coins
  let c' ← C.run (K.keygen kc).1 (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
  return decide (c' ≠ (K.encaps (K.keygen kc).1 ec).2 ∧
    K.decaps (K.keygen kc).2 c' = K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2)
```

Both halves must be correct. The first half's IND-CCA is not assumed.

### 11.2 Where the bad event comes from

Three steps are exact hops as in section 10.7. The fourth compares two experiments that differ only
on a query `(c₁', c₂*)` with `c₁' ≠ c₁*` and the same first-half secret, which asks the PRF at the
challenge's point: one answers with the challenge value, the other with the combiner's. Both run
with an oracle that records such a query:

```lean
def flagImpl (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₂.SS)
    (ans : Key) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) (StateT (Option K₁.CT) ProbComp) :=
  QueryImpl.add (fun n => (StateT.lift (query (spec := unifSpec) n) :
      StateT (Option K₁.CT) ProbComp _)) fun c => StateT.mk fun s =>
    if c = cStar then pure (none, s)
    else if c.2 = cStar.2 then
      (if K₁.decaps sk₁ c.1 = K₁.decaps sk₁ cStar.1 then pure (some ans, some c.1)
        else pure (some (F (K₁.decaps sk₁ c.1) (kb, c.2, pk₂)), s))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)), s)
```

`StateT (Option K₁.CT) ProbComp` is a randomized program with a state, here `none` until a bad
query sets it. `StateT.mk` builds a step from a function of the state, and `StateT.lift` runs a
step that leaves it alone. `ans` is the challenge value in `flagGame false` and the combiner's value
in `flagGame true`. `flagImpl_fst` shows that recording changes no answer.

### 11.3 The bound

VCVio's identical-until-bad lemma needs three facts about one step: `flagImpl_agree`, the two
steps agree unless they record; `flagImpl_mono`, a record stays; and `flagImpl_inv`, a record is a
second preimage of `c₁*`. The file lifts the first two to whole games (`flagGame_agree`,
`flagGame_bad_eq`) with `prEvent_simulateQ_run_and_not_bad_eq` and `prEvent_bind_congr_of_support`.
Then:

```lean
theorem prf_false_boolDist_le [DecidableEq K₂.PK] (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[prfExp (combSecond K₁ K₂ F) (redPRFSecond K₁ K₂ F A) false].boolDist
        𝒟[indccaExp K₂.toScheme (redSecond K₁ K₂ F false A) false]
      ≤ c2priAdvantage K₁ (redC2PRI K₁ K₂ F A) := by
  rw [prfExp_false_eq_flagGame, indccaExp_false_eq_flagGame]
  calc _ ≤ measureETVDist (Prod.fst <$> flagGame K₁ K₂ F false A)
          (Prod.fst <$> flagGame K₁ K₂ F true A) :=
        measure_absDiff_apply_le_measureETVDist _ _ (measurableSet_singleton true)
    _ ≤ Pr{let z ← flagGame K₁ K₂ F false A}[z.2.isSome = true] :=
        measureETVDist_map_le_prEvent_of_agree _ _ Prod.fst
          (fun z : Bool × Option K₁.CT => z.2.isSome = true)
          (flagGame_agree K₁ K₂ F A) (flagGame_bad_eq K₁ K₂ F A).ge
    _ ≤ _ := flagGame_bad_le K₁ K₂ F A
```

The distance between the `true` probabilities is at most the total-variation distance, which is at
most the probability of a record, which `flagGame_bad_le` bounds by the C2PRI advantage: the
reduction holds `sk₁`, runs the same game and outputs the recorded ciphertext, which wins by
`flagImpl_inv` (`prEvent_mono_of_support`). `hybrid_indcca_of_second` chains the four steps with
the triangle inequality, as in section 10.8.

### 11.4 What it does not cover

X-Wing's X25519 is a raw Diffie-Hellman KEM (`dhKEM`), which is not IND-CCA: decapsulating
`2 • c*`, which is not the challenge, returns `2 • ss*` and tests the key. Thus this theorem covers
a second half that is IND-CCA on its own, such as a hashed Diffie-Hellman KEM, and does not reach
X-Wing as built. Section 12 proves X-Wing's own X25519 argument.

## 12. X-Wing's X25519 side, with a random oracle (`Privacy/XWingROM.lean`)

X-Wing's X25519 side needs a random oracle and a reduction that runs the game without the
receiver's secret.

### 12.1 The random oracle

`xwingRO` is `hybridRO` with a first half `K₁` and the Diffie-Hellman KEM, its key the oracle query
`H (ss₁, ss₂, c₂, pk₂)`. `ProbCompRuntime.rom` answers it with a table that starts empty and, on a
new input, draws a uniform answer and stores it. In Lean the table is a `QueryCache` and the oracle
`randomOracle`, a step of type `StateT QueryCache ProbComp`.

### 12.2 The statement

```lean
theorem xwing_indcca_of_x25519 (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ preHit K₁ F g Key A + strongDHAdvantage F g (redSDH K₁ F g Key A)
        + c2priAdvantage K₁ (redC2PRIrom K₁ F g Key A) := by
  ...
```

`preHit A` is the probability that the adversary's first phase, before the challenge exists,
already asks the oracle at the challenge's input `(ss₁*, x • Y, Y, X)`, directly or through
decapsulation; `Y = r • g` is drawn later, so it is at most `q / |F|` (section 12.4).
`c2priAdvantage` is section 11.1's game. `strongDHAdvantage` is X25519's strong Diffie-Hellman
problem against `redSDH`:

```lean
noncomputable def strongDHExp (B : StrongDHAdversary G) : ProbComp Bool := do
  let x ← $ᵗ F
  let y ← $ᵗ F
  let Z ← simulateQ (ddhImpl F G x) (B.run (x • g) (y • g))
  return decide (Z = (x * y) • g)
```

The adversary must output `(x * y) • g` from `x • g` and `y • g`, and may ask a decision oracle,
`ddhImpl F G x`, whether `B = x • A` for pairs of its choice. `x` is not one of its inputs. The
first half's IND-CCA is not assumed.

### 12.3 The proof

A `calc` at the end of the file chains four steps:
1. `advantage_eq` and `hop`: the two experiments differ only in the oracle's answer at the
   challenge input. VCVio's programming lemma (`roSim.prEvent_run_uncached_le_run_cacheQuery`)
   bounds the difference by the probability that a middle game, which sets nothing, ends with that
   input in its table (`midRun`)
2. `mid_le_flag`: the input is there only if `preHit` happened or a later query asked for it. An
   oracle that records such queries, `flagR`, records an adversary's query by `x • Y` and a
   decapsulation query `(c₁, Y)` with `c₁ ≠ c₁*` and the same first-half secret by `c₁`, and
   `prEvent_or_le` splits the two
3. `flag_ro_le`: a recorded group element is `(x * r) • g`, the strong Diffie-Hellman answer.
   `redSDH` plays the game without `x`. It cannot compute `x • c₂` for decapsulation, so it keeps
   two tables: decapsulation queries are answered from one keyed by `(D₁ c₁, c₂)`, and an oracle
   query `(s, Z, c₂, X)` from that table if the decision oracle says `Z = x • c₂`, from the other
   otherwise:

```lean
noncomputable def lookup {σ : Type} (X : G) (pt : K₁.SS × G × G × G)
    (onP : ProbComp (Key × σ)) (onT : ProbComp (Key × σ)) :
    OracleComp (unifSpec + ddhSpec G) (Key × σ) :=
  if pt.2.2.2 = X then
    (liftM ((unifSpec + ddhSpec G).query (.inr (pt.2.2.1, pt.2.1))) :
      OracleComp (unifSpec + ddhSpec G) Bool) >>= fun b => if b then liftM onP else liftM onT
  else liftM onT
```

   `pre_proj` and `post_proj` prove that these answers are the real oracle's on `merge`, the one
   table the two stand for, with VCVio's `map_run_simulateQ_eq_of_query_map_eq`
4. `flag_dec_le`: a recorded `c₁` is a second preimage. `redC2PRIrom` holds `sk₁`, draws `x`,
   runs the same game and outputs it, and `recInv`, kept by `rec_inv` through
   `simulateQ_run_preservesInv`, makes "recorded implies a break" hold at every step

The experiments draw `x` and the first half's keys in different orders, which
`prEvent_bind_bind_swap_of_uniform` swaps before `prEvent_bind_mono_of_support` compares them step
by step.

### 12.4 Bounding the guessing term

```lean
theorem preHit_le [Fintype F] (hg : Function.Injective fun r : F => r • g)
    (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q) :
    preHit K₁ F g Key A ≤ q / Fintype.card F := by
  ...
```

`hg` says `g` generates a group of order `|F|`. For X25519, `F` stands for the integers modulo the
base point's prime order, about 2^252. `hq` bounds the first phase's oracle and decapsulation
queries, the `counted` ones, by `q` for every public key (VCVio's `IsQueryBoundP`). The proof has
three steps:
- `pre_step`: one step adds at most one table entry
- `pre_keys`: by induction on the program (`OracleComp.inductionOn`), the first phase ends with at
  most `q` entries
- `hit_le`: since `r` is drawn afterwards and the map from `r` to `r • g` is injective, at most `q`
  values of `r` hit, a probability at most `q / |F|` (`prEvent_uniformSample_mem_le`)

`xwing_indcca_of_x25519_bound` combines the two theorems:

```
Adv(A) ≤ q / |F| + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

### 12.5 What it does not cover

- the theorem rests on X25519, which a quantum adversary breaks. Section 13 proves the ML-KEM-768
  direction for this scheme
- X25519 is a module with a generator, SHA3-256 is the random oracle, and perfect correctness
  stands in for ML-KEM's decryption failures

## 13. X-Wing's ML-KEM side, with a random oracle (`Privacy/XWingMLKEM.lean`)

This is section 10's direction, from ML-KEM-768 alone, for `xwingRO`. Nothing is assumed of
X25519.

### 13.1 The statement

```lean
theorem xwing_indcca_of_mlkem (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ K₁.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp (redMLKEM K₁ F g Key A)
        + mlHit K₁ F g Key A := by
  rw [advantage_eq, indcca_advantage_eq, indccaExp_ml, indccaExp_ml, mlHit]
  refine (hop K₁ F g Key A).trans ?_
  rw [ml_real K₁ F g Key hK₁ A, add_comm]
  exact pr_le_add_boolDist _ _
```

The advantage is at most the first half's standard-model IND-CCA advantage against `redMLKEM`,
plus a guessing term `mlHit A`.

### 13.2 The reduction

`redMLKEM` has coin flips and the first half's decapsulation as oracles (`k1Spec K₁`), and must
answer `A`'s oracle and decapsulation queries without the first half's secret key:

```lean
noncomputable def redMLKEM (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    K₁.toScheme.IND_CCA_Adversary where
  State := A.State × F × (roSpec K₁ (G := G) Key).QueryCache
  preChallenge pk₁ := do
    let x ← (liftM ($ᵗ F) : OracleComp (k1Spec K₁) F)
    let z ← (simulateQ (mlPre K₁ F g Key x) (A.preChallenge (pk₁, x • g))).run ∅
    return (z.1, x, z.2)
  postChallenge s c₁ k := do
    let r ← (liftM ($ᵗ F) : OracleComp (k1Spec K₁) F)
    let kR ← (liftM ($ᵗ Key) : OracleComp (k1Spec K₁) Key)
    let z ← (simulateQ (mlPost K₁ F g Key s.2.1 (c₁, r • g) k)
      (A.postChallenge s.1 (c₁, r • g) kR)).run s.2.2
    return (z.2 (k, r • (s.2.1 • g), r • g, s.2.1 • g)).isSome
```

It draws the X25519 secret `x` itself and keeps the oracle's table in its state, sampling it
lazily. `mlPre` answers `(c₁, c₂)` by decapsulating `c₁` with its own oracle and querying the
table at `(k, x • c₂, c₂, x • g)`. On its challenge `(c₁*, k)` it gives `A` the ciphertext
`(c₁*, r • g)` with a uniform key, and `mlPost` answers `(c₁*, c₂)` with `k` in place of the
secret, since its own oracle refuses `c₁*`. It outputs whether the challenge's combiner input, with
`k` first, is in the table.

### 13.3 The real world

`hop` (section 12.3) bounds the advantage by the probability that the middle game ends with the
challenge input in the table, and `ml_real` proves that this is the probability that `redMLKEM`
outputs `true` with the real `k`. `indccaExp_ml` writes that experiment as one program, `mlExp A b`,
through `mlPre_compose`, `mlPost_compose` and VCVio's `QueryImpl.simulateQ_compose`. `postK_real`
is the one use of correctness: the hybrid answers `(c₁*, c₂)` with `decaps sk₁ c₁*`, which
`K₁.Correct` makes the encapsulated `k`. `pr_le_add_boolDist` then bounds it by `mlHit A`, the
probability with `k` uniform, plus the distance between `mlExp A true` and `mlExp A false`, which
is the first half's IND-CCA advantage.

### 13.4 The random world: a hidden seed

With `k = u` uniform, `u` enters only as the first component of combiner inputs `(u, p)`, and the
adversary never sees it, so it should hit the challenge point with probability at most one in
`|SS|` per query. VCVio's `HiddenSeed` module covers this. A `SecretEncoding` makes an oracle input
from a secret seed and a public point, here by pairing:

```lean
def seedEnc : SecretEncoding (roSpec K₁ (G := G) Key) K₁.SS (G × G × G) Key where
  enc u p := (u, p)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.ext_iff.1 h).2
```

A derivation query at `p` stands for a public query at `enc u p` (`withDerivations`). `hsGame`
writes the random world with queries that reuse `c₁*` as derivation queries, and `ml_rand_eq`
proves it has the same distribution. `SecretEncoding.prEvent_realImpl_le_add_mul` bounds an event
in the real run by the ideal run, where derivations go to a separate table, plus `q * ε`:
- `ε = 1 / |SS|`, since an input `t` is `enc u p` only if `u = t.1`
- `q = q₁ + q₂`, the public queries, bounded by `hsGame_bound`
- the event has probability zero in the ideal run (`hs_ideal`): the derivation table never holds
  the challenge point, since `(c₁*, r • g)` is the refused challenge

`ml_rand_le` combines them, and `mlHit_le` states the result:

```lean
theorem mlHit_le [Fintype K₁.SS] (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    mlHit K₁ F g Key A ≤ (q₁ + q₂ : ℕ) / Fintype.card K₁.SS
```

`xwing_indcca_of_mlkem_bound` adds the two theorems:

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + (q₁ + q₂) / |SS|
```

### 13.5 X-Wing's suite record

`XWingSuite.lean` builds suite `0x01` in the random oracle model:

```lean
noncomputable def xwingModel : SecModel (hybridFn M (dhKEM F g) Key H) where
  ι := ℕ ⊕ (M.SS × G × G × G)
  spec := unifSpec + roSpec M (G := G) Key
  scheme := xwingRO M F g Key
  runtime := ProbCompRuntime.rom (roSpec M (G := G) Key)
  real := fnImpl Key H
  keygen_real := fn_keygen M (dhKEM F g) Key H
  encaps_real := fn_encaps M (dhKEM F g) Key H
  decaps_real := fn_decaps M (dhKEM F g) Key H
```

`fnImpl Key H` answers the oracle with `H`, and the `fn_` theorems, `simp` proofs with VCVio's
`uniformSample_prod_eq_bind`, prove that `xwingRO` so answered is the suite's KEM. The IND-CCA
field uses both theorems. The file names its parts (`XWingIndAssumption`, `xwingIndAdvantage`,
`xwingIndReduction`, `xwingIndSlack` and the proof `xwing_ind_cca`), which the ANO-CCA field
reuses; inlined, the IND-CCA field reads:

```lean
noncomputable def xwingSuite (hM : M.Correct) : ERCSuite where
  kem := hybridFn M (dhKEM F g) Key H
  correct := hybridFn_correct M (dhKEM F g) Key H hM (dhKEM_correct F g)
  model := xwingModel M F g Key H
  IndAssumption := (StrongDHAdversary G × C2PRIAdversary M) × M.toScheme.IND_CCA_Adversary
  indAdvantage p := min (strongDHAdvantage F g p.1.1 + c2priAdvantage M p.1.2)
    (M.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp p.2)
  indReduction A := ((redSDH M F g Key A, redC2PRIrom M F g Key A), redMLKEM M F g Key A)
  indSlack A := max (preHit M F g Key A) (mlHit M F g Key A)
  ind_cca A := (le_min ((xwing_indcca_of_x25519 M F g Key hM A).trans_eq (by ring))
    (xwing_indcca_of_mlkem M F g Key hM A)).trans (min_add_le_add_max _ _ _ _)
  ...
```

The assumption is three problems, X25519's strong Diffie-Hellman, ML-KEM-768's C2PRI and
ML-KEM-768's IND-CCA, with one adversary each. Its advantage is the smaller of the two routes', so
the bound is small if either half holds, and the slack is the larger guessing term. `le_min` and
`min_add_le_add_max`, `min (a + c) (b + d) ≤ min a b + max c d`, combine them.
`xwingSuite_ind_bound` replaces the slack by `max (q₁ / |F|) ((q₁ + q₂) / |SS|)`. The ANO-CCA field
is proved in the same model from X-Wing's IND-CCA, twice, and the first half's `openAnoAdvantage`
(`xwing_ano_cca`, section 6.7); its slack is the two IND-CCA slacks.

### 13.6 What it does not cover

- the random oracle is classical. A quantum adversary can query SHA3-256 in superposition, the
  quantum random oracle model (QROM), which sections 12 and 13 do not cover. Section 13 removes
  X25519 from the assumption; the classical oracle stays
- `Unlinkability.lean`'s game runs the suite's KEM with the function `H`, so its bound covers
  suites in the standard model and leaves out X-Wing's, and `UnlinkabilityROM.lean` proves
  unlinkability for X-Wing's suite in the random oracle model (section 7)
- the curve, SHA3-256 and ML-KEM's decryption failures are not modeled in sections 12 and 13;
  `XWingErr.lean` adds a correctness error to the route of section 13, and `SpecSuites.lean` uses
  X25519 on byte strings (section 7)
