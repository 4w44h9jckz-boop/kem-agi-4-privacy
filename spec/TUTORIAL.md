# The Lean specification: a tutorial

This repository's specification is written in Lean 4, a programming language whose type checker
also checks mathematical proofs. This tutorial walks through it for a reader who knows some
programming and what a key encapsulation mechanism (KEM) is, but has not used Lean or any proof
assistant. Each Lean idea is introduced where the specification first uses it, with short excerpts
quoted from the files, so you can read along with the files open. It ends with commands to run,
exercises, and a walk through the security proofs. Reading takes about two hours.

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
| `spec/vcvio/Privacy/XWingSuite.lean` | X-Wing as a suite in the random oracle model, its IND-CCA field proved from either half | |
| `spec/vcvio/Privacy/Unlinkability.lean` | the receiver-unlinkability game and the bound it should meet | |
| `spec/vcvio/Privacy/Toy.lean`, `spec/vcvio/SwapERC.lean` | toy suites of the ERC's type, and a measured swap into them (commit `346722b`) | |

Status in one paragraph: everything in `spec/lean` is proved, about functional correctness only.
The VCVio layer proves some statements, among them four security theorems: a hybrid in X-Wing's
shape is IND-CCA if its first half is (section 10), and if its second half is, given the first
half's ciphertext second-preimage resistance (section 11); and X-Wing itself, with a random
oracle, from X25519's strong Diffie-Hellman (section 12) or from ML-KEM-768 alone (section 13),
which together fill X-Wing's suite record's IND-CCA field. It assumes others by citing published
proofs, and
writes down two statements that are not proved: the hybrid's ANO-CCA from its halves, and receiver
unlinkability. Section 7 has the exact table.

## 1. Getting set up

Install elan, Lean's toolchain manager, following the Lean documentation. Each package has a
`lean-toolchain` file naming `leanprover/lean4:v4.36.0`; elan fetches that version the first time
you run `lake` (Lean's build tool) in the package. If `lake` is not on your `PATH`, use its full
path, for example `/root/.elan/bin/lake` as in `spec/vcvio/README.md`.

Build the core model and run its checks:

```bash
cd spec/lean
lake build
lake env lean Axioms.lean
```

`lake build` compiles `PQSAP.lean` and `Lists.lean` and prints the result of every `#eval` line as
`info: PQSAP.lean:270:0: true` and so on. `lake env lean <file>` runs one file with the package's
compiled modules in scope; that is how the check files (`Axioms.lean`, `Swap.lean`, `Trace.lean`)
are run.

Two ways to experiment while reading:
- Open `spec/lean` (or `spec/vcvio`) as a folder in VS Code with the Lean 4 extension. Put the cursor
  inside a proof and the side panel shows the current goal: what is left to prove.
- Write a scratch file anywhere, say `/tmp/Scratch.lean`, starting with `import PQSAP` and
  `open PQSAP`, and run `lake env lean /tmp/Scratch.lean` from `spec/lean`. Three commands ask Lean
  questions: `#check e` prints the type of `e`, `#print d` prints the definition `d`, and `#eval e`
  runs `e`.

## 2. Part one: a KEM and a stealth-address protocol (`PQSAP.lean`)

### 2.1 Reading a Lean file

`/- ... -/` is a comment, `--` a line comment, `/-- ... -/` a docstring attached to the next
declaration, and `/-! ... -/` a section heading. `namespace PQSAP` prefixes every name in the file,
so the theorem `scan_correct` is really `PQSAP.scan_correct`; another file writes `open PQSAP` to use
the short names. `PQSAP.lean` uses ASCII syntax (`->`, `forall`, `Prod A B`); the other files use
the equivalent Unicode (`→`, `∀`, `A × B`). Section 9 has a table.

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

A `structure` is a record type with named fields. Two things are new compared with most languages:

- **Types are values.** `PK : Type` says the field `PK` is itself a type. A particular KEM fills it
  in: `Nat` for a toy, a group for X25519.
- **Field types can mention earlier fields.** `keygen : Coins -> Prod PK SK` is a function from
  that KEM's coins to a pair of that KEM's keys. For `K : KEM`, `K.keygen` has type
  `K.Coins -> Prod K.PK K.SK`.

`Prod PK SK` is the type of pairs (also written `PK × SK`); `(a, b)` builds one, and `.1` and `.2`
take it apart. Note the order: `encaps` returns the shared secret first and the ciphertext second.

Why "explicit randomness"? A Lean function is a mathematical function: same input, same output. A
randomized algorithm is modelled as a function of its coins, and the caller chooses the coins. Part
three gets randomness back by sampling the coins uniformly. `decaps` returns a secret for every
ciphertext; there is no failure in this model.

### 2.3 Correctness is a `Prop`

```lean
/-- Perfect correctness: decapsulating an honest encapsulation under an honest
key pair returns the encapsulated shared secret. -/
@[reducible] def KEM.Correct (K : KEM) : Prop :=
  forall (kc ec : K.Coins),
    K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
      = (K.encaps (K.keygen kc).1 ec).1
```

- `def KEM.Correct (K : KEM) : Prop := ...` defines a function from KEMs to `Prop`. Because the
  name starts with `KEM.`, you can write `K.Correct` for any `K : KEM` ("dot notation").
- `Prop` is the type of **statements**. `K.Correct` is the statement "for all key-generation coins
  `kc` and encapsulation coins `ec`, decapsulating with the secret key from `kc` the ciphertext made
  under the public key from `kc` with `ec` gives the secret that encapsulation produced". Defining it
  proves nothing: it only names the statement. A **proof** of it is a separate object.
- `forall (kc ec : K.Coins), ...` quantifies over all coins. `Nat` is infinite, so no program could
  check this by trying every input; it has to be proved.
- `@[reducible]` lets Lean unfold the definition whenever it needs to. It matters most for the toy
  KEMs below, also marked `@[reducible]`: it is how Lean sees that `toyA.Coins` is `Nat`, so the
  numeral `5` is accepted as coins. Copy `toyA` under another name with a plain `def` and `#eval`
  on it fails with "failed to synthesize instance of type class `OfNat ... 5`".

This is the KEM's only property in part one and two: perfect correctness. The file's header says
why that is a simplification: ML-KEM has a small decryption-failure probability.

### 2.4 Laws inside structures, and type classes

The spend scheme (ERC-5564's scheme 1, `P_stealth = P_spend + s_h * G`) is another structure:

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

The field `homomorphic` has a `Prop` as its type, so its value is a **proof**: you cannot build a
`SpendScheme` without proving that tweaking the private key then taking the public key equals
tweaking the public key. Structures bundle data with the laws the data must satisfy, and theorems
later use the law by name (`S.homomorphic`).

`decEq : DecidableEq Pub` is an algorithm that decides whether two public keys are equal.
`attribute [instance]` registers it with Lean's **type classes**, the mechanism that finds such
algorithms automatically: whenever code compares two `S.Pub` values, Lean uses `S.decEq` without
being told.

### 2.5 The protocol, once for any KEM: `section`, `variable`, and `Bool`

```lean
section SAP

variable (K : KEM) (S : SpendScheme) (D : Derive K.SS S.Tweak)
```

`variable` declares names that every declaration until `end SAP` may use; Lean adds the ones a
declaration uses as its first arguments. `D`'s type mentions `K` and `S`: a `Derive K.SS S.Tweak`
holds the two derivations from `K`'s shared secret, the tweak and the 1-byte view tag. Round
brackets make these **explicit** arguments, so callers pass them. Asking Lean confirms it:

```text
#check @send
send : (K : KEM) → (S : SpendScheme) → Derive K.SS S.Tweak → MetaAddress K S → K.Coins → Announcement K S
```

The sender builds a structure value with `{ field := value, ... }`:

```lean
/-- Sender: encapsulate to the viewing key, tweak the spending key. -/
def send (m : MetaAddress K S) (c : K.Coins) : Announcement K S :=
  { ct := (K.encaps m.view c).2
    tag := D.tag (K.encaps m.view c).1
    stealth := S.tweakPub m.spend (D.tweak (K.encaps m.view c).1) }
```

`K.encaps m.view c` appears three times. Since Lean functions are pure, it is the same value each
time: the ciphertext, and the tag and tweak derived from the one shared secret.

The scanner returns a `Bool`, not a `Prop`:

```lean
/-- Scanner: decapsulate, check the view tag, then the stealth address. -/
def scan (vsk : K.SK) (spendPub : S.Pub) (a : Announcement K S) : Bool :=
  D.tag (K.decaps vsk a.ct) == a.tag
    && decide (S.tweakPub spendPub (D.tweak (K.decaps vsk a.ct)) = a.stealth)
```

`Bool` has two values, `true` and `false`, and is computed by running code. `Prop` is a statement,
established by proof. `==` and `&&` are Boolean operations; `x = y` is a `Prop`, and
`decide (x = y)` turns it into a `Bool` using the decision algorithm that `S.decEq` provides. Code
that runs (`scan`) returns `Bool`; things we prove (`K.Correct`) are `Prop`; and a theorem about code
says something like `scan ... = true`, which is a `Prop` about a `Bool`.

### 2.6 The first theorem

```lean
/-- Correctness of scanning, from the KEM's correctness alone. -/
theorem scan_correct (hK : K.Correct) (kc ec : K.Coins) (ssk : S.Priv) :
    scan K S D (K.keygen kc).2 (S.pub ssk) (send K S D (metaOf K S kc ssk) ec) = true := by
  have h := hK kc ec
  simp [scan, send, metaOf, h]
```

The shape is `theorem name (arguments) : statement := proof`. Read the arguments as "for every":
for every KEM `K`, spend scheme `S` and derivation `D` (the section variables), if `K` is correct
(`hK`), then for all coins and every spending key, scanning the honest announcement with the honest
viewing key returns `true`.

A hypothesis is just an argument whose type is a `Prop`. `hK : K.Correct` is a proof of a
`forall`, and a proof of a `forall` is a function: `hK kc ec` is the proof of the equation for those
particular coins.

`by` switches to **tactic mode**: instead of writing the proof object by hand, you give commands
that build it.
- `have h := hK kc ec` adds the fact `h` (decapsulation returns the encapsulated secret) to the
  context.
- `simp [scan, send, metaOf, h]` simplifies the goal: it unfolds the three definitions, rewrites with
  `h`, and keeps going with Lean's library of simplification lemmas. Once `decaps` is rewritten, both
  checks compare a value with itself, `x == x` and `decide (y = y)` become `true`, and so does
  `true && true`. The goal becomes `true = true`, which `simp` closes.

`spend_correct`, just below it, has the same shape and adds `S.homomorphic` to the `simp` list: the
law stored in the structure is used as a rewrite rule.

### 2.7 What "the kernel checks it" means

When Lean accepts a theorem, the tactic script has produced a **proof term**, an expression whose
type is the statement. A small, separate program, the **kernel**, then type-checks that term from
scratch. Tactics such as `simp` are large and untrusted: if one produced a wrong term, the kernel
would reject it. What you trust is the kernel, the axioms the proof uses (section 5 shows how to
list them), and one thing no checker can do for you: that the definitions say what the ERC means.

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

`def ... : KEM where` builds a value of the structure field by field; `keygen c := ...` defines the
function field with argument `c`. Keys, ciphertexts and coins are pairs, one half per KEM, and the
shared secret is a combiner `comb` applied to both secrets and both ciphertexts. (The docstring
notes that X-Wing's combiner also binds the X25519 public key, which this `hybrid` omits.)

```lean
theorem hybrid_correct (K1 K2 : KEM) (Out : Type)
    (comb : K1.SS -> K2.SS -> K1.CT -> K2.CT -> Out)
    (h1 : K1.Correct) (h2 : K2.Correct) : (hybrid K1 K2 Out comb).Correct := by
  intro kc ec
  simp only [hybrid, h1 kc.1 ec.1, h2 kc.2 ec.2]
```

- The goal `(hybrid K1 K2 Out comb).Correct` unfolds to `forall kc ec, ...`. **`intro kc ec`** says
  "let `kc` and `ec` be arbitrary": it moves them into the context and leaves the equation for them.
- **`simp only [...]`** simplifies with only the listed facts: unfold `hybrid`, then rewrite each
  half's decapsulation with that half's correctness at its half of the coins. Both sides become
  `comb` of the same four arguments.

The statement: a hybrid is correct whenever both halves are, for any combiner. This is correctness
only; the security of hybrids is part three's business.

### 2.9 Agility: types that depend on values, and implicit arguments

```lean
structure Agile (Suite : Type) (S : SpendScheme) where
  kem : Suite -> KEM
  derive : (s : Suite) -> Derive (kem s).SS S.Tweak
```

`(s : Suite) -> Derive (kem s).SS S.Tweak` is a **dependent function type**: the type of the result
depends on the value of the argument. Suite `s`'s derivation takes suite `s`'s shared-secret type.
The docstring draws the consequence: a ciphertext's type depends on its suite, so one suite's
ciphertext cannot even be given to another suite's decapsulation. On bytes, binding `suite_id` in
the KDF plays that role.

```lean
structure Envelope {Suite : Type} {S : SpendScheme} (A : Agile Suite S) where
  suite : Suite
  body : Announcement (A.kem suite) S
```

Curly braces mark **implicit arguments**: Lean infers them, here from the type of `A`, so you write
`Envelope A`, not `Envelope Suite S A`. `#check @Envelope` (with `@`) shows them all. The field
`body` has a type that depends on the field `suite`.

```lean
theorem agile_scan_correct {Suite : Type} {S : SpendScheme} (A : Agile Suite S)
    (s : Suite) (hs : (A.kem s).Correct) (kc ec : (A.kem s).Coins) (ssk : S.Priv) :
    scan (A.kem s) S (A.derive s) ((A.kem s).keygen kc).2 (S.pub ssk)
      (agileSend A s (metaOf (A.kem s) S kc ssk) ec).body = true :=
  scan_correct (A.kem s) S (A.derive s) hs kc ec ssk
```

There is no `by`: the proof is a term, `scan_correct` applied to arguments like a function. This is
the point of the design: the SAP's proof is reused, unchanged, for every suite whose KEM is correct.

### 2.10 Toy KEMs, `exact`, and definitional unfolding

The toys are insecure on purpose (the public key is the secret key); they exist so the generic
definitions can run.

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

After `intro kc ec` the goal, as Lean displays it, is

```text
kc ec : toyA.Coins
⊢ toyA.decaps (toyA.keygen kc).snd (toyA.encaps (toyA.keygen kc).fst ec).snd = (toyA.encaps (toyA.keygen kc).fst ec).fst
```

(`.fst` and `.snd` are `.1` and `.2`). Computing it by hand: `keygen kc = (kc, kc)`,
`encaps kc ec = (ec, ec + kc)`, so the goal is `ec + kc - kc = ec`. **`exact e`** closes a goal with
a term `e` whose type matches it, and "matches" includes unfolding definitions. Lean's library has
`Nat.add_sub_cancel : ∀ (n m : Nat), n + m - m = n`, so `Nat.add_sub_cancel ec kc` is exactly the
proof. To see the unfolding, add a `show` step, which restates the goal in a form Lean must accept as
the same:

```lean
example : toyA.Correct := by
  intro kc ec
  show ec + kc - kc = ec
  exact Nat.add_sub_cancel ec kc
```

Two facts about `Nat` arithmetic matter for the toys. Subtraction stops at zero (`3 - 5 = 0`), and
division by zero gives zero. The third toy KEM works around the second:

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

`Nat.mul_div_cancel` needs a proof that the divisor is positive; `Nat.succ_pos kc` proves
`0 < kc + 1`. Exercise 1 removes the `+ 1` and reads the error.

`toyB` is the same idea over `Int`, with other types for every field: the SAP does not care. The
hybrid toy reuses `hybrid_correct`, with `_` for an argument Lean can fill in:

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

`inductive` declares a type by listing its constructors; here it is an enumeration with values
`Suite.a`, `Suite.b`, `Suite.ab`, `Suite.c`. Where the expected type is known, `.a` is short for
`Suite.a`. `deriving DecidableEq, Repr` asks Lean to generate an equality test and a printer.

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

Both fields are defined by **pattern matching**: one case per constructor. Lean checks that the
cases are exhaustive, so adding a constructor without a case is an error. `fun (ss : Nat) => ss` is
an anonymous function. `suites_correct` is a proof by cases written the same way: for each suite,
the proof that its KEM is correct.

`example` is a declaration without a name: Lean checks it and throws it away. The file uses one to
show the swap: the SAP theorem holds for every suite, with no per-suite SAP proof.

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

`#eval` runs code and prints the result; `lake build` shows it as `info: PQSAP.lean:270:0: true`.
These are tests, not proofs: each checks one input, and its result comes from running the code, not
from the kernel.

`spec/lean/Trace.lean` runs the toy suites on fixed inputs and prints 364 lines such as

```text
sap a kc=0 ec=0 ssk=11 ct=0 tag=0 stealth=11 scan=true key=11 wrong=true
```

`wallet/src/toy.rs` ports the toys to Rust and runs them through the wallet crate's generic SAP and
pool code; `wallet/tests/differential.rs` compares its lines with Lean's recorded output
(`wallet/tests/fixtures/lean_trace.txt`), and `wallet/scripts/differential.py` reruns both live. A
match is evidence that the crate's generic code computes what the specification computes on those
inputs; it is not a proof about the Rust code.

The `wrong=` column scans with a wrong viewing key. It is `true` on 57 lines, because the toys are
insecure: with `ec = 0`, toy A's ciphertext is `kc`, and the wrong key `kc + 1` decapsulates it to
`kc - (kc + 1) = 0`, the right secret, since subtraction stops at zero. Correctness theorems say
nothing about wrong keys.

### 2.13 A second protocol shape: `Option` and the pool

Section 7 of the file reuses the KEM interface for a pool that seals a note's opening (Railgun's
shape). The note is sealed with an authenticated encryption scheme:

```lean
structure AEAD (Key : Type) where
  PT : Type
  CT : Type
  enc : Key -> PT -> CT
  dec : Key -> CT -> Option PT
```

`Option PT` is Lean's type for "a `PT`, or nothing": its values are `some m` and `none`. Decryption
returns `none` on failure, and correctness (`AEAD.Correct`) says `A.dec k (A.enc k m) = some m`.
`structure AEAD (Key : Type)` is a structure with a parameter: an `AEAD Nat` is keyed by `Nat`. In
`section Pool`, `variable (K : KEM) (A : AEAD K.SS)` keys the AEAD by the KEM's shared secret.
`poolSend` encapsulates to the receiver and seals the opening under the secret; the receiver
decapsulates and opens:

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

The proof is the same two lines as `scan_correct`, with the AEAD's correctness added. The two
`#eval` lines at the end of the file print `some 42`.

## 3. Part two: the ERC's lists (`Lists.lean`)

`Lists.lean` models the ERC draft's lists (`erc/erc-agile-kem-suites.md`, cited by section in the
file's comments) on top of the agile SAP. Its header lists what is modelled and proved; read it
first. Everything here is functional correctness and bookkeeping; no probability yet.

### 3.1 The data: lists and dependent pairs

```lean
structure Meta {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  spends : List (Prod P.Id S.Pub)
  suites : List (Sigma fun s => (A.kem s).PK)
```

`List T` is an ordered list: `[x, y]`, `x :: l` (put `x` in front of `l`), `l1 ++ l2` (append). A
meta-address is two lists in the receiver's order of preference: spending schemes with their keys,
and suites with their viewing keys.

`Sigma fun s => (A.kem s).PK` is a **dependent pair**: a suite `s` together with a public key of
suite `s`'s type. An ordinary pair cannot hold this, because the key's type changes with the suite.
It is written `⟨.ab, pk⟩`, and `e.1` and `e.2` are its parts.

A sender's policy is data too, and the theorems quantify over all of them, so they hold for every
deny list:

```lean
structure Sender {Suite : Type} {S : SpendScheme} (A : Agile Suite S) (P : Spending S) where
  supports : Suite -> Bool
  deny : List Suite
  keyOk : (s : Suite) -> (A.kem s).PK -> Bool
  supportsSpend : P.Id -> Bool
  denySpend : List P.Id
```

### 3.2 The sender: `find?` and `match`

The section's variables use all three kinds of brackets:

```lean
variable {Suite : Type} [DecidableEq Suite] {S : SpendScheme}
  (A : Agile Suite S) (P : Spending S) {Key : Type} (N : AEAD Key)
  (noteKey : (s : Suite) -> (A.kem s).SS -> Key)
```

Round brackets are explicit, curly brackets implicit (inferred from other arguments), and square
brackets are **instance arguments**, found by type-class search. `[DecidableEq Suite]` is needed to
decide whether a suite is in a deny list.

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

`l.find? p` returns `some x` for the first `x` in `l` with `p x = true`, and `none` if there is
none:

```lean
#eval [3, 8, 5].find? (fun n => n > 4)   -- some 8
#eval [3, 1, 2].find? (fun n => n > 4)   -- none
```

`Sender.acceptsEntry A P w` is a partial application: the function still waiting for the entry.

```lean
def pay (w : Sender A P) (m : Meta A P) (coins : (s : Suite) -> (A.kem s).Coins)
    (note : N.PT) : Option (Payment A P N) :=
  match chooseSuite A P w m.suites, chooseSpend A P w m.spends with
  | some e, some sp => some (payUnder A P N noteKey e.1 e.2 sp.1 sp.2 note (coins e.1))
  | _, _ => none
```

`match ... with` pattern-matches on both choices at once; `_` matches anything. If either choice is
`none`, there is no payment: the ERC's "no fallback". `coins` gives fresh randomness for whichever
suite is chosen, a dependent function again. `payUnder` is the generic `send` of part one, the
chosen scheme's address, and the note sealed under a key from the shared secret.

### 3.3 The scanner

`scanKey` tries one viewing key: decapsulate, check the view tag (`if ... then ... else none`), then
try each spending scheme's address in turn. `scanAll` tries every key the receiver holds for the
payment's suite:

```lean
def scanAll (r : Receiver A P) (p : Payment A P N) : Option (Found P N) :=
  (r.keys p.suite).findSome? (scanKey A P N noteKey r p)
```

`l.findSome? f` returns the first `some` that `f` produces on the elements of `l`.

### 3.4 Small proofs: `cases`, `obtain`, `rw`

`pay_eq` says that a payment, if made, is `payUnder` of the two choices:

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

- `exists e sp, X /\ Y /\ Z` reads "there are `e` and `sp` such that X and Y and Z".
- `unfold pay at h` replaces `pay` in the hypothesis `h` by its definition.
- **`cases he : x with | none => ... | some e => ...`** splits the proof into one case per
  constructor of the `Option`, and `he` records which case holds.
- In the `none` cases, `h` says `none = some p`. `simp ... at h` reduces it to `False`, and a false
  hypothesis closes the goal.
- `⟨e, sp, rfl, rfl, h.symm⟩` builds the proof of the existential and the conjunctions in one go.
  `rfl` proves `a = a`; `h.symm` turns `a = b` into `b = a`.

`pay_not_denied` uses it:

```lean
  obtain ⟨e, sp, he, hs, rfl⟩ := pay_eq A P N noteKey w m coins note p h
  have h1 := chooseSuite_accepts A P w _ e he
  have h2 := chooseSpend_accepts A P w _ sp hs
  exact ⟨h1.1, h1.2.1, sp, hs, h2⟩
```

**`obtain ⟨...⟩ := proof`** takes an existential or a conjunction apart and names the pieces. The
pattern `rfl` in the last position substitutes `p := payUnder ...` everywhere. `h1.2.1` takes the
middle part of `X /\ Y /\ Z`, which Lean reads as `X /\ (Y /\ Z)`.

`no_payment_if_all_denied` shows **`rw`**:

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

`List.find?_eq_none` is the library fact
`List.find? p l = none ↔ ∀ (x : α), x ∈ l → ¬p x = true`. `rw [lemma]` rewrites the goal with it
once, exactly where it matches, turning "the search finds nothing" into "no element passes". Then
`intro x hx` takes an arbitrary listed entry, and `simp` uses `h x hx` (it is denied) to show it
fails the test. `simp` rewrites as far as it can with many lemmas; `rw` makes one rewrite you chose.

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

In words: assume every listed suite's KEM is correct (`hA`) and the AEAD is correct (`hN`). Take any
sender `w`, a receiver whose keys come from coins `kc`, who also keeps older viewing keys and
retired spending keys, and any payment `p` the sender made to that receiver's meta-address. Then the
scanner finds something, `f`; `f`'s one-time key opens the address paid; and the note opens to the
note sent.

The proof begins by taking the payment apart:

```lean
  obtain ⟨e, sp, he, hsp, rfl⟩ := pay_eq A P N noteKey w _ coins note p h
  have hem := List.mem_of_find?_eq_some he
  have hspm := List.mem_of_find?_eq_some hsp
  simp only [listMeta, List.mem_map] at hem hspm
  obtain ⟨s, hs, rfl⟩ := hem
  obtain ⟨x, hx, rfl⟩ := hspm
  have hK := hA s hs (kc s) (coins s)
```

The chosen entries are members of the meta-address's lists (`mem_of_find?_eq_some`). Those lists are
`map`s of the receiver's suites and spending keys, so the chosen suite entry is suite `s`'s
advertised key for some listed `s`, and the chosen spending entry comes from some `x` in `spends`.
`hK` is suite `s`'s correctness at the coins used.

The core step, inside `have hkey : ... := by`, proves that the advertised key's attempt, `scanKey`,
finds a good result:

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

- The `simp only` rewrites decapsulation with `hK`, so the view-tag check compares a tag with itself
  (`beq_self_eq_true`) and the `if` takes its `then` branch (`ite_true`).
- **`refine e`** is `exact` with holes: each `?_` in `e` becomes a new goal. `findSome_spec`, proved
  earlier in the file, says that `findSome?` finds something if some element gives a result, and
  that what it finds has every property all results have. The two holes are those two obligations.
- `·` focuses on one goal at a time.
- `split at hy` splits on the `if` inside `hy`; in the `then` case it adds the `if`'s condition (the
  address matches) as a hypothesis. `cases hy` on `some {...} = some f` makes `f` that record; on
  `none = some f` it closes the impossible case.
- `rw [S.homomorphic]` uses the spend scheme's law, after which **`assumption`** finds the goal among
  the hypotheses. `exact hN _ _` is the AEAD's correctness.

The last lines use `findSome_head`: the advertised key is first in the receiver's list, so `scanAll`
returns what that key found.

### 3.6 Spending schemes and separation

`ercSpending` models the ERC's spending schemes `0x01` (the stealth key's own address) and `0x02`
(the account whose initial signer that address is). `Separated` says two schemes never give the same
address, and the proof that the ERC's two are separated, assuming no key address is an account
address, shows case analysis on two enumerations:

```lean
  intro i j p q hij
  cases i <;> cases j
  · rfl
  · exact absurd hij (h p q)
  · exact absurd hij.symm (h q p)
  · rfl
```

`t1 <;> t2` runs `t2` on every goal `t1` produces, so `cases i <;> cases j` gives four goals, one per
pair of schemes. Equal schemes: `rfl`. Different schemes: the hypothesis `hij` (the addresses are
equal) contradicts `h`, and `absurd : a → ¬a → b` derives anything from a contradiction.
`pay_found_under_chosen` uses separation to show the scanner reports the scheme the sender chose.

### 3.7 Non-interference and the pause rule

`pay_noninterference` says a payment under the first accepted suite `e` depends only on `e`'s entry:
the entries before it matter only in not being accepted, those after not at all.
`scan_noninterference` says the scanner's answer depends only on the payment's suite's keys and the
spending keys:

```lean
theorem scan_noninterference (r1 r2 : Receiver A P) (p : Payment A P N)
    (hk : r1.keys p.suite = r2.keys p.suite) (hs : r1.spends = r2.spends) :
    scanAll A P N noteKey r1 p = scanAll A P N noteKey r2 p := by
  have hkey : scanKey A P N noteKey r1 p = scanKey A P N noteKey r2 p := by
    funext vsk
    simp only [scanKey, hs]
  simp only [scanAll, hk, hkey]
```

`funext vsk` proves two functions equal by proving them equal at an arbitrary argument `vsk`. The
line `omit [DecidableEq Suite] in` above this theorem removes a section variable it does not need.

These are the functional halves of the ERC's argument that adding a suite does not weaken the
others. The probabilistic half (a reduction against one suite that simulates all the others) is not
stated here; the file's header says so.

The pause rule after a signature-break notice is a small function and two theorems:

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

After a notice (`true`) with no authenticated change (`false`), any entry other than the trusted one,
removals and reorderings included, gives no payment.

The registry may also hold a commitment to the meta-address, which the receiver delivers off chain
(ERC Section 4.1). `Registered E C` is either kind of entry, and `resolve` is the sender's check:

```lean
def resolve : Registered E C -> Option E -> Option E
  | .plain e, _ => some e
  | .commitment c, some d => if commit d = c then some d else none
  | .commitment _, none => none
```

Each line of the `match` is one case: a plain entry is used as it is; a commitment uses the
delivered meta-address only if its commitment is the registered one; and with nothing delivered
there is nothing to use. `payCommitted_matches` shows that a payment under a commitment comes
from such a meta-address. `pay_found_committed` shows that `pay_found` still holds for it, and
`pause_committed` that the pause rule applies unchanged. The commitment is an abstract function
`commit`, so the model does not say how hard it is to find two meta-addresses with one
commitment. The file ends with `#eval` checks of the sender's choice, the scanner and the pause
rule on toy data.

## 4. The measured swap (`Swap.lean`, commit `75ec0de`)

The claim under test: adding a suite is a new KEM, its correctness proof and one case in each table,
and nothing else changes. Commit `75ec0de` added the fourth toy suite, `.c`, with 19 added lines, all
in `spec/lean/PQSAP.lean`: `toyC`, `toyC_correct`, the constructor `| c`, and one case in each of
`suites.kem`, `suites.derive` and `suites_correct`. See it with `git show 75ec0de`.

`Lists.lean` did not change, because every statement there quantifies over any suite type or any
agile family, and its demo receiver answers `[]` for suites it does not name (`| _ => []`).
`Swap.lean` is the check: the list theorems apply to `.c` as they stand, and the code runs with it.

```lean
/-- The new suite's correctness is the only proof it brings. -/
example : (suites.kem .c).Correct := suites_correct .c

/-- Every payment to a receiver listing `.c` first is found and spendable, and found under
the spending scheme the sender chose: the theorems of Lists.lean, unchanged. -/
example := toy_pay_found [Suite.c, Suite.a]
example := toy_pay_found_under_chosen [Suite.c, Suite.a]
```

`example := toy_pay_found [Suite.c, Suite.a]` applies the theorem to its first argument only; Lean
checks that this much type-checks. `lake env lean Swap.lean` prints:

```text
some (PQSAP.Suite.c)
some (PQSAP.Suite.a)
some (PQSAP.SpendId.eoa, 17, some 42)
```

`python3 spec/check_spec.py <lake> --swap 75ec0de` records the commit's diff and checks that it
touches only `PQSAP.lean`, deletes no line, and that `Swap.lean` prints the lines above.

## 5. What is trusted: `Axioms.lean` and `check_spec.py`

Lean's logic has three standard axioms that Mathlib and most Lean developments use: `propext`
(equivalent propositions are equal), `Classical.choice` (the axiom of choice) and `Quot.sound`
(quotient types). Anything beyond them is a reason to look closer. `Axioms.lean` asks, for each
theorem:

```lean
#print axioms PQSAP.scan_correct
#print axioms PQSAP.spend_correct
#print axioms PQSAP.hybrid_correct
```

and Lean answers with lines such as

```text
'PQSAP.scan_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'PQSAP.ercSpending_separated' does not depend on any axioms
```

Two things would show up here. `sorry` is a placeholder that makes Lean accept any statement with a
warning; an `axiom` declaration adds a statement to the logic without proof. In a scratch file
(with the two header lines of section 1):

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

The axiom above is false, and that is the danger of axioms: section 8 builds an incorrect KEM `toyC'`
and proves `Not toyC'.Correct`, and then `toyC'_not_correct (everything_is_correct toyC')` is a proof
of `False`, after which Lean can prove anything. The specification has no `sorry` and no `axiom`.

`spec/check_spec.py` automates the check. It deletes `spec/lean/.lake/build` so the `#eval` output is
printed again, runs `lake build` and `lake env lean Axioms.lean`, and checks that the build succeeds
with no warnings (a `sorry` is a warning), that every `#eval` prints what it should, that every
required theorem is listed, and that each rests only on the three standard axioms. It writes the
result to `bench/results/<date>-lean-spec-check.json`.

What none of this checks: that the definitions model the ERC faithfully, and the modelling choices
themselves (perfect correctness; no bytes, encodings or curves; toy KEMs standing in for real ones).

## 6. Part three: probability and security games (`spec/vcvio`)

Correctness is a property of functions. Security is a property of probabilities: an adversary's
chance of winning a game. `spec/vcvio` uses VCVio, a Lean framework for cryptographic proofs built on
Mathlib, to state the ERC's security requirements for suites. Read `spec/vcvio/README.md` first.

### 6.1 The package

```lean
package pqsapPrivacy where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require VCVio from git
  "https://github.com/Verified-zkEVM/VCV-io" @ "0ac1b41eba007fea9536ebe4818fab228f9b0869"

require pqsap from ".." / "lean"
```

VCVio is pinned to a commit (and pins Mathlib in turn), and the core model is imported by path, so
`PQSAP.KEM` here is the same type as in part one. `autoImplicit false` makes Lean reject an
undeclared name instead of silently turning it into an implicit argument. The files here use Unicode
notation and Mathlib's: `ℝ≥0∞` is the non-negative reals with infinity, where probabilities and
advantages live; `•` is scalar multiplication.

### 6.2 Programs that flip coins: `OracleComp`, `ProbComp`, `$ᵗ`

In VCVio, `OracleComp spec α` is a program that returns an `α` and may query the oracles described by
`spec`. It is syntax: a tree whose nodes are queries and whose branches are the possible answers. It
does not say how the oracles answer; that comes later. `ProbComp α` is the special case whose only
oracle is uniform choice, so a `ProbComp α` is a randomized program returning `α`. `$ᵗ T` samples
uniformly from the type `T`, which needs an instance `SampleableType T`.

VCVio's KEM interface returns its outputs inside such programs:

```lean
structure KEMScheme (m : Type → Type u) [Monad m] (K PK SK C : Type) where
  /-- Sample a public/secret key pair. -/
  keygen : m (PK × SK)
  /-- Encapsulate under a public key, producing a ciphertext and the shared key it carries. -/
  encaps : PK → m (C × K)
  /-- Decapsulate a ciphertext under a secret key, returning `none` on rejection. -/
  decaps : SK → C → m (Option K)
```

(from `VCVio/CryptoFoundations/KeyEncapMech.lean` in VCVio). `m` is the kind of computation, a
**monad**: `ProbComp`, or `OracleComp` with more oracles. Here `K` is the shared-key type, not a KEM.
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

- `do` blocks sequence steps; `let c ← $ᵗ K.Coins` draws `c` uniformly; `return` ends with a value.
- `encaps` swaps the pair, because VCVio's order is (ciphertext, key) and the core model's is
  (secret, ciphertext).
- `decaps` wraps the result in `some`: the core KEM never rejects.
- `noncomputable` means Lean generates no executable code for the definition; the definitions here
  exist to be reasoned about, not run. Anything that contains a probability (a real number) must be
  marked so, such as `ERCSuite.ofCited` below.

### 6.3 `evalDist` and perfect correctness

A program becomes probabilities through `evalDist`, which gives the distribution of its output as a
Mathlib measure: a function from sets of outputs to probabilities. VCVio packages a semantics as a
**runtime**: `ProbCompRuntime.probComp` for plain randomized programs, and
`ProbCompRuntime.rom spec` for programs that also query a random oracle, answered by a table sampled
lazily as queries arrive. VCVio defines correctness as an experiment:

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

"The experiment returns `true` with probability 1." The bridge proves it from part one's correctness:

```lean
/-- Functional correctness gives VCVio's perfect correctness of the bridged KEM. -/
theorem KEM.toScheme_perfectlyCorrect (K : KEM) [SampleableType K.Coins] [DecidableEq K.SS]
    (h : K.Correct) : K.toScheme.PerfectlyCorrect ProbCompRuntime.probComp := by
  unfold KEMScheme.PerfectlyCorrect
  rw [ProbCompRuntime.probComp_evalDist, K.toScheme_correctnessExperiment h,
    OracleComp.evalDist_map_const]
  simp
```

The lemma before it, `KEM.toScheme_correctnessExperiment`, shows that with `h` the experiment is
`(fun _ => true) <$> (two uniform draws)`: `<$>` maps a function over a program's result, and this
one ignores the draws and returns `true`. The `rw` line then computes the probability of `{true}` for
a program that always returns `true`, and `simp` finishes. (Its proof uses `congr 1` and `funext` to
step inside the `do` block.)

### 6.4 Security games and advantages

A **security game** is a program that runs an adversary and returns `true` when the adversary wins.
VCVio's IND-CCA game for a KEM:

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

Line by line: generate keys; run the adversary's first phase on the public key; flip the hidden bit
`b`; encapsulate the challenge; sample a random key; run the second phase on the challenge ciphertext
and either the real or the random key; the adversary wins if its guess `b'` equals `b`.

The adversary is a structure with a `State` type and two phases, each an `OracleComp` that may query
a decapsulation oracle. **`simulateQ impl prog`** runs `prog` with every oracle query answered by
`impl`: here, decapsulation with the real secret key, and after the challenge the challenge
ciphertext itself answered with `none`. `runtime.liftProbComp` lifts a plain random draw into the
game's kind of program.

The **advantage** is how far the game's outcome is from a coin toss:

```lean
noncomputable def IND_CCA_Advantage {kem : KEMScheme (OracleComp spec) K PK SK C}
    (runtime : ProbCompRuntime (OracleComp spec))
    (adversary : kem.IND_CCA_Adversary) : ℝ≥0∞ :=
  (runtime.evalDist (IND_CCA_Game runtime adversary)).boolBias
```

`boolBias` is `|Pr[true] - Pr[false]|`. For a game that always finishes it equals
`2 * |Pr[true] - 1/2|` (VCVio's `boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure`), twice
the "advantage over guessing" of some textbooks.

VCVio's ANO-CCA game (`VCVio/CryptoFoundations/KeyEncapMech/ANO.lean`) has the same shape for
anonymity: two key pairs, a hidden bit choosing which public key the challenge is encapsulated
under, decapsulation under either secret key, and the adversary given both the challenge ciphertext
and the encapsulated key ("key-revealing").

### 6.5 The suite type: assumptions as hypotheses, reductions by name

The ERC requires every suite's KEM to be IND-CCA and ANO-CCA with published proofs. `ERCSuite` makes
that a type:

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

(the ANO-CCA fields follow in the same form, then the citation strings `indCited` and `anoCited`.)

- Square-bracket fields are instances, registered with `attribute [instance]` below the structure.
- `correct` is part one's correctness, a proof.
- `model` says where the security games run. In the standard model they run the KEM itself. In
  the random oracle model they run a version of the KEM whose hash function is a query to a
  random oracle (section 12), so the scheme and the runtime are part of the model:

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

  `spec` lists the oracles the scheme may query, `runtime` says how a game runs them, and
  `real` answers them as the suite itself does: with the hash function. The three equations are
  proofs that, answered by `real`, the scheme is the suite's KEM step by step. Without them a
  model could pair the suite with a game about some other KEM. `SecModel.standard K` is the
  standard model: no oracle but coins, `scheme` is `K.toScheme`, and the equations hold because
  simulating with the identity changes nothing (`simulateQ_id'`).
- `IndAssumption` is the type of the assumption's adversaries: for a proved reduction, adversaries
  against an underlying problem; for a cited property, the KEM's own adversaries (section 6.6). It
  is `Type 1`, a "bigger" universe of types, because adversaries are structures that themselves
  contain a type (`State`).
- `ind_cca` is a proved inequality: for every IND-CCA adversary `A` against the suite's KEM, its
  advantage is at most the assumption's advantage on the **named reduction** `indReduction A`, plus
  a slack term.

Why "named"? An adversary type says nothing about running time, so a statement "there exists an
adversary `B` against the assumption with `Adv(A) ≤ Adv(B)`" can be met by an inefficient `B` and
says little. A named reduction is a definition a reader can inspect.

Why is the assumption a field, not an `axiom`? An axiom is global and unconditional; if it is false,
the logic proves `False` (section 5), and "every adversary has small advantage" is false for
adversaries with no resource bound. As a field or hypothesis, the assumption is part of each
statement that relies on it: a theorem reads "if this assumption holds, then ...", and
`#print axioms` stays clean. The repository's rule, in `spec/vcvio/README.md`: no assumption is an
`axiom` or a `sorry`.

### 6.6 Citing is assuming: `ERCSuite.ofCited`

For the real suites, IND-CCA and ANO-CCA are cited, not proved here. `ofCited` builds a suite whose
assumption is the KEM's own security:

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

The model is the standard one, the reduction is the identity and the slack is zero, so `ind_cca`
says `Adv(A) ≤ Adv(A) + 0`, which `le_of_eq (add_zero _).symm` proves. This proves nothing about security, on purpose: it makes the KEM's own advantage the
named assumption, so every bound built on the suite shows it by name, next to a citation string Lean
does not check. You can confirm the identity in a scratch file that starts with `import Privacy` and
`open PQSAP`, run from `spec/vcvio`:

```lean
example (K : KEM) [SampleableType K.Coins] [SampleableType K.SS] [DecidableEq K.CT]
    (h : K.Correct) (i a : String) (A : K.toScheme.IND_CCA_Adversary) :
    (ERCSuite.ofCited K h i a).indAdvantage ((ERCSuite.ofCited K h i a).indReduction A)
        + (ERCSuite.ofCited K h i a).indSlack A
      = K.toScheme.IND_CCA_Advantage ProbCompRuntime.probComp A := by
  exact add_zero _
```

`add_zero _` is `x + 0 = x`. Lean accepts it because both sides unfold, by the definitions alone, to
that shape. So the type forces the security terms to be **named**, not to be **true**: the insecure toy suites
of section 6.9 are `ERCSuite`s too.

The list theorems of part two carry over to families of suites. `ercAgile F D` turns a family of
`ERCSuite`s into an `Agile` family, and `erc_pay_found` is one application of `pay_found`, with each
suite's `correct` field as the correctness hypothesis:

```lean
  pay_found (ercAgile F D) P N noteKey suites (fun s _ => (F s).correct) hN w kc older spends
    retired coins note p h
```

`ERCSuite.perfectlyCorrect` likewise gives every suite VCVio's perfect correctness from its `correct`
field.

### 6.7 X25519 and X-Wing (`XWing.lean`)

X-Wing is ML-KEM-768 combined with X25519. X25519 is modelled as a Diffie-Hellman KEM over a group
`G` with scalars `F` and a generator `g`; the curve, its clamping and its encodings are not modelled.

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

`F`, `G` and `g` are section variables: `[CommRing F]`, `[AddCommGroup G]` and `[Module F G]` say
the scalars commute and act on the group, so `c • g` is "`c` times the generator". The goal after
`show` is the Diffie-Hellman equation; Mathlib's `smul_smul : a₁ • a₂ • b = (a₁ * a₂) • b` and
`mul_comm` prove it. `#print axioms` reports that this proof uses no axioms at all.

The anonymity fact proved with no hardness assumption:

```lean
/-- The DH half's ciphertext is `r • g` for a uniform `r`, whatever the public key. -/
theorem dhKEM_ciphertext_eq (pk : G) :
    Prod.fst <$> (dhKEM F g).toScheme.encaps pk = (fun r : F => r • g) <$> ($ᵗ F) := by
  simp
```

This is an equality of programs, stronger than equality of distributions: the ciphertext is computed
without looking at `pk`. `dhKEM_ciphertext_indep` follows by `rw`, and
`dhKEM_ano_experiment_ciphertextOnly` lifts it to VCVio's ANO-CPA experiment for adversaries that see
only the ciphertext (`ciphertextOnly`): the two branches of the experiment are the same program.
This is weak anonymity; the key-revealing ANO-CCA that the ERC requires is not proved for X25519 here.

`hybridRO` defines the hybrid as X-Wing uses it, with the combiner a random oracle:

```lean
abbrev combinerSpec (K₁ K₂ C₂ PK₂ Key : Type) : OracleSpec (K₁ × K₂ × C₂ × PK₂) :=
  (K₁ × K₂ × C₂ × PK₂) →ₒ Key
```

`A →ₒ B` is an oracle taking inputs in `A` and answering in `B`; here the inputs are X-Wing's: both
shared secrets, the second half's ciphertext and public key. `hybridRO A B` is a `KEMScheme` over
`OracleComp (unifSpec + combinerSpec ...)`: programs that may draw randomness (`unifSpec`) and query
the combiner. Its encapsulation:

```lean
  encaps pk := do
    let e₁ ← liftM (A.encaps pk.1)
    let e₂ ← liftM (B.encaps pk.2)
    let k ← (query (spec := unifSpec + combinerSpec K₁ K₂ C₂ PK₂ Key)
      (.inr (e₁.2, e₂.2, e₂.1, pk.2)) : OracleComp _ Key)
    return ((e₁.1, e₂.1), k)
```

`liftM` lifts each half's `ProbComp` into the larger kind of program; each `eᵢ` is a (ciphertext,
key) pair. `query (.inr x)` asks the right-hand oracle of the sum, the combiner, at `x`; the result
is the hybrid's key, returned with both ciphertexts. The secret key also stores the second half's
public key, because the combiner needs it at decapsulation.

The suites themselves are built with `ofCited`:

```lean
noncomputable def mlkem1024Suite (M : KEM) [SampleableType M.Coins] [SampleableType M.SS]
    [DecidableEq M.CT] (hM : M.Correct) : ERCSuite :=
  ERCSuite.ofCited M hM mlkemIndCited mlkemAnoCited
```

ML-KEM is not implemented here: it is a parameter `M : KEM`, and its correctness a hypothesis `hM`.
X-Wing's suite is not built with `ofCited`. `XWing.lean` also defines `hybridFn`, a KEM of part one
with the key `H (ss₁, ss₂, c₂, pk₂)` for a function `H` standing for SHA3-256, and proves that
`hybridRO`, with its oracle answered by `H`, is `hybridFn` (`fn_keygen`, `fn_encaps`,
`fn_decaps`). `xwingSuite`, in `XWingSuite.lean`, is `hybridFn` with its games in the random
oracle model, and section 13.5 shows it.

Four hybrid theorems are proved, each in its own file: IND-CCA from the first half (section 10)
and from the second half given the first half's ciphertext second-preimage resistance (section
11), both in the standard model, and X-Wing's X25519 side (section 12) and ML-KEM side (section
13), both with a random oracle. One is stated in the comment at the top of `XWing.lean`, with its
bound, and is not a Lean theorem yet: ANO-CCA from both halves. The same comment lists what
remains for it. Sections 12 and 13 fill `xwingSuite`'s IND-CCA field together. Section 10's, from
ML-KEM-768, is about `hybridKEM`, whose combiner is keyed by ML-KEM-768's secret, and does not
reach the suite; section 13 is the same direction for the suite's combiner.

### 6.8 Unlinkability: a game, an advantage, an unproved bound

`Unlinkability.lean` states the protocol-level privacy goal: a payment does not reveal which of two
receivers it is for. The derivations (tweak and view tag) are a random oracle, `deriveSpec`.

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

Two receivers get viewing keys and spending keys; the adversary sees both meta-addresses; a hidden
bit picks the receiver; the sender encapsulates to that receiver (`e` is (ciphertext, secret)); the
derivation oracle gives the tweak and tag for the secret; the adversary sees the ciphertext, the tag
and the stealth key, and guesses. It may query the derivation oracle throughout; it has no scanning
or decapsulation oracle in this game.

```lean
noncomputable def unlinkAdvantage (A : UnlinkAdversary s S Tag) : ℝ≥0∞ :=
  ((ProbCompRuntime.rom (deriveSpec s S Tag)).evalDist (unlinkGame s S Tag A)).boolBias
```

The advantage uses the random-oracle runtime. The bound is a **definition**, not a theorem:

```lean
def UnlinkabilityBound (indRed : UnlinkAdversary s S Tag → s.model.scheme.IND_CCA_Adversary)
    (anoRed : UnlinkAdversary s S Tag → s.model.scheme.ANO_CCA_Adversary)
    (queryTerm : UnlinkAdversary s S Tag → ℝ≥0∞) : Prop :=
  ∀ A, unlinkAdvantage s S Tag A
    ≤ 2 * (s.indAdvantage (s.indReduction (indRed A)) + s.indSlack (indRed A) + queryTerm A)
      + (s.anoAdvantage (s.anoReduction (anoRed A)) + s.anoSlack (anoRed A))
```

`UnlinkabilityBound indRed anoRed q` is a `Prop`: the statement that the bound holds for those
reductions. Nothing proves it. It reaches the suite's assumptions through the suite's own fields,
so its right-hand side names only the suite's IND-CCA and ANO-CCA terms and a query term. It is not
a theorem for arbitrary maps `indRed` and `anoRed`; it should become one for the specific reductions
the file's header describes, through four game hops. The header lists what remains: the reductions
as VCVio programs, the hops, the bad-event bound, and a hypothesis that the tweak acts transitively
on public keys. The reductions target the suite's model (`s.model.scheme`), while the game runs the
suite's KEM as a function (`s.kem.toScheme`). For a standard-model suite these are the same. For
X-Wing, whose model is the random oracle model, a proof must first run the game in that model too.

### 6.9 The toy family and the ERC-level swap

`Toy.lean` builds toy suites of the ERC's type from the Diffie-Hellman KEM over `ZMod p` (integers
modulo `p`) with generator 1, so the public key equals the secret key:

```lean
noncomputable def toyERC : ToySuite → ERCSuite
  | .a => ERCSuite.ofCited (dhKEM (ZMod 5) (1 : ZMod 5)) (dhKEM_correct (ZMod 5) 1) toyCited toyCited
  | .b => ERCSuite.ofCited (dhKEM (ZMod 7) (1 : ZMod 7)) (dhKEM_correct (ZMod 7) 1) toyCited toyCited
  | .c => ERCSuite.ofCited (dhKEM (ZMod 11) (1 : ZMod 11)) (dhKEM_correct (ZMod 11) 1) toyCited toyCited
```

`toyCited` says, in its string, that the toys have no IND-CCA or ANO-CCA. Commit `346722b` added
`.c` with three lines, all in `Toy.lean`: the constructor, the `toyERC` case and the derivation case.
`SwapERC.lean` checks that the theorems on families of `ERCSuite`s cover it unchanged:

```lean
example := @ERCSuite.perfectlyCorrect (toyERC .c) (inferInstanceAs (DecidableEq (ZMod 11)))
```

The `@` switches off implicit and instance arguments so they can be given by hand. The theorem needs
`DecidableEq` for the suite's shared-secret type, and `inferInstanceAs (DecidableEq (ZMod 11))` tells
Lean where to find it, since that type is `ZMod 11` once unfolded.

`spec/vcvio/Axioms.lean` runs `#print axioms` on the layer's theorems and definitions; every line
lists only the standard axioms (`dhKEM_correct` lists none).

## 7. Status: proved, assumed, stated

From `spec/vcvio/README.md`, with the Lean names `spec/check_spec.py` records:

| Term | Status | Lean |
|---|---|---|
| A suite's correctness gives VCVio's perfect correctness of its KEM | proved | `KEM.toScheme_correctnessExperiment`, `KEM.toScheme_perfectlyCorrect`, `ERCSuite.perfectlyCorrect` |
| On lists of `ERCSuite`s, every payment under any deny lists is found, under the spending scheme chosen, and its key and note open | proved | `erc_pay_found`, `erc_pay_found_under_chosen`, `toy_erc_*` |
| X25519 (a DH KEM over a module) is correct | proved | `dhKEM_correct` |
| X25519's ciphertext does not depend on the receiver's key; the ciphertext-only ANO-CPA experiment is the same computation for both keys | proved, no hardness assumption | `dhKEM_ciphertext_eq`, `dhKEM_ciphertext_indep`, `dhKEM_ano_experiment_ciphertextOnly` |
| X-Wing is correct if ML-KEM-768 is | proved | `xwingSuite` (by `hybridFn_correct`) |
| ML-KEM's correctness | assumed (a hypothesis) | `hM` in `xwingSuite`, `mlkem1024Suite` |
| ML-KEM-768's and ML-KEM-1024's IND-CCA and ANO-CCA | assumed, cited (FIPS 203 and HHK17; ePrint 2022/1696 and the FIPS 203 conditions of CRYPTREC-EX-3502-2025) | `mlkem1024Suite` through `ERCSuite.ofCited` |
| X-Wing's IND-CCA, the suite's field, in the random oracle model, from either half: ML-KEM-768's IND-CCA alone, or X25519's strong Diffie-Hellman with ML-KEM-768's C2PRI | proved; the oracle classical | `xwingSuite`, `xwingSuite_ind_bound`, from `XWingROM.xwing_indcca_of_x25519` and `XWingROM.xwing_indcca_of_mlkem` with `min_add_le_add_max`; the model's equations `fn_keygen`, `fn_encaps`, `fn_decaps` |
| X-Wing's ANO-CCA | assumed, cited (ePrint 2026/396) | `xwingSuite`'s `ano_cca`, the identity reduction in the random oracle model |
| A hybrid in X-Wing's shape is IND-CCA if its first half is correct and IND-CCA and the combiner is a PRF keyed by the first half's secret, standard model | proved | `hybrid_indcca_of_first`, from `hop_real`, `hop_prf_real`, `hop_prf_rand`, `hop_rand` |
| The same hybrid is IND-CCA if its second half is correct and IND-CCA, its first half is correct and C2PRI, and the combiner keyed by the second half's secret is a PRF, standard model | proved | `hybrid_indcca_of_second`, from `hopSecond_real`, `hopSecond_prf_real`, `prf_false_boolDist_le`, `hopSecond_rand` |
| X-Wing's X25519 side: IND-CCA from X25519's strong Diffie-Hellman and the first half's correctness and C2PRI, the combiner a random oracle, up to a guessing term `preHit` | proved | `XWingROM.xwing_indcca_of_x25519`, from `hop`, `mid_le_flag`, `flag_pre_eq`, `flag_ro_le`, `flag_dec_le` |
| The guessing term is at most `q / \|F\|` for `q` oracle and decapsulation queries before the challenge and a generator of order `\|F\|` | proved | `XWingROM.preHit_le`, from `pre_step`, `pre_keys`, `hit_le`; with the theorem above, `XWingROM.xwing_indcca_of_x25519_bound` |
| X-Wing's ML-KEM side: IND-CCA from the first half's correctness and IND-CCA alone, the combiner a random oracle, up to a guessing term `mlHit` | proved | `XWingROM.xwing_indcca_of_mlkem`, from `hop`, `indccaExp_ml`, `ml_real`, `pr_le_add_boolDist` |
| That guessing term is at most `(q₁ + q₂) / \|SS\|` for `q₁` and `q₂` oracle and decapsulation queries before and after the challenge | proved | `XWingROM.mlHit_le`, from `ml_rand_eq`, `hsGame_bound`, `hs_ideal` and VCVio's `SecretEncoding.prEvent_realImpl_le_add_mul`; with the theorem above, `XWingROM.xwing_indcca_of_mlkem_bound` |
| A hybrid is ANO-CCA if both halves are | stated, not proved | `XWing.lean`'s header |
| SAP receiver unlinkability from the chosen suite's IND-CCA and ANO-CCA, the derivations a random oracle | stated, not proved; the game and the bound are defined | `unlinkGame`, `unlinkAdvantage`, `UnlinkabilityBound` |

And everything in part one and two (`spec/lean`) is proved, from each KEM's and the AEAD's
correctness, for functional correctness only.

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
python3 spec/check_spec.py /root/.elan/bin/lake --swap 75ec0de --privacy --erc-swap 346722b
```

The first `lake build` in `spec/vcvio` compiles the VCVio modules these files import and can take a
while; VCVio and Mathlib take about 8 GB of disk under `spec/vcvio/.lake/`. `check_spec.py` deletes
`spec/lean/.lake/build` before building and writes a new JSON file each run. The differential trace
against the Rust crate is `python3 wallet/scripts/differential.py [path-to-lake]` (it needs Rust; see
`wallet/README.md`).

### 8.2 Exercise 1: break a toy KEM and read the error

Make a scratch file outside the repository, say `/tmp/Break.lean`, with `toyC` minus its `+ 1`:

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

Run `lake env lean /tmp/Break.lean` from `spec/lean`. Lean reports:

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

Read it: the lemma needs the divisor, the public key `kc`, to be positive, and `Nat.succ_pos` only
proves `0 < kc + 1`. Is the theorem merely hard to prove, or false? Replace the theorem with a
counterexample and a disproof:

```lean
-- The receiver with coins 0 gets 0 back instead of the sender's 7.
#eval toyC'.decaps (toyC'.keygen 0).2 (toyC'.encaps (toyC'.keygen 0).1 7).2

theorem toyC'_not_correct : Not toyC'.Correct := by
  intro h
  have h0 := h 0 7
  simp at h0
```

`#eval` prints `0`. In the proof, `Not P` is `P -> False`, so `intro h` assumes correctness;
`h 0 7` is the equation at coins 0 and 7, which unfolds to `7 * 0 / 0 = 7`; `simp at h0` reduces it
to `False` and closes the goal. With this in the file, adding the axiom of section 5 lets you prove
`False`: `theorem oops : False := toyC'_not_correct (everything_is_correct toyC')`.

### 8.3 Exercise 2: swap in a fifth toy suite

Follow commit `75ec0de` (`git show 75ec0de`). In `spec/lean/PQSAP.lean`, after `toyC_correct`, add a
KEM and its proof:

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

**`omega`** decides linear arithmetic over `Nat` and `Int`. It needs to see `Nat`: without
`simp only [toyD]`, the variables have type `toyD.Coins`, and `omega` reports "No usable constraints
found. You may need to unfold definitions ...". (Try it.)

Then add `| d` to `inductive Suite`, `| .d => toyD` to `suites.kem`,
`| .d => { tweak := fun (ss : Nat) => ss, tag := fun (ss : Nat) => ss.toUInt8 }` to
`suites.derive`, and `| .d => toyD_correct` to `suites_correct`. If you forget one of the last
three, the build fails with `Missing cases:`. Check with `lake build` (no warnings, the same `#eval`
output) and a scratch file run from `spec/lean`:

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

`(·.1)` is shorthand for `fun x => x.1`. `git diff --numstat` should show 20 added lines in one file,
`Lists.lean` untouched. Undo with `git checkout -- spec/lean/PQSAP.lean`.

### 8.4 Exercise 3: a fourth toy suite of the ERC's type

Follow commit `346722b` in `spec/vcvio/Privacy/Toy.lean`: add `| d` to `ToySuite`, then

```lean
  | .d => ERCSuite.ofCited (dhKEM (ZMod 13) (1 : ZMod 13)) (dhKEM_correct (ZMod 13) 1) toyCited toyCited
```

to `toyERC`, and

```lean
  | .d => { tweak := fun (ss : ZMod 13) => ss.val, tag := fun (ss : ZMod 13) => ss.val.toUInt8 }
```

to `toyERCDerive`. Run `lake build` in `spec/vcvio`, then a scratch file with `import Privacy`,
`open PQSAP`, and the lines of `SwapERC.lean` with `.c` replaced by `.d` and `ZMod 11` by `ZMod 13`.
It prints nothing when it passes. Three lines again, and every theorem in `Toy.lean` covers the new
suite. Then reread section 6.6: this suite is an `ERCSuite` although it is insecure, because
`ofCited` names its security terms without proving them. Undo with
`git checkout -- spec/vcvio/Privacy/Toy.lean`.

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

Tactics used in the specification: `intro`, `exact`, `simp`, `simp only`, `rw`, `unfold`, `have`,
`show`, `cases`, `obtain`, `refine`, `split`, `funext`, `assumption`, `rfl`, `omega`, `congr`; and in
sections 10 to 13: `apply`, `rintro`, `rcases`, `dsimp only`, `by_cases`, `split_ifs`, `erw`, `set`,
`calc`, `gcongr`, `change`, `subst`.

## 10. The hybrid IND-CCA proof (`Privacy/HybridINDCCA.lean`)

This is the one security theorem the repository proves so far. It is longer than anything before
it and uses the ideas of part three throughout. This section follows the file in order and stops at
each new idea.

### 10.1 The statement

In words: a hybrid of two KEMs in X-Wing's shape is IND-CCA if its first half is. This holds in the
standard model, with no random oracle. The first half must also be perfectly correct, and the
combiner must be pseudorandom when keyed by the first half's shared secret. Nothing is assumed of the
second half. For X-Wing the first half is ML-KEM-768 and the combiner is SHA3-256, so the theorem
reads: X-Wing is IND-CCA if ML-KEM-768 is and SHA3-256 is a PRF, whatever happens to X25519.

The bound, for an adversary `A` against the hybrid:

```text
Adv(A) ≤ Adv₁(redFirst true A) + prfAdvantage F (redPRF A) + Adv₁(redFirst false A)
```

`Adv₁` is the first half's IND-CCA advantage. `redFirst true A`, `redFirst false A` and `redPRF A`
are reductions: programs, defined in the file, that turn `A` into adversaries against the first
half and against the combiner. The rest of this section builds up to the proof of that line.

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

- It is written directly as a VCVio `KEMScheme` over `ProbComp`, not as a core `KEM`: each half's
  coins are drawn with `$ᵗ`.
- The key is `F` applied to the first half's shared secret and to a triple: the second half's shared
  secret, ciphertext and public key. The first half's ciphertext is not an input. Section 10.9 shows
  why that matters.
- The secret key also stores the second half's public key, because `F` needs it at decapsulation, as
  in `hybridRO` (section 6.7).
- The section's `variable` line also asks for `DecidableEq` on both ciphertext types, since the game
  compares each query with the challenge.

### 10.3 Two experiments instead of one game

VCVio's game (section 6.4) flips the hidden bit in the middle, after the adversary's first phase.
Game-hopping proofs are easier with the bit fixed, so the file defines one experiment per bit:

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

and proves that VCVio's advantage is the distance between the two experiments:

```lean
theorem indcca_advantage_eq (kem : KEMScheme ProbComp K PK SK C) (A : kem.IND_CCA_Adversary) :
    kem.IND_CCA_Advantage ProbCompRuntime.probComp A
      = 𝒟[indccaExp kem A true].boolDist 𝒟[indccaExp kem A false] := by
  ...
```

- `𝒟[p]` is notation for `evalDist p`, the distribution of `p`'s output.
- `μ.boolDist ν` is `|μ {true} - ν {true}|`: how much more often the adversary says `true` in one
  experiment than in the other. It is `Measure.boolDist`, from VCVio's additions to Mathlib.
- The proof moves the coin flip to the front of the game. Two steps that do not use each other's
  result can be swapped without changing the distribution (VCVio's
  `evalDist_bind_bind_swap_of_uniform`). Then VCVio's `evalDist_boolBias_bind_coin` says that the
  bias of "flip `b`, run the experiment for `b`, compare" is the distance between the two
  experiments.

`indccaExp_true` drops the uniform key, which the `true` experiment never uses. `prfExp_true` does
the same for the PRF experiment below.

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

- A `PRFAdversary` has two phases. `choose` picks a point `x*` and keeps a state. `guess` gets a value
  for `x*` and may query an oracle.
- `prfOracle f k xStar` answers `f k x` at every `x` except `x*`, where it answers `none`. Its type
  `QueryImpl spec ProbComp` says how to answer each query of `spec` with a randomized program.
  `QueryImpl.add` joins two of these into one for the sum `unifSpec + (X →ₒ Option Key)`: randomness
  is passed through (`unifSpec.passthrough`), and the right-hand oracle's queries go to the function.
- `prfAdvantage` is a definition, not a fact. The theorem has it on the right of `≤`: if it is small
  for `redPRF A`, the hybrid's advantage is small too. This is section 6.5's pattern, applied to a
  new assumption.

### 10.5 Reductions are programs

The reduction against the first half:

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

Read it as an adversary against the first half (`K₁.toScheme.IND_CCA_Adversary`) that runs `A`
inside:
- In its first phase it gets the first half's public key `pk₁`. It draws the second half's key coins
  `kc₂` itself, then runs `A`'s first phase on both public keys. `liftM` lifts the draw into the
  reduction's kind of program, which also has a decapsulation oracle.
- It answers `A`'s decapsulation queries with `redPreImpl`. That sends the first ciphertext to its
  own oracle and decapsulates the second with the second half's secret key, which it knows.
- In its second phase it gets the challenge's first ciphertext `c₁` and a key `kb`, real or random.
  It encapsulates the second half itself, with coins `e₂`, and gives `A` both ciphertexts and a key:
  `F kb (...)` if `real`, a uniform key if not.
- Its `State` is `A.State × K₂.Coins`: it remembers `A`'s state and its own key coins.
- The long type ascriptions `(query (spec := ...) ... : OracleComp ... _)` are there because
  `IND_CCA_oracleSpec` is a definition Lean does not unfold when it searches for instances. Spelling
  out the spec lets it find them.

After the challenge the reduction answers with `redPostImpl`. Every hop below comes down to one
oracle, `postWith`:

```lean
def postWith (sk₁ : K₁.SK) (sk₂ : K₂.SK) (pk₂ : K₂.PK) (cStar : K₁.CT × K₂.CT) (kb : K₁.SS) :
    QueryImpl ((hybridKEM K₁ K₂ F).IND_CCA_oracleSpec) ProbComp :=
  QueryImpl.add unifSpec.passthrough fun c =>
    if c = cStar then pure none
    else if c.1 = cStar.1 then pure (some (F kb (K₂.decaps sk₂ c.2, c.2, pk₂)))
    else pure (some (F (K₁.decaps sk₁ c.1) (K₂.decaps sk₂ c.2, c.2, pk₂)))
```

It refuses the challenge itself, answers a query that reuses the challenge's first ciphertext with
`F kb (...)`, and decapsulates every other query honestly. The hybrid's own game is `postWith` with
`kb` the first half's decapsulation of the challenge's first ciphertext (`hybPost_eq`).

`redPRF A`, the third reduction, attacks the combiner. It plays the whole hybrid game with keys it
generates, so it knows both secret keys. Its `choose` phase returns `x* = (ss₂*, c₂*, pk₂)`, the
challenge's second half, and queries that reuse the challenge's first ciphertext go to its PRF oracle.

### 10.6 Two layers of oracles

When a reduction runs inside the first half's game, `A`'s queries are answered twice. The reduction's
`QueryImpl` turns each into a program that queries the first half's oracle, and the game answers
that. The lemmas under "The oracles each hop reaches" say what the two layers compute together:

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

- `apply QueryImpl.simulateQ_simulateQ_eq_of_apply` turns a statement about whole programs into one
  about single queries: answerers that agree on each query agree on every program.
- `rintro (n | c)` introduces the query and splits the sum: `n` is a randomness query (`.inl`), `c` a
  decapsulation query (`.inr`). `·` focuses on each case.
- `dsimp only [...]` unfolds the named definitions in the goal.
- `by_cases h : c = (c₁, c₂)` splits into two cases, with `h` or its negation as a hypothesis.
  `simp only [h, ↓reduceIte]` then rewrites the `if` with `h` and keeps the branch taken.
- `erw` is `rw` that matches up to unfolding definitions. Plain `rw` fails here, because
  `IND_CCA_oracleSpec` must be unfolded before `simulateQ_spec_query` matches.

`redFirst_pre` and `redFirst_post` use these lemmas to compute each phase of `redFirst` inside the
first half's game. Some theorems are preceded by a line like `omit [SampleableType K₁.SS] in`, which
leaves out a section variable the theorem does not need. Without it Lean warns.

### 10.7 The hops

Each hop is an equality of distributions between two experiments. Hop 1:

```lean
theorem hop_real (hK₁ : K₁.Correct) (A : (hybridKEM K₁ K₂ F).IND_CCA_Adversary) :
    𝒟[indccaExp (hybridKEM K₁ K₂ F) A true]
      = 𝒟[indccaExp K₁.toScheme (redFirst K₁ K₂ F true A) true] := by
  rw [indccaExp_true, indccaExp_true]
  simp only [redFirst_pre, redFirst_post, ↓reduceIte, bind_assoc, pure_bind]
  simp only [hybridKEM, KEM.toScheme, hybPost_eq, hK₁]
  rfl
```

- After `indccaExp_true`, both sides are real experiments. `simp only` unfolds the reduction's phases
  (`redFirst_pre`, `redFirst_post`), the hybrid, `KEM.toScheme` and the hybrid's own oracle
  (`hybPost_eq`). `↓reduceIte` reduces `if true then ... else ...`.
- `hK₁`, the first half's correctness, is the step that matters. The hybrid's game answers queries
  that reuse the challenge's first ciphertext using the first half's decapsulation of it. The
  reduction answers them with the encapsulated key it was given. By correctness, the two are equal.
- `rfl` closes the goal: both sides are now the same program, up to unfolding definitions.

Hop 2, `hop_prf_real`, ends with:

```lean
  refine evalDist_bind_congr_of_support _ _ _ fun kc₁ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun kc₂ _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun st _ => ?_
  refine evalDist_bind_congr_of_support _ _ _ fun e₁ _ => ?_
  exact evalDist_bind_bind_swap_of_uniform _ _ _
```

`evalDist_bind_congr_of_support` steps inside one `let x ← ...`. If the rest of the two programs has
the same distribution for every value `x` can take, so do the whole programs. It is used four times:
for the two halves' key coins, the adversary's state and the first half's encapsulation coins. What
remains differs only in order. The first half's game draws its random key before the second half's
coins, and the PRF experiment draws its key after. `evalDist_bind_bind_swap_of_uniform` swaps the two
draws.

Hops 3 and 4 have the same shape. Together:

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

- The first `rw` turns each IND-CCA advantage into a distance between two experiments (section 10.3),
  and `unfold prfAdvantage` does the same for the PRF.
- The second `rw` applies the four hops. `← hop_rand` rewrites right to left. `Measure.boolDist_comm`
  flips one distance: `|x - y| = |y - x|`.
- `set a := ...` gives a long expression a short name, so that the rest reads like a paper proof. The
  goal is now `a.boolDist d ≤ a.boolDist pt + pt.boolDist pf + pf.boolDist d`.
- `calc` proves it as a chain. Each line states the next expression and, after `:=`, why it follows.
  `_` stands for the previous line's right-hand side.
- `Measure.boolDist_triangle` is the triangle inequality, `|x - z| ≤ |x - y| + |y - z|`. It is used
  twice: through `pt`, then through `pf`.
- `gcongr` ("generalized congruence") reduces `u + v ≤ u + w` to `v ≤ w`, and `add_assoc` regroups
  the sum.

`spec/vcvio/Axioms.lean` checks it:

```lean
#print axioms PQSAP.hybrid_indcca_of_first
```

prints `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, and no assumption is hidden as
an axiom: `prfAdvantage` and the first half's advantages all sit on the right of the `≤`.

### 10.9 What the theorem does not say

- **The other half.** It does not say that the hybrid is IND-CCA if the second half is. For this
  shape that would be false without more, because `F` does not read the first ciphertext. Suppose
  the first half has two ciphertexts `c₁* ≠ c₁'` that decapsulate to the same secret. The adversary
  queries `(c₁', c₂*)`. That is not the challenge, so the oracle answers it, and the answer is the
  challenge key. The fix is to assume that the first half is ciphertext second-preimage resistant
  (C2PRI), and section 11 proves the theorem with it.
- **Decryption failures.** `K₁.Correct` is perfect correctness. ML-KEM fails with a tiny probability,
  which a complete proof would add as a term.
- **X-Wing's suite.** `xwingSuite` (section 13.5) is not built on `hybridKEM`: its combiner is a
  random oracle on X-Wing's input, not a PRF keyed by the first half's secret, so this theorem
  does not reach it. Section 13 proves the same direction for that combiner.

### 10.10 Exercise 4: find where correctness is used

Copy `spec/vcvio/Privacy/HybridINDCCA.lean` to a scratch file outside the repository. In `hop_real`,
delete `hK₁` from the second `simp only`:

```lean
  simp only [hybridKEM, KEM.toScheme, hybPost_eq]
  rfl
```

Run `lake env lean <scratch file>` from `spec/vcvio`. Lean reports ``Tactic `rfl` failed`` and prints
both sides. Find the last argument of `postWith` on each. On the left it is

```text
(K₁.decaps (K₁.keygen x).2 (K₁.encaps (K₁.keygen x).1 x_2).2)
```

the first half's decapsulation of the challenge, as the hybrid's game computes it. On the right it is

```text
(K₁.encaps (K₁.keygen x).1 x_3).1
```

the encapsulated key, as the reduction was given it. `hK₁` is exactly the equation between the two.
The encapsulation coins are `x_2` on one side and `x_3` on the other only because Lean numbers
unnamed variables by position, and the right-hand side has one more `let`. They are the same draw.

## 11. The other half: identical until bad (`Privacy/HybridINDCCASecond.lean`)

Section 10.9 explained why the hybrid is not IND-CCA from its second half alone. This file proves
the repaired statement, and it needs one Lean idea that section 10 did not: bounding two games that
agree until something bad happens.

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

In words: the hybrid's advantage is at most the sum of four terms, each an advantage of a named
reduction.
- `redSecond true A` and `redSecond false A` attack the second half's IND-CCA. They mirror
  `redFirst`, with the roles of the halves swapped.
- `redPRFSecond A` attacks the combiner keyed by the second half's secret (`combSecond F`).
- `redC2PRI A` attacks the first half's ciphertext second-preimage resistance.

The C2PRI game gives the adversary both keys and an honest ciphertext `c₁*`, and asks for another
ciphertext with the same shared secret:

```lean
noncomputable def c2priExp (C : C2PRIAdversary K) : ProbComp Bool := do
  let kc ← $ᵗ K.Coins
  let ec ← $ᵗ K.Coins
  let c' ← C.run (K.keygen kc).1 (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2
  return decide (c' ≠ (K.encaps (K.keygen kc).1 ec).2 ∧
    K.decaps (K.keygen kc).2 c' = K.decaps (K.keygen kc).2 (K.encaps (K.keygen kc).1 ec).2)
```

`hK₁` and `hK₂` are both halves' correctness. The first half's IND-CCA is not assumed.

### 11.2 Where the bad event comes from

Three of the four steps are exact hops, written like section 10.7 (`hopSecond_real`,
`hopSecond_prf_real`, `hopSecond_rand`). The fourth compares two experiments that answer one kind
of query differently. The query is `(c₁', c₂*)`, where `c₁' ≠ c₁*` but `c₁'` decapsulates to the
same secret as `c₁*`. It asks the PRF at the challenge's own point. One experiment answers it with
the challenge value, and the other with the combiner's real value. Every other query gets the same
answer in both.

So the file runs both experiments with an oracle that also records such a query in its state:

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

- `StateT (Option K₁.CT) ProbComp` is a randomized program that also reads and writes a value of
  type `Option K₁.CT`. It starts at `none`, and a bad query sets it to `some c.1`.
- `StateT.mk fun s => ...` builds a step from a function of the current state `s`. `pure (a, s')`
  answers `a` and leaves `s'` as the new state.
- `StateT.lift` runs a randomized step that leaves the state alone.
- The parameter `ans` is the answer to a bad query. The two experiments are `flagGame false`,
  where `ans` is the challenge value `y`, and `flagGame true`, where it is the combiner's value.

`flagImpl_fst` says that dropping the state gives back the stateless oracle, so recording changes
no answer.

### 11.3 The bound

VCVio's identical-until-bad lemma needs three facts about one step of the two oracles:
- `flagImpl_agree`: from a state with nothing recorded, the two steps give every event the same
  probability unless they record. On a bad query both record, so both sides are 0.
- `flagImpl_mono`: once something is recorded, it stays recorded.
- `flagImpl_inv`: anything recorded is a second preimage of `c₁*`.

The file lifts the first two from one step to a whole game (`flagGame_agree`, `flagGame_bad_eq`).
VCVio's `prEvent_simulateQ_run_and_not_bad_eq` does this for the adversary's queries, and
`prEvent_bind_congr_of_support` does it for each draw before them. Then:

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

- `measure_absDiff_apply_le_measureETVDist` bounds the distance between the two `true`
  probabilities by the total-variation distance between the two experiments.
- `measureETVDist_map_le_prEvent_of_agree` bounds that by the probability that a query is
  recorded, given the agreement away from a recorded state.
- `flagGame_bad_le` bounds that by the C2PRI advantage. The C2PRI reduction runs the same game,
  since it holds `sk₁`, and outputs the recorded ciphertext. By `flagImpl_inv` that ciphertext
  wins whenever one is recorded. The comparison is `prEvent_mono_of_support`: one event implies
  the other on every possible output.

The rest of the proof (`hybrid_indcca_of_second`) chains the four steps with the triangle
inequality three times, as in section 10.8.

### 11.4 What it does not cover

X-Wing's X25519 is a raw Diffie-Hellman KEM, `dhKEM` in `XWing.lean`, and a raw Diffie-Hellman KEM
is not IND-CCA. An adversary asks the decapsulation oracle for `2 • c*`, which is not the
challenge, receives `2 • ss*`, and checks the key it was given. So this theorem covers a second
half that is IND-CCA on its own, such as a Diffie-Hellman KEM that hashes its output, and not X-Wing
as built. X-Wing's own proof of its X25519 side uses the random oracle and the strong
Diffie-Hellman assumption. Section 12 proves it.

## 12. X-Wing's X25519 side, with a random oracle (`Privacy/XWingROM.lean`)

Section 11.4 left one gap: X-Wing's X25519 half is not IND-CCA on its own, so section 11's theorem
does not reach it. X-Wing's own proof of that side needs two things sections 10 and 11 did not
have: a random oracle, and a reduction that runs the game without the receiver's secret. This
file proves it.

### 12.1 The random oracle

The scheme is `xwingRO`, which is `hybridRO` of `XWing.lean` with a first half `K₁` and the
Diffie-Hellman KEM. Its key is `H (ss₁, ss₂, c₂, pk₂)`, and `H` is a query to an oracle rather
than a function. The game runs it under `ProbCompRuntime.rom`, VCVio's random oracle: a table that
starts empty, and on a query looks the input up, or draws a uniform answer and stores it. Two
queries at the same input get the same answer; a query at a new input gets a fresh uniform one.
In Lean the table is a `QueryCache`, a function from inputs to `Option` answers, and the oracle is
`randomOracle`, a step of type `StateT QueryCache ProbComp`.

### 12.2 The statement

```lean
theorem xwing_indcca_of_x25519 (hK₁ : K₁.Correct) (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) :
    (xwingRO K₁ F g Key).IND_CCA_Advantage (ProbCompRuntime.rom (roSpec K₁ (G := G) Key)) A
      ≤ preHit K₁ F g Key A + strongDHAdvantage F g (redSDH K₁ F g Key A)
        + c2priAdvantage K₁ (redC2PRIrom K₁ F g Key A) := by
  ...
```

In words: the advantage is at most the sum of three terms.
- `preHit A` is a guessing term. It is the probability that the adversary's first phase, which
  runs before the challenge exists, already asks the oracle at the challenge's input
  `(ss₁*, x • Y, Y, X)`, directly or through a decapsulation query. `Y = r • g` is drawn after
  that phase, so with `q` queries and a generator of order `|F|` the term is at most `q / |F|`.
  The theorem keeps the term as a defined probability, and section 12.4 proves that bound.
- `strongDHAdvantage F g (redSDH ...)` is X25519's strong Diffie-Hellman problem, against the
  reduction `redSDH`:

```lean
noncomputable def strongDHExp (B : StrongDHAdversary G) : ProbComp Bool := do
  let x ← $ᵗ F
  let y ← $ᵗ F
  let Z ← simulateQ (ddhImpl F G x) (B.run (x • g) (y • g))
  return decide (Z = (x * y) • g)
```

  The adversary gets `x • g` and `y • g` and must output `(x * y) • g`. "Strong" means it may also
  ask a decision oracle whether `B = x • A` for pairs `(A, B)` of its choice. `ddhImpl F G x`
  answers those queries. The adversary is an `OracleComp (unifSpec + ddhSpec G) G`: it samples
  and asks queries, and `x` is not one of its inputs.
- `c2priAdvantage K₁ (redC2PRIrom ...)` is the first half's ciphertext second-preimage
  resistance, the game of section 11.1.

`hK₁` is the first half's correctness. Its IND-CCA is not assumed.

### 12.3 The proof

The proof is a chain of inequalities, written as a `calc` at the end of the file.

1. `advantage_eq` and `hop`. The two experiments of the IND-CCA game differ in one place: the
   oracle's answer at the challenge input, which one of them sets to the key the adversary was
   given. VCVio's programming lemma (`roSim.prEvent_run_uncached_le_run_cacheQuery`) says that
   setting an answer at an input not yet in the table changes the probability of an event by at
   most the probability that the input is in the table at the end. So the distance is at most
   the probability that a middle game, which sets nothing, ends with the challenge input in its
   table (`midRun`).
2. `mid_le_flag`. That happens only if the input was there before the challenge, which is
   `preHit`, or a query after the challenge asked for it. The file runs the second phase with an
   oracle that records such a query, `flagR`, the same idea as section 11.2's `flagImpl`. A query
   by the adversary is recorded by its group element `x • Y`. A decapsulation query `(c₁, Y)`
   with `c₁ ≠ c₁*` and the same first-half secret is recorded by `c₁`. `prEvent_or_le` splits
   the probability into the two records.
3. `flag_ro_le`. A recorded group element is `(x * r) • g`, the answer to strong Diffie-Hellman.
   The reduction `redSDH` plays the whole game without `x`. The hard part is decapsulation: the
   real oracle answers `(c₁, c₂)` with `H (D₁ c₁, x • c₂, c₂, X)`, and the reduction cannot
   compute `x • c₂`. It keeps two tables instead. A decapsulation query is answered from a table
   keyed by `(D₁ c₁, c₂)`. An oracle query `(s, Z, c₂, X)` is answered from the same table at
   `(s, c₂)` if the decision oracle says `Z = x • c₂`, and from the other table otherwise:

```lean
noncomputable def lookup {σ : Type} (X : G) (pt : K₁.SS × G × G × G)
    (onP : ProbComp (Key × σ)) (onT : ProbComp (Key × σ)) :
    OracleComp (unifSpec + ddhSpec G) (Key × σ) :=
  if pt.2.2.2 = X then
    (liftM ((unifSpec + ddhSpec G).query (.inr (pt.2.2.1, pt.2.1))) :
      OracleComp (unifSpec + ddhSpec G) Bool) >>= fun b => if b then liftM onP else liftM onT
  else liftM onT
```

   `merge` is the single table the two stand for, and `pre_proj` and `post_proj` prove that the
   reduction's answers are exactly the real oracle's on it. They use VCVio's
   `map_run_simulateQ_eq_of_query_map_eq`: if every step of one stateful oracle, followed by a
   map of its state, is a step of another, then so is every whole run. A recorded query at the
   challenge input has the group element `x • Y`, which the reduction outputs.
4. `flag_dec_le`. A recorded ciphertext `c₁` has `c₁ ≠ c₁*` and decapsulates to `ss₁*`, so it is
   a second preimage. `redC2PRIrom` holds `sk₁`, draws `x` itself, runs the same game, and
   outputs it. The invariant that makes "recorded implies a break" true at every step is
   `recInv`, kept by `rec_inv` through VCVio's `simulateQ_run_preservesInv`.

The draws come in a different order in each experiment: `x` before the first half's keys in the
strong Diffie-Hellman game, after them in the IND-CCA game. Independent draws can be swapped
without changing a probability (`prEvent_bind_bind_swap_of_uniform`), and the proof does that
before comparing the experiments step by step with `prEvent_bind_mono_of_support`.

### 12.4 Bounding the guessing term

`preHit_le` turns the guessing term into a number:

```lean
theorem preHit_le [Fintype F] (hg : Function.Injective fun r : F => r • g)
    (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q : ℕ)
    (hq : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q) :
    preHit K₁ F g Key A ≤ q / Fintype.card F := by
  ...
```

It has two hypotheses.
- `hg` says that `r ↦ r • g` is injective: `g` generates a group of order `|F|`. For X25519, `F`
  stands for the integers modulo `ℓ ≈ 2^252`, the prime order of the curve's base point.
- `hq` is a query bound. VCVio's `IsQueryBoundP oa p q` says that every run of `oa` makes at most
  `q` queries whose index satisfies `p`. Here `p` is `counted`, which is true for the random
  oracle and for decapsulation and false for the adversary's coin flips. The bound holds for
  every public key.

The proof has three steps.
1. `pre_step`. One step of the first phase's oracle adds at most one entry to the table: a coin
   flip adds none, and an oracle or decapsulation query adds its own input.
2. `pre_keys`. By induction on the adversary's program (`OracleComp.inductionOn`), a run with at
   most `n` counted queries, from a table whose entries are in a list `l₀`, ends with a table
   whose entries are in a list of length at most `n + |l₀|`. Starting from the empty table, the
   first phase ends with at most `q` entries.
3. `hit_le`. The challenge input's third component is `r • g`, and `r` is drawn after the first
   phase. Since `r ↦ r • g` is injective, at most `q` values of `r` put the input in the table.
   VCVio's `prEvent_uniformSample_mem_le` bounds the probability that a uniform `r` is in a list
   of length `q` by `q / |F|`.

`xwing_indcca_of_x25519_bound` adds the two theorems:

```
Adv(A) ≤ q / |F| + strongDHAdvantage (redSDH A) + c2priAdvantage K₁ (redC2PRIrom A)
```

### 12.5 What it does not cover

- The theorem rests on X25519, which a quantum adversary breaks. Section 10's theorem rests on
  ML-KEM-768 alone, but it is about `hybridKEM`, whose combiner is keyed by ML-KEM-768's secret.
  Section 13 proves that direction for this file's scheme.
- The curve, its encodings and SHA3-256 are not modelled: X25519 is a module over `F` with a
  generator `g`, and SHA3-256 is the random oracle. As in sections 10 and 11, perfect
  correctness of the first half stands in for ML-KEM's decryption-failure bound.

## 13. X-Wing's ML-KEM side, with a random oracle (`Privacy/XWingMLKEM.lean`)

Section 12 rests on X25519. Section 10 rests on ML-KEM-768 alone, the direction that should
survive a quantum computer, but for a different combiner. This file proves section 10's direction
for section 12's scheme, `xwingRO`, whose combiner is a random oracle on `(ss₁, ss₂, c₂, pk₂)`.
Nothing is assumed of X25519.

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

In words: the advantage is at most the first half's IND-CCA advantage, against one reduction
`redMLKEM`, in the standard model, plus a guessing term `mlHit A`. The whole proof is the four
lines shown; each names a lemma of the file or of section 12.

### 13.2 The reduction

`redMLKEM A` is an IND-CCA adversary against the first half. Its oracles are coin flips and the
first half's decapsulation, `k1Spec K₁ := unifSpec + (K₁.CT →ₒ Option K₁.SS)`. It must answer
`A`'s queries to the random oracle and to the hybrid's decapsulation without the first half's
secret key:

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

- It draws the X25519 secret `x` itself, so it can compute `x • c₂` for any `c₂`.
- It keeps the random oracle's table in its state and samples it lazily, as `ProbCompRuntime.rom`
  would. That is the `QueryCache` in `State`.
- `mlPre` answers a decapsulation query `(c₁, c₂)` by asking its own decapsulation oracle at `c₁`
  and, if that returns a secret `k`, the random oracle at `(k, x • c₂, c₂, x • g)`.
- On its challenge `(c₁*, k)` it draws `r` and gives `A` the ciphertext `(c₁*, r • g)` with a
  uniform key `kR`. `mlPost` refuses the challenge itself, answers a query `(c₁*, c₂)` with `k` in
  place of the secret, since its own oracle refuses `c₁*`, and every other query as before.
- It outputs whether the challenge's combiner input, with `k` first, is in the table.

### 13.3 The real world

`hop`, from section 12.3, bounds `A`'s advantage by the probability that the middle game ends with
the challenge input in the table. `ml_real` proves that this is the probability that `redMLKEM`
outputs `true` when `k` is the real secret. Two things make it an equality:
- `indccaExp_ml` writes the first half's experiment against `redMLKEM` as one `ProbComp`, `mlExp
  A b`, with the first half's decapsulation inlined. Its proof unfolds `simulateQ` through the
  reduction's oracles step by step (`mlPre_compose`, `mlPost_compose`), with VCVio's
  `QueryImpl.simulateQ_compose`: simulating `A` with `mlPre`, then simulating that with the
  first half's oracles, is simulating `A` with the composed oracle.
- `postK_real`: answering a query `(c₁*, c₂)` with `decaps sk₁ c₁*` is what the hybrid's
  decapsulation does. `K₁.Correct` says that this is the encapsulated secret, the `k` the
  reduction gets in the real world. This is the one use of correctness.

`pr_le_add_boolDist` then says that a probability in one game is at most the probability in
another plus their distance, and the distance between `mlExp A true` and `mlExp A false` is the
first half's IND-CCA advantage. What is left is `mlHit A`, the probability with `k` uniform.

### 13.4 The random world: a hidden seed

With `k = u` uniform, `u` enters the game only as the first component of combiner inputs `(u, p)`:
in the answers to queries that reuse `c₁*`, and in the point the reduction looks up at the end.
The adversary never sees `u`. So it should find the challenge point only by guessing `u`, with
probability at most one in `|SS|` per query.

VCVio has a module for this pattern, `HiddenSeed`. A `SecretEncoding` says how a secret seed and a
public point make an input of a public oracle. Here the encoding is pairing:

```lean
def seedEnc : SecretEncoding (roSpec K₁ (G := G) Key) K₁.SS (G × G × G) Key where
  enc u p := (u, p)
  range_eq _ _ := rfl
  injective _ _ _ h := (Prod.ext_iff.1 h).2
```

The module adds a derivation oracle to the public one (`withDerivations`): a derivation query at
`p` stands for a public query at `enc u p`. The file writes the random world as one program with
such queries, `hsGame`, in which a query that reuses `c₁*` is a derivation query at
`(x • c₂, c₂, x • g)`, and `ml_rand_eq` proves it has the same distribution.

VCVio's lemma `SecretEncoding.prEvent_realImpl_le_add_mul` compares two ways to run that program.
In the real way, derivations go to the public oracle at `enc u p`. In the ideal way, they go to a
separate table. An event's probability in the real way is at most its probability in the ideal
way plus `q * ε`, where `q` bounds the public queries and `ε` bounds the chance that one public
input is an encoding under the uniform seed. Here:
- `ε = 1 / |SS|`: an input `t` is `enc u p` only if `u = t.1`.
- `q = q₁ + q₂`: `hsGame_bound` proves that the program makes at most `q₁ + q₂` public queries,
  from the adversary's query bounds in its two phases.
- The event has probability zero in the ideal way (`hs_ideal`). The derivation table holds only
  points `(x • c₂, c₂, x • g)` of queries `(c₁*, c₂)` with `c₂ ≠ r • g`, since `(c₁*, r • g)` is
  the challenge, which is refused. So it never holds the challenge point `(r • (x • g), r • g,
  x • g)`.

`ml_rand_le` puts the three together, and `mlHit_le` states the result:

```lean
theorem mlHit_le [Fintype K₁.SS] (A : (xwingRO K₁ F g Key).IND_CCA_Adversary) (q₁ q₂ : ℕ)
    (hpre : ∀ pk, IsQueryBoundP (A.preChallenge pk) (fun t => counted t = true) q₁)
    (hpost : ∀ st c k, IsQueryBoundP (A.postChallenge st c k) (fun t => counted t = true) q₂) :
    mlHit K₁ F g Key A ≤ (q₁ + q₂ : ℕ) / Fintype.card K₁.SS
```

The hypotheses are section 12.4's query bounds, now for both phases. `xwing_indcca_of_mlkem_bound`
adds the two theorems:

```
Adv(A) ≤ Adv^{IND-CCA}_{K₁}(redMLKEM A) + (q₁ + q₂) / |SS|
```

### 13.5 X-Wing's suite record

`XWingSuite.lean` builds suite `0x01` on sections 12 and 13. Its model is the random oracle model:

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

The games run `xwingRO` under VCVio's random-oracle runtime. `fnImpl Key H` answers the oracle with
the function `H`, and the three `fn_` theorems prove that `xwingRO` answered that way is the suite's
KEM, `hybridFn M (dhKEM F g) Key H`. Each is a `simp` proof that unfolds both sides; the one
non-obvious step is VCVio's `uniformSample_prod_eq_bind`, which says that drawing a pair of coins
is drawing one coin, then the other.

The suite fills its IND-CCA field with both theorems:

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

- The assumption is three problems: X25519's strong Diffie-Hellman, ML-KEM-768's C2PRI, and
  ML-KEM-768's IND-CCA. Its adversary is a triple, one for each, and the field's type is already
  `Type 1` because VCVio's IND-CCA adversary is (section 6.5).
- Its advantage is the smaller of the two routes': the X25519 route's sum and the ML-KEM route's
  advantage. So the bound is small if either half holds.
- The slack is the larger of the two guessing terms.
- `ind_cca` combines the two theorems. `le_min` says the advantage is below both bounds, and
  `min_add_le_add_max`, proved in the file, says `min (a + c) (b + d) ≤ min a b + max c d`.
  `trans_eq (by ring)` reorders section 12's sum.

`xwingSuite_ind_bound` replaces the slack by `max (q₁ / |F|) ((q₁ + q₂) / |SS|)` under the
hypotheses of sections 12.4 and 13.4. The ANO-CCA field is cited, through the identity reduction,
as in `ofCited` but in the random oracle model.

### 13.6 What it does not cover

- The random oracle is classical. A quantum adversary can query SHA3-256 in superposition, which
  is the quantum random oracle model (QROM), and neither section 12 nor this section covers it.
  This section removes X25519 from the assumption, not the classical oracle.
- `Unlinkability.lean`'s game runs the suite's KEM with the function `H`, not with the random
  oracle. A proof of the unlinkability bound for X-Wing must first run that game in the random
  oracle model too.
- As before, the curve, SHA3-256 and ML-KEM's decryption failures are not modelled.
