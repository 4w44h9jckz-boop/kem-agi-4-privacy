# kem-ct's helpers in Anneal

[Anneal](https://github.com/google/anneal) captures the MIR that rustc emits for a crate and checks
a Lean proof against Anneal's model of that MIR. This directory uses it on the three helpers that
the printer (`CT/EmitRust.lean`) relies on for the meaning of the constant-time IR (`CT/Lang.lean`):

- `ct_div(a, b)` must be `a / b` on `UInt64`, so 0 when `b = 0`
- `ct_mod(a, b)` must be `a % b`, so `a` when `b = 0`
- `ix(i)` must give `i` back as a `usize` (on x86-64, where `usize` has 64 bits)

`Spec.lean` states this for every input, together with a normal return and no divergence, and
names each body by its capture identity. `Proof.lean` proves it: each body is run step by step on
symbolic `u64` arguments, and the two branches (`b != 0`, `i > usize::MAX`) are split by case.
`cargo anneal verify` checks the proof in its sandbox, replays it in a second kernel and binds
the result to hashes of the request, the capture and the specification. The latest run,
`bench/results/2026-12-23-kem-ct-anneal-2.json` at `e49eff1`, verified the three bodies, with the
axioms `propext` and `Quot.sound` only, as the run at `c722a44` did
(`bench/results/2026-12-15-kem-ct-anneal.json`).

IMPORTANT: Anneal is at 0.2.0-alpha.18, which its documentation calls stage 0 and experimental.

What this does not show:
- anything about the other bodies of the crate, among them every generated KEM function
- that the machine code computes the same thing: the capture is at opt-level 0 with overflow
  checks off, and Anneal does not relate its MIR model to what LLVM emits for the release build
- anything about timing. The constant-time theorems are the ones in `spec/kem`, about the
  programs in the IR

## The probes

`probe/` asks whether Anneal would take the generated code itself. It runs capture on
`gen::mlkem768::ek_check` (FIPS 203's modulus check on an encapsulation key) and on the other
helpers, with a trivial contract and a proof that does not check. On 2026-12-23, capture refused
(`bench/results/2026-12-23-kem-ct-anneal-2.json`):
- `ek_check`, with panic=unwind and with panic=abort: the call to `IntoIterator::into_iter` with
  which a `for` loop over a range starts
- `vb`: the inline `asm!` of the value barrier
- `wipe`: the type `slice::IterMut<u64>` of its loop

It admitted `declassified`. Capture names one refusal per body, so these are the first ones, not
necessarily the only ones. On 2026-12-15 (`bench/results/2026-12-15-kem-ct-anneal.json`), when the
generated functions still kept their buffers in `Vec`, capture stopped earlier in `ek_check`: at
the unwind cleanup block that drops the two `Vec` buffers, and with panic=abort at
`alloc::vec::from_elem`, i.e. the `vec!` that allocates them. PLAN 16.2 put the buffers in
fixed-size arrays. Thus before a proof could start, the generated functions would need loops that
Anneal can model in place of `for` over a range, a barrier that Anneal can model, and an indexed
loop in `wipe`. Note that the barrier is there to stop the compiler from using what it knows about a
value, which is the part an Anneal proof says nothing about.

## Running it

After installing cargo-anneal 0.2.0-alpha.18 and `cargo anneal setup`, from the repository root:

```bash
python3 spec/kem/rust/anneal/record.py
```

It writes `bench/results/<date>-kem-ct-anneal.json` with the verdict, the receipt's hashes,
axioms and assumptions, each probe's verdict, and the SHA3-256 of every input. A single proof
run is `cargo anneal verify --request spec/kem/rust/anneal/request.json`.
