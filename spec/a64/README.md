# ARM64 machine code from the constant-time IR

## TLDR;

In this README we describe a Lake package for the ARM64 back end of `spec/kem` (PLAN 13). The
goal is to emit ARM64 machine code from the IR of `spec/kem/CT/Lang.lean` in Lean, and to prove
once, for every program, that the code computes what `exec` computes and that its trace depends
only on the IR's trace. Every program that passes `check` would then keep its constant-time
theorem as machine code, and the programs proved equal to their specification would keep that
too.

We TL;DR:
- fetch the trusted ARM64 model of `arm64-semantics` (google-deepmind/code-verification,
  Apache-2.0) at a pinned commit, and check every file against `model.lock.json`
- build it with Lean v4.36.0, the toolchain of `spec/kem`. Its two trusted packages, `asm-core`
  and `arm64`, need Lean core only
- check that the model's decoder accepts the instructions the emitter will use (`A64/Smoke.lean`)

The emitter (13.2) and its proof (13.3) come next. Nothing here is a claim about machine code yet.

## The model

The model executes bytes: an instruction is fetched from memory as a 32-bit word and decoded by
the model's trusted decoder, then executed by `execInstPure` (`Arm64/Trusted/ISA/Eval.lean`). The
step relation is `Arm64.Step` (`Arm64/Trusted/ISA/Semantics.lean`). Each step also yields leakage
events (`Arm64/Trusted/Linux/Effects.lean`): the `pc`, the outcome of each conditional branch,
the address and width of every load and store, the operands of `udiv`, and the operands of any
instruction outside Arm's `FEAT_DIT` list. These are close to the IR's trace (branch, array
index, operands of variable-time operations).

The model is part of what a theorem here trusts, with the Lean kernel. Its authors test it
against LLVM, Unicorn and Arm's Sail model (`arm64-semantics/Arm64/TESTING.md` upstream); that
testing is not re-run here.

## Running it

```
cd spec/a64
python3 -I fetch.py           # the model into .deps/, checked against model.lock.json
lake build                    # the model and A64
```

From the repository root, `python3 -I spec/a64/record.py LAKE OUT.json` builds a clean export of
HEAD and writes a record with the build time, the disk it used and the axioms of each theorem.

## Files

- `fetch.py`, `model.lock.json`: the pinned commit, the paths fetched (a shallow, sparse checkout),
  and the sha256 of each of the 133 files
- `lakefile.toml`: the package, with the model as a path requirement into `.deps/`
- `A64/Smoke.lean`: the instruction words `llvm-mc -triple=aarch64` (LLVM 18.1.3) gives for
  `add`, `sub`, `mul`, `umulh`, `and`, `orr`, `eor`, `lsl`, `lsr`, `asr`, `udiv`, `msub`, `mvn`,
  `neg`, `ldr` and `str` with a scaled register index, `cbnz` and `ret`, and the kernel-checked
  theorem that the model decodes each of them
- `record.py`: the record

## What it does not cover

- whether the model matches a CPU. A proof about the model says nothing about a core where it
  is wrong
- speculation, caches and power, as in `spec/kem`
