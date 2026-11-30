import Lake
open Lake DSL

/-! The privacy layer of the specification: the ERC's suite type with IND-CCA and ANO-CCA
terms, X-Wing's privacy terms, and the list-level model on suites of that type. It uses
VCVio (and through it Mathlib) at a fixed commit, on the toolchain `spec/lean` pins, and
imports the core model in `spec/lean` by path. -/
package pqsapPrivacy where
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require VCVio from git
  "https://github.com/Verified-zkEVM/VCV-io" @ "0ac1b41eba007fea9536ebe4818fab228f9b0869"

require pqsap from ".." / "lean"

@[default_target]
lean_lib Privacy where
  roots := #[`Privacy]
