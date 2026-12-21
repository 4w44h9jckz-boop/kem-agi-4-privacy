import Lake
open Lake DSL

/-! A Lean specification of the delivery descriptor draft (erc/erc-delivery-descriptor.md) and of
the agility part the suites draft defines: the three formats, the rules A1 to A11 and B1 to B6 as
decidable checks, the address forms, the envelope, the receiver's part and the sender's choice,
the ids (RFC 8785 and keccak256) and the KEM descriptors' sizes. Lean core only, the suites draft's model in `spec/lean`
by path, and the KEM specifications of `spec/kem` (keccak256 and the sizes) by path. -/
package descriptor where
  -- An unknown name is an error, not a new implicit argument.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

require pqsap from ".." / "lean"
require kem from ".." / "kem"

@[default_target]
lean_lib Descriptor where
  roots := #[`Descriptor]

/-- Fails the build if a declaration depends on an axiom outside the standard three, or if the
kernel's checking is turned off. Adds no declaration. -/
@[default_target]
lean_lib Checks where
  globs := #[.submodules `DescriptorChecks]
  leanOptions := #[⟨`warningAsError, true⟩]

/-- Reads both vectors files and the kit's descriptors, runs the checks, prints the results as
JSON. `differential.py` compares them with `checklist/kitlib.py`. -/
@[default_target]
lean_exe differential where
  root := `Differential
