import Lake
open Lake DSL

package pqsap where
  -- An unknown name is an error, not a new implicit argument.
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib PQSAP where
  roots := #[`PQSAP, `Lists]

/-- Fails the build if a declaration depends on an axiom outside the standard three, or if the
kernel's checking is turned off. Adds no declaration. -/
@[default_target]
lean_lib Checks where
  globs := #[.submodules `Checks]
  leanOptions := #[⟨`warningAsError, true⟩]
