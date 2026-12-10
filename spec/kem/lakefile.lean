import Lake
open Lake DSL

package kem

/-- The constant-time model: the language, its leakage semantics, the checker and its proof. -/
@[default_target]
lean_lib CT where
  globs := #[.submodules `CT]

/-- Executable specifications, one module per KEM family, written from the standards. -/
@[default_target]
lean_lib KemSpec where
  globs := #[.submodules `KemSpec]

/-- Implementations in the constant-time language, with their constant-time theorems. -/
@[default_target]
lean_lib KemImpl where
  globs := #[.submodules `KemImpl]

lean_lib KemCheck where
  globs := #[.submodules `KemCheck]

lean_exe «check-keccak» where root := `KemCheck.Keccak
lean_exe «check-mlkem» where root := `KemCheck.MLKEM
lean_exe «check-xwing» where root := `KemCheck.XWing
lean_exe «check-frodo» where root := `KemCheck.Frodo
lean_exe «check-hqc» where root := `KemCheck.HQC
lean_exe «check-bike» where root := `KemCheck.BIKE
lean_exe «check-mceliece» where root := `KemCheck.McEliece
lean_exe «check-ntru» where root := `KemCheck.NTRU
lean_exe «check-kopis» where root := `KemCheck.Kopis
lean_exe «check-isogeny» where root := `KemCheck.Isogeny
lean_exe «emit-c» where root := `KemCheck.EmitC
lean_exe «check-mulvar» where root := `KemCheck.MulVar
lean_exe «check-recipient» where root := `KemCheck.Recipient
