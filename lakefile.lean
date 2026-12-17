import Lake
open Lake DSL

package emRounding where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Pinned to the FloatLib commit this code was checked against (Lean 4.36.0, Mathlib v4.36.0).
require floatlib from git
  "https://github.com/lean-dojo/FloatLib.git" @ "b8cb1416a39d903b42bdef15e0e85a195c1129d9"

@[default_target]
lean_lib EMRounding

lean_exe emdemo where
  root := `Main
