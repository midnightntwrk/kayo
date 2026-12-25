import Lake
open Lake DSL

package «example-proofs» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from "../../../lean/kayo-prelude"

@[default_target]
lean_lib Sm83Spec

@[default_target]
lean_lib EvmSpec

@[default_target]
lean_lib ExampleProofs
