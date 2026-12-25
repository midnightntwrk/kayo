import Lake
open Lake DSL

package «mini-k-proofs» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from "../../../lean/kayo-prelude"

@[default_target]
lean_lib MiniKSpec

@[default_target]
lean_lib MiniKProofs
