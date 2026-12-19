import Lake
open Lake DSL

package «core-ir-proofs»
require «kayo-prelude» from "../../../lean/kayo-prelude"

@[default_target]
lean_lib Spec

@[default_target]
lean_lib CoreIrProofs where
  globs := #[.submodules `CoreIrProofs]
