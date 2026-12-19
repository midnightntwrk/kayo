import Lake
open Lake DSL

package «kayo-lang-proofs»
require «kayo-prelude» from "../../../lean/kayo-prelude"

@[default_target]
lean_lib Spec

@[default_target]
lean_lib KayoLangProofs where
  globs := #[.andSubmodules `KayoLangProofs]
