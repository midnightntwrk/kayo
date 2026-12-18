import Lake
open Lake DSL

package «kayo-lang-proofs»
require «kayo-prelude» from "../kayo-prelude"

@[default_target]
lean_lib Spec
@[default_target]
lean_lib Sm83Spec
@[default_target]
lean_lib EvmSpec
@[default_target]
lean_lib MiniKSpec

@[default_target]
lean_lib KayoLangProofs where
  globs := #[.andSubmodules `KayoLangProofs]
