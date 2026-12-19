import Lake
open Lake DSL

package «kayo-bridge» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from "../kayo-prelude"
require «kore-in-lean» from "../../kore-in-lean"

@[default_target]
lean_lib KayoBridge where
  globs := #[.one `KayoBridge, .submodules `KayoBridge]

@[default_target]
lean_lib KayoBridgeExamples where
  globs := #[.submodules `examples]
