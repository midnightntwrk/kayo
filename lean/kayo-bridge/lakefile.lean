import Lake
open Lake DSL

package «kayo-bridge» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from "../kayo-prelude"
require «kore-in-lean» from "../../kore-in-lean"
require «core-ir-proofs» from "../../semantics/kayo-lang-ir/lean"

@[default_target]
lean_lib KayoBridge where
  globs := #[.one `KayoBridge, .submodules `KayoBridge]

@[default_target]
lean_lib KayoBridgeExamples where
  globs := #[.submodules `examples]
