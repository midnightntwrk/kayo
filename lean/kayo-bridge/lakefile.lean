import Lake
open Lake DSL

package «kayo-bridge» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require «kayo-prelude» from "../kayo-prelude"
require «kore-in-lean» from "../../kore-in-lean"
require «core-ir-proofs» from "../../semantics/kayo-lang-ir/lean"

@[default_target]
lean_lib KayoBridge where
  roots := #[`KayoBridge.Encode, `KayoBridge.EqModel, `KayoBridge.Machine, `KayoBridge.Model,
    `KayoBridge.RuleSim, `KayoBridge.EffectSim]
  globs := #[.one `KayoBridge, .one `KayoBridge.Encode, .andSubmodules `KayoBridge.EqModel,
    .one `KayoBridge.Machine, .one `KayoBridge.Model, .one `KayoBridge.RuleSim,
    .one `KayoBridge.EffectSim]

@[default_target]
lean_lib KayoBridgeCertificates where
  globs := #[.one `KayoBridge.Certificates]

@[default_target]
lean_lib KayoBridgeExamples where
  globs := #[.submodules `examples, .one `KayoBridge.RuleOutcome]
