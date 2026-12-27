module
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Admitted where
  | Admitted : (List KoreModule) → KorePattern → (List KoreReading) → Admitted
inductive InferFrame where
  | Visit : KorePattern → Int → InferFrame
  | Build : KorePattern → Int → UInt64 → InferFrame
inductive P1Outcome where
  | Accept : String → P1Outcome
  | Refuse : String → P1Outcome
  | Unsupported : String → P1Outcome
inductive PSort where
  | Invalid : PSort
  | Unknown : PSort
  | Known : KoreSort → PSort

end KayoSpec
