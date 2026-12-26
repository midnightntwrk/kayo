module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
public import Spec.HookViewsDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.SignatureDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Admitted where
  | Admitted : (List KoreModule) → KorePattern → (List KoreReading) → Admitted
inductive P1Outcome where
  | Accept : String → P1Outcome
  | Refuse : String → P1Outcome
  | Unsupported : String → P1Outcome
inductive PSort where
  | Invalid : PSort
  | Unknown : PSort
  | Known : KoreSort → PSort

end KayoSpec
