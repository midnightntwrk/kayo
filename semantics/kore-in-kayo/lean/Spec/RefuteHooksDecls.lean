module
public import Spec.EvalDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive HkHv where
  | Val : KorePattern → HkHv
  | NoVal : HkHv
  | Unknown : HkHv
structure HkMarks where
  total_fn : (KayoSet String)
  one_value : (KayoSet String)
  claim : (KayoSet String)
  hooked_total : Bool
  apps : (List KorePattern)
inductive HkPaint where
  | HkPaint : (KayoMap String Int) → Bool → Bool → HkPaint

end KayoSpec
