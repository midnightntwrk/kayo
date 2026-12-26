module
public import Spec.BuiltinsJsonDecls
public import Spec.MatchingDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive SAns where
  | Term : KorePattern → SAns
  | Capture : SAns
  | Uncovered : SAns
inductive SEntry where
  | Entry : String → KorePattern → (List String) → SEntry

end KayoSpec
