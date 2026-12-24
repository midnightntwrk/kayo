module
public import KayoPrelude
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive SymInfo where
  | Sym : (List String) → (List KoreSort) → KoreSort → SymInfo
inductive SortInfo where
  | Sort : (List String) → Bool → (List KoreApp) → SortInfo
structure Sig where
  sorts : (KayoMap String SortInfo)
  symbols : (KayoMap String SymInfo)

end KayoSpec
