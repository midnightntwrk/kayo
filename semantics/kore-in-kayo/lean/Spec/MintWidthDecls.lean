module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
public import Spec.HookViewsDecls
public import Spec.SignatureDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure Words where
  present : Bool
  families : (KayoSet String)
  widths : (KayoMap String Int)
  unsettled : (KayoSet String)
  conflicted : (KayoSet String)
inductive Spelling where
  | Keep : Spelling
  | Respell : String → Spelling
  | Ticket : String → Spelling
structure Suffixes where
  known : Bool
  all : (List Int)

end KayoSpec
