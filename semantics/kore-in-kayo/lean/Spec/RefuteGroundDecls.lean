module
public import Spec.RefuteDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure GkCover where
  sort : KoreSort
  gens : (List KorePattern)
structure GkLaw where
  vars : (List (String × KoreSort))
  body : KorePattern
  least : Bool
  spread : Bool
  source : String
structure GkCx where
  th : Theory
  kb : RfKb
  pol : SemPolicy
  off : (KayoSet String)
  covers : (List GkCover)
  laws : (List GkLaw)
  seeds : (List KorePattern)
  wits : (List (KorePattern × KorePattern))
  small : (List KoreSort)
  covered : (KayoSet String)
  kin : (List (String × String))
  ways : Bool
  closed : Bool
  has_hooks : Bool
  has_json : Bool
structure GkSt where
  eg : EGraph
  held : (List (Int × Int))

end KayoSpec
