module
public import KayoPrelude
public import Spec.AnywhereDecls
public import Spec.AstDecls
public import Spec.BuiltinsIntDecls
public import Spec.HookViewsDecls
public import Spec.MintWidthDecls
public import Spec.NormalizeDecls
public import Spec.OverloadDecls
public import Spec.SignatureDecls
public import Spec.TheoryDecls
public import Spec.ValidateDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
inductive Meet where
  | At : (List KoreSort) → Meet
  | Apart : Meet
  | Unknown : Meet
structure Naming where
  syms : (KayoMap String SymInfo)
  funcs : (KayoSet String)
  hooks : (KayoMap String String)
  named : (KayoSet String)
  ctors : (KayoSet String)
  valued : (KayoSet String)
  edges : (List (KoreSort × KoreSort))
inductive Spot where
  | Sort : KoreSort → Spot
  | Anywhere : Spot
structure Written where
  names : (KayoSet String)
  spots : (List Spot)

end KayoSpec
