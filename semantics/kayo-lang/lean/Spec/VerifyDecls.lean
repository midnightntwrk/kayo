module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.HelpersDecls
public import Spec.TyformsDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
structure BuiltinSig where
  vars : (List String)
  params : (List KType)
  ret : KType
structure FnParts where
  partiality : Bool
  transparency : Bool
  attrs : (List KAttr)
  name : String
  generics : KGenericParams
  params : (List KParam)
  ret : KType
  guard : (Option KExpr)
  body : KBlock
structure FnSig where
  generics : (List KGenericParam)
  params : (List KType)
  ret : KType
  is_fn : Bool
structure GrammarSigs where
  toks : (KayoMap String KType)
  nts : (KayoMap String KType)
  params : (KayoMap String (List KType))
inductive Payload where
  | Tuple : (List KType) → Payload
  | Record : (List KFieldDecl) → Payload
structure RuleSig where
  params : (List KType)
  ret : KType
  takes_input : Bool
structure VerifyEnv where
  vars : (KayoMap String KType)
  bounds : (KayoMap String Int)
  generics : (KayoMap String (List KGenericParam))
  structs : (KayoMap String (List KFieldDecl))
  variants : (KayoMap String (List KVariantDecl))
  fns : (KayoMap String FnSig)
  ops : (KayoMap String FnSig)
  machines : (KayoMap String (List KFieldDecl))
  rules : (KayoMap String RuleSig)
  events : (KayoMap String KType)
  tapes_groups : (KayoMap String (List KFieldDecl))
  tokens_groups : (KayoMap String (KayoMap String KType))
  effect_scope : String
  fn_ret : (Option KType)
  callback_ret : (Option KType)
  in_rule : Bool
  machine : String

end KayoSpec
