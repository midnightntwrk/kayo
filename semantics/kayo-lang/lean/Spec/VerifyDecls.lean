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
structure AbiSig where
  generics : (List KGenericParam)
  items : (List KAbiItem)
structure BuiltinSig where
  vars : (List String)
  params : (List KType)
  ret : KType
structure FnSig where
  generics : (List KGenericParam)
  params : (List KType)
  ret : KType
  is_fn : Bool
structure HostSig where
  ifaces : (List KType)
  effects : (List String)
structure RuleSig where
  params : (List KType)
  out : (Option KType)
  guarded : Bool
  takes_input : Bool
  «from» : (Option String)
  «to» : (Option (List String))
structure VerifyEnv where
  vars : (KayoMap String KType)
  bounds : (KayoMap String Int)
  generics : (KayoMap String (List KGenericParam))
  structs : (KayoMap String (List KFieldDecl))
  kinds : (KayoMap String String)
  variants : (KayoMap String (List KVariantDecl))
  fns : (KayoMap String FnSig)
  ops : (KayoMap String FnSig)
  machines : (KayoMap String (List KFieldDecl))
  rules : (KayoMap String RuleSig)
  machine_states : (KayoMap String (List String))
  hosts : (KayoMap String HostSig)
  abis : (KayoMap String AbiSig)
  param_abis : (KayoMap String KType)
  events : (KayoMap String KType)
  tapes_groups : (KayoMap String (List KFieldDecl))
  tokens_groups : (KayoMap String (KayoMap String KType))
  effect_scope : String
  fn_ret : (Option KType)
  callback_ret : (Option KType)
  in_rule : Bool
  prunes : Bool
  dead : Bool
  machine : String
  entries : (KayoMap String (KayoMap String (KayoMap String KType)))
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
structure GrammarSigs where
  toks : (KayoMap String KType)
  nts : (KayoMap String KType)
  params : (KayoMap String (List KType))
inductive Payload where
  | Tuple : (List KType) → Payload
  | Record : (List KFieldDecl) → Payload

end KayoSpec
