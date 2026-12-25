module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.HelpersDecls
public import RegexSpec.AstDecls
public import RegexSpec.RegexDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
inductive CfgAction where
  | Ctor : String → String → (List UInt64) → CfgAction
  | UnitCtor : String → String → CfgAction
  | Pass : UInt64 → CfgAction
  | OptNone : CfgAction
  | OptSome : CfgAction
  | ListNil : CfgAction
  | ListSingle : CfgAction
  | ListSnoc : CfgAction
  | ListSnocSep : CfgAction
inductive CfgSym where
  | Lit : String → CfgSym
  | Tok : String → CfgSym
  | Nt : String → CfgSym
  | SelfNt : String → CfgSym
  | NtCall : String → (List KExpr) → CfgSym
structure CfgRule where
  lhs : String
  rhs : (List CfgSym)
  action : CfgAction
  prec : Int
  assoc : String
  binds : (List (String × UInt64))
  guard : (List KStmt)
inductive LrAction where
  | Shift : UInt64 → LrAction
  | Reduce : UInt64 → LrAction
  | Accept : LrAction
  | Conflict : LrAction
structure LrTable where
  rules : (List CfgRule)
  action : (KayoMap (UInt64 × String) LrAction)
  goto : (KayoMap (UInt64 × String) UInt64)
structure ObjTokSpec where
  name : String
  ty : (Option KType)
  pat : String
  compiled_re : (Option (Re × Bool))
  scope : String
  is_skip : Bool
structure ObjGrammar where
  start_nt : String
  toks : (List ObjTokSpec)
  rules : (List CfgRule)
  base_rules_by_nt : (KayoMap String (List CfgRule))
  lr_rules_by_nt : (KayoMap String (List CfgRule))
  helper_nts : (KayoSet String)
  nt_params : (KayoMap String (List KParam))
  tok_prec : (KayoMap String (Int × String))
  lits : (KayoSet String)
  highlight_lits : (KayoSet String)
  lit_list : (List String)
  lr : (Except String LrTable)

end KayoSpec
