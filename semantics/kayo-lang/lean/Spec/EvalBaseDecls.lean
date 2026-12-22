module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.HelpersDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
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
structure CfgRule where
  lhs : String
  rhs : (List CfgSym)
  action : CfgAction
  prec : Int
  assoc : String
structure ObjTokSpec where
  name : String
  ty : (Option KType)
  pat : String
  scope : String
  is_skip : Bool
structure ObjGrammar where
  start_nt : String
  toks : (List ObjTokSpec)
  rules : (List CfgRule)
  tok_prec : (KayoMap String (Int × String))
  lits : (KayoSet String)
  highlight_lits : (KayoSet String)
  lit_list : (List String)
inductive LrAction where
  | Shift : UInt64 → LrAction
  | Reduce : UInt64 → LrAction
  | Accept : LrAction
  | Conflict : LrAction
structure LrTable where
  rules : (List CfgRule)
  action : (KayoMap (UInt64 × String) LrAction)
  goto : (KayoMap (UInt64 × String) UInt64)
inductive Re where
  | Empty : Re
  | Eps : Re
  | Byte : UInt8 → Re
  | Class : Bool → (List (UInt8 × UInt8)) → Re
  | Utf8Mb : Re
  | Utf8MbExcept : (List (List UInt8)) → Re
  | Utf8Ws : Bool → Re
  | Utf8Tail : UInt8 → UInt8 → UInt8 → Re
  | Utf8TailExcept : UInt8 → UInt8 → UInt8 → (List (List UInt8)) → Re
  | StartAnchor : Re
  | EndAnchor : Re
  | WordBoundary : Bool → Re
  | Seq : Re → Re → Re
  | Alt : Re → Re → Re
  | Star : Re → Re
  | Plus : Re → Re
inductive ReBraceQuant where
  | NotQuant : ReBraceQuant
  | Valid : UInt64 → (Option UInt64) → UInt64 → ReBraceQuant
  | Invalid : ReBraceQuant
inductive ReGroupHeader where
  | Scoped : Bool → Bool → UInt64 → ReGroupHeader
  | Inline : Bool → Bool → UInt64 → ReGroupHeader

end KayoSpec
