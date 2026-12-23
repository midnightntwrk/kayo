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
  | Rep : Re → UInt64 → (Option UInt64) → Re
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
inductive LrAction where
  | Shift : UInt64 → LrAction
  | Reduce : UInt64 → LrAction
  | Accept : LrAction
  | Conflict : LrAction
structure LrTable where
  rules : (List CfgRule)
  action : (KayoMap (UInt64 × String) LrAction)
  goto : (KayoMap (UInt64 × String) UInt64)
inductive ReBraceQuant where
  | NotQuant : ReBraceQuant
  | Valid : UInt64 → (Option UInt64) → UInt64 → ReBraceQuant
  | Invalid : ReBraceQuant
inductive ReGroupHeader where
  | Scoped : Bool → Bool → UInt64 → ReGroupHeader
  | Inline : Bool → Bool → UInt64 → ReGroupHeader
structure ReParseFrame where
  alts : (List Re)
  «prefix» : (List Re)
  ci : Bool
  dot_nl : Bool
  group_nodes : UInt64
  group_max_depth : UInt64
structure ReParseState where
  idx : UInt64
  alts : (List Re)
  «prefix» : (List Re)
  last : (Option Re)
  ci : Bool
  dot_nl : Bool
  group_nodes : UInt64
  last_nodes : UInt64
  group_max_depth : UInt64
  last_depth : UInt64
  stack_len : UInt64
  stack : (List ReParseFrame)
inductive ReParseStep where
  | More : ReParseState → ReParseStep
  | Done : (Option Re) → ReParseStep
structure RePrefixState where
  rs : (List Re)
  prev_non_ascii : Bool
  prev_w : Bool
  idx : UInt64
  best_end : UInt64
inductive RePrefixRes where
  | More : RePrefixState → RePrefixRes
  | Done : UInt64 → RePrefixRes
structure ReStepState where
  rs : (List Re)
  prev_non_ascii : Bool
  prev_w : Bool
  idx : UInt64
inductive ReStepRes where
  | More : ReStepState → ReStepRes
  | Done : Bool → ReStepRes

end KayoSpec
