module
public import KayoPrelude
public import Spec.AstDecls
public import Spec.CheckDecls
public import Spec.ElaborateDecls
public import Spec.EvalBaseDecls
public import Spec.HelpersDecls
public import RegexSpec.AstDecls
public import RegexSpec.RegexDecls
public import Spec.LimitsDecls
public import Spec.TyformsDecls
public import Spec.UsefulnessDecls
public import Spec.VerifyDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
inductive EvalFlow where
  | Ok : KVal → EvalFlow
  | PropNone : EvalFlow
  | PropErr : KVal → EvalFlow
  | SelfTail : (List KVal) → EvalFlow
  | Refused : String → EvalFlow
  | Incomplete : String → EvalFlow
structure FnMeasure where
  name : String
  args : (KayoMap String KType)
  value : Int
structure HookEntry where
  hook_ns : String
  op_name : String
  args : (List KVal)
  res : KVal
structure SealedFn where
  name : String
  generics : (List KGenericParam)
  params : (List KParam)
  ret_ty : KType
  req : (Option KExpr)
  decreases : (Option KExpr)
  body : KBlock
structure SealedRule where
  name : String
  has_params : Bool
  params : (List KParam)
  ret_ty : (Option KType)
  trans : (Option (KStatePat × KStateExpr))
  diffs : (List KTapeDiff)
  wh : (Option KBlock)
  guarded : Bool
structure SealedMachine where
  name : String
  generics : (List KGenericParam)
  state_owner : String
  tps : (KayoMap String KType)
  ro_tps : (KayoSet String)
  sts : (List KVariantDecl)
  terminals : (KayoSet String)
  rls : (List SealedRule)
structure SealedMapping where
  src_w : KWidth
  arms : (List KMappingArm)
structure EvalWorld where
  consts : (KayoMap String KVal)
  fns : (KayoMap String SealedFn)
  queries : (KayoMap String ((List KParam) × (KType × KBlock)))
  laws : (KayoMap String KLawBody)
  mappings : (KayoMap String SealedMapping)
  grammars : (KayoMap String ObjGrammar)
  machines : (KayoMap String SealedMachine)
  struct_fields : (KayoMap String (KayoMap String KType))
  tapes_groups : (KayoMap String (List KTapeDecl))
  tokens_groups : (KayoMap String (List ObjTokSpec))
  hooks : (KayoSet String)
  enums : (KayoMap String (KayoSet String))
  hook_binds : (List HookEntry)
  caller_measure : (Option FnMeasure)
  generic_args : (KayoMap String KType)
  in_rule_mode : Bool
  limits : Limits
  depth : Int
  const_steps : (Option Int)
  ord : DeclOrder
structure GuardMemo where
  memo : (KayoMap (String × ((List KVal) × UInt64)) ((List (KVal × UInt64)) × UInt64))
  depth_memo : (KayoMap (String × ((List KVal) × (UInt64 × UInt64))) ((List (KVal × UInt64)) × UInt64))
  hit_cycle : Bool
  hit_depth : Bool
  ever_hit_depth : Bool
  max_depth : UInt64
inductive RuleFireResult where
  | Fired : KVal → KVal → RuleFireResult
  | NotEnabled : RuleFireResult
  | Refused : String → RuleFireResult
  | Incomplete : String → RuleFireResult
inductive WhereOutcome where
  | Matched : (KayoMap String KVal) → KVal → (Option KExpr) → WhereOutcome
  | Rollback : WhereOutcome
  | Refused : String → WhereOutcome
  | Incomplete : String → WhereOutcome

end KayoSpec
