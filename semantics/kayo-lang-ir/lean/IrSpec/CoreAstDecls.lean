module
public import KayoPrelude

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
inductive Signed where
  | Positive : Int → Signed
  | Negative : Int → Signed
inductive NatTerm where
  | Term : String → Signed → NatTerm
inductive CoreTy where
  | Atom : String → CoreTy
  | App : String → (List CoreTy) → CoreTy
  | Nat : Signed → (List NatTerm) → CoreTy
inductive BuiltinOp where
  | MapEmpty : BuiltinOp
  | MapInsert : BuiltinOp
  | MapGet : BuiltinOp
  | MapGetOr : BuiltinOp
  | MapContains : BuiltinOp
  | MapRemove : BuiltinOp
  | MapEntries : BuiltinOp
  | SetEmpty : BuiltinOp
  | SetInsert : BuiltinOp
  | SetContains : BuiltinOp
  | ListLen : BuiltinOp
  | ListPush : BuiltinOp
  | ListGet : BuiltinOp
  | ListGetOr : BuiltinOp
  | ListSet : BuiltinOp
  | ListTake : BuiltinOp
  | ListDrop : BuiltinOp
  | ListReverse : BuiltinOp
  | ListConcat : BuiltinOp
  | StrLen : BuiltinOp
  | StrConcat : BuiltinOp
  | StrStartsWith : BuiltinOp
  | StrEndsWith : BuiltinOp
  | StrStripPrefix : BuiltinOp
  | StrStripSuffix : BuiltinOp
  | StrSlice : BuiltinOp
  | StrByteAt : BuiltinOp
  | StrUnescapeLit : BuiltinOp
  | BytesEmpty : BuiltinOp
  | BytesFromU8 : BuiltinOp
  | BytesFromList : BuiltinOp
  | BytesZeros : BuiltinOp
  | BytesLen : BuiltinOp
  | BytesGet : BuiltinOp
  | BytesGetOr : BuiltinOp
  | BytesSlice : BuiltinOp
  | BytesConcat : BuiltinOp
  | BytesToU256Be : BuiltinOp
  | BytesFromU256Be : BuiltinOp
  | U256ToHex : BuiltinOp
  | U256FromHex : BuiltinOp
  | IntWrappingAdd : String → BuiltinOp
  | IntWrappingSub : String → BuiltinOp
  | IntWrappingMul : String → BuiltinOp
  | IntCheckedAdd : String → BuiltinOp
  | IntCheckedSub : String → BuiltinOp
  | IntCheckedMul : String → BuiltinOp
  | IntCheckedDiv : String → BuiltinOp
  | IntCheckedRem : String → BuiltinOp
  | IntTruncDiv : String → BuiltinOp
  | IntTruncRem : String → BuiltinOp
  | IntSaturatingAdd : String → BuiltinOp
  | IntSaturatingSub : String → BuiltinOp
  | IntSaturatingMul : String → BuiltinOp
  | IntToStr : String → BuiltinOp
  | IntCast : String → String → BuiltinOp
  | FloatFromBits : String → BuiltinOp
  | FloatToBits : String → BuiltinOp
  | FloatIsNaN : String → BuiltinOp
  | FloatIsInfinite : String → BuiltinOp
  | FloatNeg : String → BuiltinOp
  | FloatAbs : String → BuiltinOp
  | FloatAdd : String → BuiltinOp
  | FloatSub : String → BuiltinOp
  | FloatMul : String → BuiltinOp
  | FloatDiv : String → BuiltinOp
  | FloatRem : String → BuiltinOp
  | FloatSqrt : String → BuiltinOp
  | FloatIeeeEq : String → BuiltinOp
  | FloatIeeeLt : String → BuiltinOp
  | FloatIeeeLe : String → BuiltinOp
  | FloatIeeeGt : String → BuiltinOp
  | FloatIeeeGe : String → BuiltinOp
  | FloatCast : String → String → BuiltinOp
  | IntClz : String → BuiltinOp
  | IntCtz : String → BuiltinOp
  | IntPopcnt : String → BuiltinOp
  | IntRotl : String → BuiltinOp
  | IntRotr : String → BuiltinOp
  | IntLtS : String → BuiltinOp
  | IntLeS : String → BuiltinOp
  | IntGtS : String → BuiltinOp
  | IntGeS : String → BuiltinOp
  | IntDivS : String → BuiltinOp
  | IntRemS : String → BuiltinOp
  | IntCheckedDivS : String → BuiltinOp
  | IntCheckedRemS : String → BuiltinOp
  | IntShrSMasked : String → BuiltinOp
  | IntShrSSat : String → BuiltinOp
  | IntSext : String → BuiltinOp
inductive VarId where
  | Id : Int → VarId
inductive BitPart where
  | Lit : Int → Int → BitPart
  | Take : VarId → Int → BitPart
mutual
inductive CorePat where
  | Wild : CorePat
  | Num : Signed → CorePat
  | Float : String → Int → CorePat
  | True : CorePat
  | False : CorePat
  | Text : String → CorePat
  | Bind : VarId → CorePat
  | EqVar : VarId → CorePat
  | At : VarId → CorePat → CorePat
  | Or : CorePat → CorePat → CorePat
  | Pair : CorePat → CorePat → CorePat
  | Some : CorePat → CorePat
  | None : CorePat
  | Ok : CorePat → CorePat
  | Err : CorePat → CorePat
  | Ctor : String → String → (List CorePat) → CorePat
  | Variant : String → String → (List FieldPat) → CorePat
  | Record : String → (List FieldPat) → CorePat
  | Bits : (List BitPart) → CorePat
  | Nil : CorePat
  | Single : CorePat → CorePat
  | Cons : CorePat → CorePat → CorePat
inductive FieldPat where
  | Field : String → CorePat → FieldPat
  | Rest : FieldPat
end
mutual
inductive Arm where
  | Case : CorePat → CoreExpr → Arm
inductive CoreExpr where
  | Typed : CoreTy → Node → CoreExpr
inductive FieldExpr where
  | Field : String → CoreExpr → FieldExpr
inductive MaybeExpr where
  | Absent : MaybeExpr
  | Present : CoreExpr → MaybeExpr
inductive Node where
  | Unconstrained : Node
  | Unit : Node
  | Num : Signed → Node
  | Float : String → Int → Node
  | True : Node
  | False : Node
  | Text : String → Node
  | Var : VarId → Node
  | Const : String → Node
  | ConstParam : String → Node
  | Coerce : String → CoreExpr → Node
  | Pair : CoreExpr → CoreExpr → Node
  | Some : CoreExpr → Node
  | None : Node
  | Ok : CoreExpr → Node
  | Err : CoreExpr → Node
  | List : (List CoreExpr) → Node
  | Cons : CoreExpr → CoreExpr → Node
  | Fold : CoreExpr → CoreExpr → VarId → VarId → CoreExpr → Node
  | Quant : String → VarId → VarId → CoreExpr → Node
  | Builtin : BuiltinOp → (List CoreExpr) → Node
  | Call : String → (List CoreExpr) → Node
  | CallInst : String → CoreTy → (List CoreTy) → (List CoreExpr) → Node
  | Ctor : String → String → (List CoreExpr) → Node
  | Variant : String → String → (List FieldExpr) → Node
  | Record : String → MaybeExpr → (List FieldExpr) → Node
  | Field : String → CoreExpr → Node
  | Try : String → CoreExpr → Node
  | Assert : CoreExpr → MaybeExpr → Node
  | Let : CorePat → CoreTy → CoreExpr → CoreExpr → Node
  | If : CoreExpr → CoreExpr → CoreExpr → Node
  | Match : CoreExpr → (List Arm) → Node
  | Unary : String → CoreExpr → Node
  | Binary : String → String → CoreExpr → CoreExpr → Node
  | Is : CoreExpr → CorePat → Node
  | HookCall : String → String → (List CoreExpr) → Node
end
inductive Param where
  | Arg : VarId → CoreTy → Param
structure CoreAbiFnSig where
  name : String
  params : (List Param)
  ret_ty : CoreTy
structure CoreAbiRuleSig where
  name : String
  params : (List Param)
  ret_ty : (Option CoreTy)
inductive CoreGenericParam where
  | Type : String → (Option CoreTy) → CoreGenericParam
  | ConstNat : String → Int → CoreGenericParam
  | RefBound : String → CoreTy → CoreTy → CoreGenericParam
structure CoreUsingLawGroup where
  group : String
  version : String
  except : (List String)
structure CoreLawHeader where
  name : String
  is_premise : Bool
  using_groups : (List CoreUsingLawGroup)
structure CoreAbi where
  name : String
  generic_params : (List CoreGenericParam)
  fns : (List CoreAbiFnSig)
  rules : (List CoreAbiRuleSig)
  laws : (List CoreLawHeader)
inductive CoreConst where
  | Const : String → CoreTy → CoreExpr → CoreConst
structure CoreCrashRuleRef where
  tape : String
  rule : String
structure CoreCrashClause where
  persist : (List CoreCrashRuleRef)
  faults : (List CoreCrashRuleRef)
  barrier : (List CoreCrashRuleRef)
  reboot : (Option String)
structure CoreDeclMod where
  ns : String
  name : String
  module_id : String
inductive CoreVal where
  | Unit : CoreVal
  | Num : String → Int → CoreVal
  | Float : String → Int → CoreVal
  | Bool : Bool → CoreVal
  | Text : String → CoreVal
  | Raw : KayoBytes → CoreVal
  | Opt : (Option CoreVal) → CoreVal
  | Outcome : (Except CoreVal CoreVal) → CoreVal
  | Pair : CoreVal → CoreVal → CoreVal
  | Seq : (List CoreVal) → CoreVal
  | Dict : (KayoMap CoreVal CoreVal) → CoreVal
  | Keys : (KayoMap CoreVal CoreVal) → CoreVal
  | Record : String → (KayoMap String CoreVal) → CoreVal
  | Ctor : String → String → (List CoreVal) → CoreVal
  | Variant : String → String → (KayoMap String CoreVal) → CoreVal
inductive ParamName where
  | Name : String → ParamName
  | ConstNat : String → ParamName
  | ConstNatMin : String → Int → ParamName
inductive CoreFn where
  | Fn : String → String → (List ParamName) → (List Param) → CoreTy → MaybeExpr → MaybeExpr → CoreExpr → CoreFn
structure CoreGrammarRule where
  lhs : String
  ctor : String
  rhs : (List String)
structure CoreTokenSpec where
  name : String
  pattern : String
  skip : Bool
structure CoreGrammar where
  name : String
  ast_ty : String
  tok_specs : (List CoreTokenSpec)
  rules : (List CoreGrammarRule)
structure CoreHookFn where
  name : String
  params : (List CoreTy)
  ret_ty : CoreTy
structure CoreHook where
  name : String
  fns : (List CoreHookFn)
structure CoreHookBind where
  hook_ns : String
  op_name : String
  args : (List CoreExpr)
  result : CoreExpr
inductive CoreLaw where
  | Expr : String → CoreExpr → CoreLaw
  | Steps : String → String → VarId → VarId → CoreExpr → CoreLaw
  | Runs : String → String → VarId → CoreExpr → CoreLaw
structure CoreLawGroup where
  name : String
  version : String
  laws : (List CoreLawHeader)
structure CoreStateTrans where
  from_ctor : String
  from_pats : (List CorePat)
  to_ctor : String
  to_exprs : (List CoreExpr)
structure CoreTapeDiff where
  tape : String
  pat : CorePat
  after : MaybeExpr
inductive CoreWhere where
  | Requires : CoreExpr → CoreWhere
  | Let : CorePat → CoreTy → CoreExpr → CoreWhere
  | Emit : CoreExpr → CoreWhere
structure CoreRule where
  name : String
  is_input : Bool
  params : (List Param)
  ret_ty : (Option CoreTy)
  trans : (Option CoreStateTrans)
  diffs : (List CoreTapeDiff)
  wheres : (List CoreWhere)
structure CoreTape where
  name : String
  ty : CoreTy
  is_readonly : Bool
inductive FieldTy where
  | Field : String → CoreTy → FieldTy
inductive Variant where
  | Unit : String → Variant
  | Tuple : String → (List CoreTy) → Variant
  | Record : String → (List FieldTy) → Variant
structure CoreMachine where
  name : String
  emits_ty : (Option CoreTy)
  abi : (Option CoreTy)
  tape_decls : (List CoreTape)
  state_decls : (List Variant)
  terminals : (List String)
  rules : (List CoreRule)
structure CoreMachineHeader where
  name : String
  generic_params : (List CoreGenericParam)
  abi : (Option CoreTy)
structure CoreMappingArm where
  src_pat : CorePat
  dst_pat : CorePat
  src_expr : CoreExpr
  dst_expr : CoreExpr
structure CoreMapping where
  name : String
  src_ty : CoreTy
  dst_ty : CoreTy
  arms : (List CoreMappingArm)
structure CoreModule where
  id : String
  digest : String
structure CoreOverlap where
  machine_name : String
  rule_a : String
  rule_b : String
  status : String
inductive CoreTest where
  | Test : String → CoreExpr → CoreTest
inductive DataDecl where
  | Struct : String → (List ParamName) → (List FieldTy) → DataDecl
  | Enum : String → (List ParamName) → (List Variant) → DataDecl
inductive CoreProgram where
  | Program : (List DataDecl) → (List CoreConst) → (List CoreFn) → (List CoreTest) → CoreProgram
structure CoreQuery where
  name : String
  params : (List Param)
  ret_ty : CoreTy
  body : CoreExpr
structure CoreTapeGroup where
  name : String
  tape_decls : (List CoreTape)
structure CoreTestFull where
  name : String
  hook_binds : (List CoreHookBind)
  body : CoreExpr
structure CoreProgramFull where
  semantic_digest : String
  structs : (List DataDecl)
  enums : (List DataDecl)
  consts : (List CoreConst)
  hooks : (List CoreHook)
  fns : (List CoreFn)
  mappings : (List CoreMapping)
  grammars : (List CoreGrammar)
  machines : (List CoreMachine)
  laws : (List CoreLaw)
  queries : (List CoreQuery)
  tests : (List CoreTestFull)
  tape_groups : (List CoreTapeGroup)
  overlaps : (List CoreOverlap)
  modules : (List CoreModule)
  decl_modules : (List CoreDeclMod)
structure CoreRefinement where
  name : String
  generic_params : (List CoreGenericParam)
  impl_ty : CoreTy
  spec_ty : CoreTy
  map_relation : (Option String)
  observes : (List String)
  allow_undef : (List String)
  crash : (Option CoreCrashClause)
  using_groups : (List CoreUsingLawGroup)
structure CoreRelation where
  name : String
  params : (List Param)
  proof_only : Bool
structure CoreUseLawGroup where
  package : (Option String)
  module : String
  name : String
  version : String
structure CoreProgramV2 where
  abis : (List CoreAbi)
  law_groups : (List CoreLawGroup)
  use_law_groups : (List CoreUseLawGroup)
  relations : (List CoreRelation)
  refinements : (List CoreRefinement)
  transparent_fns : (List String)
  law_headers : (List CoreLawHeader)
  machine_headers : (List CoreMachineHeader)
structure CoreStep where
  machine_name : String
  tape_vals : (KayoMap String CoreVal)
  cur_state : CoreVal
  event : (Option CoreVal)

end KayoSpec.IrSpec
