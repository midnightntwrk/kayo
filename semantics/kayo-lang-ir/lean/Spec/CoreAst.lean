module
public import Spec.Types

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
inductive CoreTy where
  | Atom : String → CoreTy
  | App : String → (List CoreTy) → CoreTy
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
inductive VarId where
  | Id : Int → VarId
inductive BitPart where
  | Lit : Int → Int → BitPart
  | Take : VarId → Int → BitPart
inductive Signed where
  | Positive : Int → Signed
  | Negative : Int → Signed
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
end
inductive CoreConst where
  | Const : String → CoreTy → CoreExpr → CoreConst
structure CoreDeclMod where
  ns : String
  name : String
  module_id : String
inductive Param where
  | Arg : VarId → CoreTy → Param
inductive ParamName where
  | Name : String → ParamName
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
  refines_base : (Option String)
  tape_decls : (List CoreTape)
  state_decls : (List Variant)
  terminals : (List String)
  rules : (List CoreRule)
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
structure CoreStep where
  machine_name : String
  tape_vals : (KayoMap String CoreVal)
  cur_state : CoreVal
  event : (Option CoreVal)

end KayoSpec
end

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
mutual
def __kayo_canon_CoreTy (x : CoreTy) : String :=
  match x with
  | .Atom a0 => "ctor(CoreTy::Atom(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .App a0 a1 => "ctor(CoreTy::App(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_CoreTy_nested0 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_CoreTy_nested0 (x : (List CoreTy)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreTy a) :: __kayo_canon_CoreTy_nested0 xs
termination_by structural x
end
instance : KayoCanon CoreTy := ⟨__kayo_canon_CoreTy⟩
instance : Repr CoreTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CoreTy : CoreTy → Nat
  | .Atom _ => 0
  | .App _ _ => 1
mutual
def __kayo_cmp_CoreTy (x y : CoreTy) : Ordering :=
  match x with
  | .Atom a0 => match y with | .Atom b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CoreTy y)
  | .App a0 a1 => match y with | .App b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreTy_nested0 a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CoreTy y)
termination_by structural x
def __kayo_cmp_CoreTy_nested0 (x y : (List CoreTy)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreTy a b) with | .eq => __kayo_cmp_CoreTy_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp CoreTy := ⟨__kayo_cmp_CoreTy⟩
instance : BEq CoreTy := ⟨fun x y => __kayo_cmp_CoreTy x y == .eq⟩
instance : KayoKeyOrd CoreTy := ⟨fun x y => __kayo_cmp_CoreTy x y == .lt⟩
def __kayo_canon_BuiltinOp (x : BuiltinOp) : String :=
  match x with
  | .MapEmpty => "ctor(BuiltinOp::MapEmpty" ++ String.intercalate ", " [] ++ ")"
  | .MapInsert => "ctor(BuiltinOp::MapInsert" ++ String.intercalate ", " [] ++ ")"
  | .MapGet => "ctor(BuiltinOp::MapGet" ++ String.intercalate ", " [] ++ ")"
  | .MapGetOr => "ctor(BuiltinOp::MapGetOr" ++ String.intercalate ", " [] ++ ")"
  | .MapContains => "ctor(BuiltinOp::MapContains" ++ String.intercalate ", " [] ++ ")"
  | .MapRemove => "ctor(BuiltinOp::MapRemove" ++ String.intercalate ", " [] ++ ")"
  | .MapEntries => "ctor(BuiltinOp::MapEntries" ++ String.intercalate ", " [] ++ ")"
  | .SetEmpty => "ctor(BuiltinOp::SetEmpty" ++ String.intercalate ", " [] ++ ")"
  | .SetInsert => "ctor(BuiltinOp::SetInsert" ++ String.intercalate ", " [] ++ ")"
  | .SetContains => "ctor(BuiltinOp::SetContains" ++ String.intercalate ", " [] ++ ")"
  | .ListLen => "ctor(BuiltinOp::ListLen" ++ String.intercalate ", " [] ++ ")"
  | .ListPush => "ctor(BuiltinOp::ListPush" ++ String.intercalate ", " [] ++ ")"
  | .ListGet => "ctor(BuiltinOp::ListGet" ++ String.intercalate ", " [] ++ ")"
  | .ListGetOr => "ctor(BuiltinOp::ListGetOr" ++ String.intercalate ", " [] ++ ")"
  | .ListSet => "ctor(BuiltinOp::ListSet" ++ String.intercalate ", " [] ++ ")"
  | .ListTake => "ctor(BuiltinOp::ListTake" ++ String.intercalate ", " [] ++ ")"
  | .ListDrop => "ctor(BuiltinOp::ListDrop" ++ String.intercalate ", " [] ++ ")"
  | .ListReverse => "ctor(BuiltinOp::ListReverse" ++ String.intercalate ", " [] ++ ")"
  | .ListConcat => "ctor(BuiltinOp::ListConcat" ++ String.intercalate ", " [] ++ ")"
  | .StrLen => "ctor(BuiltinOp::StrLen" ++ String.intercalate ", " [] ++ ")"
  | .StrConcat => "ctor(BuiltinOp::StrConcat" ++ String.intercalate ", " [] ++ ")"
  | .StrStartsWith => "ctor(BuiltinOp::StrStartsWith" ++ String.intercalate ", " [] ++ ")"
  | .StrEndsWith => "ctor(BuiltinOp::StrEndsWith" ++ String.intercalate ", " [] ++ ")"
  | .StrStripPrefix => "ctor(BuiltinOp::StrStripPrefix" ++ String.intercalate ", " [] ++ ")"
  | .StrStripSuffix => "ctor(BuiltinOp::StrStripSuffix" ++ String.intercalate ", " [] ++ ")"
  | .StrSlice => "ctor(BuiltinOp::StrSlice" ++ String.intercalate ", " [] ++ ")"
  | .StrByteAt => "ctor(BuiltinOp::StrByteAt" ++ String.intercalate ", " [] ++ ")"
  | .StrUnescapeLit => "ctor(BuiltinOp::StrUnescapeLit" ++ String.intercalate ", " [] ++ ")"
  | .BytesEmpty => "ctor(BuiltinOp::BytesEmpty" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromU8 => "ctor(BuiltinOp::BytesFromU8" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromList => "ctor(BuiltinOp::BytesFromList" ++ String.intercalate ", " [] ++ ")"
  | .BytesZeros => "ctor(BuiltinOp::BytesZeros" ++ String.intercalate ", " [] ++ ")"
  | .BytesLen => "ctor(BuiltinOp::BytesLen" ++ String.intercalate ", " [] ++ ")"
  | .BytesGet => "ctor(BuiltinOp::BytesGet" ++ String.intercalate ", " [] ++ ")"
  | .BytesGetOr => "ctor(BuiltinOp::BytesGetOr" ++ String.intercalate ", " [] ++ ")"
  | .BytesSlice => "ctor(BuiltinOp::BytesSlice" ++ String.intercalate ", " [] ++ ")"
  | .BytesConcat => "ctor(BuiltinOp::BytesConcat" ++ String.intercalate ", " [] ++ ")"
  | .BytesToU256Be => "ctor(BuiltinOp::BytesToU256Be" ++ String.intercalate ", " [] ++ ")"
  | .BytesFromU256Be => "ctor(BuiltinOp::BytesFromU256Be" ++ String.intercalate ", " [] ++ ")"
  | .U256ToHex => "ctor(BuiltinOp::U256ToHex" ++ String.intercalate ", " [] ++ ")"
  | .U256FromHex => "ctor(BuiltinOp::U256FromHex" ++ String.intercalate ", " [] ++ ")"
  | .IntWrappingAdd a0 => "ctor(BuiltinOp::IntWrappingAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntWrappingSub a0 => "ctor(BuiltinOp::IntWrappingSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntWrappingMul a0 => "ctor(BuiltinOp::IntWrappingMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedAdd a0 => "ctor(BuiltinOp::IntCheckedAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedSub a0 => "ctor(BuiltinOp::IntCheckedSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedMul a0 => "ctor(BuiltinOp::IntCheckedMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedDiv a0 => "ctor(BuiltinOp::IntCheckedDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedRem a0 => "ctor(BuiltinOp::IntCheckedRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntTruncDiv a0 => "ctor(BuiltinOp::IntTruncDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntTruncRem a0 => "ctor(BuiltinOp::IntTruncRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingAdd a0 => "ctor(BuiltinOp::IntSaturatingAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingSub a0 => "ctor(BuiltinOp::IntSaturatingSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSaturatingMul a0 => "ctor(BuiltinOp::IntSaturatingMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntToStr a0 => "ctor(BuiltinOp::IntToStr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCast a0 a1 => "ctor(BuiltinOp::IntCast(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .FloatFromBits a0 => "ctor(BuiltinOp::FloatFromBits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatToBits a0 => "ctor(BuiltinOp::FloatToBits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIsNaN a0 => "ctor(BuiltinOp::FloatIsNaN(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIsInfinite a0 => "ctor(BuiltinOp::FloatIsInfinite(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatNeg a0 => "ctor(BuiltinOp::FloatNeg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatAbs a0 => "ctor(BuiltinOp::FloatAbs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatAdd a0 => "ctor(BuiltinOp::FloatAdd(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatSub a0 => "ctor(BuiltinOp::FloatSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatMul a0 => "ctor(BuiltinOp::FloatMul(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatDiv a0 => "ctor(BuiltinOp::FloatDiv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatRem a0 => "ctor(BuiltinOp::FloatRem(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatSqrt a0 => "ctor(BuiltinOp::FloatSqrt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeEq a0 => "ctor(BuiltinOp::FloatIeeeEq(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeLt a0 => "ctor(BuiltinOp::FloatIeeeLt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeLe a0 => "ctor(BuiltinOp::FloatIeeeLe(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeGt a0 => "ctor(BuiltinOp::FloatIeeeGt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatIeeeGe a0 => "ctor(BuiltinOp::FloatIeeeGe(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatCast a0 a1 => "ctor(BuiltinOp::FloatCast(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon BuiltinOp := ⟨__kayo_canon_BuiltinOp⟩
instance : Repr BuiltinOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_BuiltinOp : BuiltinOp → Nat
  | .MapEmpty => 0
  | .MapInsert => 1
  | .MapGet => 2
  | .MapGetOr => 3
  | .MapContains => 4
  | .MapRemove => 5
  | .MapEntries => 6
  | .SetEmpty => 7
  | .SetInsert => 8
  | .SetContains => 9
  | .ListLen => 10
  | .ListPush => 11
  | .ListGet => 12
  | .ListGetOr => 13
  | .ListSet => 14
  | .ListTake => 15
  | .ListDrop => 16
  | .ListReverse => 17
  | .ListConcat => 18
  | .StrLen => 19
  | .StrConcat => 20
  | .StrStartsWith => 21
  | .StrEndsWith => 22
  | .StrStripPrefix => 23
  | .StrStripSuffix => 24
  | .StrSlice => 25
  | .StrByteAt => 26
  | .StrUnescapeLit => 27
  | .BytesEmpty => 28
  | .BytesFromU8 => 29
  | .BytesFromList => 30
  | .BytesZeros => 31
  | .BytesLen => 32
  | .BytesGet => 33
  | .BytesGetOr => 34
  | .BytesSlice => 35
  | .BytesConcat => 36
  | .BytesToU256Be => 37
  | .BytesFromU256Be => 38
  | .U256ToHex => 39
  | .U256FromHex => 40
  | .IntWrappingAdd _ => 41
  | .IntWrappingSub _ => 42
  | .IntWrappingMul _ => 43
  | .IntCheckedAdd _ => 44
  | .IntCheckedSub _ => 45
  | .IntCheckedMul _ => 46
  | .IntCheckedDiv _ => 47
  | .IntCheckedRem _ => 48
  | .IntTruncDiv _ => 49
  | .IntTruncRem _ => 50
  | .IntSaturatingAdd _ => 51
  | .IntSaturatingSub _ => 52
  | .IntSaturatingMul _ => 53
  | .IntToStr _ => 54
  | .IntCast _ _ => 55
  | .FloatFromBits _ => 56
  | .FloatToBits _ => 57
  | .FloatIsNaN _ => 58
  | .FloatIsInfinite _ => 59
  | .FloatNeg _ => 60
  | .FloatAbs _ => 61
  | .FloatAdd _ => 62
  | .FloatSub _ => 63
  | .FloatMul _ => 64
  | .FloatDiv _ => 65
  | .FloatRem _ => 66
  | .FloatSqrt _ => 67
  | .FloatIeeeEq _ => 68
  | .FloatIeeeLt _ => 69
  | .FloatIeeeLe _ => 70
  | .FloatIeeeGt _ => 71
  | .FloatIeeeGe _ => 72
  | .FloatCast _ _ => 73
def __kayo_cmp_BuiltinOp (x y : BuiltinOp) : Ordering :=
  match x with
  | .MapEmpty => match y with | .MapEmpty => Ordering.eq | _ => compare 0 (__kayo_tag_BuiltinOp y)
  | .MapInsert => match y with | .MapInsert => Ordering.eq | _ => compare 1 (__kayo_tag_BuiltinOp y)
  | .MapGet => match y with | .MapGet => Ordering.eq | _ => compare 2 (__kayo_tag_BuiltinOp y)
  | .MapGetOr => match y with | .MapGetOr => Ordering.eq | _ => compare 3 (__kayo_tag_BuiltinOp y)
  | .MapContains => match y with | .MapContains => Ordering.eq | _ => compare 4 (__kayo_tag_BuiltinOp y)
  | .MapRemove => match y with | .MapRemove => Ordering.eq | _ => compare 5 (__kayo_tag_BuiltinOp y)
  | .MapEntries => match y with | .MapEntries => Ordering.eq | _ => compare 6 (__kayo_tag_BuiltinOp y)
  | .SetEmpty => match y with | .SetEmpty => Ordering.eq | _ => compare 7 (__kayo_tag_BuiltinOp y)
  | .SetInsert => match y with | .SetInsert => Ordering.eq | _ => compare 8 (__kayo_tag_BuiltinOp y)
  | .SetContains => match y with | .SetContains => Ordering.eq | _ => compare 9 (__kayo_tag_BuiltinOp y)
  | .ListLen => match y with | .ListLen => Ordering.eq | _ => compare 10 (__kayo_tag_BuiltinOp y)
  | .ListPush => match y with | .ListPush => Ordering.eq | _ => compare 11 (__kayo_tag_BuiltinOp y)
  | .ListGet => match y with | .ListGet => Ordering.eq | _ => compare 12 (__kayo_tag_BuiltinOp y)
  | .ListGetOr => match y with | .ListGetOr => Ordering.eq | _ => compare 13 (__kayo_tag_BuiltinOp y)
  | .ListSet => match y with | .ListSet => Ordering.eq | _ => compare 14 (__kayo_tag_BuiltinOp y)
  | .ListTake => match y with | .ListTake => Ordering.eq | _ => compare 15 (__kayo_tag_BuiltinOp y)
  | .ListDrop => match y with | .ListDrop => Ordering.eq | _ => compare 16 (__kayo_tag_BuiltinOp y)
  | .ListReverse => match y with | .ListReverse => Ordering.eq | _ => compare 17 (__kayo_tag_BuiltinOp y)
  | .ListConcat => match y with | .ListConcat => Ordering.eq | _ => compare 18 (__kayo_tag_BuiltinOp y)
  | .StrLen => match y with | .StrLen => Ordering.eq | _ => compare 19 (__kayo_tag_BuiltinOp y)
  | .StrConcat => match y with | .StrConcat => Ordering.eq | _ => compare 20 (__kayo_tag_BuiltinOp y)
  | .StrStartsWith => match y with | .StrStartsWith => Ordering.eq | _ => compare 21 (__kayo_tag_BuiltinOp y)
  | .StrEndsWith => match y with | .StrEndsWith => Ordering.eq | _ => compare 22 (__kayo_tag_BuiltinOp y)
  | .StrStripPrefix => match y with | .StrStripPrefix => Ordering.eq | _ => compare 23 (__kayo_tag_BuiltinOp y)
  | .StrStripSuffix => match y with | .StrStripSuffix => Ordering.eq | _ => compare 24 (__kayo_tag_BuiltinOp y)
  | .StrSlice => match y with | .StrSlice => Ordering.eq | _ => compare 25 (__kayo_tag_BuiltinOp y)
  | .StrByteAt => match y with | .StrByteAt => Ordering.eq | _ => compare 26 (__kayo_tag_BuiltinOp y)
  | .StrUnescapeLit => match y with | .StrUnescapeLit => Ordering.eq | _ => compare 27 (__kayo_tag_BuiltinOp y)
  | .BytesEmpty => match y with | .BytesEmpty => Ordering.eq | _ => compare 28 (__kayo_tag_BuiltinOp y)
  | .BytesFromU8 => match y with | .BytesFromU8 => Ordering.eq | _ => compare 29 (__kayo_tag_BuiltinOp y)
  | .BytesFromList => match y with | .BytesFromList => Ordering.eq | _ => compare 30 (__kayo_tag_BuiltinOp y)
  | .BytesZeros => match y with | .BytesZeros => Ordering.eq | _ => compare 31 (__kayo_tag_BuiltinOp y)
  | .BytesLen => match y with | .BytesLen => Ordering.eq | _ => compare 32 (__kayo_tag_BuiltinOp y)
  | .BytesGet => match y with | .BytesGet => Ordering.eq | _ => compare 33 (__kayo_tag_BuiltinOp y)
  | .BytesGetOr => match y with | .BytesGetOr => Ordering.eq | _ => compare 34 (__kayo_tag_BuiltinOp y)
  | .BytesSlice => match y with | .BytesSlice => Ordering.eq | _ => compare 35 (__kayo_tag_BuiltinOp y)
  | .BytesConcat => match y with | .BytesConcat => Ordering.eq | _ => compare 36 (__kayo_tag_BuiltinOp y)
  | .BytesToU256Be => match y with | .BytesToU256Be => Ordering.eq | _ => compare 37 (__kayo_tag_BuiltinOp y)
  | .BytesFromU256Be => match y with | .BytesFromU256Be => Ordering.eq | _ => compare 38 (__kayo_tag_BuiltinOp y)
  | .U256ToHex => match y with | .U256ToHex => Ordering.eq | _ => compare 39 (__kayo_tag_BuiltinOp y)
  | .U256FromHex => match y with | .U256FromHex => Ordering.eq | _ => compare 40 (__kayo_tag_BuiltinOp y)
  | .IntWrappingAdd a0 => match y with | .IntWrappingAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 41 (__kayo_tag_BuiltinOp y)
  | .IntWrappingSub a0 => match y with | .IntWrappingSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 42 (__kayo_tag_BuiltinOp y)
  | .IntWrappingMul a0 => match y with | .IntWrappingMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 43 (__kayo_tag_BuiltinOp y)
  | .IntCheckedAdd a0 => match y with | .IntCheckedAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 44 (__kayo_tag_BuiltinOp y)
  | .IntCheckedSub a0 => match y with | .IntCheckedSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 45 (__kayo_tag_BuiltinOp y)
  | .IntCheckedMul a0 => match y with | .IntCheckedMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 46 (__kayo_tag_BuiltinOp y)
  | .IntCheckedDiv a0 => match y with | .IntCheckedDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 47 (__kayo_tag_BuiltinOp y)
  | .IntCheckedRem a0 => match y with | .IntCheckedRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 48 (__kayo_tag_BuiltinOp y)
  | .IntTruncDiv a0 => match y with | .IntTruncDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 49 (__kayo_tag_BuiltinOp y)
  | .IntTruncRem a0 => match y with | .IntTruncRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 50 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingAdd a0 => match y with | .IntSaturatingAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 51 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingSub a0 => match y with | .IntSaturatingSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 52 (__kayo_tag_BuiltinOp y)
  | .IntSaturatingMul a0 => match y with | .IntSaturatingMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 53 (__kayo_tag_BuiltinOp y)
  | .IntToStr a0 => match y with | .IntToStr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 54 (__kayo_tag_BuiltinOp y)
  | .IntCast a0 a1 => match y with | .IntCast b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 55 (__kayo_tag_BuiltinOp y)
  | .FloatFromBits a0 => match y with | .FloatFromBits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 56 (__kayo_tag_BuiltinOp y)
  | .FloatToBits a0 => match y with | .FloatToBits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 57 (__kayo_tag_BuiltinOp y)
  | .FloatIsNaN a0 => match y with | .FloatIsNaN b0 => (KayoCmp.kCmp a0 b0) | _ => compare 58 (__kayo_tag_BuiltinOp y)
  | .FloatIsInfinite a0 => match y with | .FloatIsInfinite b0 => (KayoCmp.kCmp a0 b0) | _ => compare 59 (__kayo_tag_BuiltinOp y)
  | .FloatNeg a0 => match y with | .FloatNeg b0 => (KayoCmp.kCmp a0 b0) | _ => compare 60 (__kayo_tag_BuiltinOp y)
  | .FloatAbs a0 => match y with | .FloatAbs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 61 (__kayo_tag_BuiltinOp y)
  | .FloatAdd a0 => match y with | .FloatAdd b0 => (KayoCmp.kCmp a0 b0) | _ => compare 62 (__kayo_tag_BuiltinOp y)
  | .FloatSub a0 => match y with | .FloatSub b0 => (KayoCmp.kCmp a0 b0) | _ => compare 63 (__kayo_tag_BuiltinOp y)
  | .FloatMul a0 => match y with | .FloatMul b0 => (KayoCmp.kCmp a0 b0) | _ => compare 64 (__kayo_tag_BuiltinOp y)
  | .FloatDiv a0 => match y with | .FloatDiv b0 => (KayoCmp.kCmp a0 b0) | _ => compare 65 (__kayo_tag_BuiltinOp y)
  | .FloatRem a0 => match y with | .FloatRem b0 => (KayoCmp.kCmp a0 b0) | _ => compare 66 (__kayo_tag_BuiltinOp y)
  | .FloatSqrt a0 => match y with | .FloatSqrt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 67 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeEq a0 => match y with | .FloatIeeeEq b0 => (KayoCmp.kCmp a0 b0) | _ => compare 68 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeLt a0 => match y with | .FloatIeeeLt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 69 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeLe a0 => match y with | .FloatIeeeLe b0 => (KayoCmp.kCmp a0 b0) | _ => compare 70 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeGt a0 => match y with | .FloatIeeeGt b0 => (KayoCmp.kCmp a0 b0) | _ => compare 71 (__kayo_tag_BuiltinOp y)
  | .FloatIeeeGe a0 => match y with | .FloatIeeeGe b0 => (KayoCmp.kCmp a0 b0) | _ => compare 72 (__kayo_tag_BuiltinOp y)
  | .FloatCast a0 a1 => match y with | .FloatCast b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 73 (__kayo_tag_BuiltinOp y)
instance : KayoCmp BuiltinOp := ⟨__kayo_cmp_BuiltinOp⟩
instance : BEq BuiltinOp := ⟨fun x y => __kayo_cmp_BuiltinOp x y == .eq⟩
instance : KayoKeyOrd BuiltinOp := ⟨fun x y => __kayo_cmp_BuiltinOp x y == .lt⟩
def __kayo_canon_VarId (x : VarId) : String :=
  match x with
  | .Id a0 => "ctor(VarId::Id(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon VarId := ⟨__kayo_canon_VarId⟩
instance : Repr VarId where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_VarId (x y : VarId) : Ordering :=
  match x with
  | .Id a0 => match y with | .Id b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp VarId := ⟨__kayo_cmp_VarId⟩
instance : BEq VarId := ⟨fun x y => __kayo_cmp_VarId x y == .eq⟩
instance : KayoKeyOrd VarId := ⟨fun x y => __kayo_cmp_VarId x y == .lt⟩
def __kayo_canon_BitPart (x : BitPart) : String :=
  match x with
  | .Lit a0 a1 => "ctor(BitPart::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Take a0 a1 => "ctor(BitPart::Take(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon BitPart := ⟨__kayo_canon_BitPart⟩
instance : Repr BitPart where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_BitPart : BitPart → Nat
  | .Lit _ _ => 0
  | .Take _ _ => 1
def __kayo_cmp_BitPart (x y : BitPart) : Ordering :=
  match x with
  | .Lit a0 a1 => match y with | .Lit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_BitPart y)
  | .Take a0 a1 => match y with | .Take b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_BitPart y)
instance : KayoCmp BitPart := ⟨__kayo_cmp_BitPart⟩
instance : BEq BitPart := ⟨fun x y => __kayo_cmp_BitPart x y == .eq⟩
instance : KayoKeyOrd BitPart := ⟨fun x y => __kayo_cmp_BitPart x y == .lt⟩
def __kayo_canon_Signed (x : Signed) : String :=
  match x with
  | .Positive a0 => "ctor(Signed::Positive(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Negative a0 => "ctor(Signed::Negative(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Signed := ⟨__kayo_canon_Signed⟩
instance : Repr Signed where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_Signed : Signed → Nat
  | .Positive _ => 0
  | .Negative _ => 1
def __kayo_cmp_Signed (x y : Signed) : Ordering :=
  match x with
  | .Positive a0 => match y with | .Positive b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Signed y)
  | .Negative a0 => match y with | .Negative b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_Signed y)
instance : KayoCmp Signed := ⟨__kayo_cmp_Signed⟩
instance : BEq Signed := ⟨fun x y => __kayo_cmp_Signed x y == .eq⟩
instance : KayoKeyOrd Signed := ⟨fun x y => __kayo_cmp_Signed x y == .lt⟩
mutual
def __kayo_canon_CorePat (x : CorePat) : String :=
  match x with
  | .Wild => "ctor(CorePat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 => "ctor(CorePat::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Float a0 a1 => "ctor(CorePat::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .True => "ctor(CorePat::True" ++ String.intercalate ", " [] ++ ")"
  | .False => "ctor(CorePat::False" ++ String.intercalate ", " [] ++ ")"
  | .Text a0 => "ctor(CorePat::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bind a0 => "ctor(CorePat::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .EqVar a0 => "ctor(CorePat::EqVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .At a0 a1 => "ctor(CorePat::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Or a0 a1 => "ctor(CorePat::Or(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Pair a0 a1 => "ctor(CorePat::Pair(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Some a0 => "ctor(CorePat::Some(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .None => "ctor(CorePat::None" ++ String.intercalate ", " [] ++ ")"
  | .Ok a0 => "ctor(CorePat::Ok(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Err a0 => "ctor(CorePat::Err(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(CorePat::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested0 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(CorePat::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested1 a2) ++ "])" )] ++ "))"
  | .Record a0 a1 => "ctor(CorePat::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_CorePat_nested1 a1) ++ "])" )] ++ "))"
  | .Bits a0 => "ctor(CorePat::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Nil => "ctor(CorePat::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(CorePat::Single(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(CorePat::Cons(" ++ String.intercalate ", " [(__kayo_canon_CorePat a0), (__kayo_canon_CorePat a1)] ++ "))"
termination_by structural x
def __kayo_canon_FieldPat (x : FieldPat) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldPat::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CorePat a1)] ++ "))"
  | .Rest => "ctor(FieldPat::Rest" ++ String.intercalate ", " [] ++ ")"
termination_by structural x
def __kayo_canon_CorePat_nested0 (x : (List CorePat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CorePat a) :: __kayo_canon_CorePat_nested0 xs
termination_by structural x
def __kayo_canon_CorePat_nested1 (x : (List FieldPat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_FieldPat a) :: __kayo_canon_CorePat_nested1 xs
termination_by structural x
end
instance : KayoCanon CorePat := ⟨__kayo_canon_CorePat⟩
instance : Repr CorePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon FieldPat := ⟨__kayo_canon_FieldPat⟩
instance : Repr FieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CorePat : CorePat → Nat
  | .Wild => 0
  | .Num _ => 1
  | .Float _ _ => 2
  | .True => 3
  | .False => 4
  | .Text _ => 5
  | .Bind _ => 6
  | .EqVar _ => 7
  | .At _ _ => 8
  | .Or _ _ => 9
  | .Pair _ _ => 10
  | .Some _ => 11
  | .None => 12
  | .Ok _ => 13
  | .Err _ => 14
  | .Ctor _ _ _ => 15
  | .Variant _ _ _ => 16
  | .Record _ _ => 17
  | .Bits _ => 18
  | .Nil => 19
  | .Single _ => 20
  | .Cons _ _ => 21
def __kayo_tag_FieldPat : FieldPat → Nat
  | .Field _ _ => 0
  | .Rest => 1
mutual
def __kayo_cmp_CorePat (x y : CorePat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_CorePat y)
  | .Num a0 => match y with | .Num b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_CorePat y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_CorePat y)
  | .True => match y with | .True => Ordering.eq | _ => compare 3 (__kayo_tag_CorePat y)
  | .False => match y with | .False => Ordering.eq | _ => compare 4 (__kayo_tag_CorePat y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_CorePat y)
  | .Bind a0 => match y with | .Bind b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_CorePat y)
  | .EqVar a0 => match y with | .EqVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_CorePat y)
  | .At a0 a1 => match y with | .At b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 8 (__kayo_tag_CorePat y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 9 (__kayo_tag_CorePat y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 10 (__kayo_tag_CorePat y)
  | .Some a0 => match y with | .Some b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 11 (__kayo_tag_CorePat y)
  | .None => match y with | .None => Ordering.eq | _ => compare 12 (__kayo_tag_CorePat y)
  | .Ok a0 => match y with | .Ok b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 13 (__kayo_tag_CorePat y)
  | .Err a0 => match y with | .Err b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 14 (__kayo_tag_CorePat y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CorePat_nested0 a2 b2) | o => o) | o => o) | _ => compare 15 (__kayo_tag_CorePat y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CorePat_nested1 a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_CorePat y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat_nested1 a1 b1) | o => o) | _ => compare 17 (__kayo_tag_CorePat y)
  | .Bits a0 => match y with | .Bits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 18 (__kayo_tag_CorePat y)
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 19 (__kayo_tag_CorePat y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_CorePat a0 b0) | _ => compare 20 (__kayo_tag_CorePat y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_CorePat a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 21 (__kayo_tag_CorePat y)
termination_by structural x
def __kayo_cmp_FieldPat (x y : FieldPat) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CorePat a1 b1) | o => o) | _ => compare 0 (__kayo_tag_FieldPat y)
  | .Rest => match y with | .Rest => Ordering.eq | _ => compare 1 (__kayo_tag_FieldPat y)
termination_by structural x
def __kayo_cmp_CorePat_nested0 (x y : (List CorePat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CorePat a b) with | .eq => __kayo_cmp_CorePat_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_CorePat_nested1 (x y : (List FieldPat)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_FieldPat a b) with | .eq => __kayo_cmp_CorePat_nested1 xs ys | o => o
termination_by structural x
end
instance : KayoCmp CorePat := ⟨__kayo_cmp_CorePat⟩
instance : BEq CorePat := ⟨fun x y => __kayo_cmp_CorePat x y == .eq⟩
instance : KayoKeyOrd CorePat := ⟨fun x y => __kayo_cmp_CorePat x y == .lt⟩
instance : KayoCmp FieldPat := ⟨__kayo_cmp_FieldPat⟩
instance : BEq FieldPat := ⟨fun x y => __kayo_cmp_FieldPat x y == .eq⟩
instance : KayoKeyOrd FieldPat := ⟨fun x y => __kayo_cmp_FieldPat x y == .lt⟩
mutual
def __kayo_canon_Arm (x : Arm) : String :=
  match x with
  | .Case a0 a1 => "ctor(Arm::Case(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_CoreExpr (x : CoreExpr) : String :=
  match x with
  | .Typed a0 a1 => "ctor(CoreExpr::Typed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_Node a1)] ++ "))"
termination_by structural x
def __kayo_canon_FieldExpr (x : FieldExpr) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldExpr::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_MaybeExpr (x : MaybeExpr) : String :=
  match x with
  | .Absent => "ctor(MaybeExpr::Absent" ++ String.intercalate ", " [] ++ ")"
  | .Present a0 => "ctor(MaybeExpr::Present(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_Node (x : Node) : String :=
  match x with
  | .Unconstrained => "ctor(Node::Unconstrained" ++ String.intercalate ", " [] ++ ")"
  | .Unit => "ctor(Node::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 => "ctor(Node::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Float a0 a1 => "ctor(Node::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .True => "ctor(Node::True" ++ String.intercalate ", " [] ++ ")"
  | .False => "ctor(Node::False" ++ String.intercalate ", " [] ++ ")"
  | .Text a0 => "ctor(Node::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(Node::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Const a0 => "ctor(Node::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Coerce a0 a1 => "ctor(Node::Coerce(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Pair a0 a1 => "ctor(Node::Pair(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Some a0 => "ctor(Node::Some(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .None => "ctor(Node::None" ++ String.intercalate ", " [] ++ ")"
  | .Ok a0 => "ctor(Node::Ok(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .Err a0 => "ctor(Node::Err(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0)] ++ "))"
  | .List a0 => "ctor(Node::List(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a0) ++ "])" )] ++ "))"
  | .Cons a0 a1 => "ctor(Node::Cons(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Fold a0 a1 a2 a3 a4 => "ctor(Node::Fold(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (__kayo_canon_CoreExpr a4)] ++ "))"
  | .Quant a0 a1 a2 a3 => "ctor(Node::Quant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .Builtin a0 a1 => "ctor(Node::Builtin(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a1) ++ "])" )] ++ "))"
  | .Call a0 a1 => "ctor(Node::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a1) ++ "])" )] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(Node::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(Node::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested1 a2) ++ "])" )] ++ "))"
  | .Record a0 a1 a2 => "ctor(Node::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_MaybeExpr a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested1 a2) ++ "])" )] ++ "))"
  | .Field a0 a1 => "ctor(Node::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Try a0 a1 => "ctor(Node::Try(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Assert a0 a1 => "ctor(Node::Assert(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_MaybeExpr a1)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(Node::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreExpr a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .If a0 a1 a2 => "ctor(Node::If(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (__kayo_canon_CoreExpr a1), (__kayo_canon_CoreExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(Node::Match(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested2 a1) ++ "])" )] ++ "))"
  | .Unary a0 a1 => "ctor(Node::Unary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreExpr a1)] ++ "))"
  | .Binary a0 a1 a2 a3 => "ctor(Node::Binary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreExpr a2), (__kayo_canon_CoreExpr a3)] ++ "))"
  | .Is a0 a1 => "ctor(Node::Is(" ++ String.intercalate ", " [(__kayo_canon_CoreExpr a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_Arm_nested0 (x : (List CoreExpr)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreExpr a) :: __kayo_canon_Arm_nested0 xs
termination_by structural x
def __kayo_canon_Arm_nested1 (x : (List FieldExpr)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_FieldExpr a) :: __kayo_canon_Arm_nested1 xs
termination_by structural x
def __kayo_canon_Arm_nested2 (x : (List Arm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_Arm a) :: __kayo_canon_Arm_nested2 xs
termination_by structural x
end
instance : KayoCanon Arm := ⟨__kayo_canon_Arm⟩
instance : Repr Arm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon CoreExpr := ⟨__kayo_canon_CoreExpr⟩
instance : Repr CoreExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon FieldExpr := ⟨__kayo_canon_FieldExpr⟩
instance : Repr FieldExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon MaybeExpr := ⟨__kayo_canon_MaybeExpr⟩
instance : Repr MaybeExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon Node := ⟨__kayo_canon_Node⟩
instance : Repr Node where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_MaybeExpr : MaybeExpr → Nat
  | .Absent => 0
  | .Present _ => 1
def __kayo_tag_Node : Node → Nat
  | .Unconstrained => 0
  | .Unit => 1
  | .Num _ => 2
  | .Float _ _ => 3
  | .True => 4
  | .False => 5
  | .Text _ => 6
  | .Var _ => 7
  | .Const _ => 8
  | .Coerce _ _ => 9
  | .Pair _ _ => 10
  | .Some _ => 11
  | .None => 12
  | .Ok _ => 13
  | .Err _ => 14
  | .List _ => 15
  | .Cons _ _ => 16
  | .Fold _ _ _ _ _ => 17
  | .Quant _ _ _ _ => 18
  | .Builtin _ _ => 19
  | .Call _ _ => 20
  | .Ctor _ _ _ => 21
  | .Variant _ _ _ => 22
  | .Record _ _ _ => 23
  | .Field _ _ => 24
  | .Try _ _ => 25
  | .Assert _ _ => 26
  | .Let _ _ _ _ => 27
  | .If _ _ _ => 28
  | .Match _ _ => 29
  | .Unary _ _ => 30
  | .Binary _ _ _ _ => 31
  | .Is _ _ => 32
mutual
def __kayo_cmp_Arm (x y : Arm) : Ordering :=
  match x with
  | .Case a0 a1 => match y with | .Case b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_CoreExpr (x y : CoreExpr) : Ordering :=
  match x with
  | .Typed a0 a1 => match y with | .Typed b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Node a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_FieldExpr (x y : FieldExpr) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_MaybeExpr (x y : MaybeExpr) : Ordering :=
  match x with
  | .Absent => match y with | .Absent => Ordering.eq | _ => compare 0 (__kayo_tag_MaybeExpr y)
  | .Present a0 => match y with | .Present b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 1 (__kayo_tag_MaybeExpr y)
termination_by structural x
def __kayo_cmp_Node (x y : Node) : Ordering :=
  match x with
  | .Unconstrained => match y with | .Unconstrained => Ordering.eq | _ => compare 0 (__kayo_tag_Node y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 1 (__kayo_tag_Node y)
  | .Num a0 => match y with | .Num b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_Node y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_Node y)
  | .True => match y with | .True => Ordering.eq | _ => compare 4 (__kayo_tag_Node y)
  | .False => match y with | .False => Ordering.eq | _ => compare 5 (__kayo_tag_Node y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_Node y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_Node y)
  | .Const a0 => match y with | .Const b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_Node y)
  | .Coerce a0 a1 => match y with | .Coerce b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 9 (__kayo_tag_Node y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 10 (__kayo_tag_Node y)
  | .Some a0 => match y with | .Some b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 11 (__kayo_tag_Node y)
  | .None => match y with | .None => Ordering.eq | _ => compare 12 (__kayo_tag_Node y)
  | .Ok a0 => match y with | .Ok b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 13 (__kayo_tag_Node y)
  | .Err a0 => match y with | .Err b0 => (__kayo_cmp_CoreExpr a0 b0) | _ => compare 14 (__kayo_tag_Node y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_Arm_nested0 a0 b0) | _ => compare 15 (__kayo_tag_Node y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 16 (__kayo_tag_Node y)
  | .Fold a0 a1 a2 a3 a4 => match y with | .Fold b0 b1 b2 b3 b4 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (match (__kayo_cmp_CoreExpr a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (__kayo_cmp_CoreExpr a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 17 (__kayo_tag_Node y)
  | .Quant a0 a1 a2 a3 => match y with | .Quant b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 18 (__kayo_tag_Node y)
  | .Builtin a0 a1 => match y with | .Builtin b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Arm_nested0 a1 b1) | o => o) | _ => compare 19 (__kayo_tag_Node y)
  | .Call a0 a1 => match y with | .Call b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_Arm_nested0 a1 b1) | o => o) | _ => compare 20 (__kayo_tag_Node y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_Arm_nested0 a2 b2) | o => o) | o => o) | _ => compare 21 (__kayo_tag_Node y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_Arm_nested1 a2 b2) | o => o) | o => o) | _ => compare 22 (__kayo_tag_Node y)
  | .Record a0 a1 a2 => match y with | .Record b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_MaybeExpr a1 b1) with | .eq => (__kayo_cmp_Arm_nested1 a2 b2) | o => o) | o => o) | _ => compare 23 (__kayo_tag_Node y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 24 (__kayo_tag_Node y)
  | .Try a0 a1 => match y with | .Try b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 25 (__kayo_tag_Node y)
  | .Assert a0 a1 => match y with | .Assert b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_MaybeExpr a1 b1) | o => o) | _ => compare 26 (__kayo_tag_Node y)
  | .Let a0 a1 a2 a3 => match y with | .Let b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_CoreExpr a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 27 (__kayo_tag_Node y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (match (__kayo_cmp_CoreExpr a1 b1) with | .eq => (__kayo_cmp_CoreExpr a2 b2) | o => o) | o => o) | _ => compare 28 (__kayo_tag_Node y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (__kayo_cmp_Arm_nested2 a1 b1) | o => o) | _ => compare 29 (__kayo_tag_Node y)
  | .Unary a0 a1 => match y with | .Unary b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreExpr a1 b1) | o => o) | _ => compare 30 (__kayo_tag_Node y)
  | .Binary a0 a1 a2 a3 => match y with | .Binary b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_CoreExpr a2 b2) with | .eq => (__kayo_cmp_CoreExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 31 (__kayo_tag_Node y)
  | .Is a0 a1 => match y with | .Is b0 b1 => (match (__kayo_cmp_CoreExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 32 (__kayo_tag_Node y)
termination_by structural x
def __kayo_cmp_Arm_nested0 (x y : (List CoreExpr)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreExpr a b) with | .eq => __kayo_cmp_Arm_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_Arm_nested1 (x y : (List FieldExpr)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_FieldExpr a b) with | .eq => __kayo_cmp_Arm_nested1 xs ys | o => o
termination_by structural x
def __kayo_cmp_Arm_nested2 (x y : (List Arm)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_Arm a b) with | .eq => __kayo_cmp_Arm_nested2 xs ys | o => o
termination_by structural x
end
instance : KayoCmp Arm := ⟨__kayo_cmp_Arm⟩
instance : BEq Arm := ⟨fun x y => __kayo_cmp_Arm x y == .eq⟩
instance : KayoKeyOrd Arm := ⟨fun x y => __kayo_cmp_Arm x y == .lt⟩
instance : KayoCmp CoreExpr := ⟨__kayo_cmp_CoreExpr⟩
instance : BEq CoreExpr := ⟨fun x y => __kayo_cmp_CoreExpr x y == .eq⟩
instance : KayoKeyOrd CoreExpr := ⟨fun x y => __kayo_cmp_CoreExpr x y == .lt⟩
instance : KayoCmp FieldExpr := ⟨__kayo_cmp_FieldExpr⟩
instance : BEq FieldExpr := ⟨fun x y => __kayo_cmp_FieldExpr x y == .eq⟩
instance : KayoKeyOrd FieldExpr := ⟨fun x y => __kayo_cmp_FieldExpr x y == .lt⟩
instance : KayoCmp MaybeExpr := ⟨__kayo_cmp_MaybeExpr⟩
instance : BEq MaybeExpr := ⟨fun x y => __kayo_cmp_MaybeExpr x y == .eq⟩
instance : KayoKeyOrd MaybeExpr := ⟨fun x y => __kayo_cmp_MaybeExpr x y == .lt⟩
instance : KayoCmp Node := ⟨__kayo_cmp_Node⟩
instance : BEq Node := ⟨fun x y => __kayo_cmp_Node x y == .eq⟩
instance : KayoKeyOrd Node := ⟨fun x y => __kayo_cmp_Node x y == .lt⟩
def __kayo_canon_CoreConst (x : CoreConst) : String :=
  match x with
  | .Const a0 a1 a2 => "ctor(CoreConst::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon CoreConst := ⟨__kayo_canon_CoreConst⟩
instance : Repr CoreConst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreConst (x y : CoreConst) : Ordering :=
  match x with
  | .Const a0 a1 a2 => match y with | .Const b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreConst := ⟨__kayo_cmp_CoreConst⟩
instance : BEq CoreConst := ⟨fun x y => __kayo_cmp_CoreConst x y == .eq⟩
instance : KayoKeyOrd CoreConst := ⟨fun x y => __kayo_cmp_CoreConst x y == .lt⟩
def __kayo_canon_CoreDeclMod (x : CoreDeclMod) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreDeclMod{" ++ String.intercalate ", " [("module_id: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a1)), ("ns: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreDeclMod := ⟨__kayo_canon_CoreDeclMod⟩
instance : Repr CoreDeclMod where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreDeclMod (x y : CoreDeclMod) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreDeclMod := ⟨__kayo_cmp_CoreDeclMod⟩
instance : BEq CoreDeclMod := ⟨fun x y => __kayo_cmp_CoreDeclMod x y == .eq⟩
instance : KayoKeyOrd CoreDeclMod := ⟨fun x y => __kayo_cmp_CoreDeclMod x y == .lt⟩
def __kayo_canon_Param (x : Param) : String :=
  match x with
  | .Arg a0 a1 => "ctor(Param::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Param := ⟨__kayo_canon_Param⟩
instance : Repr Param where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_Param (x y : Param) : Ordering :=
  match x with
  | .Arg a0 a1 => match y with | .Arg b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp Param := ⟨__kayo_cmp_Param⟩
instance : BEq Param := ⟨fun x y => __kayo_cmp_Param x y == .eq⟩
instance : KayoKeyOrd Param := ⟨fun x y => __kayo_cmp_Param x y == .lt⟩
def __kayo_canon_ParamName (x : ParamName) : String :=
  match x with
  | .Name a0 => "ctor(ParamName::Name(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon ParamName := ⟨__kayo_canon_ParamName⟩
instance : Repr ParamName where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_ParamName (x y : ParamName) : Ordering :=
  match x with
  | .Name a0 => match y with | .Name b0 => (KayoCmp.kCmp a0 b0)
instance : KayoCmp ParamName := ⟨__kayo_cmp_ParamName⟩
instance : BEq ParamName := ⟨fun x y => __kayo_cmp_ParamName x y == .eq⟩
instance : KayoKeyOrd ParamName := ⟨fun x y => __kayo_cmp_ParamName x y == .lt⟩
def __kayo_canon_CoreFn (x : CoreFn) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => "ctor(CoreFn::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6), (KayoCanon.kCanon a7)] ++ "))"
instance : KayoCanon CoreFn := ⟨__kayo_canon_CoreFn⟩
instance : Repr CoreFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreFn (x y : CoreFn) : Ordering :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => match y with | .Fn b0 b1 b2 b3 b4 b5 b6 b7 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (KayoCmp.kCmp a7 b7) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreFn := ⟨__kayo_cmp_CoreFn⟩
instance : BEq CoreFn := ⟨fun x y => __kayo_cmp_CoreFn x y == .eq⟩
instance : KayoKeyOrd CoreFn := ⟨fun x y => __kayo_cmp_CoreFn x y == .lt⟩
def __kayo_canon_CoreGrammarRule (x : CoreGrammarRule) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreGrammarRule{" ++ String.intercalate ", " [("ctor: " ++ (KayoCanon.kCanon a1)), ("lhs: " ++ (KayoCanon.kCanon a0)), ("rhs: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreGrammarRule := ⟨__kayo_canon_CoreGrammarRule⟩
instance : Repr CoreGrammarRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreGrammarRule (x y : CoreGrammarRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreGrammarRule := ⟨__kayo_cmp_CoreGrammarRule⟩
instance : BEq CoreGrammarRule := ⟨fun x y => __kayo_cmp_CoreGrammarRule x y == .eq⟩
instance : KayoKeyOrd CoreGrammarRule := ⟨fun x y => __kayo_cmp_CoreGrammarRule x y == .lt⟩
def __kayo_canon_CoreTokenSpec (x : CoreTokenSpec) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTokenSpec{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("pattern: " ++ (KayoCanon.kCanon a1)), ("skip: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreTokenSpec := ⟨__kayo_canon_CoreTokenSpec⟩
instance : Repr CoreTokenSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTokenSpec (x y : CoreTokenSpec) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTokenSpec := ⟨__kayo_cmp_CoreTokenSpec⟩
instance : BEq CoreTokenSpec := ⟨fun x y => __kayo_cmp_CoreTokenSpec x y == .eq⟩
instance : KayoKeyOrd CoreTokenSpec := ⟨fun x y => __kayo_cmp_CoreTokenSpec x y == .lt⟩
def __kayo_canon_CoreGrammar (x : CoreGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreGrammar{" ++ String.intercalate ", " [("ast_ty: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("rules: " ++ (KayoCanon.kCanon a3)), ("tok_specs: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreGrammar := ⟨__kayo_canon_CoreGrammar⟩
instance : Repr CoreGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreGrammar (x y : CoreGrammar) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreGrammar := ⟨__kayo_cmp_CoreGrammar⟩
instance : BEq CoreGrammar := ⟨fun x y => __kayo_cmp_CoreGrammar x y == .eq⟩
instance : KayoKeyOrd CoreGrammar := ⟨fun x y => __kayo_cmp_CoreGrammar x y == .lt⟩
def __kayo_canon_CoreHookFn (x : CoreHookFn) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreHookFn{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreHookFn := ⟨__kayo_canon_CoreHookFn⟩
instance : Repr CoreHookFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreHookFn (x y : CoreHookFn) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreHookFn := ⟨__kayo_cmp_CoreHookFn⟩
instance : BEq CoreHookFn := ⟨fun x y => __kayo_cmp_CoreHookFn x y == .eq⟩
instance : KayoKeyOrd CoreHookFn := ⟨fun x y => __kayo_cmp_CoreHookFn x y == .lt⟩
def __kayo_canon_CoreHook (x : CoreHook) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreHook{" ++ String.intercalate ", " [("fns: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreHook := ⟨__kayo_canon_CoreHook⟩
instance : Repr CoreHook where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreHook (x y : CoreHook) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreHook := ⟨__kayo_cmp_CoreHook⟩
instance : BEq CoreHook := ⟨fun x y => __kayo_cmp_CoreHook x y == .eq⟩
instance : KayoKeyOrd CoreHook := ⟨fun x y => __kayo_cmp_CoreHook x y == .lt⟩
def __kayo_canon_CoreHookBind (x : CoreHookBind) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreHookBind{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("result: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreHookBind := ⟨__kayo_canon_CoreHookBind⟩
instance : Repr CoreHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreHookBind (x y : CoreHookBind) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreHookBind := ⟨__kayo_cmp_CoreHookBind⟩
instance : BEq CoreHookBind := ⟨fun x y => __kayo_cmp_CoreHookBind x y == .eq⟩
instance : KayoKeyOrd CoreHookBind := ⟨fun x y => __kayo_cmp_CoreHookBind x y == .lt⟩
def __kayo_canon_CoreLaw (x : CoreLaw) : String :=
  match x with
  | .Expr a0 a1 => "ctor(CoreLaw::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Steps a0 a1 a2 a3 a4 => "ctor(CoreLaw::Steps(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .Runs a0 a1 a2 a3 => "ctor(CoreLaw::Runs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon CoreLaw := ⟨__kayo_canon_CoreLaw⟩
instance : Repr CoreLaw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CoreLaw : CoreLaw → Nat
  | .Expr _ _ => 0
  | .Steps _ _ _ _ _ => 1
  | .Runs _ _ _ _ => 2
def __kayo_cmp_CoreLaw (x y : CoreLaw) : Ordering :=
  match x with
  | .Expr a0 a1 => match y with | .Expr b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_CoreLaw y)
  | .Steps a0 a1 a2 a3 a4 => match y with | .Steps b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_CoreLaw y)
  | .Runs a0 a1 a2 a3 => match y with | .Runs b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_CoreLaw y)
instance : KayoCmp CoreLaw := ⟨__kayo_cmp_CoreLaw⟩
instance : BEq CoreLaw := ⟨fun x y => __kayo_cmp_CoreLaw x y == .eq⟩
instance : KayoKeyOrd CoreLaw := ⟨fun x y => __kayo_cmp_CoreLaw x y == .lt⟩
def __kayo_canon_CoreStateTrans (x : CoreStateTrans) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStateTrans{" ++ String.intercalate ", " [("from_ctor: " ++ (KayoCanon.kCanon a0)), ("from_pats: " ++ (KayoCanon.kCanon a1)), ("to_ctor: " ++ (KayoCanon.kCanon a2)), ("to_exprs: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreStateTrans := ⟨__kayo_canon_CoreStateTrans⟩
instance : Repr CoreStateTrans where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreStateTrans (x y : CoreStateTrans) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreStateTrans := ⟨__kayo_cmp_CoreStateTrans⟩
instance : BEq CoreStateTrans := ⟨fun x y => __kayo_cmp_CoreStateTrans x y == .eq⟩
instance : KayoKeyOrd CoreStateTrans := ⟨fun x y => __kayo_cmp_CoreStateTrans x y == .lt⟩
def __kayo_canon_CoreTapeDiff (x : CoreTapeDiff) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTapeDiff{" ++ String.intercalate ", " [("after: " ++ (KayoCanon.kCanon a2)), ("pat: " ++ (KayoCanon.kCanon a1)), ("tape: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreTapeDiff := ⟨__kayo_canon_CoreTapeDiff⟩
instance : Repr CoreTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTapeDiff (x y : CoreTapeDiff) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTapeDiff := ⟨__kayo_cmp_CoreTapeDiff⟩
instance : BEq CoreTapeDiff := ⟨fun x y => __kayo_cmp_CoreTapeDiff x y == .eq⟩
instance : KayoKeyOrd CoreTapeDiff := ⟨fun x y => __kayo_cmp_CoreTapeDiff x y == .lt⟩
def __kayo_canon_CoreWhere (x : CoreWhere) : String :=
  match x with
  | .Requires a0 => "ctor(CoreWhere::Requires(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Let a0 a1 a2 => "ctor(CoreWhere::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Emit a0 => "ctor(CoreWhere::Emit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CoreWhere := ⟨__kayo_canon_CoreWhere⟩
instance : Repr CoreWhere where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CoreWhere : CoreWhere → Nat
  | .Requires _ => 0
  | .Let _ _ _ => 1
  | .Emit _ => 2
def __kayo_cmp_CoreWhere (x y : CoreWhere) : Ordering :=
  match x with
  | .Requires a0 => match y with | .Requires b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_CoreWhere y)
  | .Let a0 a1 a2 => match y with | .Let b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_CoreWhere y)
  | .Emit a0 => match y with | .Emit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_CoreWhere y)
instance : KayoCmp CoreWhere := ⟨__kayo_cmp_CoreWhere⟩
instance : BEq CoreWhere := ⟨fun x y => __kayo_cmp_CoreWhere x y == .eq⟩
instance : KayoKeyOrd CoreWhere := ⟨fun x y => __kayo_cmp_CoreWhere x y == .lt⟩
def __kayo_canon_CoreRule (x : CoreRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreRule{" ++ String.intercalate ", " [("diffs: " ++ (KayoCanon.kCanon a5)), ("is_input: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a2)), ("ret_ty: " ++ (KayoCanon.kCanon a3)), ("trans: " ++ (KayoCanon.kCanon a4)), ("wheres: " ++ (KayoCanon.kCanon a6))] ++ "})"
instance : KayoCanon CoreRule := ⟨__kayo_canon_CoreRule⟩
instance : Repr CoreRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreRule (x y : CoreRule) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreRule := ⟨__kayo_cmp_CoreRule⟩
instance : BEq CoreRule := ⟨fun x y => __kayo_cmp_CoreRule x y == .eq⟩
instance : KayoKeyOrd CoreRule := ⟨fun x y => __kayo_cmp_CoreRule x y == .lt⟩
def __kayo_canon_CoreTape (x : CoreTape) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTape{" ++ String.intercalate ", " [("is_readonly: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a0)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreTape := ⟨__kayo_canon_CoreTape⟩
instance : Repr CoreTape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTape (x y : CoreTape) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTape := ⟨__kayo_cmp_CoreTape⟩
instance : BEq CoreTape := ⟨fun x y => __kayo_cmp_CoreTape x y == .eq⟩
instance : KayoKeyOrd CoreTape := ⟨fun x y => __kayo_cmp_CoreTape x y == .lt⟩
def __kayo_canon_FieldTy (x : FieldTy) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldTy::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon FieldTy := ⟨__kayo_canon_FieldTy⟩
instance : Repr FieldTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_FieldTy (x y : FieldTy) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp FieldTy := ⟨__kayo_cmp_FieldTy⟩
instance : BEq FieldTy := ⟨fun x y => __kayo_cmp_FieldTy x y == .eq⟩
instance : KayoKeyOrd FieldTy := ⟨fun x y => __kayo_cmp_FieldTy x y == .lt⟩
def __kayo_canon_Variant (x : Variant) : String :=
  match x with
  | .Unit a0 => "ctor(Variant::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(Variant::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Record a0 a1 => "ctor(Variant::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Variant := ⟨__kayo_canon_Variant⟩
instance : Repr Variant where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_Variant : Variant → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Record _ _ => 2
def __kayo_cmp_Variant (x y : Variant) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_Variant y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_Variant y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_Variant y)
instance : KayoCmp Variant := ⟨__kayo_cmp_Variant⟩
instance : BEq Variant := ⟨fun x y => __kayo_cmp_Variant x y == .eq⟩
instance : KayoKeyOrd Variant := ⟨fun x y => __kayo_cmp_Variant x y == .lt⟩
def __kayo_canon_CoreMachine (x : CoreMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreMachine{" ++ String.intercalate ", " [("emits_ty: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("refines_base: " ++ (KayoCanon.kCanon a2)), ("rules: " ++ (KayoCanon.kCanon a6)), ("state_decls: " ++ (KayoCanon.kCanon a4)), ("tape_decls: " ++ (KayoCanon.kCanon a3)), ("terminals: " ++ (KayoCanon.kCanon a5))] ++ "})"
instance : KayoCanon CoreMachine := ⟨__kayo_canon_CoreMachine⟩
instance : Repr CoreMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreMachine (x y : CoreMachine) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMachine := ⟨__kayo_cmp_CoreMachine⟩
instance : BEq CoreMachine := ⟨fun x y => __kayo_cmp_CoreMachine x y == .eq⟩
instance : KayoKeyOrd CoreMachine := ⟨fun x y => __kayo_cmp_CoreMachine x y == .lt⟩
def __kayo_canon_CoreMappingArm (x : CoreMappingArm) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMappingArm{" ++ String.intercalate ", " [("dst_expr: " ++ (KayoCanon.kCanon a3)), ("dst_pat: " ++ (KayoCanon.kCanon a1)), ("src_expr: " ++ (KayoCanon.kCanon a2)), ("src_pat: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreMappingArm := ⟨__kayo_canon_CoreMappingArm⟩
instance : Repr CoreMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreMappingArm (x y : CoreMappingArm) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMappingArm := ⟨__kayo_cmp_CoreMappingArm⟩
instance : BEq CoreMappingArm := ⟨fun x y => __kayo_cmp_CoreMappingArm x y == .eq⟩
instance : KayoKeyOrd CoreMappingArm := ⟨fun x y => __kayo_cmp_CoreMappingArm x y == .lt⟩
def __kayo_canon_CoreMapping (x : CoreMapping) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMapping{" ++ String.intercalate ", " [("arms: " ++ (KayoCanon.kCanon a3)), ("dst_ty: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a0)), ("src_ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreMapping := ⟨__kayo_canon_CoreMapping⟩
instance : Repr CoreMapping where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreMapping (x y : CoreMapping) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreMapping := ⟨__kayo_cmp_CoreMapping⟩
instance : BEq CoreMapping := ⟨fun x y => __kayo_cmp_CoreMapping x y == .eq⟩
instance : KayoKeyOrd CoreMapping := ⟨fun x y => __kayo_cmp_CoreMapping x y == .lt⟩
def __kayo_canon_CoreModule (x : CoreModule) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreModule{" ++ String.intercalate ", " [("digest: " ++ (KayoCanon.kCanon a1)), ("id: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreModule := ⟨__kayo_canon_CoreModule⟩
instance : Repr CoreModule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreModule (x y : CoreModule) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreModule := ⟨__kayo_cmp_CoreModule⟩
instance : BEq CoreModule := ⟨fun x y => __kayo_cmp_CoreModule x y == .eq⟩
instance : KayoKeyOrd CoreModule := ⟨fun x y => __kayo_cmp_CoreModule x y == .lt⟩
def __kayo_canon_CoreOverlap (x : CoreOverlap) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreOverlap{" ++ String.intercalate ", " [("machine_name: " ++ (KayoCanon.kCanon a0)), ("rule_a: " ++ (KayoCanon.kCanon a1)), ("rule_b: " ++ (KayoCanon.kCanon a2)), ("status: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreOverlap := ⟨__kayo_canon_CoreOverlap⟩
instance : Repr CoreOverlap where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreOverlap (x y : CoreOverlap) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreOverlap := ⟨__kayo_cmp_CoreOverlap⟩
instance : BEq CoreOverlap := ⟨fun x y => __kayo_cmp_CoreOverlap x y == .eq⟩
instance : KayoKeyOrd CoreOverlap := ⟨fun x y => __kayo_cmp_CoreOverlap x y == .lt⟩
def __kayo_canon_CoreTest (x : CoreTest) : String :=
  match x with
  | .Test a0 a1 => "ctor(CoreTest::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon CoreTest := ⟨__kayo_canon_CoreTest⟩
instance : Repr CoreTest where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTest (x y : CoreTest) : Ordering :=
  match x with
  | .Test a0 a1 => match y with | .Test b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreTest := ⟨__kayo_cmp_CoreTest⟩
instance : BEq CoreTest := ⟨fun x y => __kayo_cmp_CoreTest x y == .eq⟩
instance : KayoKeyOrd CoreTest := ⟨fun x y => __kayo_cmp_CoreTest x y == .lt⟩
def __kayo_canon_DataDecl (x : DataDecl) : String :=
  match x with
  | .Struct a0 a1 a2 => "ctor(DataDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(DataDecl::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon DataDecl := ⟨__kayo_canon_DataDecl⟩
instance : Repr DataDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_DataDecl : DataDecl → Nat
  | .Struct _ _ _ => 0
  | .Enum _ _ _ => 1
def __kayo_cmp_DataDecl (x y : DataDecl) : Ordering :=
  match x with
  | .Struct a0 a1 a2 => match y with | .Struct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_DataDecl y)
  | .Enum a0 a1 a2 => match y with | .Enum b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_DataDecl y)
instance : KayoCmp DataDecl := ⟨__kayo_cmp_DataDecl⟩
instance : BEq DataDecl := ⟨fun x y => __kayo_cmp_DataDecl x y == .eq⟩
instance : KayoKeyOrd DataDecl := ⟨fun x y => __kayo_cmp_DataDecl x y == .lt⟩
def __kayo_canon_CoreProgram (x : CoreProgram) : String :=
  match x with
  | .Program a0 a1 a2 a3 => "ctor(CoreProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon CoreProgram := ⟨__kayo_canon_CoreProgram⟩
instance : Repr CoreProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreProgram (x y : CoreProgram) : Ordering :=
  match x with
  | .Program a0 a1 a2 a3 => match y with | .Program b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreProgram := ⟨__kayo_cmp_CoreProgram⟩
instance : BEq CoreProgram := ⟨fun x y => __kayo_cmp_CoreProgram x y == .eq⟩
instance : KayoKeyOrd CoreProgram := ⟨fun x y => __kayo_cmp_CoreProgram x y == .lt⟩
def __kayo_canon_CoreQuery (x : CoreQuery) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreQuery{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a3)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreQuery := ⟨__kayo_canon_CoreQuery⟩
instance : Repr CoreQuery where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreQuery (x y : CoreQuery) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreQuery := ⟨__kayo_cmp_CoreQuery⟩
instance : BEq CoreQuery := ⟨fun x y => __kayo_cmp_CoreQuery x y == .eq⟩
instance : KayoKeyOrd CoreQuery := ⟨fun x y => __kayo_cmp_CoreQuery x y == .lt⟩
def __kayo_canon_CoreTapeGroup (x : CoreTapeGroup) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreTapeGroup{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("tape_decls: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreTapeGroup := ⟨__kayo_canon_CoreTapeGroup⟩
instance : Repr CoreTapeGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTapeGroup (x y : CoreTapeGroup) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp CoreTapeGroup := ⟨__kayo_cmp_CoreTapeGroup⟩
instance : BEq CoreTapeGroup := ⟨fun x y => __kayo_cmp_CoreTapeGroup x y == .eq⟩
instance : KayoKeyOrd CoreTapeGroup := ⟨fun x y => __kayo_cmp_CoreTapeGroup x y == .lt⟩
def __kayo_canon_CoreTestFull (x : CoreTestFull) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTestFull{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a2)), ("hook_binds: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreTestFull := ⟨__kayo_canon_CoreTestFull⟩
instance : Repr CoreTestFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreTestFull (x y : CoreTestFull) : Ordering :=
  match x with
  | .mk a0 a1 a2 => match y with | .mk b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp CoreTestFull := ⟨__kayo_cmp_CoreTestFull⟩
instance : BEq CoreTestFull := ⟨fun x y => __kayo_cmp_CoreTestFull x y == .eq⟩
instance : KayoKeyOrd CoreTestFull := ⟨fun x y => __kayo_cmp_CoreTestFull x y == .lt⟩
def __kayo_canon_CoreProgramFull (x : CoreProgramFull) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => "struct(CoreProgramFull{" ++ String.intercalate ", " [("consts: " ++ (KayoCanon.kCanon a3)), ("decl_modules: " ++ (KayoCanon.kCanon a15)), ("enums: " ++ (KayoCanon.kCanon a2)), ("fns: " ++ (KayoCanon.kCanon a5)), ("grammars: " ++ (KayoCanon.kCanon a7)), ("hooks: " ++ (KayoCanon.kCanon a4)), ("laws: " ++ (KayoCanon.kCanon a9)), ("machines: " ++ (KayoCanon.kCanon a8)), ("mappings: " ++ (KayoCanon.kCanon a6)), ("modules: " ++ (KayoCanon.kCanon a14)), ("overlaps: " ++ (KayoCanon.kCanon a13)), ("queries: " ++ (KayoCanon.kCanon a10)), ("semantic_digest: " ++ (KayoCanon.kCanon a0)), ("structs: " ++ (KayoCanon.kCanon a1)), ("tape_groups: " ++ (KayoCanon.kCanon a12)), ("tests: " ++ (KayoCanon.kCanon a11))] ++ "})"
instance : KayoCanon CoreProgramFull := ⟨__kayo_canon_CoreProgramFull⟩
instance : Repr CoreProgramFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreProgramFull (x y : CoreProgramFull) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => match y with | .mk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (match (KayoCmp.kCmp a6 b6) with | .eq => (match (KayoCmp.kCmp a7 b7) with | .eq => (match (KayoCmp.kCmp a8 b8) with | .eq => (match (KayoCmp.kCmp a9 b9) with | .eq => (match (KayoCmp.kCmp a10 b10) with | .eq => (match (KayoCmp.kCmp a11 b11) with | .eq => (match (KayoCmp.kCmp a12 b12) with | .eq => (match (KayoCmp.kCmp a13 b13) with | .eq => (match (KayoCmp.kCmp a14 b14) with | .eq => (KayoCmp.kCmp a15 b15) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp CoreProgramFull := ⟨__kayo_cmp_CoreProgramFull⟩
instance : BEq CoreProgramFull := ⟨fun x y => __kayo_cmp_CoreProgramFull x y == .eq⟩
instance : KayoKeyOrd CoreProgramFull := ⟨fun x y => __kayo_cmp_CoreProgramFull x y == .lt⟩
mutual
def __kayo_canon_CoreVal (x : CoreVal) : String :=
  match x with
  | .Unit => "ctor(CoreVal::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Num a0 a1 => "ctor(CoreVal::Num(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Float a0 a1 => "ctor(CoreVal::Float(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Bool a0 => "ctor(CoreVal::Bool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Text a0 => "ctor(CoreVal::Text(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Raw a0 => "ctor(CoreVal::Raw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Opt a0 => "ctor(CoreVal::Opt(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested0 a0)] ++ "))"
  | .Outcome a0 => "ctor(CoreVal::Outcome(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested1 a0)] ++ "))"
  | .Pair a0 a1 => "ctor(CoreVal::Pair(" ++ String.intercalate ", " [(__kayo_canon_CoreVal a0), (__kayo_canon_CoreVal a1)] ++ "))"
  | .Seq a0 => "ctor(CoreVal::Seq(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested2 a0) ++ "])" )] ++ "))"
  | .Dict a0 => "ctor(CoreVal::Dict(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested3 a0)] ++ "))"
  | .Keys a0 => "ctor(CoreVal::Keys(" ++ String.intercalate ", " [(__kayo_canon_CoreVal_nested3 a0)] ++ "))"
  | .Record a0 a1 => "ctor(CoreVal::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_CoreVal_nested4 a1)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(CoreVal::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested2 a2) ++ "])" )] ++ "))"
  | .Variant a0 a1 a2 => "ctor(CoreVal::Variant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_CoreVal_nested4 a2)] ++ "))"
termination_by structural x
def __kayo_canon_CoreVal_nested0 (x : (Option CoreVal)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_CoreVal a) ++ ")"
termination_by structural x
def __kayo_canon_CoreVal_nested1 (x : (Except CoreVal CoreVal)) : String :=
  match x with
  | .ok a => "ok(" ++ (__kayo_canon_CoreVal a) ++ ")"
  | .error c => "err(" ++ (__kayo_canon_CoreVal c) ++ ")"
termination_by structural x
def __kayo_canon_CoreVal_nested2 (x : (List CoreVal)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreVal a) :: __kayo_canon_CoreVal_nested2 xs
termination_by structural x
def __kayo_canon_CoreVal_nested3 (x : (KayoMap CoreVal CoreVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested3_entries a) ++ "})"
termination_by structural x
def __kayo_canon_CoreVal_nested3_entries (x : List (CoreVal × CoreVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_CoreVal a) ++ " => " ++ (__kayo_canon_CoreVal b)) :: __kayo_canon_CoreVal_nested3_entries xs
termination_by structural x
def __kayo_canon_CoreVal_nested4 (x : (KayoMap String CoreVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_CoreVal_nested4_entries a) ++ "})"
termination_by structural x
def __kayo_canon_CoreVal_nested4_entries (x : List (String × CoreVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_CoreVal b)) :: __kayo_canon_CoreVal_nested4_entries xs
termination_by structural x
end
instance : KayoCanon CoreVal := ⟨__kayo_canon_CoreVal⟩
instance : Repr CoreVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_tag_CoreVal : CoreVal → Nat
  | .Unit => 0
  | .Num _ _ => 1
  | .Float _ _ => 2
  | .Bool _ => 3
  | .Text _ => 4
  | .Raw _ => 5
  | .Opt _ => 6
  | .Outcome _ => 7
  | .Pair _ _ => 8
  | .Seq _ => 9
  | .Dict _ => 10
  | .Keys _ => 11
  | .Record _ _ => 12
  | .Ctor _ _ _ => 13
  | .Variant _ _ _ => 14
mutual
def __kayo_cmp_CoreVal (x y : CoreVal) : Ordering :=
  match x with
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 0 (__kayo_tag_CoreVal y)
  | .Num a0 a1 => match y with | .Num b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_CoreVal y)
  | .Float a0 a1 => match y with | .Float b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_CoreVal y)
  | .Bool a0 => match y with | .Bool b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_CoreVal y)
  | .Text a0 => match y with | .Text b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_CoreVal y)
  | .Raw a0 => match y with | .Raw b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_CoreVal y)
  | .Opt a0 => match y with | .Opt b0 => (__kayo_cmp_CoreVal_nested0 a0 b0) | _ => compare 6 (__kayo_tag_CoreVal y)
  | .Outcome a0 => match y with | .Outcome b0 => (__kayo_cmp_CoreVal_nested1 a0 b0) | _ => compare 7 (__kayo_tag_CoreVal y)
  | .Pair a0 a1 => match y with | .Pair b0 b1 => (match (__kayo_cmp_CoreVal a0 b0) with | .eq => (__kayo_cmp_CoreVal a1 b1) | o => o) | _ => compare 8 (__kayo_tag_CoreVal y)
  | .Seq a0 => match y with | .Seq b0 => (__kayo_cmp_CoreVal_nested2 a0 b0) | _ => compare 9 (__kayo_tag_CoreVal y)
  | .Dict a0 => match y with | .Dict b0 => (__kayo_cmp_CoreVal_nested3 a0 b0) | _ => compare 10 (__kayo_tag_CoreVal y)
  | .Keys a0 => match y with | .Keys b0 => (__kayo_cmp_CoreVal_nested3 a0 b0) | _ => compare 11 (__kayo_tag_CoreVal y)
  | .Record a0 a1 => match y with | .Record b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_CoreVal_nested4 a1 b1) | o => o) | _ => compare 12 (__kayo_tag_CoreVal y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CoreVal_nested2 a2 b2) | o => o) | o => o) | _ => compare 13 (__kayo_tag_CoreVal y)
  | .Variant a0 a1 a2 => match y with | .Variant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_CoreVal_nested4 a2 b2) | o => o) | o => o) | _ => compare 14 (__kayo_tag_CoreVal y)
termination_by structural x
def __kayo_cmp_CoreVal_nested0 (x y : (Option CoreVal)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_CoreVal a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
def __kayo_cmp_CoreVal_nested1 (x y : (Except CoreVal CoreVal)) : Ordering :=
  match x, y with
  | .ok a, .ok b => (__kayo_cmp_CoreVal a b)
  | .error c, .error d => (__kayo_cmp_CoreVal c d)
  | .ok _, .error _ => .lt
  | .error _, .ok _ => .gt
termination_by structural x
def __kayo_cmp_CoreVal_nested2 (x y : (List CoreVal)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal a b) with | .eq => __kayo_cmp_CoreVal_nested2 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested3 (x y : (KayoMap CoreVal CoreVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_CoreVal_nested5 a b)
termination_by structural x
def __kayo_cmp_CoreVal_nested4 (x y : (KayoMap String CoreVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_CoreVal_nested6 a b)
termination_by structural x
def __kayo_cmp_CoreVal_nested5 (x y : (List (CoreVal × CoreVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal_nested7 a b) with | .eq => __kayo_cmp_CoreVal_nested5 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested6 (x y : (List (String × CoreVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_CoreVal_nested8 a b) with | .eq => __kayo_cmp_CoreVal_nested6 xs ys | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested7 (x y : (CoreVal × CoreVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (__kayo_cmp_CoreVal a b) with | .eq => (__kayo_cmp_CoreVal c d) | o => o
termination_by structural x
def __kayo_cmp_CoreVal_nested8 (x y : (String × CoreVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_CoreVal c d) | o => o
termination_by structural x
end
instance : KayoCmp CoreVal := ⟨__kayo_cmp_CoreVal⟩
instance : BEq CoreVal := ⟨fun x y => __kayo_cmp_CoreVal x y == .eq⟩
instance : KayoKeyOrd CoreVal := ⟨fun x y => __kayo_cmp_CoreVal x y == .lt⟩
def __kayo_canon_CoreStep (x : CoreStep) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStep{" ++ String.intercalate ", " [("cur_state: " ++ (KayoCanon.kCanon a2)), ("event: " ++ (KayoCanon.kCanon a3)), ("machine_name: " ++ (KayoCanon.kCanon a0)), ("tape_vals: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreStep := ⟨__kayo_canon_CoreStep⟩
instance : Repr CoreStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_cmp_CoreStep (x y : CoreStep) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp CoreStep := ⟨__kayo_cmp_CoreStep⟩
instance : BEq CoreStep := ⟨fun x y => __kayo_cmp_CoreStep x y == .eq⟩
instance : KayoKeyOrd CoreStep := ⟨fun x y => __kayo_cmp_CoreStep x y == .lt⟩

end KayoSpec
end

