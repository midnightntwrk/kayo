module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_KBitField (x : KBitField) : String :=
  match x with
  | .Lit a0 a1 => "ctor(KBitField::Lit(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .HexLit a0 a1 => "ctor(KBitField::HexLit(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Var a0 a1 => "ctor(KBitField::Var(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KBitField := ⟨__kayo_canon_KBitField⟩
instance : Repr KBitField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KFieldPat.build (x : KFieldPat) : KayoCanon.Builder :=
  match x with
  | .Shorthand a0 => kayoChunk "ctor(KFieldPat::Shorthand(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Field a0 a1 => kayoChunk "ctor(KFieldPat::Field(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KPat.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KFieldPatList.build (x : KFieldPatList) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KFieldPatList::Nil)"
  | .Rest => kayoChunk "ctor(KFieldPatList::Rest)"
  | .Single a0 => kayoChunk "ctor(KFieldPatList::Single(" ++ (__kayo_canon_KFieldPat.build a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KFieldPatList::Cons(" ++ (__kayo_canon_KFieldPat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KFieldPatList.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KListPatElem.build (x : KListPatElem) : KayoCanon.Builder :=
  match x with
  | .Elem a0 => kayoChunk "ctor(KListPatElem::Elem(" ++ (__kayo_canon_KPat.build a0) ++ kayoChunk "))"
  | .RestWild => kayoChunk "ctor(KListPatElem::RestWild)"
  | .RestBind a0 => kayoChunk "ctor(KListPatElem::RestBind(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KListPatElemList.build (x : KListPatElemList) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KListPatElemList::Nil)"
  | .Single a0 => kayoChunk "ctor(KListPatElemList::Single(" ++ (__kayo_canon_KListPatElem.build a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KListPatElemList::Cons(" ++ (__kayo_canon_KListPatElem.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KListPatElemList.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KPat.build (x : KPat) : KayoCanon.Builder :=
  match x with
  | .Wild => kayoChunk "ctor(KPat::Wild)"
  | .Var a0 => kayoChunk "ctor(KPat::Var(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .IntLit a0 => kayoChunk "ctor(KPat::IntLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .DecLit a0 => kayoChunk "ctor(KPat::DecLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .HexLit a0 => kayoChunk "ctor(KPat::HexLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .FloatLit a0 => kayoChunk "ctor(KPat::FloatLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NegDecLit a0 => kayoChunk "ctor(KPat::NegDecLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NegHexLit a0 => kayoChunk "ctor(KPat::NegHexLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NegFloatLit a0 => kayoChunk "ctor(KPat::NegFloatLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .BoolTrue => kayoChunk "ctor(KPat::BoolTrue)"
  | .BoolFalse => kayoChunk "ctor(KPat::BoolFalse)"
  | .StrLit a0 => kayoChunk "ctor(KPat::StrLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Unit => kayoChunk "ctor(KPat::Unit)"
  | .Tuple a0 a1 => kayoChunk "ctor(KPat::Tuple(" ++ (__kayo_canon_KPat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KPatList.build a1) ++ kayoChunk "))"
  | .List a0 => kayoChunk "ctor(KPat::List(" ++ (__kayo_canon_KListPatElemList.build a0) ++ kayoChunk "))"
  | .CtorTuple a0 a1 a2 => kayoChunk "ctor(KPat::CtorTuple(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KPatList.build a2) ++ kayoChunk "))"
  | .CtorStruct a0 a1 a2 => kayoChunk "ctor(KPat::CtorStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KFieldPatList.build a2) ++ kayoChunk "))"
  | .CtorUnit a0 a1 => kayoChunk "ctor(KPat::CtorUnit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Struct a0 a1 => kayoChunk "ctor(KPat::Struct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KFieldPatList.build a1) ++ kayoChunk "))"
  | .AnonStruct a0 => kayoChunk "ctor(KPat::AnonStruct(" ++ (__kayo_canon_KFieldPatList.build a0) ++ kayoChunk "))"
  | .Bits a0 => kayoChunk "ctor(KPat::Bits(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .At a0 a1 => kayoChunk "ctor(KPat::At(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KPat.build a1) ++ kayoChunk "))"
  | .Or a0 a1 => kayoChunk "ctor(KPat::Or(" ++ (__kayo_canon_KPat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KPat.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KPatList.build (x : KPatList) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KPatList::Nil)"
  | .Single a0 => kayoChunk "ctor(KPatList::Single(" ++ (__kayo_canon_KPat.build a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KPatList::Cons(" ++ (__kayo_canon_KPat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KPatList.build a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KFieldPat (x : KFieldPat) : String := (__kayo_canon_KFieldPat.build x).render
instance : KayoCanon KFieldPat := ⟨__kayo_canon_KFieldPat⟩
instance : Repr KFieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFieldPatList (x : KFieldPatList) : String := (__kayo_canon_KFieldPatList.build x).render
instance : KayoCanon KFieldPatList := ⟨__kayo_canon_KFieldPatList⟩
instance : Repr KFieldPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KListPatElem (x : KListPatElem) : String := (__kayo_canon_KListPatElem.build x).render
instance : KayoCanon KListPatElem := ⟨__kayo_canon_KListPatElem⟩
instance : Repr KListPatElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KListPatElemList (x : KListPatElemList) : String := (__kayo_canon_KListPatElemList.build x).render
instance : KayoCanon KListPatElemList := ⟨__kayo_canon_KListPatElemList⟩
instance : Repr KListPatElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KPat (x : KPat) : String := (__kayo_canon_KPat.build x).render
instance : KayoCanon KPat := ⟨__kayo_canon_KPat⟩
instance : Repr KPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KPatList (x : KPatList) : String := (__kayo_canon_KPatList.build x).render
instance : KayoCanon KPatList := ⟨__kayo_canon_KPatList⟩
instance : Repr KPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KIdList.build (x : KIdList) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KIdList::Nil)"
  | .Single a0 => kayoChunk "ctor(KIdList::Single(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KIdList::Cons(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KIdList.build a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KIdList (x : KIdList) : String := (__kayo_canon_KIdList.build x).render
instance : KayoCanon KIdList := ⟨__kayo_canon_KIdList⟩
instance : Repr KIdList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KType.build (x : KType) : KayoCanon.Builder :=
  match x with
  | .Unit => kayoChunk "ctor(KType::Unit)"
  | .Bool => kayoChunk "ctor(KType::Bool)"
  | .U8 => kayoChunk "ctor(KType::U8)"
  | .U16 => kayoChunk "ctor(KType::U16)"
  | .U32 => kayoChunk "ctor(KType::U32)"
  | .U64 => kayoChunk "ctor(KType::U64)"
  | .I64 => kayoChunk "ctor(KType::I64)"
  | .U256 => kayoChunk "ctor(KType::U256)"
  | .F32 => kayoChunk "ctor(KType::F32)"
  | .F64 => kayoChunk "ctor(KType::F64)"
  | .Int => kayoChunk "ctor(KType::Int)"
  | .Str => kayoChunk "ctor(KType::Str)"
  | .Bytes => kayoChunk "ctor(KType::Bytes)"
  | .Named a0 => kayoChunk "ctor(KType::Named(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .MachineStep a0 => kayoChunk "ctor(KType::MachineStep(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk "))"
  | .MachineTapes a0 => kayoChunk "ctor(KType::MachineTapes(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk "))"
  | .MachineStates a0 a1 => kayoChunk "ctor(KType::MachineStates(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Generic a0 a1 => kayoChunk "ctor(KType::Generic(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KTypeList.build a1) ++ kayoChunk "))"
  | .Tuple a0 a1 => kayoChunk "ctor(KType::Tuple(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KTypeList.build a1) ++ kayoChunk "))"
  | .NatLit a0 => kayoChunk "ctor(KType::NatLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NatAdd a0 a1 => kayoChunk "ctor(KType::NatAdd(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KType.build a1) ++ kayoChunk "))"
  | .NatSub a0 a1 => kayoChunk "ctor(KType::NatSub(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KType.build a1) ++ kayoChunk "))"
  | .NatMul a0 a1 => kayoChunk "ctor(KType::NatMul(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KType.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KTypeList.build (x : KTypeList) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KTypeList::Nil)"
  | .Single a0 => kayoChunk "ctor(KTypeList::Single(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KTypeList::Cons(" ++ (__kayo_canon_KType.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KTypeList.build a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KType (x : KType) : String := (__kayo_canon_KType.build x).render
instance : KayoCanon KType := ⟨__kayo_canon_KType⟩
instance : Repr KType where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTypeList (x : KTypeList) : String := (__kayo_canon_KTypeList.build x).render
instance : KayoCanon KTypeList := ⟨__kayo_canon_KTypeList⟩
instance : Repr KTypeList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KEffectBind (x : KEffectBind) : String :=
  match x with
  | .Bind a0 a1 => "ctor(KEffectBind::Bind(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KEffectBind := ⟨__kayo_canon_KEffectBind⟩
instance : Repr KEffectBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KEffectBinds (x : KEffectBinds) : String :=
  match x with
  | .One a0 => "ctor(KEffectBinds::One(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Many a0 => "ctor(KEffectBinds::Many(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KEffectBinds := ⟨__kayo_canon_KEffectBinds⟩
instance : Repr KEffectBinds where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KStatePat (x : KStatePat) : String :=
  match x with
  | .Unit a0 => "ctor(KStatePat::Unit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Tuple a0 a1 => "ctor(KStatePat::Tuple(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Struct a0 a1 => "ctor(KStatePat::Struct(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KStatePat := ⟨__kayo_canon_KStatePat⟩
instance : Repr KStatePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KBlock.build (x : KBlock) : KayoCanon.Builder :=
  match x with
  | .Empty => kayoChunk "ctor(KBlock::Empty)"
  | .Tail a0 => kayoChunk "ctor(KBlock::Tail(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .ExprSeq a0 a1 => kayoChunk "ctor(KBlock::ExprSeq(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KBlock.build a1) ++ kayoChunk "))"
  | .StmtSeq a0 a1 => kayoChunk "ctor(KBlock::StmtSeq(" ++ (__kayo_canon_KStmt.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KBlock.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KCondExpr.build (x : KCondExpr) : KayoCanon.Builder :=
  match x with
  | .Wrap a0 => kayoChunk "ctor(KCondExpr::Wrap(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KExpr.build (x : KExpr) : KayoCanon.Builder :=
  match x with
  | .Unconstrained a0 => kayoChunk "ctor(KExpr::Unconstrained(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Unit => kayoChunk "ctor(KExpr::Unit)"
  | .IntLit a0 => kayoChunk "ctor(KExpr::IntLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .FixedLit a0 a1 => kayoChunk "ctor(KExpr::FixedLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .HexLit a0 => kayoChunk "ctor(KExpr::HexLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .FloatLit a0 => kayoChunk "ctor(KExpr::FloatLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .BoolTrue => kayoChunk "ctor(KExpr::BoolTrue)"
  | .BoolFalse => kayoChunk "ctor(KExpr::BoolFalse)"
  | .StrLit a0 => kayoChunk "ctor(KExpr::StrLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Var a0 => kayoChunk "ctor(KExpr::Var(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Block a0 => kayoChunk "ctor(KExpr::Block(" ++ (__kayo_canon_KBlock.build a0) ++ kayoChunk "))"
  | .Tuple a0 a1 => kayoChunk "ctor(KExpr::Tuple(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .List a0 => kayoChunk "ctor(KExpr::List(" ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested1.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .StructLit a0 a1 => kayoChunk "ctor(KExpr::StructLit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Call a0 a1 => kayoChunk "ctor(KExpr::Call(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .QualPath a0 a1 => kayoChunk "ctor(KExpr::QualPath(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .QualCall a0 a1 a2 => kayoChunk "ctor(KExpr::QualCall(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .QualStruct a0 a1 a2 => kayoChunk "ctor(KExpr::QualStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .MachineInit a0 a1 => kayoChunk "ctor(KExpr::MachineInit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .MachineRun a0 a1 => kayoChunk "ctor(KExpr::MachineRun(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Turbofish a0 a1 a2 => kayoChunk "ctor(KExpr::Turbofish(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KTurbofishTail.build a2) ++ kayoChunk "))"
  | .Inst a0 a1 => kayoChunk "ctor(KExpr::Inst(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Field a0 a1 => kayoChunk "ctor(KExpr::Field(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Index a0 a1 => kayoChunk "ctor(KExpr::Index(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .MethodCall a0 a1 a2 => kayoChunk "ctor(KExpr::MethodCall(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Try a0 => kayoChunk "ctor(KExpr::Try(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Handle a0 a1 => kayoChunk "ctor(KExpr::Handle(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested3.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .HandleEffect a0 a1 => kayoChunk "ctor(KExpr::HandleEffect(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .IsPat a0 a1 => kayoChunk "ctor(KExpr::IsPat(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Neg a0 => kayoChunk "ctor(KExpr::Neg(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Not a0 => kayoChunk "ctor(KExpr::Not(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Mul a0 a1 => kayoChunk "ctor(KExpr::Mul(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Div a0 a1 => kayoChunk "ctor(KExpr::Div(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Rem a0 a1 => kayoChunk "ctor(KExpr::Rem(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Add a0 a1 => kayoChunk "ctor(KExpr::Add(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Sub a0 a1 => kayoChunk "ctor(KExpr::Sub(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Concat a0 a1 => kayoChunk "ctor(KExpr::Concat(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Shl a0 a1 => kayoChunk "ctor(KExpr::Shl(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Shr a0 a1 => kayoChunk "ctor(KExpr::Shr(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .BitAnd a0 a1 => kayoChunk "ctor(KExpr::BitAnd(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .BitXor a0 a1 => kayoChunk "ctor(KExpr::BitXor(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .BitOr a0 a1 => kayoChunk "ctor(KExpr::BitOr(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Eq a0 a1 => kayoChunk "ctor(KExpr::Eq(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Ne a0 a1 => kayoChunk "ctor(KExpr::Ne(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Lt a0 a1 => kayoChunk "ctor(KExpr::Lt(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Le a0 a1 => kayoChunk "ctor(KExpr::Le(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Gt a0 a1 => kayoChunk "ctor(KExpr::Gt(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Ge a0 a1 => kayoChunk "ctor(KExpr::Ge(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .And a0 a1 => kayoChunk "ctor(KExpr::And(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Or a0 a1 => kayoChunk "ctor(KExpr::Or(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Implies a0 a1 => kayoChunk "ctor(KExpr::Implies(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Pipe a0 a1 => kayoChunk "ctor(KExpr::Pipe(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .If a0 a1 a2 => kayoChunk "ctor(KExpr::If(" ++ (__kayo_canon_KCondExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KBlock.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KBlock_nested4.build a2) ++ kayoChunk "))"
  | .Match a0 a1 => kayoChunk "ctor(KExpr::Match(" ++ (__kayo_canon_KCondExpr.build a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested5.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Lambda a0 a1 => kayoChunk "ctor(KExpr::Lambda(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Forall a0 a1 a2 => kayoChunk "ctor(KExpr::Forall(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a2) ++ kayoChunk "))"
  | .Exists a0 a1 a2 => kayoChunk "ctor(KExpr::Exists(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a2) ++ kayoChunk "))"
  | .Let a0 a1 a2 a3 => kayoChunk "ctor(KExpr::Let(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a2) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a3) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KFieldInit.build (x : KFieldInit) : KayoCanon.Builder :=
  match x with
  | .Shorthand a0 => kayoChunk "ctor(KFieldInit::Shorthand(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Init a0 a1 => kayoChunk "ctor(KFieldInit::Init(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
  | .Spread a0 => kayoChunk "ctor(KFieldInit::Spread(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KHandleArm.build (x : KHandleArm) : KayoCanon.Builder :=
  match x with
  | .Arm a0 a1 => kayoChunk "ctor(KHandleArm::Arm(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KListElem.build (x : KListElem) : KayoCanon.Builder :=
  match x with
  | .Expr a0 => kayoChunk "ctor(KListElem::Expr(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Spread a0 => kayoChunk "ctor(KListElem::Spread(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KMatchArm.build (x : KMatchArm) : KayoCanon.Builder :=
  match x with
  | .Arm a0 a1 a2 => kayoChunk "ctor(KMatchArm::Arm(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KBlock_nested6.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a2) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KStmt.build (x : KStmt) : KayoCanon.Builder :=
  match x with
  | .Let a0 a1 a2 => kayoChunk "ctor(KStmt::Let(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KExpr.build a2) ++ kayoChunk "))"
  | .Requires a0 => kayoChunk "ctor(KStmt::Requires(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Emit a0 => kayoChunk "ctor(KStmt::Emit(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Discard a0 => kayoChunk "ctor(KStmt::Discard(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
  | .Expr a0 => kayoChunk "ctor(KStmt::Expr(" ++ (__kayo_canon_KExpr.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KTurbofishTail.build (x : KTurbofishTail) : KayoCanon.Builder :=
  match x with
  | .Call a0 => kayoChunk "ctor(KTurbofishTail::Call(" ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .QualCall a0 a1 => kayoChunk "ctor(KTurbofishTail::QualCall(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .QualPath a0 => kayoChunk "ctor(KTurbofishTail::QualPath(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .QualStruct a0 a1 => kayoChunk "ctor(KTurbofishTail::QualStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .StructLit a0 => kayoChunk "ctor(KTurbofishTail::StructLit(" ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .MachineInit a0 => kayoChunk "ctor(KTurbofishTail::MachineInit(" ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .MachineRun a0 => kayoChunk "ctor(KTurbofishTail::MachineRun(" ++ (kayoChunk "list([" ++ __kayo_canon_KBlock_nested2.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KBlock_nested0.build (x : (List KExpr)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KExpr.build a)) xs.isEmpty (__kayo_canon_KBlock_nested0.build xs)
termination_by structural x
def __kayo_canon_KBlock_nested1.build (x : (List KListElem)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KListElem.build a)) xs.isEmpty (__kayo_canon_KBlock_nested1.build xs)
termination_by structural x
def __kayo_canon_KBlock_nested2.build (x : (List KFieldInit)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KFieldInit.build a)) xs.isEmpty (__kayo_canon_KBlock_nested2.build xs)
termination_by structural x
def __kayo_canon_KBlock_nested3.build (x : (List KHandleArm)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KHandleArm.build a)) xs.isEmpty (__kayo_canon_KBlock_nested3.build xs)
termination_by structural x
def __kayo_canon_KBlock_nested4.build (x : (Option KExpr)) : KayoCanon.Builder :=
  match x with
  | none => kayoChunk "none"
  | some a => kayoChunk "some(" ++ (__kayo_canon_KExpr.build a) ++ kayoChunk ")"
termination_by structural x
def __kayo_canon_KBlock_nested5.build (x : (List KMatchArm)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KMatchArm.build a)) xs.isEmpty (__kayo_canon_KBlock_nested5.build xs)
termination_by structural x
def __kayo_canon_KBlock_nested6.build (x : (Option KBlock)) : KayoCanon.Builder :=
  match x with
  | none => kayoChunk "none"
  | some a => kayoChunk "some(" ++ (__kayo_canon_KBlock.build a) ++ kayoChunk ")"
termination_by structural x
end
def __kayo_canon_KBlock (x : KBlock) : String := (__kayo_canon_KBlock.build x).render
instance : KayoCanon KBlock := ⟨__kayo_canon_KBlock⟩
instance : Repr KBlock where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCondExpr (x : KCondExpr) : String := (__kayo_canon_KCondExpr.build x).render
instance : KayoCanon KCondExpr := ⟨__kayo_canon_KCondExpr⟩
instance : Repr KCondExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KExpr (x : KExpr) : String := (__kayo_canon_KExpr.build x).render
instance : KayoCanon KExpr := ⟨__kayo_canon_KExpr⟩
instance : Repr KExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFieldInit (x : KFieldInit) : String := (__kayo_canon_KFieldInit.build x).render
instance : KayoCanon KFieldInit := ⟨__kayo_canon_KFieldInit⟩
instance : Repr KFieldInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KHandleArm (x : KHandleArm) : String := (__kayo_canon_KHandleArm.build x).render
instance : KayoCanon KHandleArm := ⟨__kayo_canon_KHandleArm⟩
instance : Repr KHandleArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KListElem (x : KListElem) : String := (__kayo_canon_KListElem.build x).render
instance : KayoCanon KListElem := ⟨__kayo_canon_KListElem⟩
instance : Repr KListElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMatchArm (x : KMatchArm) : String := (__kayo_canon_KMatchArm.build x).render
instance : KayoCanon KMatchArm := ⟨__kayo_canon_KMatchArm⟩
instance : Repr KMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KStmt (x : KStmt) : String := (__kayo_canon_KStmt.build x).render
instance : KayoCanon KStmt := ⟨__kayo_canon_KStmt⟩
instance : Repr KStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTurbofishTail (x : KTurbofishTail) : String := (__kayo_canon_KTurbofishTail.build x).render
instance : KayoCanon KTurbofishTail := ⟨__kayo_canon_KTurbofishTail⟩
instance : Repr KTurbofishTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KParam (x : KParam) : String :=
  match x with
  | .Param a0 a1 => "ctor(KParam::Param(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KParam := ⟨__kayo_canon_KParam⟩
instance : Repr KParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KLawBody (x : KLawBody) : String :=
  match x with
  | .Expr a0 => "ctor(KLawBody::Expr(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .ForallSlice a0 a1 a2 a3 => "ctor(KLawBody::ForallSlice(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .ForallSliceInst a0 a1 a2 a3 a4 => "ctor(KLawBody::ForallSliceInst(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
  | .ForallVals a0 a1 => "ctor(KLawBody::ForallVals(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KLawBody := ⟨__kayo_canon_KLawBody⟩
instance : Repr KLawBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KUsingGroup (x : KUsingGroup) : String :=
  match x with
  | .Group a0 a1 => "ctor(KUsingGroup::Group(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Except a0 a1 a2 => "ctor(KUsingGroup::Except(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KUsingGroup := ⟨__kayo_canon_KUsingGroup⟩
instance : Repr KUsingGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KUsing (x : KUsing) : String :=
  match x with
  | .None => "ctor(KUsing::None)"
  | .Groups a0 => "ctor(KUsing::Groups(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KUsing := ⟨__kayo_canon_KUsing⟩
instance : Repr KUsing where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KLawDecl (x : KLawDecl) : String :=
  match x with
  | .Law a0 a1 => "ctor(KLawDecl::Law(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .LawUsing a0 a1 a2 => "ctor(KLawDecl::LawUsing(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Premise a0 a1 a2 => "ctor(KLawDecl::Premise(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KLawDecl := ⟨__kayo_canon_KLawDecl⟩
instance : Repr KLawDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KAbiItem (x : KAbiItem) : String :=
  match x with
  | .FnSig a0 a1 a2 => "ctor(KAbiItem::FnSig(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .RuleSig a0 a1 a2 => "ctor(KAbiItem::RuleSig(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Law a0 => "ctor(KAbiItem::Law(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KAbiItem := ⟨__kayo_canon_KAbiItem⟩
instance : Repr KAbiItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGenericParam (x : KGenericParam) : String :=
  match x with
  | .Type a0 => "ctor(KGenericParam::Type(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Bound a0 a1 => "ctor(KGenericParam::Bound(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .RefBound a0 a1 a2 => "ctor(KGenericParam::RefBound(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .ConstNat a0 => "ctor(KGenericParam::ConstNat(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .ConstNatGe a0 a1 => "ctor(KGenericParam::ConstNatGe(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KGenericParam := ⟨__kayo_canon_KGenericParam⟩
instance : Repr KGenericParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFieldDecl (x : KFieldDecl) : String :=
  match x with
  | .Field a0 a1 => "ctor(KFieldDecl::Field(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KFieldDecl := ⟨__kayo_canon_KFieldDecl⟩
instance : Repr KFieldDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KAttr (x : KAttr) : String :=
  match x with
  | .Flag a0 => "ctor(KAttr::Flag(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Arg a0 a1 => "ctor(KAttr::Arg(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Decreases a0 => "ctor(KAttr::Decreases(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Stuck a0 a1 a2 a3 a4 => "ctor(KAttr::Stuck(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
instance : KayoCanon KAttr := ⟨__kayo_canon_KAttr⟩
instance : Repr KAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptRuleParams (x : KOptRuleParams) : String :=
  match x with
  | .Params a0 => "ctor(KOptRuleParams::Params(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KOptRuleParams := ⟨__kayo_canon_KOptRuleParams⟩
instance : Repr KOptRuleParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeDiff (x : KTapeDiff) : String :=
  match x with
  | .Read a0 a1 => "ctor(KTapeDiff::Read(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Write a0 a1 a2 => "ctor(KTapeDiff::Write(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KTapeDiff := ⟨__kayo_canon_KTapeDiff⟩
instance : Repr KTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleSecondBrace (x : KRuleSecondBrace) : String :=
  match x with
  | .None => "ctor(KRuleSecondBrace::None)"
  | .Diffs a0 => "ctor(KRuleSecondBrace::Diffs(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KRuleSecondBrace := ⟨__kayo_canon_KRuleSecondBrace⟩
instance : Repr KRuleSecondBrace where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KStateExpr.build (x : KStateExpr) : KayoCanon.Builder :=
  match x with
  | .Unit a0 => kayoChunk "ctor(KStateExpr::Unit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Tuple a0 a1 => kayoChunk "ctor(KStateExpr::Tuple(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Struct a0 a1 => kayoChunk "ctor(KStateExpr::Struct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .If a0 a1 a2 => kayoChunk "ctor(KStateExpr::If(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KStateExpr.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KStateExpr.build a2) ++ kayoChunk "))"
  | .Match a0 a1 => kayoChunk "ctor(KStateExpr::Match(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KStateExpr_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KStateMatchArm.build (x : KStateMatchArm) : KayoCanon.Builder :=
  match x with
  | .Arm a0 a1 => kayoChunk "ctor(KStateMatchArm::Arm(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KStateExpr.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KStateExpr_nested0.build (x : (List KStateMatchArm)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KStateMatchArm.build a)) xs.isEmpty (__kayo_canon_KStateExpr_nested0.build xs)
termination_by structural x
end
def __kayo_canon_KStateExpr (x : KStateExpr) : String := (__kayo_canon_KStateExpr.build x).render
instance : KayoCanon KStateExpr := ⟨__kayo_canon_KStateExpr⟩
instance : Repr KStateExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KStateMatchArm (x : KStateMatchArm) : String := (__kayo_canon_KStateMatchArm.build x).render
instance : KayoCanon KStateMatchArm := ⟨__kayo_canon_KStateMatchArm⟩
instance : Repr KStateMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeOrInit (x : KTapeOrInit) : String :=
  match x with
  | .ReadOrInit a0 a1 => "ctor(KTapeOrInit::ReadOrInit(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .ReadWild a0 => "ctor(KTapeOrInit::ReadWild(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .WriteExpr a0 a1 a2 => "ctor(KTapeOrInit::WriteExpr(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .WriteWild a0 a1 => "ctor(KTapeOrInit::WriteWild(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KTapeOrInit := ⟨__kayo_canon_KTapeOrInit⟩
instance : Repr KTapeOrInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleBody (x : KRuleBody) : String :=
  match x with
  | .Plain a0 => "ctor(KRuleBody::Plain(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .TransTuple a0 a1 a2 a3 => "ctor(KRuleBody::TransTuple(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .TransIf a0 a1 a2 a3 a4 => "ctor(KRuleBody::TransIf(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
  | .TransMatch a0 a1 a2 a3 => "ctor(KRuleBody::TransMatch(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .TransBrace a0 a1 a2 a3 => "ctor(KRuleBody::TransBrace(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon KRuleBody := ⟨__kayo_canon_KRuleBody⟩
instance : Repr KRuleBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleDecl (x : KRuleDecl) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::Rule(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
  | .Pure a0 a1 a2 a3 => "ctor(KRuleDecl::Pure(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon KRuleDecl := ⟨__kayo_canon_KRuleDecl⟩
instance : Repr KRuleDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeDecl (x : KTapeDecl) : String :=
  match x with
  | .Rw a0 a1 => "ctor(KTapeDecl::Rw(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Ro a0 a1 => "ctor(KTapeDecl::Ro(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Spread a0 => "ctor(KTapeDecl::Spread(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KTapeDecl := ⟨__kayo_canon_KTapeDecl⟩
instance : Repr KTapeDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KVariantDecl (x : KVariantDecl) : String :=
  match x with
  | .Unit a0 => "ctor(KVariantDecl::Unit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Tuple a0 a1 => "ctor(KVariantDecl::Tuple(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Struct a0 a1 => "ctor(KVariantDecl::Struct(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TermUnit a0 => "ctor(KVariantDecl::TermUnit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .TermTuple a0 a1 => "ctor(KVariantDecl::TermTuple(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TermStruct a0 a1 => "ctor(KVariantDecl::TermStruct(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KVariantDecl := ⟨__kayo_canon_KVariantDecl⟩
instance : Repr KVariantDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineItem (x : KMachineItem) : String :=
  match x with
  | .Tapes a0 => "ctor(KMachineItem::Tapes(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .States a0 => "ctor(KMachineItem::States(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Rule a0 => "ctor(KMachineItem::Rule(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KMachineItem := ⟨__kayo_canon_KMachineItem⟩
instance : Repr KMachineItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGenericParamList.build (x : KGenericParamList) : KayoCanon.Builder :=
  match x with
  | .Single a0 => kayoChunk "ctor(KGenericParamList::Single(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KGenericParamList::Cons(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KGenericParamList.build a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KGenericParamList (x : KGenericParamList) : String := (__kayo_canon_KGenericParamList.build x).render
instance : KayoCanon KGenericParamList := ⟨__kayo_canon_KGenericParamList⟩
instance : Repr KGenericParamList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineSig (x : KMachineSig) : String :=
  match x with
  | .Generic a0 => "ctor(KMachineSig::Generic(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .GenericAbi a0 a1 => "ctor(KMachineSig::GenericAbi(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Abi a0 => "ctor(KMachineSig::Abi(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KMachineSig := ⟨__kayo_canon_KMachineSig⟩
instance : Repr KMachineSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineDecl (x : KMachineDecl) : String :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => "ctor(KMachineDecl::Machine(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
  | .Typed a0 a1 a2 a3 a4 a5 => "ctor(KMachineDecl::Typed(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ "))"
instance : KayoCanon KMachineDecl := ⟨__kayo_canon_KMachineDecl⟩
instance : Repr KMachineDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTokenDecl (x : KTokenDecl) : String :=
  match x with
  | .Spread a0 => "ctor(KTokenDecl::Spread(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Token a0 a1 a2 a3 => "ctor(KTokenDecl::Token(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon KTokenDecl := ⟨__kayo_canon_KTokenDecl⟩
instance : Repr KTokenDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KHookBind (x : KHookBind) : String :=
  match x with
  | .Bind a0 a1 a2 a3 => "ctor(KHookBind::Bind(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon KHookBind := ⟨__kayo_canon_KHookBind⟩
instance : Repr KHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptWith (x : KOptWith) : String :=
  match x with
  | .With a0 => "ctor(KOptWith::With(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KOptWith := ⟨__kayo_canon_KOptWith⟩
instance : Repr KOptWith where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTestDecl (x : KTestDecl) : String :=
  match x with
  | .Test a0 a1 a2 => "ctor(KTestDecl::Test(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KTestDecl := ⟨__kayo_canon_KTestDecl⟩
instance : Repr KTestDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGenericParams (x : KGenericParams) : String :=
  match x with
  | .None => "ctor(KGenericParams::None)"
  | .Some a0 => "ctor(KGenericParams::Some(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KGenericParams := ⟨__kayo_canon_KGenericParams⟩
instance : Repr KGenericParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFnDecl (x : KFnDecl) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::Fn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ ", " ++ (KayoCanon.kCanon a6) ++ "))"
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::PartialFn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ ", " ++ (KayoCanon.kCanon a6) ++ "))"
  | .TransparentFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::TransparentFn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ ", " ++ (KayoCanon.kCanon a6) ++ "))"
  | .TransparentPartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::TransparentPartialFn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ ", " ++ (KayoCanon.kCanon a6) ++ "))"
instance : KayoCanon KFnDecl := ⟨__kayo_canon_KFnDecl⟩
instance : Repr KFnDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFormatTarget (x : KFormatTarget) : String :=
  match x with
  | .NonTerm a0 => "ctor(KFormatTarget::NonTerm(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Ctor a0 a1 => "ctor(KFormatTarget::Ctor(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .CtorField a0 a1 a2 => "ctor(KFormatTarget::CtorField(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon KFormatTarget := ⟨__kayo_canon_KFormatTarget⟩
instance : Repr KFormatTarget where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFormatArgs (x : KFormatArgs) : String :=
  match x with
  | .Lits a0 => "ctor(KFormatArgs::Lits(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Inside a0 a1 => "ctor(KFormatArgs::Inside(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Targets a0 => "ctor(KFormatArgs::Targets(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .OptTargets a0 a1 => "ctor(KFormatArgs::OptTargets(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KFormatArgs := ⟨__kayo_canon_KFormatArgs⟩
instance : Repr KFormatArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KFormatDir.build (x : KFormatDir) : KayoCanon.Builder :=
  match x with
  | .Scoped a0 a1 => kayoChunk "ctor(KFormatDir::Scoped(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KFormatDir_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Rule a0 a1 => kayoChunk "ctor(KFormatDir::Rule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KFormatDir_nested0.build (x : (List KFormatDir)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KFormatDir.build a)) xs.isEmpty (__kayo_canon_KFormatDir_nested0.build xs)
termination_by structural x
end
def __kayo_canon_KFormatDir (x : KFormatDir) : String := (__kayo_canon_KFormatDir.build x).render
instance : KayoCanon KFormatDir := ⟨__kayo_canon_KFormatDir⟩
instance : Repr KFormatDir where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGrammarRhs.build (x : KGrammarRhs) : KayoCanon.Builder :=
  match x with
  | .Ctor a0 a1 a2 => kayoChunk "ctor(KGrammarRhs::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .UnitCtor a0 a1 => kayoChunk "ctor(KGrammarRhs::UnitCtor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .BracketVar a0 => kayoChunk "ctor(KGrammarRhs::BracketVar(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Guarded a0 a1 => kayoChunk "ctor(KGrammarRhs::Guarded(" ++ (__kayo_canon_KGrammarRhs.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KGrammarRhs (x : KGrammarRhs) : String := (__kayo_canon_KGrammarRhs.build x).render
instance : KayoCanon KGrammarRhs := ⟨__kayo_canon_KGrammarRhs⟩
instance : Repr KGrammarRhs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptCallArgs (x : KOptCallArgs) : String :=
  match x with
  | .None => "ctor(KOptCallArgs::None)"
  | .Some a0 => "ctor(KOptCallArgs::Some(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KOptCallArgs := ⟨__kayo_canon_KOptCallArgs⟩
instance : Repr KOptCallArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGrammarSym (x : KGrammarSym) : String :=
  match x with
  | .Lit a0 => "ctor(KGrammarSym::Lit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .TokCap a0 a1 => "ctor(KGrammarSym::TokCap(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TokVariant a0 a1 a2 => "ctor(KGrammarSym::TokVariant(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .NonTerm a0 => "ctor(KGrammarSym::NonTerm(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .TypedOne a0 a1 => "ctor(KGrammarSym::TypedOne(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TypedOpt a0 a1 => "ctor(KGrammarSym::TypedOpt(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TypedMany0 a0 a1 => "ctor(KGrammarSym::TypedMany0(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TypedMany1 a0 a1 => "ctor(KGrammarSym::TypedMany1(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .TypedSep0 a0 a1 a2 => "ctor(KGrammarSym::TypedSep0(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .TypedSep1 a0 a1 a2 => "ctor(KGrammarSym::TypedSep1(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .TypedSep0Trailing a0 a1 a2 => "ctor(KGrammarSym::TypedSep0Trailing(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .TypedSep1Trailing a0 a1 a2 => "ctor(KGrammarSym::TypedSep1Trailing(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .TypedCall a0 a1 a2 => "ctor(KGrammarSym::TypedCall(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .ByteRead a0 a1 a2 a3 => "ctor(KGrammarSym::ByteRead(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon KGrammarSym := ⟨__kayo_canon_KGrammarSym⟩
instance : Repr KGrammarSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KQualCtor (x : KQualCtor) : String :=
  match x with
  | .Ctor a0 a1 => "ctor(KQualCtor::Ctor(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KQualCtor := ⟨__kayo_canon_KQualCtor⟩
instance : Repr KQualCtor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KPrecLevel (x : KPrecLevel) : String :=
  match x with
  | .Left a0 => "ctor(KPrecLevel::Left(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Right a0 => "ctor(KPrecLevel::Right(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NonAssoc a0 => "ctor(KPrecLevel::NonAssoc(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Default a0 => "ctor(KPrecLevel::Default(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KPrecLevel := ⟨__kayo_canon_KPrecLevel⟩
instance : Repr KPrecLevel where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGrammarIdentTail.build (x : KGrammarIdentTail) : KayoCanon.Builder :=
  match x with
  | .NonTermBlock a0 a1 => kayoChunk "ctor(KGrammarIdentTail::NonTermBlock(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KGrammarIdentTail_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .NonTermBlockSelf a0 => kayoChunk "ctor(KGrammarIdentTail::NonTermBlockSelf(" ++ (kayoChunk "list([" ++ __kayo_canon_KGrammarIdentTail_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .ParamNonTermBlock a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::ParamNonTermBlock(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KGrammarIdentTail_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .TokCapRule a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::TokCapRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .TokVariantRule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TokVariantRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TypedOneRule a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::TypedOneRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .TypedOptRule a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::TypedOptRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .TypedMany0Rule a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::TypedMany0Rule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .TypedMany1Rule a0 a1 a2 => kayoChunk "ctor(KGrammarIdentTail::TypedMany1Rule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .TypedSep0Rule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TypedSep0Rule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TypedSep1Rule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TypedSep1Rule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TypedSep0TrailingRule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TypedSep0TrailingRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TypedSep1TrailingRule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TypedSep1TrailingRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TypedCallRule a0 a1 a2 a3 => kayoChunk "ctor(KGrammarIdentTail::TypedCallRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .ByteReadRule a0 a1 a2 a3 a4 => kayoChunk "ctor(KGrammarIdentTail::ByteReadRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a4) ++ kayoChunk "))"
  | .NonTermRule a0 a1 => kayoChunk "ctor(KGrammarIdentTail::NonTermRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KGrammarItemDecl.build (x : KGrammarItemDecl) : KayoCanon.Builder :=
  match x with
  | .InlineToken a0 a1 a2 a3 => kayoChunk "ctor(KGrammarItemDecl::InlineToken(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .Precedence a0 => kayoChunk "ctor(KGrammarItemDecl::Precedence(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Format a0 => kayoChunk "ctor(KGrammarItemDecl::Format(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .RuleEmpty a0 => kayoChunk "ctor(KGrammarItemDecl::RuleEmpty(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .RuleLead a0 a1 a2 => kayoChunk "ctor(KGrammarItemDecl::RuleLead(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .IdentRule a0 a1 => kayoChunk "ctor(KGrammarItemDecl::IdentRule(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KGrammarIdentTail.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KGrammarIdentTail_nested0.build (x : (List KGrammarItemDecl)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KGrammarItemDecl.build a)) xs.isEmpty (__kayo_canon_KGrammarIdentTail_nested0.build xs)
termination_by structural x
end
def __kayo_canon_KGrammarIdentTail (x : KGrammarIdentTail) : String := (__kayo_canon_KGrammarIdentTail.build x).render
instance : KayoCanon KGrammarIdentTail := ⟨__kayo_canon_KGrammarIdentTail⟩
instance : Repr KGrammarIdentTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGrammarItemDecl (x : KGrammarItemDecl) : String := (__kayo_canon_KGrammarItemDecl.build x).render
instance : KayoCanon KGrammarItemDecl := ⟨__kayo_canon_KGrammarItemDecl⟩
instance : Repr KGrammarItemDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KHookItem (x : KHookItem) : String :=
  match x with
  | .FnSig a0 a1 a2 a3 => "ctor(KHookItem::FnSig(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .Law a0 => "ctor(KHookItem::Law(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KHookItem := ⟨__kayo_canon_KHookItem⟩
instance : Repr KHookItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMappingArm (x : KMappingArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KMappingArm::Arm(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KMappingArm := ⟨__kayo_canon_KMappingArm⟩
instance : Repr KMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashRef (x : KCrashRef) : String :=
  match x with
  | .Ref a0 a1 => "ctor(KCrashRef::Ref(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KCrashRef := ⟨__kayo_canon_KCrashRef⟩
instance : Repr KCrashRef where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashRefs (x : KCrashRefs) : String :=
  match x with
  | .One a0 => "ctor(KCrashRefs::One(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Set a0 => "ctor(KCrashRefs::Set(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KCrashRefs := ⟨__kayo_canon_KCrashRefs⟩
instance : Repr KCrashRefs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashField (x : KCrashField) : String :=
  match x with
  | .Persist a0 => "ctor(KCrashField::Persist(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Faults a0 => "ctor(KCrashField::Faults(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Barrier a0 => "ctor(KCrashField::Barrier(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Reboot a0 => "ctor(KCrashField::Reboot(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KCrashField := ⟨__kayo_canon_KCrashField⟩
instance : Repr KCrashField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KCrashFields.build (x : KCrashFields) : KayoCanon.Builder :=
  match x with
  | .Nil => kayoChunk "ctor(KCrashFields::Nil)"
  | .Single a0 => kayoChunk "ctor(KCrashFields::Single(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(KCrashFields::Cons(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KCrashFields.build a1) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KCrashFields (x : KCrashFields) : String := (__kayo_canon_KCrashFields.build x).render
instance : KayoCanon KCrashFields := ⟨__kayo_canon_KCrashFields⟩
instance : Repr KCrashFields where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRefineField (x : KRefineField) : String :=
  match x with
  | .Map a0 => "ctor(KRefineField::Map(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Observes a0 => "ctor(KRefineField::Observes(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .AllowUndef a0 => "ctor(KRefineField::AllowUndef(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Crash a0 => "ctor(KRefineField::Crash(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon KRefineField := ⟨__kayo_canon_KRefineField⟩
instance : Repr KRefineField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KTopItem.build (x : KTopItem) : KayoCanon.Builder :=
  match x with
  | .Import a0 a1 => kayoChunk "ctor(KTopItem::Import(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Const a0 a1 a2 => kayoChunk "ctor(KTopItem::Const(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Struct a0 a1 a2 => kayoChunk "ctor(KTopItem::Struct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .LinearStruct a0 a1 a2 => kayoChunk "ctor(KTopItem::LinearStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .AffineStruct a0 a1 a2 => kayoChunk "ctor(KTopItem::AffineStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Enum a0 a1 a2 => kayoChunk "ctor(KTopItem::Enum(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Fn a0 => kayoChunk "ctor(KTopItem::Fn(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .TapesGroup a0 a1 => kayoChunk "ctor(KTopItem::TapesGroup(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Machine a0 => kayoChunk "ctor(KTopItem::Machine(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Effect a0 a1 a2 => kayoChunk "ctor(KTopItem::Effect(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Law a0 => kayoChunk "ctor(KTopItem::Law(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Mapping a0 a1 a2 a3 => kayoChunk "ctor(KTopItem::Mapping(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .TokensGroup a0 a1 => kayoChunk "ctor(KTopItem::TokensGroup(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Grammar a0 a1 a2 a3 => kayoChunk "ctor(KTopItem::Grammar(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .Query a0 a1 a2 a3 => kayoChunk "ctor(KTopItem::Query(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
  | .Pub a0 => kayoChunk "ctor(KTopItem::Pub(" ++ (__kayo_canon_KTopItem.build a0) ++ kayoChunk "))"
  | .ImportPkg a0 a1 a2 => kayoChunk "ctor(KTopItem::ImportPkg(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .UseLawGroup a0 a1 => kayoChunk "ctor(KTopItem::UseLawGroup(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Abi a0 a1 a2 => kayoChunk "ctor(KTopItem::Abi(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Refinement a0 a1 a2 a3 a4 a5 => kayoChunk "ctor(KTopItem::Refinement(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a4) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a5) ++ kayoChunk "))"
  | .LawGroup a0 a1 a2 => kayoChunk "ctor(KTopItem::LawGroup(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
  | .Relation a0 a1 a2 => kayoChunk "ctor(KTopItem::Relation(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KTopItem (x : KTopItem) : String := (__kayo_canon_KTopItem.build x).render
instance : KayoCanon KTopItem := ⟨__kayo_canon_KTopItem⟩
instance : Repr KTopItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KProgram (x : KProgram) : String :=
  match x with
  | .Program a0 a1 => "ctor(KProgram::Program(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon KProgram := ⟨__kayo_canon_KProgram⟩
instance : Repr KProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
