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
  | .Lit a0 a1 => "ctor(KBitField::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 a1 => "ctor(KBitField::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Var a0 a1 => "ctor(KBitField::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KBitField := ⟨__kayo_canon_KBitField⟩
instance : Repr KBitField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KFieldPat (x : KFieldPat) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldPat::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Field a0 a1 => "ctor(KFieldPat::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldPatList (x : KFieldPatList) : String :=
  match x with
  | .Nil => "ctor(KFieldPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Rest => "ctor(KFieldPatList::Rest" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldPat a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElem (x : KListPatElem) : String :=
  match x with
  | .Elem a0 => "ctor(KListPatElem::Elem(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .RestWild => "ctor(KListPatElem::RestWild" ++ String.intercalate ", " [] ++ ")"
  | .RestBind a0 => "ctor(KListPatElem::RestBind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListPatElemList (x : KListPatElemList) : String :=
  match x with
  | .Nil => "ctor(KListPatElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListPatElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListPatElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListPatElem a0), (__kayo_canon_KListPatElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPat (x : KPat) : String :=
  match x with
  | .Wild => "ctor(KPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Var a0 => "ctor(KPat::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntLit a0 => "ctor(KPat::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .DecLit a0 => "ctor(KPat::DecLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .HexLit a0 => "ctor(KPat::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatLit a0 => "ctor(KPat::FloatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NegDecLit a0 => "ctor(KPat::NegDecLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NegHexLit a0 => "ctor(KPat::NegHexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NegFloatLit a0 => "ctor(KPat::NegFloatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KPat::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KPat::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KPat::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unit => "ctor(KPat::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Tuple a0 a1 => "ctor(KPat::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
  | .List a0 => "ctor(KPat::List(" ++ String.intercalate ", " [(__kayo_canon_KListPatElemList a0)] ++ "))"
  | .CtorTuple a0 a1 a2 => "ctor(KPat::CtorTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KPatList a2)] ++ "))"
  | .CtorStruct a0 a1 a2 => "ctor(KPat::CtorStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldPatList a2)] ++ "))"
  | .CtorUnit a0 a1 => "ctor(KPat::CtorUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KPat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldPatList a1)] ++ "))"
  | .AnonStruct a0 => "ctor(KPat::AnonStruct(" ++ String.intercalate ", " [(__kayo_canon_KFieldPatList a0)] ++ "))"
  | .Bits a0 => "ctor(KPat::Bits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .At a0 a1 => "ctor(KPat::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KPat a1)] ++ "))"
  | .Or a0 a1 => "ctor(KPat::Or(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPat a1)] ++ "))"
termination_by structural x
def __kayo_canon_KPatList (x : KPatList) : String :=
  match x with
  | .Nil => "ctor(KPatList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KPatList::Single(" ++ String.intercalate ", " [(__kayo_canon_KPat a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KPatList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KPat a0), (__kayo_canon_KPatList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldPat := ⟨__kayo_canon_KFieldPat⟩
instance : Repr KFieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldPatList := ⟨__kayo_canon_KFieldPatList⟩
instance : Repr KFieldPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElem := ⟨__kayo_canon_KListPatElem⟩
instance : Repr KListPatElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListPatElemList := ⟨__kayo_canon_KListPatElemList⟩
instance : Repr KListPatElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPat := ⟨__kayo_canon_KPat⟩
instance : Repr KPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KPatList := ⟨__kayo_canon_KPatList⟩
instance : Repr KPatList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KIdList (x : KIdList) : String :=
  match x with
  | .Nil => "ctor(KIdList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KIdList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KIdList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KIdList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KIdList := ⟨__kayo_canon_KIdList⟩
instance : Repr KIdList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KType (x : KType) : String :=
  match x with
  | .Unit => "ctor(KType::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Bool => "ctor(KType::Bool" ++ String.intercalate ", " [] ++ ")"
  | .U8 => "ctor(KType::U8" ++ String.intercalate ", " [] ++ ")"
  | .U16 => "ctor(KType::U16" ++ String.intercalate ", " [] ++ ")"
  | .U32 => "ctor(KType::U32" ++ String.intercalate ", " [] ++ ")"
  | .U64 => "ctor(KType::U64" ++ String.intercalate ", " [] ++ ")"
  | .I64 => "ctor(KType::I64" ++ String.intercalate ", " [] ++ ")"
  | .U256 => "ctor(KType::U256" ++ String.intercalate ", " [] ++ ")"
  | .F32 => "ctor(KType::F32" ++ String.intercalate ", " [] ++ ")"
  | .F64 => "ctor(KType::F64" ++ String.intercalate ", " [] ++ ")"
  | .Int => "ctor(KType::Int" ++ String.intercalate ", " [] ++ ")"
  | .Str => "ctor(KType::Str" ++ String.intercalate ", " [] ++ ")"
  | .Bytes => "ctor(KType::Bytes" ++ String.intercalate ", " [] ++ ")"
  | .Named a0 => "ctor(KType::Named(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .LiteralRange a0 a1 => "ctor(KType::LiteralRange(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Any => "ctor(KType::Any" ++ String.intercalate ", " [] ++ ")"
  | .Conflict => "ctor(KType::Conflict" ++ String.intercalate ", " [] ++ ")"
  | .MachineStep a0 => "ctor(KType::MachineStep(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .MachineTapes a0 => "ctor(KType::MachineTapes(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .MachineStates a0 a1 => "ctor(KType::MachineStates(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Generic a0 a1 => "ctor(KType::Generic(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTypeList a1)] ++ "))"
  | .Tuple a0 a1 => "ctor(KType::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
  | .NatLit a0 => "ctor(KType::NatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NatAdd a0 a1 => "ctor(KType::NatAdd(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KType a1)] ++ "))"
  | .NatSub a0 a1 => "ctor(KType::NatSub(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KType a1)] ++ "))"
  | .NatMul a0 a1 => "ctor(KType::NatMul(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KType a1)] ++ "))"
termination_by structural x
def __kayo_canon_KTypeList (x : KTypeList) : String :=
  match x with
  | .Nil => "ctor(KTypeList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTypeList::Single(" ++ String.intercalate ", " [(__kayo_canon_KType a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTypeList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KType := ⟨__kayo_canon_KType⟩
instance : Repr KType where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KTypeList := ⟨__kayo_canon_KTypeList⟩
instance : Repr KTypeList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KEffectBind (x : KEffectBind) : String :=
  match x with
  | .Bind a0 a1 => "ctor(KEffectBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KEffectBind := ⟨__kayo_canon_KEffectBind⟩
instance : Repr KEffectBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KEffectBinds (x : KEffectBinds) : String :=
  match x with
  | .One a0 => "ctor(KEffectBinds::One(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Many a0 => "ctor(KEffectBinds::Many(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KEffectBinds := ⟨__kayo_canon_KEffectBinds⟩
instance : Repr KEffectBinds where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KStatePat (x : KStatePat) : String :=
  match x with
  | .Unit a0 => "ctor(KStatePat::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStatePat::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStatePat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KStatePat := ⟨__kayo_canon_KStatePat⟩
instance : Repr KStatePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KBlock (x : KBlock) : String :=
  match x with
  | .Empty => "ctor(KBlock::Empty" ++ String.intercalate ", " [] ++ ")"
  | .Tail a0 => "ctor(KBlock::Tail(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .ExprSeq a0 a1 => "ctor(KBlock::ExprSeq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KBlock a1)] ++ "))"
  | .StmtSeq a0 a1 => "ctor(KBlock::StmtSeq(" ++ String.intercalate ", " [(__kayo_canon_KStmt a0), (__kayo_canon_KBlock a1)] ++ "))"
termination_by structural x
def __kayo_canon_KCondExpr (x : KCondExpr) : String :=
  match x with
  | .Wrap a0 => "ctor(KCondExpr::Wrap(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KExpr (x : KExpr) : String :=
  match x with
  | .Unconstrained a0 => "ctor(KExpr::Unconstrained(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unit => "ctor(KExpr::Unit" ++ String.intercalate ", " [] ++ ")"
  | .IntLit a0 => "ctor(KExpr::IntLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FixedLit a0 a1 => "ctor(KExpr::FixedLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 => "ctor(KExpr::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .FloatLit a0 => "ctor(KExpr::FloatLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .BoolTrue => "ctor(KExpr::BoolTrue" ++ String.intercalate ", " [] ++ ")"
  | .BoolFalse => "ctor(KExpr::BoolFalse" ++ String.intercalate ", " [] ++ ")"
  | .StrLit a0 => "ctor(KExpr::StrLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(KExpr::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Block a0 => "ctor(KExpr::Block(" ++ String.intercalate ", " [(__kayo_canon_KBlock a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KExpr::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a1) ++ "])" )] ++ "))"
  | .List a0 => "ctor(KExpr::List(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested1 a0) ++ "])" )] ++ "))"
  | .StructLit a0 a1 => "ctor(KExpr::StructLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a1) ++ "])" )] ++ "))"
  | .Call a0 a1 => "ctor(KExpr::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a1) ++ "])" )] ++ "))"
  | .QualPath a0 a1 => "ctor(KExpr::QualPath(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .QualCall a0 a1 a2 => "ctor(KExpr::QualCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a2) ++ "])" )] ++ "))"
  | .QualStruct a0 a1 a2 => "ctor(KExpr::QualStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a2) ++ "])" )] ++ "))"
  | .MachineInit a0 a1 => "ctor(KExpr::MachineInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a1) ++ "])" )] ++ "))"
  | .MachineRun a0 a1 => "ctor(KExpr::MachineRun(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a1) ++ "])" )] ++ "))"
  | .Turbofish a0 a1 a2 => "ctor(KExpr::Turbofish(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KTurbofishTail a2)] ++ "))"
  | .Inst a0 a1 => "ctor(KExpr::Inst(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Field a0 a1 => "ctor(KExpr::Field(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Index a0 a1 => "ctor(KExpr::Index(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .MethodCall a0 a1 a2 => "ctor(KExpr::MethodCall(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a2) ++ "])" )] ++ "))"
  | .Try a0 => "ctor(KExpr::Try(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Handle a0 a1 => "ctor(KExpr::Handle(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested3 a1) ++ "])" )] ++ "))"
  | .HandleEffect a0 a1 => "ctor(KExpr::HandleEffect(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .IsPat a0 a1 => "ctor(KExpr::IsPat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Neg a0 => "ctor(KExpr::Neg(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Not a0 => "ctor(KExpr::Not(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Mul a0 a1 => "ctor(KExpr::Mul(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Div a0 a1 => "ctor(KExpr::Div(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Rem a0 a1 => "ctor(KExpr::Rem(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Add a0 a1 => "ctor(KExpr::Add(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Sub a0 a1 => "ctor(KExpr::Sub(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Concat a0 a1 => "ctor(KExpr::Concat(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shl a0 a1 => "ctor(KExpr::Shl(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Shr a0 a1 => "ctor(KExpr::Shr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitAnd a0 a1 => "ctor(KExpr::BitAnd(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitXor a0 a1 => "ctor(KExpr::BitXor(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .BitOr a0 a1 => "ctor(KExpr::BitOr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Eq a0 a1 => "ctor(KExpr::Eq(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ne a0 a1 => "ctor(KExpr::Ne(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Lt a0 a1 => "ctor(KExpr::Lt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Le a0 a1 => "ctor(KExpr::Le(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Gt a0 a1 => "ctor(KExpr::Gt(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Ge a0 a1 => "ctor(KExpr::Ge(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .And a0 a1 => "ctor(KExpr::And(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Or a0 a1 => "ctor(KExpr::Or(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Implies a0 a1 => "ctor(KExpr::Implies(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Pipe a0 a1 => "ctor(KExpr::Pipe(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KExpr::If(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KBlock a1), (__kayo_canon_KBlock_nested4 a2)] ++ "))"
  | .Match a0 a1 => "ctor(KExpr::Match(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested5 a1) ++ "])" )] ++ "))"
  | .Lambda a0 a1 => "ctor(KExpr::Lambda(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Forall a0 a1 a2 => "ctor(KExpr::Forall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Exists a0 a1 a2 => "ctor(KExpr::Exists(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(KExpr::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2), (__kayo_canon_KExpr a3)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInit (x : KFieldInit) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldInit::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Init a0 a1 => "ctor(KFieldInit::Init(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Spread a0 => "ctor(KFieldInit::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArm (x : KHandleArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KHandleArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListElem (x : KListElem) : String :=
  match x with
  | .Expr a0 => "ctor(KListElem::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Spread a0 => "ctor(KListElem::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArm (x : KMatchArm) : String :=
  match x with
  | .Arm a0 a1 a2 => "ctor(KMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBlock_nested6 a1), (__kayo_canon_KExpr a2)] ++ "))"
termination_by structural x
def __kayo_canon_KStmt (x : KStmt) : String :=
  match x with
  | .Let a0 a1 a2 => "ctor(KStmt::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Requires a0 => "ctor(KStmt::Requires(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Emit a0 => "ctor(KStmt::Emit(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Discard a0 => "ctor(KStmt::Discard(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Expr a0 => "ctor(KStmt::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KTurbofishTail (x : KTurbofishTail) : String :=
  match x with
  | .Call a0 => "ctor(KTurbofishTail::Call(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a0) ++ "])" )] ++ "))"
  | .QualCall a0 a1 => "ctor(KTurbofishTail::QualCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested0 a1) ++ "])" )] ++ "))"
  | .QualPath a0 => "ctor(KTurbofishTail::QualPath(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .QualStruct a0 a1 => "ctor(KTurbofishTail::QualStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a1) ++ "])" )] ++ "))"
  | .StructLit a0 => "ctor(KTurbofishTail::StructLit(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a0) ++ "])" )] ++ "))"
  | .MachineInit a0 => "ctor(KTurbofishTail::MachineInit(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a0) ++ "])" )] ++ "))"
  | .MachineRun a0 => "ctor(KTurbofishTail::MachineRun(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KBlock_nested2 a0) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_KBlock_nested0 (x : (List KExpr)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KExpr a) :: __kayo_canon_KBlock_nested0 xs
termination_by structural x
def __kayo_canon_KBlock_nested1 (x : (List KListElem)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KListElem a) :: __kayo_canon_KBlock_nested1 xs
termination_by structural x
def __kayo_canon_KBlock_nested2 (x : (List KFieldInit)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KFieldInit a) :: __kayo_canon_KBlock_nested2 xs
termination_by structural x
def __kayo_canon_KBlock_nested3 (x : (List KHandleArm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KHandleArm a) :: __kayo_canon_KBlock_nested3 xs
termination_by structural x
def __kayo_canon_KBlock_nested4 (x : (Option KExpr)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KExpr a) ++ ")"
termination_by structural x
def __kayo_canon_KBlock_nested5 (x : (List KMatchArm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KMatchArm a) :: __kayo_canon_KBlock_nested5 xs
termination_by structural x
def __kayo_canon_KBlock_nested6 (x : (Option KBlock)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KBlock a) ++ ")"
termination_by structural x
end
instance : KayoCanon KBlock := ⟨__kayo_canon_KBlock⟩
instance : Repr KBlock where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KCondExpr := ⟨__kayo_canon_KCondExpr⟩
instance : Repr KCondExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KExpr := ⟨__kayo_canon_KExpr⟩
instance : Repr KExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInit := ⟨__kayo_canon_KFieldInit⟩
instance : Repr KFieldInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArm := ⟨__kayo_canon_KHandleArm⟩
instance : Repr KHandleArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElem := ⟨__kayo_canon_KListElem⟩
instance : Repr KListElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArm := ⟨__kayo_canon_KMatchArm⟩
instance : Repr KMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStmt := ⟨__kayo_canon_KStmt⟩
instance : Repr KStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KTurbofishTail := ⟨__kayo_canon_KTurbofishTail⟩
instance : Repr KTurbofishTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KParam (x : KParam) : String :=
  match x with
  | .Param a0 a1 => "ctor(KParam::Param(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KParam := ⟨__kayo_canon_KParam⟩
instance : Repr KParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KLawBody (x : KLawBody) : String :=
  match x with
  | .Expr a0 => "ctor(KLawBody::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ForallSlice a0 a1 a2 a3 => "ctor(KLawBody::ForallSlice(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ForallSliceInst a0 a1 a2 a3 a4 => "ctor(KLawBody::ForallSliceInst(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .ForallVals a0 a1 => "ctor(KLawBody::ForallVals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawBody := ⟨__kayo_canon_KLawBody⟩
instance : Repr KLawBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KUsingGroup (x : KUsingGroup) : String :=
  match x with
  | .Group a0 a1 => "ctor(KUsingGroup::Group(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Except a0 a1 a2 => "ctor(KUsingGroup::Except(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KUsingGroup := ⟨__kayo_canon_KUsingGroup⟩
instance : Repr KUsingGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KUsing (x : KUsing) : String :=
  match x with
  | .None => "ctor(KUsing::None" ++ String.intercalate ", " [] ++ ")"
  | .Groups a0 => "ctor(KUsing::Groups(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KUsing := ⟨__kayo_canon_KUsing⟩
instance : Repr KUsing where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KLawDecl (x : KLawDecl) : String :=
  match x with
  | .Law a0 a1 => "ctor(KLawDecl::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .LawUsing a0 a1 a2 => "ctor(KLawDecl::LawUsing(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Premise a0 a1 a2 => "ctor(KLawDecl::Premise(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KLawDecl := ⟨__kayo_canon_KLawDecl⟩
instance : Repr KLawDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KAbiItem (x : KAbiItem) : String :=
  match x with
  | .FnSig a0 a1 a2 => "ctor(KAbiItem::FnSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .RuleSig a0 a1 a2 => "ctor(KAbiItem::RuleSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Law a0 => "ctor(KAbiItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KAbiItem := ⟨__kayo_canon_KAbiItem⟩
instance : Repr KAbiItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGenericParam (x : KGenericParam) : String :=
  match x with
  | .Type a0 => "ctor(KGenericParam::Type(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bound a0 a1 => "ctor(KGenericParam::Bound(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .RefBound a0 a1 a2 => "ctor(KGenericParam::RefBound(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .ConstNat a0 => "ctor(KGenericParam::ConstNat(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ConstNatGe a0 a1 => "ctor(KGenericParam::ConstNatGe(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KGenericParam := ⟨__kayo_canon_KGenericParam⟩
instance : Repr KGenericParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptRuleParams (x : KOptRuleParams) : String :=
  match x with
  | .Params a0 => "ctor(KOptRuleParams::Params(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptRuleParams := ⟨__kayo_canon_KOptRuleParams⟩
instance : Repr KOptRuleParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeDiff (x : KTapeDiff) : String :=
  match x with
  | .Read a0 a1 => "ctor(KTapeDiff::Read(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Write a0 a1 a2 => "ctor(KTapeDiff::Write(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTapeDiff := ⟨__kayo_canon_KTapeDiff⟩
instance : Repr KTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleSecondBrace (x : KRuleSecondBrace) : String :=
  match x with
  | .None => "ctor(KRuleSecondBrace::None" ++ String.intercalate ", " [] ++ ")"
  | .Diffs a0 => "ctor(KRuleSecondBrace::Diffs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KRuleSecondBrace := ⟨__kayo_canon_KRuleSecondBrace⟩
instance : Repr KRuleSecondBrace where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KStateExpr (x : KStateExpr) : String :=
  match x with
  | .Unit a0 => "ctor(KStateExpr::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStateExpr::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStateExpr::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KStateExpr::If(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1), (__kayo_canon_KStateExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(KStateExpr::Match(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KStateExpr_nested0 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArm (x : KStateMatchArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KStateMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateExpr_nested0 (x : (List KStateMatchArm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KStateMatchArm a) :: __kayo_canon_KStateExpr_nested0 xs
termination_by structural x
end
instance : KayoCanon KStateExpr := ⟨__kayo_canon_KStateExpr⟩
instance : Repr KStateExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArm := ⟨__kayo_canon_KStateMatchArm⟩
instance : Repr KStateMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeOrInit (x : KTapeOrInit) : String :=
  match x with
  | .ReadOrInit a0 a1 => "ctor(KTapeOrInit::ReadOrInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .ReadWild a0 => "ctor(KTapeOrInit::ReadWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .WriteExpr a0 a1 a2 => "ctor(KTapeOrInit::WriteExpr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .WriteWild a0 a1 => "ctor(KTapeOrInit::WriteWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KTapeOrInit := ⟨__kayo_canon_KTapeOrInit⟩
instance : Repr KTapeOrInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleBody (x : KRuleBody) : String :=
  match x with
  | .Plain a0 => "ctor(KRuleBody::Plain(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TransTuple a0 a1 a2 a3 => "ctor(KRuleBody::TransTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransIf a0 a1 a2 a3 a4 => "ctor(KRuleBody::TransIf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .TransMatch a0 a1 a2 a3 => "ctor(KRuleBody::TransMatch(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransBrace a0 a1 a2 a3 => "ctor(KRuleBody::TransBrace(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KRuleBody := ⟨__kayo_canon_KRuleBody⟩
instance : Repr KRuleBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRuleDecl (x : KRuleDecl) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KRuleDecl := ⟨__kayo_canon_KRuleDecl⟩
instance : Repr KRuleDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFieldDecl (x : KFieldDecl) : String :=
  match x with
  | .Field a0 a1 => "ctor(KFieldDecl::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFieldDecl := ⟨__kayo_canon_KFieldDecl⟩
instance : Repr KFieldDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KAttr (x : KAttr) : String :=
  match x with
  | .Flag a0 => "ctor(KAttr::Flag(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Arg a0 a1 => "ctor(KAttr::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Decreases a0 => "ctor(KAttr::Decreases(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Stuck a0 a1 a2 a3 a4 => "ctor(KAttr::Stuck(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KAttr := ⟨__kayo_canon_KAttr⟩
instance : Repr KAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTapeDecl (x : KTapeDecl) : String :=
  match x with
  | .Rw a0 a1 => "ctor(KTapeDecl::Rw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Ro a0 a1 => "ctor(KTapeDecl::Ro(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Spread a0 => "ctor(KTapeDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KTapeDecl := ⟨__kayo_canon_KTapeDecl⟩
instance : Repr KTapeDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KVariantDecl (x : KVariantDecl) : String :=
  match x with
  | .Unit a0 => "ctor(KVariantDecl::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KVariantDecl::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KVariantDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermUnit a0 => "ctor(KVariantDecl::TermUnit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TermTuple a0 a1 => "ctor(KVariantDecl::TermTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TermStruct a0 a1 => "ctor(KVariantDecl::TermStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KVariantDecl := ⟨__kayo_canon_KVariantDecl⟩
instance : Repr KVariantDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineItem (x : KMachineItem) : String :=
  match x with
  | .Tapes a0 => "ctor(KMachineItem::Tapes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .States a0 => "ctor(KMachineItem::States(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Rule a0 => "ctor(KMachineItem::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KMachineItem := ⟨__kayo_canon_KMachineItem⟩
instance : Repr KMachineItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGenericParamList (x : KGenericParamList) : String :=
  match x with
  | .Single a0 => "ctor(KGenericParamList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KGenericParamList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KGenericParamList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KGenericParamList := ⟨__kayo_canon_KGenericParamList⟩
instance : Repr KGenericParamList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineSig (x : KMachineSig) : String :=
  match x with
  | .Generic a0 => "ctor(KMachineSig::Generic(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .GenericAbi a0 a1 => "ctor(KMachineSig::GenericAbi(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Abi a0 => "ctor(KMachineSig::Abi(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KMachineSig := ⟨__kayo_canon_KMachineSig⟩
instance : Repr KMachineSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMachineDecl (x : KMachineDecl) : String :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => "ctor(KMachineDecl::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .Typed a0 a1 a2 a3 a4 a5 => "ctor(KMachineDecl::Typed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5)] ++ "))"
instance : KayoCanon KMachineDecl := ⟨__kayo_canon_KMachineDecl⟩
instance : Repr KMachineDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTokenDecl (x : KTokenDecl) : String :=
  match x with
  | .Spread a0 => "ctor(KTokenDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Token a0 a1 a2 a3 => "ctor(KTokenDecl::Token(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KTokenDecl := ⟨__kayo_canon_KTokenDecl⟩
instance : Repr KTokenDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KMappingArm (x : KMappingArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KMappingArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KMappingArm := ⟨__kayo_canon_KMappingArm⟩
instance : Repr KMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGenericParams (x : KGenericParams) : String :=
  match x with
  | .None => "ctor(KGenericParams::None" ++ String.intercalate ", " [] ++ ")"
  | .Some a0 => "ctor(KGenericParams::Some(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KGenericParams := ⟨__kayo_canon_KGenericParams⟩
instance : Repr KGenericParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KHookBind (x : KHookBind) : String :=
  match x with
  | .Bind a0 a1 a2 a3 => "ctor(KHookBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KHookBind := ⟨__kayo_canon_KHookBind⟩
instance : Repr KHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptWith (x : KOptWith) : String :=
  match x with
  | .With a0 => "ctor(KOptWith::With(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptWith := ⟨__kayo_canon_KOptWith⟩
instance : Repr KOptWith where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KTestDecl (x : KTestDecl) : String :=
  match x with
  | .Test a0 a1 a2 => "ctor(KTestDecl::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTestDecl := ⟨__kayo_canon_KTestDecl⟩
instance : Repr KTestDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFnDecl (x : KFnDecl) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::PartialFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .TransparentFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::TransparentFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .TransparentPartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::TransparentPartialFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
instance : KayoCanon KFnDecl := ⟨__kayo_canon_KFnDecl⟩
instance : Repr KFnDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFormatTarget (x : KFormatTarget) : String :=
  match x with
  | .NonTerm a0 => "ctor(KFormatTarget::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Ctor a0 a1 => "ctor(KFormatTarget::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .CtorField a0 a1 a2 => "ctor(KFormatTarget::CtorField(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KFormatTarget := ⟨__kayo_canon_KFormatTarget⟩
instance : Repr KFormatTarget where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KFormatArgs (x : KFormatArgs) : String :=
  match x with
  | .Lits a0 => "ctor(KFormatArgs::Lits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Inside a0 a1 => "ctor(KFormatArgs::Inside(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Targets a0 => "ctor(KFormatArgs::Targets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .OptTargets a0 a1 => "ctor(KFormatArgs::OptTargets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFormatArgs := ⟨__kayo_canon_KFormatArgs⟩
instance : Repr KFormatArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KFormatDir (x : KFormatDir) : String :=
  match x with
  | .Scoped a0 a1 => "ctor(KFormatDir::Scoped(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KFormatDir_nested0 a1) ++ "])" )] ++ "))"
  | .Rule a0 a1 => "ctor(KFormatDir::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFormatDir_nested0 (x : (List KFormatDir)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KFormatDir a) :: __kayo_canon_KFormatDir_nested0 xs
termination_by structural x
end
instance : KayoCanon KFormatDir := ⟨__kayo_canon_KFormatDir⟩
instance : Repr KFormatDir where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGrammarRhs (x : KGrammarRhs) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(KGrammarRhs::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(KGrammarRhs::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .BracketVar a0 => "ctor(KGrammarRhs::BracketVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Guarded a0 a1 => "ctor(KGrammarRhs::Guarded(" ++ String.intercalate ", " [(__kayo_canon_KGrammarRhs a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KGrammarRhs := ⟨__kayo_canon_KGrammarRhs⟩
instance : Repr KGrammarRhs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KOptCallArgs (x : KOptCallArgs) : String :=
  match x with
  | .None => "ctor(KOptCallArgs::None" ++ String.intercalate ", " [] ++ ")"
  | .Some a0 => "ctor(KOptCallArgs::Some(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptCallArgs := ⟨__kayo_canon_KOptCallArgs⟩
instance : Repr KOptCallArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KGrammarSym (x : KGrammarSym) : String :=
  match x with
  | .Lit a0 => "ctor(KGrammarSym::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TokCap a0 a1 => "ctor(KGrammarSym::TokCap(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TokVariant a0 a1 a2 => "ctor(KGrammarSym::TokVariant(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .NonTerm a0 => "ctor(KGrammarSym::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TypedOne a0 a1 => "ctor(KGrammarSym::TypedOne(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedOpt a0 a1 => "ctor(KGrammarSym::TypedOpt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany0 a0 a1 => "ctor(KGrammarSym::TypedMany0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedMany1 a0 a1 => "ctor(KGrammarSym::TypedMany1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .TypedSep0 a0 a1 a2 => "ctor(KGrammarSym::TypedSep0(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep1 a0 a1 a2 => "ctor(KGrammarSym::TypedSep1(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep0Trailing a0 a1 a2 => "ctor(KGrammarSym::TypedSep0Trailing(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep1Trailing a0 a1 a2 => "ctor(KGrammarSym::TypedSep1Trailing(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedCall a0 a1 a2 => "ctor(KGrammarSym::TypedCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .ByteRead a0 a1 a2 a3 => "ctor(KGrammarSym::ByteRead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KGrammarSym := ⟨__kayo_canon_KGrammarSym⟩
instance : Repr KGrammarSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KQualCtor (x : KQualCtor) : String :=
  match x with
  | .Ctor a0 a1 => "ctor(KQualCtor::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KQualCtor := ⟨__kayo_canon_KQualCtor⟩
instance : Repr KQualCtor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KPrecLevel (x : KPrecLevel) : String :=
  match x with
  | .Left a0 => "ctor(KPrecLevel::Left(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Right a0 => "ctor(KPrecLevel::Right(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NonAssoc a0 => "ctor(KPrecLevel::NonAssoc(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Default a0 => "ctor(KPrecLevel::Default(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KPrecLevel := ⟨__kayo_canon_KPrecLevel⟩
instance : Repr KPrecLevel where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KGrammarIdentTail (x : KGrammarIdentTail) : String :=
  match x with
  | .NonTermBlock a0 a1 => "ctor(KGrammarIdentTail::NonTermBlock(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a1) ++ "])" )] ++ "))"
  | .NonTermBlockSelf a0 => "ctor(KGrammarIdentTail::NonTermBlockSelf(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a0) ++ "])" )] ++ "))"
  | .ParamNonTermBlock a0 a1 a2 => "ctor(KGrammarIdentTail::ParamNonTermBlock(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KGrammarIdentTail_nested0 a2) ++ "])" )] ++ "))"
  | .TokCapRule a0 a1 a2 => "ctor(KGrammarIdentTail::TokCapRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TokVariantRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TokVariantRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedOneRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOneRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedOptRule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedOptRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany0Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedMany1Rule a0 a1 a2 => "ctor(KGrammarIdentTail::TypedMany1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .TypedSep0Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep0Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedSep1Rule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep1Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedSep0TrailingRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep0TrailingRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedSep1TrailingRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedSep1TrailingRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TypedCallRule a0 a1 a2 a3 => "ctor(KGrammarIdentTail::TypedCallRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ByteReadRule a0 a1 a2 a3 a4 => "ctor(KGrammarIdentTail::ByteReadRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .NonTermRule a0 a1 => "ctor(KGrammarIdentTail::NonTermRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarItemDecl (x : KGrammarItemDecl) : String :=
  match x with
  | .InlineToken a0 a1 a2 a3 => "ctor(KGrammarItemDecl::InlineToken(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Precedence a0 => "ctor(KGrammarItemDecl::Precedence(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Format a0 => "ctor(KGrammarItemDecl::Format(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleEmpty a0 => "ctor(KGrammarItemDecl::RuleEmpty(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RuleLead a0 a1 a2 => "ctor(KGrammarItemDecl::RuleLead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .IdentRule a0 a1 => "ctor(KGrammarItemDecl::IdentRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KGrammarIdentTail a1)] ++ "))"
termination_by structural x
def __kayo_canon_KGrammarIdentTail_nested0 (x : (List KGrammarItemDecl)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KGrammarItemDecl a) :: __kayo_canon_KGrammarIdentTail_nested0 xs
termination_by structural x
end
instance : KayoCanon KGrammarIdentTail := ⟨__kayo_canon_KGrammarIdentTail⟩
instance : Repr KGrammarIdentTail where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KGrammarItemDecl := ⟨__kayo_canon_KGrammarItemDecl⟩
instance : Repr KGrammarItemDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KHookItem (x : KHookItem) : String :=
  match x with
  | .FnSig a0 a1 a2 a3 => "ctor(KHookItem::FnSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Law a0 => "ctor(KHookItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KHookItem := ⟨__kayo_canon_KHookItem⟩
instance : Repr KHookItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashRef (x : KCrashRef) : String :=
  match x with
  | .Ref a0 a1 => "ctor(KCrashRef::Ref(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KCrashRef := ⟨__kayo_canon_KCrashRef⟩
instance : Repr KCrashRef where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashRefs (x : KCrashRefs) : String :=
  match x with
  | .One a0 => "ctor(KCrashRefs::One(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Set a0 => "ctor(KCrashRefs::Set(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KCrashRefs := ⟨__kayo_canon_KCrashRefs⟩
instance : Repr KCrashRefs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashField (x : KCrashField) : String :=
  match x with
  | .Persist a0 => "ctor(KCrashField::Persist(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Faults a0 => "ctor(KCrashField::Faults(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Barrier a0 => "ctor(KCrashField::Barrier(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Reboot a0 => "ctor(KCrashField::Reboot(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KCrashField := ⟨__kayo_canon_KCrashField⟩
instance : Repr KCrashField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KCrashFields (x : KCrashFields) : String :=
  match x with
  | .Nil => "ctor(KCrashFields::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KCrashFields::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KCrashFields::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KCrashFields a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KCrashFields := ⟨__kayo_canon_KCrashFields⟩
instance : Repr KCrashFields where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KRefineField (x : KRefineField) : String :=
  match x with
  | .Map a0 => "ctor(KRefineField::Map(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Observes a0 => "ctor(KRefineField::Observes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .AllowUndef a0 => "ctor(KRefineField::AllowUndef(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Crash a0 => "ctor(KRefineField::Crash(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KRefineField := ⟨__kayo_canon_KRefineField⟩
instance : Repr KRefineField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KTopItem (x : KTopItem) : String :=
  match x with
  | .Import a0 a1 => "ctor(KTopItem::Import(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Const a0 a1 a2 => "ctor(KTopItem::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Struct a0 a1 a2 => "ctor(KTopItem::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .LinearStruct a0 a1 a2 => "ctor(KTopItem::LinearStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .AffineStruct a0 a1 a2 => "ctor(KTopItem::AffineStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(KTopItem::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Fn a0 => "ctor(KTopItem::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TapesGroup a0 a1 => "ctor(KTopItem::TapesGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Machine a0 => "ctor(KTopItem::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Effect a0 a1 => "ctor(KTopItem::Effect(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Law a0 => "ctor(KTopItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Mapping a0 a1 a2 a3 => "ctor(KTopItem::Mapping(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TokensGroup a0 a1 => "ctor(KTopItem::TokensGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Grammar a0 a1 a2 a3 => "ctor(KTopItem::Grammar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Query a0 a1 a2 a3 => "ctor(KTopItem::Query(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Pub a0 => "ctor(KTopItem::Pub(" ++ String.intercalate ", " [(__kayo_canon_KTopItem a0)] ++ "))"
  | .ImportPkg a0 a1 a2 => "ctor(KTopItem::ImportPkg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UseLawGroup a0 a1 => "ctor(KTopItem::UseLawGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Abi a0 a1 a2 => "ctor(KTopItem::Abi(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Refinement a0 a1 a2 a3 a4 a5 => "ctor(KTopItem::Refinement(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5)] ++ "))"
  | .LawGroup a0 a1 a2 => "ctor(KTopItem::LawGroup(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Relation a0 a1 a2 => "ctor(KTopItem::Relation(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTopItem := ⟨__kayo_canon_KTopItem⟩
instance : Repr KTopItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KProgram (x : KProgram) : String :=
  match x with
  | .Program a0 a1 => "ctor(KProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KProgram := ⟨__kayo_canon_KProgram⟩
instance : Repr KProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
