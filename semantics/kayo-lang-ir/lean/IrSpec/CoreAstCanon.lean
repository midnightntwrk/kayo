module
public import IrSpec.CoreAstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec
def __kayo_canon_Signed (x : Signed) : String :=
  match x with
  | .Positive a0 => "ctor(Signed::Positive(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Negative a0 => "ctor(Signed::Negative(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Signed := ⟨__kayo_canon_Signed⟩
instance : Repr Signed where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NatTerm (x : NatTerm) : String :=
  match x with
  | .Term a0 a1 => "ctor(NatTerm::Term(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon NatTerm := ⟨__kayo_canon_NatTerm⟩
instance : Repr NatTerm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_CoreTy (x : CoreTy) : String :=
  match x with
  | .Atom a0 => "ctor(CoreTy::Atom(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .App a0 a1 => "ctor(CoreTy::App(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_CoreTy_nested0 a1) ++ "])" )] ++ "))"
  | .Nat a0 a1 => "ctor(CoreTy::Nat(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
termination_by structural x
def __kayo_canon_CoreTy_nested0 (x : (List CoreTy)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_CoreTy a) :: __kayo_canon_CoreTy_nested0 xs
termination_by structural x
end
instance : KayoCanon CoreTy := ⟨__kayo_canon_CoreTy⟩
instance : Repr CoreTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
  | .IntClz a0 => "ctor(BuiltinOp::IntClz(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCtz a0 => "ctor(BuiltinOp::IntCtz(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntPopcnt a0 => "ctor(BuiltinOp::IntPopcnt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntRotl a0 => "ctor(BuiltinOp::IntRotl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntRotr a0 => "ctor(BuiltinOp::IntRotr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntLtS a0 => "ctor(BuiltinOp::IntLtS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntLeS a0 => "ctor(BuiltinOp::IntLeS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntGtS a0 => "ctor(BuiltinOp::IntGtS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntGeS a0 => "ctor(BuiltinOp::IntGeS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntDivS a0 => "ctor(BuiltinOp::IntDivS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntRemS a0 => "ctor(BuiltinOp::IntRemS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedDivS a0 => "ctor(BuiltinOp::IntCheckedDivS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntCheckedRemS a0 => "ctor(BuiltinOp::IntCheckedRemS(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntShrSMasked a0 => "ctor(BuiltinOp::IntShrSMasked(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntShrSSat a0 => "ctor(BuiltinOp::IntShrSSat(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IntSext a0 => "ctor(BuiltinOp::IntSext(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon BuiltinOp := ⟨__kayo_canon_BuiltinOp⟩
instance : Repr BuiltinOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_VarId (x : VarId) : String :=
  match x with
  | .Id a0 => "ctor(VarId::Id(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon VarId := ⟨__kayo_canon_VarId⟩
instance : Repr VarId where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_BitPart (x : BitPart) : String :=
  match x with
  | .Lit a0 a1 => "ctor(BitPart::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Take a0 a1 => "ctor(BitPart::Take(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon BitPart := ⟨__kayo_canon_BitPart⟩
instance : Repr BitPart where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
  | .ConstParam a0 => "ctor(Node::ConstParam(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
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
  | .CallInst a0 a1 a2 a3 => "ctor(Node::CallInst(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a3) ++ "])" )] ++ "))"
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
  | .HookCall a0 a1 a2 => "ctor(Node::HookCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_Arm_nested0 a2) ++ "])" )] ++ "))"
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
def __kayo_canon_Param (x : Param) : String :=
  match x with
  | .Arg a0 a1 => "ctor(Param::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Param := ⟨__kayo_canon_Param⟩
instance : Repr Param where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbiFnSig (x : CoreAbiFnSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreAbiFnSig{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreAbiFnSig := ⟨__kayo_canon_CoreAbiFnSig⟩
instance : Repr CoreAbiFnSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbiRuleSig (x : CoreAbiRuleSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreAbiRuleSig{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreAbiRuleSig := ⟨__kayo_canon_CoreAbiRuleSig⟩
instance : Repr CoreAbiRuleSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGenericParam (x : CoreGenericParam) : String :=
  match x with
  | .Type a0 a1 => "ctor(CoreGenericParam::Type(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .ConstNat a0 a1 => "ctor(CoreGenericParam::ConstNat(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .RefBound a0 a1 a2 => "ctor(CoreGenericParam::RefBound(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon CoreGenericParam := ⟨__kayo_canon_CoreGenericParam⟩
instance : Repr CoreGenericParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreUsingLawGroup (x : CoreUsingLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreUsingLawGroup{" ++ String.intercalate ", " [("except: " ++ (KayoCanon.kCanon a2)), ("group: " ++ (KayoCanon.kCanon a0)), ("version: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreUsingLawGroup := ⟨__kayo_canon_CoreUsingLawGroup⟩
instance : Repr CoreUsingLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLawHeader (x : CoreLawHeader) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreLawHeader{" ++ String.intercalate ", " [("is_premise: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("using_groups: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreLawHeader := ⟨__kayo_canon_CoreLawHeader⟩
instance : Repr CoreLawHeader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbi (x : CoreAbi) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(CoreAbi{" ++ String.intercalate ", " [("fns: " ++ (KayoCanon.kCanon a2)), ("generic_params: " ++ (KayoCanon.kCanon a1)), ("laws: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("rules: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreAbi := ⟨__kayo_canon_CoreAbi⟩
instance : Repr CoreAbi where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreConst (x : CoreConst) : String :=
  match x with
  | .Const a0 a1 a2 => "ctor(CoreConst::Const(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon CoreConst := ⟨__kayo_canon_CoreConst⟩
instance : Repr CoreConst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreCrashRuleRef (x : CoreCrashRuleRef) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreCrashRuleRef{" ++ String.intercalate ", " [("rule: " ++ (KayoCanon.kCanon a1)), ("tape: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreCrashRuleRef := ⟨__kayo_canon_CoreCrashRuleRef⟩
instance : Repr CoreCrashRuleRef where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreCrashClause (x : CoreCrashClause) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreCrashClause{" ++ String.intercalate ", " [("barrier: " ++ (KayoCanon.kCanon a2)), ("faults: " ++ (KayoCanon.kCanon a1)), ("persist: " ++ (KayoCanon.kCanon a0)), ("reboot: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreCrashClause := ⟨__kayo_canon_CoreCrashClause⟩
instance : Repr CoreCrashClause where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreDeclMod (x : CoreDeclMod) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreDeclMod{" ++ String.intercalate ", " [("module_id: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a1)), ("ns: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreDeclMod := ⟨__kayo_canon_CoreDeclMod⟩
instance : Repr CoreDeclMod where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
def __kayo_canon_ParamName (x : ParamName) : String :=
  match x with
  | .Name a0 => "ctor(ParamName::Name(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ConstNat a0 => "ctor(ParamName::ConstNat(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ConstNatMin a0 a1 => "ctor(ParamName::ConstNatMin(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon ParamName := ⟨__kayo_canon_ParamName⟩
instance : Repr ParamName where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreFn (x : CoreFn) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => "ctor(CoreFn::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6), (KayoCanon.kCanon a7)] ++ "))"
instance : KayoCanon CoreFn := ⟨__kayo_canon_CoreFn⟩
instance : Repr CoreFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGrammarRule (x : CoreGrammarRule) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreGrammarRule{" ++ String.intercalate ", " [("ctor: " ++ (KayoCanon.kCanon a1)), ("lhs: " ++ (KayoCanon.kCanon a0)), ("rhs: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreGrammarRule := ⟨__kayo_canon_CoreGrammarRule⟩
instance : Repr CoreGrammarRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTokenSpec (x : CoreTokenSpec) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTokenSpec{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("pattern: " ++ (KayoCanon.kCanon a1)), ("skip: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreTokenSpec := ⟨__kayo_canon_CoreTokenSpec⟩
instance : Repr CoreTokenSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGrammar (x : CoreGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreGrammar{" ++ String.intercalate ", " [("ast_ty: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("rules: " ++ (KayoCanon.kCanon a3)), ("tok_specs: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreGrammar := ⟨__kayo_canon_CoreGrammar⟩
instance : Repr CoreGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHookFn (x : CoreHookFn) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreHookFn{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreHookFn := ⟨__kayo_canon_CoreHookFn⟩
instance : Repr CoreHookFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHook (x : CoreHook) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreHook{" ++ String.intercalate ", " [("fns: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreHook := ⟨__kayo_canon_CoreHook⟩
instance : Repr CoreHook where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHookBind (x : CoreHookBind) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreHookBind{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("result: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreHookBind := ⟨__kayo_canon_CoreHookBind⟩
instance : Repr CoreHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLaw (x : CoreLaw) : String :=
  match x with
  | .Expr a0 a1 => "ctor(CoreLaw::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Steps a0 a1 a2 a3 a4 => "ctor(CoreLaw::Steps(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .Runs a0 a1 a2 a3 => "ctor(CoreLaw::Runs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon CoreLaw := ⟨__kayo_canon_CoreLaw⟩
instance : Repr CoreLaw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLawGroup (x : CoreLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreLawGroup{" ++ String.intercalate ", " [("laws: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a0)), ("version: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreLawGroup := ⟨__kayo_canon_CoreLawGroup⟩
instance : Repr CoreLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreStateTrans (x : CoreStateTrans) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStateTrans{" ++ String.intercalate ", " [("from_ctor: " ++ (KayoCanon.kCanon a0)), ("from_pats: " ++ (KayoCanon.kCanon a1)), ("to_ctor: " ++ (KayoCanon.kCanon a2)), ("to_exprs: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreStateTrans := ⟨__kayo_canon_CoreStateTrans⟩
instance : Repr CoreStateTrans where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTapeDiff (x : CoreTapeDiff) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTapeDiff{" ++ String.intercalate ", " [("after: " ++ (KayoCanon.kCanon a2)), ("pat: " ++ (KayoCanon.kCanon a1)), ("tape: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreTapeDiff := ⟨__kayo_canon_CoreTapeDiff⟩
instance : Repr CoreTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreWhere (x : CoreWhere) : String :=
  match x with
  | .Requires a0 => "ctor(CoreWhere::Requires(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Let a0 a1 a2 => "ctor(CoreWhere::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Emit a0 => "ctor(CoreWhere::Emit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CoreWhere := ⟨__kayo_canon_CoreWhere⟩
instance : Repr CoreWhere where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRule (x : CoreRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreRule{" ++ String.intercalate ", " [("diffs: " ++ (KayoCanon.kCanon a5)), ("is_input: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a2)), ("ret_ty: " ++ (KayoCanon.kCanon a3)), ("trans: " ++ (KayoCanon.kCanon a4)), ("wheres: " ++ (KayoCanon.kCanon a6))] ++ "})"
instance : KayoCanon CoreRule := ⟨__kayo_canon_CoreRule⟩
instance : Repr CoreRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTape (x : CoreTape) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTape{" ++ String.intercalate ", " [("is_readonly: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a0)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreTape := ⟨__kayo_canon_CoreTape⟩
instance : Repr CoreTape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FieldTy (x : FieldTy) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldTy::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon FieldTy := ⟨__kayo_canon_FieldTy⟩
instance : Repr FieldTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Variant (x : Variant) : String :=
  match x with
  | .Unit a0 => "ctor(Variant::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(Variant::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Record a0 a1 => "ctor(Variant::Record(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Variant := ⟨__kayo_canon_Variant⟩
instance : Repr Variant where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMachine (x : CoreMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreMachine{" ++ String.intercalate ", " [("abi: " ++ (KayoCanon.kCanon a2)), ("emits_ty: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("rules: " ++ (KayoCanon.kCanon a6)), ("state_decls: " ++ (KayoCanon.kCanon a4)), ("tape_decls: " ++ (KayoCanon.kCanon a3)), ("terminals: " ++ (KayoCanon.kCanon a5))] ++ "})"
instance : KayoCanon CoreMachine := ⟨__kayo_canon_CoreMachine⟩
instance : Repr CoreMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMachineHeader (x : CoreMachineHeader) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreMachineHeader{" ++ String.intercalate ", " [("abi: " ++ (KayoCanon.kCanon a2)), ("generic_params: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreMachineHeader := ⟨__kayo_canon_CoreMachineHeader⟩
instance : Repr CoreMachineHeader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMappingArm (x : CoreMappingArm) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMappingArm{" ++ String.intercalate ", " [("dst_expr: " ++ (KayoCanon.kCanon a3)), ("dst_pat: " ++ (KayoCanon.kCanon a1)), ("src_expr: " ++ (KayoCanon.kCanon a2)), ("src_pat: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreMappingArm := ⟨__kayo_canon_CoreMappingArm⟩
instance : Repr CoreMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMapping (x : CoreMapping) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMapping{" ++ String.intercalate ", " [("arms: " ++ (KayoCanon.kCanon a3)), ("dst_ty: " ++ (KayoCanon.kCanon a2)), ("name: " ++ (KayoCanon.kCanon a0)), ("src_ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreMapping := ⟨__kayo_canon_CoreMapping⟩
instance : Repr CoreMapping where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreModule (x : CoreModule) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreModule{" ++ String.intercalate ", " [("digest: " ++ (KayoCanon.kCanon a1)), ("id: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreModule := ⟨__kayo_canon_CoreModule⟩
instance : Repr CoreModule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreOverlap (x : CoreOverlap) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreOverlap{" ++ String.intercalate ", " [("machine_name: " ++ (KayoCanon.kCanon a0)), ("rule_a: " ++ (KayoCanon.kCanon a1)), ("rule_b: " ++ (KayoCanon.kCanon a2)), ("status: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreOverlap := ⟨__kayo_canon_CoreOverlap⟩
instance : Repr CoreOverlap where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTest (x : CoreTest) : String :=
  match x with
  | .Test a0 a1 => "ctor(CoreTest::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon CoreTest := ⟨__kayo_canon_CoreTest⟩
instance : Repr CoreTest where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_DataDecl (x : DataDecl) : String :=
  match x with
  | .Struct a0 a1 a2 => "ctor(DataDecl::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Enum a0 a1 a2 => "ctor(DataDecl::Enum(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon DataDecl := ⟨__kayo_canon_DataDecl⟩
instance : Repr DataDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgram (x : CoreProgram) : String :=
  match x with
  | .Program a0 a1 a2 a3 => "ctor(CoreProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon CoreProgram := ⟨__kayo_canon_CoreProgram⟩
instance : Repr CoreProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreQuery (x : CoreQuery) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreQuery{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a3)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("ret_ty: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreQuery := ⟨__kayo_canon_CoreQuery⟩
instance : Repr CoreQuery where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTapeGroup (x : CoreTapeGroup) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreTapeGroup{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("tape_decls: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreTapeGroup := ⟨__kayo_canon_CoreTapeGroup⟩
instance : Repr CoreTapeGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTestFull (x : CoreTestFull) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTestFull{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a2)), ("hook_binds: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CoreTestFull := ⟨__kayo_canon_CoreTestFull⟩
instance : Repr CoreTestFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgramFull (x : CoreProgramFull) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => "struct(CoreProgramFull{" ++ String.intercalate ", " [("consts: " ++ (KayoCanon.kCanon a3)), ("decl_modules: " ++ (KayoCanon.kCanon a15)), ("enums: " ++ (KayoCanon.kCanon a2)), ("fns: " ++ (KayoCanon.kCanon a5)), ("grammars: " ++ (KayoCanon.kCanon a7)), ("hooks: " ++ (KayoCanon.kCanon a4)), ("laws: " ++ (KayoCanon.kCanon a9)), ("machines: " ++ (KayoCanon.kCanon a8)), ("mappings: " ++ (KayoCanon.kCanon a6)), ("modules: " ++ (KayoCanon.kCanon a14)), ("overlaps: " ++ (KayoCanon.kCanon a13)), ("queries: " ++ (KayoCanon.kCanon a10)), ("semantic_digest: " ++ (KayoCanon.kCanon a0)), ("structs: " ++ (KayoCanon.kCanon a1)), ("tape_groups: " ++ (KayoCanon.kCanon a12)), ("tests: " ++ (KayoCanon.kCanon a11))] ++ "})"
instance : KayoCanon CoreProgramFull := ⟨__kayo_canon_CoreProgramFull⟩
instance : Repr CoreProgramFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRefinement (x : CoreRefinement) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => "struct(CoreRefinement{" ++ String.intercalate ", " [("allow_undef: " ++ (KayoCanon.kCanon a6)), ("crash: " ++ (KayoCanon.kCanon a7)), ("generic_params: " ++ (KayoCanon.kCanon a1)), ("impl_ty: " ++ (KayoCanon.kCanon a2)), ("map_relation: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("observes: " ++ (KayoCanon.kCanon a5)), ("spec_ty: " ++ (KayoCanon.kCanon a3)), ("using_groups: " ++ (KayoCanon.kCanon a8))] ++ "})"
instance : KayoCanon CoreRefinement := ⟨__kayo_canon_CoreRefinement⟩
instance : Repr CoreRefinement where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRelation (x : CoreRelation) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreRelation{" ++ String.intercalate ", " [("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a1)), ("proof_only: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreRelation := ⟨__kayo_canon_CoreRelation⟩
instance : Repr CoreRelation where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreUseLawGroup (x : CoreUseLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreUseLawGroup{" ++ String.intercalate ", " [("module: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a2)), ("package: " ++ (KayoCanon.kCanon a0)), ("version: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon CoreUseLawGroup := ⟨__kayo_canon_CoreUseLawGroup⟩
instance : Repr CoreUseLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgramV2 (x : CoreProgramV2) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(CoreProgramV2{" ++ String.intercalate ", " [("abis: " ++ (KayoCanon.kCanon a0)), ("law_groups: " ++ (KayoCanon.kCanon a1)), ("law_headers: " ++ (KayoCanon.kCanon a6)), ("machine_headers: " ++ (KayoCanon.kCanon a7)), ("refinements: " ++ (KayoCanon.kCanon a4)), ("relations: " ++ (KayoCanon.kCanon a3)), ("transparent_fns: " ++ (KayoCanon.kCanon a5)), ("use_law_groups: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CoreProgramV2 := ⟨__kayo_canon_CoreProgramV2⟩
instance : Repr CoreProgramV2 where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreStep (x : CoreStep) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStep{" ++ String.intercalate ", " [("cur_state: " ++ (KayoCanon.kCanon a2)), ("event: " ++ (KayoCanon.kCanon a3)), ("machine_name: " ++ (KayoCanon.kCanon a0)), ("tape_vals: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CoreStep := ⟨__kayo_canon_CoreStep⟩
instance : Repr CoreStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.IrSpec
