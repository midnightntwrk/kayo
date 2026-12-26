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
  | .Positive a0 => "ctor(Signed::Positive(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Negative a0 => "ctor(Signed::Negative(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Signed := ⟨__kayo_canon_Signed⟩
instance : Repr Signed where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NatTerm (x : NatTerm) : String :=
  match x with
  | .Term a0 a1 => "ctor(NatTerm::Term(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon NatTerm := ⟨__kayo_canon_NatTerm⟩
instance : Repr NatTerm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_CoreTy.build (x : CoreTy) : KayoCanon.Builder :=
  match x with
  | .Atom a0 => kayoChunk "ctor(CoreTy::Atom(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .App a0 a1 => kayoChunk "ctor(CoreTy::App(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_CoreTy_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Nat a0 a1 => kayoChunk "ctor(CoreTy::Nat(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_CoreTy_nested0.build (x : (List CoreTy)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_CoreTy.build a)) xs.isEmpty (__kayo_canon_CoreTy_nested0.build xs)
termination_by structural x
end
def __kayo_canon_CoreTy (x : CoreTy) : String := (__kayo_canon_CoreTy.build x).render
instance : KayoCanon CoreTy := ⟨__kayo_canon_CoreTy⟩
instance : Repr CoreTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_BuiltinOp (x : BuiltinOp) : String :=
  match x with
  | .MapEmpty => "ctor(BuiltinOp::MapEmpty)"
  | .MapInsert => "ctor(BuiltinOp::MapInsert)"
  | .MapGet => "ctor(BuiltinOp::MapGet)"
  | .MapGetOr => "ctor(BuiltinOp::MapGetOr)"
  | .MapContains => "ctor(BuiltinOp::MapContains)"
  | .MapRemove => "ctor(BuiltinOp::MapRemove)"
  | .MapEntries => "ctor(BuiltinOp::MapEntries)"
  | .SetEmpty => "ctor(BuiltinOp::SetEmpty)"
  | .SetInsert => "ctor(BuiltinOp::SetInsert)"
  | .SetContains => "ctor(BuiltinOp::SetContains)"
  | .ListLen => "ctor(BuiltinOp::ListLen)"
  | .ListPush => "ctor(BuiltinOp::ListPush)"
  | .ListGet => "ctor(BuiltinOp::ListGet)"
  | .ListGetOr => "ctor(BuiltinOp::ListGetOr)"
  | .ListSet => "ctor(BuiltinOp::ListSet)"
  | .ListTake => "ctor(BuiltinOp::ListTake)"
  | .ListDrop => "ctor(BuiltinOp::ListDrop)"
  | .ListReverse => "ctor(BuiltinOp::ListReverse)"
  | .ListConcat => "ctor(BuiltinOp::ListConcat)"
  | .StrLen => "ctor(BuiltinOp::StrLen)"
  | .StrConcat => "ctor(BuiltinOp::StrConcat)"
  | .StrStartsWith => "ctor(BuiltinOp::StrStartsWith)"
  | .StrEndsWith => "ctor(BuiltinOp::StrEndsWith)"
  | .StrStripPrefix => "ctor(BuiltinOp::StrStripPrefix)"
  | .StrStripSuffix => "ctor(BuiltinOp::StrStripSuffix)"
  | .StrSlice => "ctor(BuiltinOp::StrSlice)"
  | .StrByteAt => "ctor(BuiltinOp::StrByteAt)"
  | .StrUnescapeLit => "ctor(BuiltinOp::StrUnescapeLit)"
  | .BytesEmpty => "ctor(BuiltinOp::BytesEmpty)"
  | .BytesFromU8 => "ctor(BuiltinOp::BytesFromU8)"
  | .BytesFromList => "ctor(BuiltinOp::BytesFromList)"
  | .BytesZeros => "ctor(BuiltinOp::BytesZeros)"
  | .BytesLen => "ctor(BuiltinOp::BytesLen)"
  | .BytesGet => "ctor(BuiltinOp::BytesGet)"
  | .BytesGetOr => "ctor(BuiltinOp::BytesGetOr)"
  | .BytesSlice => "ctor(BuiltinOp::BytesSlice)"
  | .BytesConcat => "ctor(BuiltinOp::BytesConcat)"
  | .BytesToU256Be => "ctor(BuiltinOp::BytesToU256Be)"
  | .BytesFromU256Be => "ctor(BuiltinOp::BytesFromU256Be)"
  | .U256ToHex => "ctor(BuiltinOp::U256ToHex)"
  | .U256FromHex => "ctor(BuiltinOp::U256FromHex)"
  | .IntWrappingAdd a0 => "ctor(BuiltinOp::IntWrappingAdd(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntWrappingSub a0 => "ctor(BuiltinOp::IntWrappingSub(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntWrappingMul a0 => "ctor(BuiltinOp::IntWrappingMul(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedAdd a0 => "ctor(BuiltinOp::IntCheckedAdd(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedSub a0 => "ctor(BuiltinOp::IntCheckedSub(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedMul a0 => "ctor(BuiltinOp::IntCheckedMul(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedDiv a0 => "ctor(BuiltinOp::IntCheckedDiv(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedRem a0 => "ctor(BuiltinOp::IntCheckedRem(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntTruncDiv a0 => "ctor(BuiltinOp::IntTruncDiv(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntTruncRem a0 => "ctor(BuiltinOp::IntTruncRem(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntSaturatingAdd a0 => "ctor(BuiltinOp::IntSaturatingAdd(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntSaturatingSub a0 => "ctor(BuiltinOp::IntSaturatingSub(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntSaturatingMul a0 => "ctor(BuiltinOp::IntSaturatingMul(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntToStr a0 => "ctor(BuiltinOp::IntToStr(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCast a0 a1 => "ctor(BuiltinOp::IntCast(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .FloatFromBits a0 => "ctor(BuiltinOp::FloatFromBits(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatToBits a0 => "ctor(BuiltinOp::FloatToBits(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIsNaN a0 => "ctor(BuiltinOp::FloatIsNaN(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIsInfinite a0 => "ctor(BuiltinOp::FloatIsInfinite(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatNeg a0 => "ctor(BuiltinOp::FloatNeg(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatAbs a0 => "ctor(BuiltinOp::FloatAbs(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatAdd a0 => "ctor(BuiltinOp::FloatAdd(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatSub a0 => "ctor(BuiltinOp::FloatSub(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatMul a0 => "ctor(BuiltinOp::FloatMul(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatDiv a0 => "ctor(BuiltinOp::FloatDiv(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatRem a0 => "ctor(BuiltinOp::FloatRem(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatSqrt a0 => "ctor(BuiltinOp::FloatSqrt(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIeeeEq a0 => "ctor(BuiltinOp::FloatIeeeEq(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIeeeLt a0 => "ctor(BuiltinOp::FloatIeeeLt(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIeeeLe a0 => "ctor(BuiltinOp::FloatIeeeLe(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIeeeGt a0 => "ctor(BuiltinOp::FloatIeeeGt(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatIeeeGe a0 => "ctor(BuiltinOp::FloatIeeeGe(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .FloatCast a0 a1 => "ctor(BuiltinOp::FloatCast(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .IntClz a0 => "ctor(BuiltinOp::IntClz(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCtz a0 => "ctor(BuiltinOp::IntCtz(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntPopcnt a0 => "ctor(BuiltinOp::IntPopcnt(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntRotl a0 => "ctor(BuiltinOp::IntRotl(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntRotr a0 => "ctor(BuiltinOp::IntRotr(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntLtS a0 => "ctor(BuiltinOp::IntLtS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntLeS a0 => "ctor(BuiltinOp::IntLeS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntGtS a0 => "ctor(BuiltinOp::IntGtS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntGeS a0 => "ctor(BuiltinOp::IntGeS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntDivS a0 => "ctor(BuiltinOp::IntDivS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntRemS a0 => "ctor(BuiltinOp::IntRemS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedDivS a0 => "ctor(BuiltinOp::IntCheckedDivS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntCheckedRemS a0 => "ctor(BuiltinOp::IntCheckedRemS(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntShrSMasked a0 => "ctor(BuiltinOp::IntShrSMasked(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntShrSSat a0 => "ctor(BuiltinOp::IntShrSSat(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .IntSext a0 => "ctor(BuiltinOp::IntSext(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon BuiltinOp := ⟨__kayo_canon_BuiltinOp⟩
instance : Repr BuiltinOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_VarId (x : VarId) : String :=
  match x with
  | .Id a0 => "ctor(VarId::Id(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon VarId := ⟨__kayo_canon_VarId⟩
instance : Repr VarId where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_BitPart (x : BitPart) : String :=
  match x with
  | .Lit a0 a1 => "ctor(BitPart::Lit(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Take a0 a1 => "ctor(BitPart::Take(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon BitPart := ⟨__kayo_canon_BitPart⟩
instance : Repr BitPart where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_CorePat.build (x : CorePat) : KayoCanon.Builder :=
  match x with
  | .Wild => kayoChunk "ctor(CorePat::Wild)"
  | .Num a0 => kayoChunk "ctor(CorePat::Num(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Float a0 a1 => kayoChunk "ctor(CorePat::Float(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .True => kayoChunk "ctor(CorePat::True)"
  | .False => kayoChunk "ctor(CorePat::False)"
  | .Text a0 => kayoChunk "ctor(CorePat::Text(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Bind a0 => kayoChunk "ctor(CorePat::Bind(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .EqVar a0 => kayoChunk "ctor(CorePat::EqVar(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .At a0 a1 => kayoChunk "ctor(CorePat::At(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CorePat.build a1) ++ kayoChunk "))"
  | .Or a0 a1 => kayoChunk "ctor(CorePat::Or(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CorePat.build a1) ++ kayoChunk "))"
  | .Pair a0 a1 => kayoChunk "ctor(CorePat::Pair(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CorePat.build a1) ++ kayoChunk "))"
  | .Some a0 => kayoChunk "ctor(CorePat::Some(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk "))"
  | .None => kayoChunk "ctor(CorePat::None)"
  | .Ok a0 => kayoChunk "ctor(CorePat::Ok(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk "))"
  | .Err a0 => kayoChunk "ctor(CorePat::Err(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk "))"
  | .Ctor a0 a1 a2 => kayoChunk "ctor(CorePat::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_CorePat_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Variant a0 a1 a2 => kayoChunk "ctor(CorePat::Variant(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_CorePat_nested1.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Record a0 a1 => kayoChunk "ctor(CorePat::Record(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_CorePat_nested1.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Bits a0 => kayoChunk "ctor(CorePat::Bits(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Nil => kayoChunk "ctor(CorePat::Nil)"
  | .Single a0 => kayoChunk "ctor(CorePat::Single(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(CorePat::Cons(" ++ (__kayo_canon_CorePat.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CorePat.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_FieldPat.build (x : FieldPat) : KayoCanon.Builder :=
  match x with
  | .Field a0 a1 => kayoChunk "ctor(FieldPat::Field(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CorePat.build a1) ++ kayoChunk "))"
  | .Rest => kayoChunk "ctor(FieldPat::Rest)"
termination_by structural x
def __kayo_canon_CorePat_nested0.build (x : (List CorePat)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_CorePat.build a)) xs.isEmpty (__kayo_canon_CorePat_nested0.build xs)
termination_by structural x
def __kayo_canon_CorePat_nested1.build (x : (List FieldPat)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_FieldPat.build a)) xs.isEmpty (__kayo_canon_CorePat_nested1.build xs)
termination_by structural x
end
def __kayo_canon_CorePat (x : CorePat) : String := (__kayo_canon_CorePat.build x).render
instance : KayoCanon CorePat := ⟨__kayo_canon_CorePat⟩
instance : Repr CorePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FieldPat (x : FieldPat) : String := (__kayo_canon_FieldPat.build x).render
instance : KayoCanon FieldPat := ⟨__kayo_canon_FieldPat⟩
instance : Repr FieldPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Arm.build (x : Arm) : KayoCanon.Builder :=
  match x with
  | .Case a0 a1 => kayoChunk "ctor(Arm::Case(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_CoreExpr.build (x : CoreExpr) : KayoCanon.Builder :=
  match x with
  | .Typed a0 a1 => kayoChunk "ctor(CoreExpr::Typed(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_Node.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_FieldExpr.build (x : FieldExpr) : KayoCanon.Builder :=
  match x with
  | .Field a0 a1 => kayoChunk "ctor(FieldExpr::Field(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_MaybeExpr.build (x : MaybeExpr) : KayoCanon.Builder :=
  match x with
  | .Absent => kayoChunk "ctor(MaybeExpr::Absent)"
  | .Present a0 => kayoChunk "ctor(MaybeExpr::Present(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_Node.build (x : Node) : KayoCanon.Builder :=
  match x with
  | .Unconstrained => kayoChunk "ctor(Node::Unconstrained)"
  | .Unit => kayoChunk "ctor(Node::Unit)"
  | .Num a0 => kayoChunk "ctor(Node::Num(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Float a0 a1 => kayoChunk "ctor(Node::Float(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .True => kayoChunk "ctor(Node::True)"
  | .False => kayoChunk "ctor(Node::False)"
  | .Text a0 => kayoChunk "ctor(Node::Text(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Var a0 => kayoChunk "ctor(Node::Var(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Const a0 => kayoChunk "ctor(Node::Const(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .ConstParam a0 => kayoChunk "ctor(Node::ConstParam(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Coerce a0 a1 => kayoChunk "ctor(Node::Coerce(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Pair a0 a1 => kayoChunk "ctor(Node::Pair(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Some a0 => kayoChunk "ctor(Node::Some(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk "))"
  | .None => kayoChunk "ctor(Node::None)"
  | .Ok a0 => kayoChunk "ctor(Node::Ok(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk "))"
  | .Err a0 => kayoChunk "ctor(Node::Err(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk "))"
  | .List a0 => kayoChunk "ctor(Node::List(" ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Cons a0 a1 => kayoChunk "ctor(Node::Cons(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Fold a0 a1 a2 a3 a4 => kayoChunk "ctor(Node::Fold(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a4) ++ kayoChunk "))"
  | .Quant a0 a1 a2 a3 => kayoChunk "ctor(Node::Quant(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a3) ++ kayoChunk "))"
  | .Builtin a0 a1 => kayoChunk "ctor(Node::Builtin(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Call a0 a1 => kayoChunk "ctor(Node::Call(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .CallInst a0 a1 a2 a3 => kayoChunk "ctor(Node::CallInst(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a3 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Ctor a0 a1 a2 => kayoChunk "ctor(Node::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Variant a0 a1 a2 => kayoChunk "ctor(Node::Variant(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested1.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Record a0 a1 a2 => kayoChunk "ctor(Node::Record(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_MaybeExpr.build a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested1.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Field a0 a1 => kayoChunk "ctor(Node::Field(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Try a0 a1 => kayoChunk "ctor(Node::Try(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Assert a0 a1 => kayoChunk "ctor(Node::Assert(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_MaybeExpr.build a1) ++ kayoChunk "))"
  | .Let a0 a1 a2 a3 => kayoChunk "ctor(Node::Let(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a2) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a3) ++ kayoChunk "))"
  | .If a0 a1 a2 => kayoChunk "ctor(Node::If(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a2) ++ kayoChunk "))"
  | .Match a0 a1 => kayoChunk "ctor(Node::Match(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested2.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Unary a0 a1 => kayoChunk "ctor(Node::Unary(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a1) ++ kayoChunk "))"
  | .Binary a0 a1 a2 a3 => kayoChunk "ctor(Node::Binary(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a2) ++ kayoChunk ", " ++ (__kayo_canon_CoreExpr.build a3) ++ kayoChunk "))"
  | .Is a0 a1 => kayoChunk "ctor(Node::Is(" ++ (__kayo_canon_CoreExpr.build a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .HookCall a0 a1 a2 => kayoChunk "ctor(Node::HookCall(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Arm_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_Arm_nested0.build (x : (List CoreExpr)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_CoreExpr.build a)) xs.isEmpty (__kayo_canon_Arm_nested0.build xs)
termination_by structural x
def __kayo_canon_Arm_nested1.build (x : (List FieldExpr)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_FieldExpr.build a)) xs.isEmpty (__kayo_canon_Arm_nested1.build xs)
termination_by structural x
def __kayo_canon_Arm_nested2.build (x : (List Arm)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_Arm.build a)) xs.isEmpty (__kayo_canon_Arm_nested2.build xs)
termination_by structural x
end
def __kayo_canon_Arm (x : Arm) : String := (__kayo_canon_Arm.build x).render
instance : KayoCanon Arm := ⟨__kayo_canon_Arm⟩
instance : Repr Arm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreExpr (x : CoreExpr) : String := (__kayo_canon_CoreExpr.build x).render
instance : KayoCanon CoreExpr := ⟨__kayo_canon_CoreExpr⟩
instance : Repr CoreExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FieldExpr (x : FieldExpr) : String := (__kayo_canon_FieldExpr.build x).render
instance : KayoCanon FieldExpr := ⟨__kayo_canon_FieldExpr⟩
instance : Repr FieldExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_MaybeExpr (x : MaybeExpr) : String := (__kayo_canon_MaybeExpr.build x).render
instance : KayoCanon MaybeExpr := ⟨__kayo_canon_MaybeExpr⟩
instance : Repr MaybeExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Node (x : Node) : String := (__kayo_canon_Node.build x).render
instance : KayoCanon Node := ⟨__kayo_canon_Node⟩
instance : Repr Node where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Param (x : Param) : String :=
  match x with
  | .Arg a0 a1 => "ctor(Param::Arg(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon Param := ⟨__kayo_canon_Param⟩
instance : Repr Param where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbiFnSig (x : CoreAbiFnSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreAbiFnSig{name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", ret_ty: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreAbiFnSig := ⟨__kayo_canon_CoreAbiFnSig⟩
instance : Repr CoreAbiFnSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbiRuleSig (x : CoreAbiRuleSig) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreAbiRuleSig{name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", ret_ty: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreAbiRuleSig := ⟨__kayo_canon_CoreAbiRuleSig⟩
instance : Repr CoreAbiRuleSig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGenericParam (x : CoreGenericParam) : String :=
  match x with
  | .Type a0 a1 => "ctor(CoreGenericParam::Type(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .ConstNat a0 a1 => "ctor(CoreGenericParam::ConstNat(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .RefBound a0 a1 a2 => "ctor(CoreGenericParam::RefBound(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon CoreGenericParam := ⟨__kayo_canon_CoreGenericParam⟩
instance : Repr CoreGenericParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreUsingLawGroup (x : CoreUsingLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreUsingLawGroup{except: " ++ (KayoCanon.kCanon a2) ++ ", group: " ++ (KayoCanon.kCanon a0) ++ ", version: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreUsingLawGroup := ⟨__kayo_canon_CoreUsingLawGroup⟩
instance : Repr CoreUsingLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLawHeader (x : CoreLawHeader) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreLawHeader{is_premise: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", using_groups: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreLawHeader := ⟨__kayo_canon_CoreLawHeader⟩
instance : Repr CoreLawHeader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreAbi (x : CoreAbi) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(CoreAbi{fns: " ++ (KayoCanon.kCanon a2) ++ ", generic_params: " ++ (KayoCanon.kCanon a1) ++ ", laws: " ++ (KayoCanon.kCanon a4) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", rules: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreAbi := ⟨__kayo_canon_CoreAbi⟩
instance : Repr CoreAbi where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreConst (x : CoreConst) : String :=
  match x with
  | .Const a0 a1 a2 => "ctor(CoreConst::Const(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon CoreConst := ⟨__kayo_canon_CoreConst⟩
instance : Repr CoreConst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreCrashRuleRef (x : CoreCrashRuleRef) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreCrashRuleRef{rule: " ++ (KayoCanon.kCanon a1) ++ ", tape: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreCrashRuleRef := ⟨__kayo_canon_CoreCrashRuleRef⟩
instance : Repr CoreCrashRuleRef where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreCrashClause (x : CoreCrashClause) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreCrashClause{barrier: " ++ (KayoCanon.kCanon a2) ++ ", faults: " ++ (KayoCanon.kCanon a1) ++ ", persist: " ++ (KayoCanon.kCanon a0) ++ ", reboot: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreCrashClause := ⟨__kayo_canon_CoreCrashClause⟩
instance : Repr CoreCrashClause where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreDeclMod (x : CoreDeclMod) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreDeclMod{module_id: " ++ (KayoCanon.kCanon a2) ++ ", name: " ++ (KayoCanon.kCanon a1) ++ ", ns: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreDeclMod := ⟨__kayo_canon_CoreDeclMod⟩
instance : Repr CoreDeclMod where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_CoreVal.build (x : CoreVal) : KayoCanon.Builder :=
  match x with
  | .Unit => kayoChunk "ctor(CoreVal::Unit)"
  | .Num a0 a1 => kayoChunk "ctor(CoreVal::Num(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Float a0 a1 => kayoChunk "ctor(CoreVal::Float(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Bool a0 => kayoChunk "ctor(CoreVal::Bool(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Text a0 => kayoChunk "ctor(CoreVal::Text(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Raw a0 => kayoChunk "ctor(CoreVal::Raw(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Opt a0 => kayoChunk "ctor(CoreVal::Opt(" ++ (__kayo_canon_CoreVal_nested0.build a0) ++ kayoChunk "))"
  | .Outcome a0 => kayoChunk "ctor(CoreVal::Outcome(" ++ (__kayo_canon_CoreVal_nested1.build a0) ++ kayoChunk "))"
  | .Pair a0 a1 => kayoChunk "ctor(CoreVal::Pair(" ++ (__kayo_canon_CoreVal.build a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreVal.build a1) ++ kayoChunk "))"
  | .Seq a0 => kayoChunk "ctor(CoreVal::Seq(" ++ (kayoChunk "list([" ++ __kayo_canon_CoreVal_nested2.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Dict a0 => kayoChunk "ctor(CoreVal::Dict(" ++ (__kayo_canon_CoreVal_nested3.build a0) ++ kayoChunk "))"
  | .Keys a0 => kayoChunk "ctor(CoreVal::Keys(" ++ (__kayo_canon_CoreVal_nested3.build a0) ++ kayoChunk "))"
  | .Record a0 a1 => kayoChunk "ctor(CoreVal::Record(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_CoreVal_nested4.build a1) ++ kayoChunk "))"
  | .Ctor a0 a1 a2 => kayoChunk "ctor(CoreVal::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_CoreVal_nested2.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Variant a0 a1 a2 => kayoChunk "ctor(CoreVal::Variant(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_CoreVal_nested4.build a2) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_CoreVal_nested0.build (x : (Option CoreVal)) : KayoCanon.Builder :=
  match x with
  | none => kayoChunk "none"
  | some a => kayoChunk "some(" ++ (__kayo_canon_CoreVal.build a) ++ kayoChunk ")"
termination_by structural x
def __kayo_canon_CoreVal_nested1.build (x : (Except CoreVal CoreVal)) : KayoCanon.Builder :=
  match x with
  | .ok a => kayoChunk "ok(" ++ (__kayo_canon_CoreVal.build a) ++ kayoChunk ")"
  | .error c => kayoChunk "err(" ++ (__kayo_canon_CoreVal.build c) ++ kayoChunk ")"
termination_by structural x
def __kayo_canon_CoreVal_nested2.build (x : (List CoreVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_CoreVal.build a)) xs.isEmpty (__kayo_canon_CoreVal_nested2.build xs)
termination_by structural x
def __kayo_canon_CoreVal_nested3.build (x : (KayoMap CoreVal CoreVal)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_CoreVal_nested3.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_CoreVal_nested3.build_entries (x : List (CoreVal × CoreVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons ((__kayo_canon_CoreVal.build a) ++ kayoChunk " => " ++ (__kayo_canon_CoreVal.build b)) xs.isEmpty (__kayo_canon_CoreVal_nested3.build_entries xs)
termination_by structural x
def __kayo_canon_CoreVal_nested4.build (x : (KayoMap String CoreVal)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_CoreVal_nested4.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_CoreVal_nested4.build_entries (x : List (String × CoreVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons (kayoChunk (KayoCanon.kCanon a) ++ kayoChunk " => " ++ (__kayo_canon_CoreVal.build b)) xs.isEmpty (__kayo_canon_CoreVal_nested4.build_entries xs)
termination_by structural x
end
def __kayo_canon_CoreVal (x : CoreVal) : String := (__kayo_canon_CoreVal.build x).render
instance : KayoCanon CoreVal := ⟨__kayo_canon_CoreVal⟩
instance : Repr CoreVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ParamName (x : ParamName) : String :=
  match x with
  | .Name a0 => "ctor(ParamName::Name(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .ConstNat a0 => "ctor(ParamName::ConstNat(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .ConstNatMin a0 a1 => "ctor(ParamName::ConstNatMin(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon ParamName := ⟨__kayo_canon_ParamName⟩
instance : Repr ParamName where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreFn (x : CoreFn) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 a7 => "ctor(CoreFn::Fn(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ ", " ++ (KayoCanon.kCanon a5) ++ ", " ++ (KayoCanon.kCanon a6) ++ ", " ++ (KayoCanon.kCanon a7) ++ "))"
instance : KayoCanon CoreFn := ⟨__kayo_canon_CoreFn⟩
instance : Repr CoreFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGrammarRule (x : CoreGrammarRule) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreGrammarRule{ctor: " ++ (KayoCanon.kCanon a1) ++ ", lhs: " ++ (KayoCanon.kCanon a0) ++ ", rhs: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreGrammarRule := ⟨__kayo_canon_CoreGrammarRule⟩
instance : Repr CoreGrammarRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTokenSpec (x : CoreTokenSpec) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTokenSpec{name: " ++ (KayoCanon.kCanon a0) ++ ", pattern: " ++ (KayoCanon.kCanon a1) ++ ", skip: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreTokenSpec := ⟨__kayo_canon_CoreTokenSpec⟩
instance : Repr CoreTokenSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreGrammar (x : CoreGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreGrammar{ast_ty: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", rules: " ++ (KayoCanon.kCanon a3) ++ ", tok_specs: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreGrammar := ⟨__kayo_canon_CoreGrammar⟩
instance : Repr CoreGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHookFn (x : CoreHookFn) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreHookFn{name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", ret_ty: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreHookFn := ⟨__kayo_canon_CoreHookFn⟩
instance : Repr CoreHookFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHook (x : CoreHook) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreHook{fns: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreHook := ⟨__kayo_canon_CoreHook⟩
instance : Repr CoreHook where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreHookBind (x : CoreHookBind) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreHookBind{args: " ++ (KayoCanon.kCanon a2) ++ ", hook_ns: " ++ (KayoCanon.kCanon a0) ++ ", op_name: " ++ (KayoCanon.kCanon a1) ++ ", result: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreHookBind := ⟨__kayo_canon_CoreHookBind⟩
instance : Repr CoreHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLaw (x : CoreLaw) : String :=
  match x with
  | .Expr a0 a1 => "ctor(CoreLaw::Expr(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Steps a0 a1 a2 a3 a4 => "ctor(CoreLaw::Steps(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ ", " ++ (KayoCanon.kCanon a4) ++ "))"
  | .Runs a0 a1 a2 a3 => "ctor(CoreLaw::Runs(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon CoreLaw := ⟨__kayo_canon_CoreLaw⟩
instance : Repr CoreLaw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreLawGroup (x : CoreLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreLawGroup{laws: " ++ (KayoCanon.kCanon a2) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", version: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreLawGroup := ⟨__kayo_canon_CoreLawGroup⟩
instance : Repr CoreLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreStateTrans (x : CoreStateTrans) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStateTrans{from_ctor: " ++ (KayoCanon.kCanon a0) ++ ", from_pats: " ++ (KayoCanon.kCanon a1) ++ ", to_ctor: " ++ (KayoCanon.kCanon a2) ++ ", to_exprs: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreStateTrans := ⟨__kayo_canon_CoreStateTrans⟩
instance : Repr CoreStateTrans where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTapeDiff (x : CoreTapeDiff) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTapeDiff{after: " ++ (KayoCanon.kCanon a2) ++ ", pat: " ++ (KayoCanon.kCanon a1) ++ ", tape: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreTapeDiff := ⟨__kayo_canon_CoreTapeDiff⟩
instance : Repr CoreTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreWhere (x : CoreWhere) : String :=
  match x with
  | .Requires a0 => "ctor(CoreWhere::Requires(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Let a0 a1 a2 => "ctor(CoreWhere::Let(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Emit a0 => "ctor(CoreWhere::Emit(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon CoreWhere := ⟨__kayo_canon_CoreWhere⟩
instance : Repr CoreWhere where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRule (x : CoreRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreRule{diffs: " ++ (KayoCanon.kCanon a5) ++ ", is_input: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a2) ++ ", ret_ty: " ++ (KayoCanon.kCanon a3) ++ ", trans: " ++ (KayoCanon.kCanon a4) ++ ", wheres: " ++ (KayoCanon.kCanon a6) ++ "})"
instance : KayoCanon CoreRule := ⟨__kayo_canon_CoreRule⟩
instance : Repr CoreRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTape (x : CoreTape) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTape{is_readonly: " ++ (KayoCanon.kCanon a2) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", ty: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreTape := ⟨__kayo_canon_CoreTape⟩
instance : Repr CoreTape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FieldTy (x : FieldTy) : String :=
  match x with
  | .Field a0 a1 => "ctor(FieldTy::Field(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon FieldTy := ⟨__kayo_canon_FieldTy⟩
instance : Repr FieldTy where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Variant (x : Variant) : String :=
  match x with
  | .Unit a0 => "ctor(Variant::Unit(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Tuple a0 a1 => "ctor(Variant::Tuple(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Record a0 a1 => "ctor(Variant::Record(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon Variant := ⟨__kayo_canon_Variant⟩
instance : Repr Variant where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMachine (x : CoreMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CoreMachine{abi: " ++ (KayoCanon.kCanon a2) ++ ", emits_ty: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", rules: " ++ (KayoCanon.kCanon a6) ++ ", state_decls: " ++ (KayoCanon.kCanon a4) ++ ", tape_decls: " ++ (KayoCanon.kCanon a3) ++ ", terminals: " ++ (KayoCanon.kCanon a5) ++ "})"
instance : KayoCanon CoreMachine := ⟨__kayo_canon_CoreMachine⟩
instance : Repr CoreMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMachineHeader (x : CoreMachineHeader) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreMachineHeader{abi: " ++ (KayoCanon.kCanon a2) ++ ", generic_params: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreMachineHeader := ⟨__kayo_canon_CoreMachineHeader⟩
instance : Repr CoreMachineHeader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMappingArm (x : CoreMappingArm) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMappingArm{dst_expr: " ++ (KayoCanon.kCanon a3) ++ ", dst_pat: " ++ (KayoCanon.kCanon a1) ++ ", src_expr: " ++ (KayoCanon.kCanon a2) ++ ", src_pat: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreMappingArm := ⟨__kayo_canon_CoreMappingArm⟩
instance : Repr CoreMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreMapping (x : CoreMapping) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreMapping{arms: " ++ (KayoCanon.kCanon a3) ++ ", dst_ty: " ++ (KayoCanon.kCanon a2) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", src_ty: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreMapping := ⟨__kayo_canon_CoreMapping⟩
instance : Repr CoreMapping where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreModule (x : CoreModule) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreModule{digest: " ++ (KayoCanon.kCanon a1) ++ ", id: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreModule := ⟨__kayo_canon_CoreModule⟩
instance : Repr CoreModule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreOverlap (x : CoreOverlap) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreOverlap{machine_name: " ++ (KayoCanon.kCanon a0) ++ ", rule_a: " ++ (KayoCanon.kCanon a1) ++ ", rule_b: " ++ (KayoCanon.kCanon a2) ++ ", status: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreOverlap := ⟨__kayo_canon_CoreOverlap⟩
instance : Repr CoreOverlap where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTest (x : CoreTest) : String :=
  match x with
  | .Test a0 a1 => "ctor(CoreTest::Test(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon CoreTest := ⟨__kayo_canon_CoreTest⟩
instance : Repr CoreTest where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_DataDecl (x : DataDecl) : String :=
  match x with
  | .Struct a0 a1 a2 => "ctor(DataDecl::Struct(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Enum a0 a1 a2 => "ctor(DataDecl::Enum(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon DataDecl := ⟨__kayo_canon_DataDecl⟩
instance : Repr DataDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgram (x : CoreProgram) : String :=
  match x with
  | .Program a0 a1 a2 a3 => "ctor(CoreProgram::Program(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon CoreProgram := ⟨__kayo_canon_CoreProgram⟩
instance : Repr CoreProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreQuery (x : CoreQuery) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreQuery{body: " ++ (KayoCanon.kCanon a3) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", ret_ty: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreQuery := ⟨__kayo_canon_CoreQuery⟩
instance : Repr CoreQuery where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTapeGroup (x : CoreTapeGroup) : String :=
  match x with
  | .mk a0 a1 => "struct(CoreTapeGroup{name: " ++ (KayoCanon.kCanon a0) ++ ", tape_decls: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreTapeGroup := ⟨__kayo_canon_CoreTapeGroup⟩
instance : Repr CoreTapeGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreTestFull (x : CoreTestFull) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreTestFull{body: " ++ (KayoCanon.kCanon a2) ++ ", hook_binds: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon CoreTestFull := ⟨__kayo_canon_CoreTestFull⟩
instance : Repr CoreTestFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgramFull (x : CoreProgramFull) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => "struct(CoreProgramFull{consts: " ++ (KayoCanon.kCanon a3) ++ ", decl_modules: " ++ (KayoCanon.kCanon a15) ++ ", enums: " ++ (KayoCanon.kCanon a2) ++ ", fns: " ++ (KayoCanon.kCanon a5) ++ ", grammars: " ++ (KayoCanon.kCanon a7) ++ ", hooks: " ++ (KayoCanon.kCanon a4) ++ ", laws: " ++ (KayoCanon.kCanon a9) ++ ", machines: " ++ (KayoCanon.kCanon a8) ++ ", mappings: " ++ (KayoCanon.kCanon a6) ++ ", modules: " ++ (KayoCanon.kCanon a14) ++ ", overlaps: " ++ (KayoCanon.kCanon a13) ++ ", queries: " ++ (KayoCanon.kCanon a10) ++ ", semantic_digest: " ++ (KayoCanon.kCanon a0) ++ ", structs: " ++ (KayoCanon.kCanon a1) ++ ", tape_groups: " ++ (KayoCanon.kCanon a12) ++ ", tests: " ++ (KayoCanon.kCanon a11) ++ "})"
instance : KayoCanon CoreProgramFull := ⟨__kayo_canon_CoreProgramFull⟩
instance : Repr CoreProgramFull where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRefinement (x : CoreRefinement) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => "struct(CoreRefinement{allow_undef: " ++ (KayoCanon.kCanon a6) ++ ", crash: " ++ (KayoCanon.kCanon a7) ++ ", generic_params: " ++ (KayoCanon.kCanon a1) ++ ", impl_ty: " ++ (KayoCanon.kCanon a2) ++ ", map_relation: " ++ (KayoCanon.kCanon a4) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", observes: " ++ (KayoCanon.kCanon a5) ++ ", spec_ty: " ++ (KayoCanon.kCanon a3) ++ ", using_groups: " ++ (KayoCanon.kCanon a8) ++ "})"
instance : KayoCanon CoreRefinement := ⟨__kayo_canon_CoreRefinement⟩
instance : Repr CoreRefinement where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreRelation (x : CoreRelation) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(CoreRelation{name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", proof_only: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreRelation := ⟨__kayo_canon_CoreRelation⟩
instance : Repr CoreRelation where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreUseLawGroup (x : CoreUseLawGroup) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreUseLawGroup{module: " ++ (KayoCanon.kCanon a1) ++ ", name: " ++ (KayoCanon.kCanon a2) ++ ", package: " ++ (KayoCanon.kCanon a0) ++ ", version: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon CoreUseLawGroup := ⟨__kayo_canon_CoreUseLawGroup⟩
instance : Repr CoreUseLawGroup where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreProgramV2 (x : CoreProgramV2) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(CoreProgramV2{abis: " ++ (KayoCanon.kCanon a0) ++ ", law_groups: " ++ (KayoCanon.kCanon a1) ++ ", law_headers: " ++ (KayoCanon.kCanon a6) ++ ", machine_headers: " ++ (KayoCanon.kCanon a7) ++ ", refinements: " ++ (KayoCanon.kCanon a4) ++ ", relations: " ++ (KayoCanon.kCanon a3) ++ ", transparent_fns: " ++ (KayoCanon.kCanon a5) ++ ", use_law_groups: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon CoreProgramV2 := ⟨__kayo_canon_CoreProgramV2⟩
instance : Repr CoreProgramV2 where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CoreStep (x : CoreStep) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(CoreStep{cur_state: " ++ (KayoCanon.kCanon a2) ++ ", event: " ++ (KayoCanon.kCanon a3) ++ ", machine_name: " ++ (KayoCanon.kCanon a0) ++ ", tape_vals: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon CoreStep := ⟨__kayo_canon_CoreStep⟩
instance : Repr CoreStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.IrSpec
