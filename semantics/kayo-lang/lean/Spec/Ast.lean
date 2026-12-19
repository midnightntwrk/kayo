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
mutual
inductive KType where
  | Unit : KType
  | Bool : KType
  | U8 : KType
  | U16 : KType
  | U32 : KType
  | U64 : KType
  | I64 : KType
  | U256 : KType
  | F32 : KType
  | F64 : KType
  | Int : KType
  | Str : KType
  | Bytes : KType
  | Named : String → KType
  | LiteralRange : Int → Int → KType
  | Any : KType
  | Conflict : KType
  | MachineStep : KType → KType
  | MachineTapes : KType → KType
  | Generic : String → KTypeList → KType
  | Tuple : KType → KTypeList → KType
inductive KTypeList where
  | Nil : KTypeList
  | Single : KType → KTypeList
  | Cons : KType → KTypeList → KTypeList
end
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
  | .Generic a0 a1 => "ctor(KType::Generic(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTypeList a1)] ++ "))"
  | .Tuple a0 a1 => "ctor(KType::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KType a0), (__kayo_canon_KTypeList a1)] ++ "))"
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
mutual
def __kayo_eq_KType (x y : KType) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .Bool, .Bool => true
  | .U8, .U8 => true
  | .U16, .U16 => true
  | .U32, .U32 => true
  | .U64, .U64 => true
  | .I64, .I64 => true
  | .U256, .U256 => true
  | .F32, .F32 => true
  | .F64, .F64 => true
  | .Int, .Int => true
  | .Str, .Str => true
  | .Bytes, .Bytes => true
  | .Named a0, .Named b0 => (a0 == b0)
  | .LiteralRange a0 a1, .LiteralRange b0 b1 => (a0 == b0) && (a1 == b1)
  | .Any, .Any => true
  | .Conflict, .Conflict => true
  | .MachineStep a0, .MachineStep b0 => (__kayo_eq_KType a0 b0)
  | .MachineTapes a0, .MachineTapes b0 => (__kayo_eq_KType a0 b0)
  | .Generic a0 a1, .Generic b0 b1 => (a0 == b0) && (__kayo_eq_KTypeList a1 b1)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KType a0 b0) && (__kayo_eq_KTypeList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KTypeList (x y : KTypeList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KType a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KType a0 b0) && (__kayo_eq_KTypeList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KType := ⟨__kayo_eq_KType⟩
instance : BEq KTypeList := ⟨__kayo_eq_KTypeList⟩
def __kayo_tag_KType : KType → Nat
  | .Unit => 0
  | .Bool => 1
  | .U8 => 2
  | .U16 => 3
  | .U32 => 4
  | .U64 => 5
  | .I64 => 6
  | .U256 => 7
  | .F32 => 8
  | .F64 => 9
  | .Int => 10
  | .Str => 11
  | .Bytes => 12
  | .Named _ => 13
  | .LiteralRange _ _ => 14
  | .Any => 15
  | .Conflict => 16
  | .MachineStep _ => 17
  | .MachineTapes _ => 18
  | .Generic _ _ => 19
  | .Tuple _ _ => 20
def __kayo_tag_KTypeList : KTypeList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KType (x y : KType) : Bool :=
  match x, y with
  | .Unit, .Unit => false
  | .Bool, .Bool => false
  | .U8, .U8 => false
  | .U16, .U16 => false
  | .U32, .U32 => false
  | .U64, .U64 => false
  | .I64, .I64 => false
  | .U256, .U256 => false
  | .F32, .F32 => false
  | .F64, .F64 => false
  | .Int, .Int => false
  | .Str, .Str => false
  | .Bytes, .Bytes => false
  | .Named a0, .Named b0 => (KayoKeyOrd.kLt a0 b0)
  | .LiteralRange a0 a1, .LiteralRange b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Any, .Any => false
  | .Conflict, .Conflict => false
  | .MachineStep a0, .MachineStep b0 => (__kayo_lt_KType a0 b0)
  | .MachineTapes a0, .MachineTapes b0 => (__kayo_lt_KType a0 b0)
  | .Generic a0 a1, .Generic b0 b1 => (if (a0 == b0) then (__kayo_lt_KTypeList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (__kayo_lt_KTypeList a1 b1) else (__kayo_lt_KType a0 b0))
  | x', y' => __kayo_tag_KType x' < __kayo_tag_KType y'
termination_by structural x
def __kayo_lt_KTypeList (x y : KTypeList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KType a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KTypeList a1 b1) else (__kayo_lt_KType a0 b0))
  | x', y' => __kayo_tag_KTypeList x' < __kayo_tag_KTypeList y'
termination_by structural x
end
instance : KayoKeyOrd KType := ⟨__kayo_lt_KType⟩
instance : KayoKeyOrd KTypeList := ⟨__kayo_lt_KTypeList⟩
inductive KEffectBind where
  | Bind : String → String → KEffectBind
def __kayo_canon_KEffectBind (x : KEffectBind) : String :=
  match x with
  | .Bind a0 a1 => "ctor(KEffectBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KEffectBind := ⟨__kayo_canon_KEffectBind⟩
instance : Repr KEffectBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KEffectBind (x y : KEffectBind) : Bool :=
  match x, y with
  | .Bind a0 a1, .Bind b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KEffectBind := ⟨__kayo_eq_KEffectBind⟩
def __kayo_lt_KEffectBind (x y : KEffectBind) : Bool :=
  match x, y with
  | .Bind a0 a1, .Bind b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KEffectBind := ⟨__kayo_lt_KEffectBind⟩
inductive KEffectBindList where
  | Nil : KEffectBindList
  | One : String → String → KEffectBindList
  | Single : KEffectBind → KEffectBindList
  | Cons : KEffectBind → KEffectBindList → KEffectBindList
mutual
def __kayo_canon_KEffectBindList (x : KEffectBindList) : String :=
  match x with
  | .Nil => "ctor(KEffectBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .One a0 a1 => "ctor(KEffectBindList::One(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Single a0 => "ctor(KEffectBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KEffectBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KEffectBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KEffectBindList := ⟨__kayo_canon_KEffectBindList⟩
instance : Repr KEffectBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KEffectBindList (x y : KEffectBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .One a0 a1, .One b0 b1 => (a0 == b0) && (a1 == b1)
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KEffectBindList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KEffectBindList := ⟨__kayo_eq_KEffectBindList⟩
def __kayo_tag_KEffectBindList : KEffectBindList → Nat
  | .Nil => 0
  | .One _ _ => 1
  | .Single _ => 2
  | .Cons _ _ => 3
mutual
def __kayo_lt_KEffectBindList (x y : KEffectBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .One a0 a1, .One b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KEffectBindList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KEffectBindList x' < __kayo_tag_KEffectBindList y'
termination_by structural x
end
instance : KayoKeyOrd KEffectBindList := ⟨__kayo_lt_KEffectBindList⟩
inductive KBitField where
  | Lit : Int → Int → KBitField
  | HexLit : String → Int → KBitField
  | Var : String → Int → KBitField
def __kayo_canon_KBitField (x : KBitField) : String :=
  match x with
  | .Lit a0 a1 => "ctor(KBitField::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .HexLit a0 a1 => "ctor(KBitField::HexLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Var a0 a1 => "ctor(KBitField::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KBitField := ⟨__kayo_canon_KBitField⟩
instance : Repr KBitField where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KBitField (x y : KBitField) : Bool :=
  match x, y with
  | .Lit a0 a1, .Lit b0 b1 => (a0 == b0) && (a1 == b1)
  | .HexLit a0 a1, .HexLit b0 b1 => (a0 == b0) && (a1 == b1)
  | .Var a0 a1, .Var b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KBitField := ⟨__kayo_eq_KBitField⟩
def __kayo_tag_KBitField : KBitField → Nat
  | .Lit _ _ => 0
  | .HexLit _ _ => 1
  | .Var _ _ => 2
def __kayo_lt_KBitField (x y : KBitField) : Bool :=
  match x, y with
  | .Lit a0 a1, .Lit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .HexLit a0 a1, .HexLit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Var a0 a1, .Var b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KBitField x' < __kayo_tag_KBitField y'
instance : KayoKeyOrd KBitField := ⟨__kayo_lt_KBitField⟩
inductive KBitFieldList where
  | Nil : KBitFieldList
  | Single : KBitField → KBitFieldList
  | Cons : KBitField → KBitFieldList → KBitFieldList
mutual
def __kayo_canon_KBitFieldList (x : KBitFieldList) : String :=
  match x with
  | .Nil => "ctor(KBitFieldList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KBitFieldList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KBitFieldList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBitFieldList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KBitFieldList := ⟨__kayo_canon_KBitFieldList⟩
instance : Repr KBitFieldList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KBitFieldList (x y : KBitFieldList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KBitFieldList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KBitFieldList := ⟨__kayo_eq_KBitFieldList⟩
def __kayo_tag_KBitFieldList : KBitFieldList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KBitFieldList (x y : KBitFieldList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KBitFieldList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KBitFieldList x' < __kayo_tag_KBitFieldList y'
termination_by structural x
end
instance : KayoKeyOrd KBitFieldList := ⟨__kayo_lt_KBitFieldList⟩
mutual
inductive KFieldPat where
  | Shorthand : String → KFieldPat
  | Field : String → KPat → KFieldPat
inductive KFieldPatList where
  | Nil : KFieldPatList
  | Rest : KFieldPatList
  | Single : KFieldPat → KFieldPatList
  | Cons : KFieldPat → KFieldPatList → KFieldPatList
inductive KListPatElem where
  | Elem : KPat → KListPatElem
  | RestWild : KListPatElem
  | RestBind : String → KListPatElem
inductive KListPatElemList where
  | Nil : KListPatElemList
  | Single : KListPatElem → KListPatElemList
  | Cons : KListPatElem → KListPatElemList → KListPatElemList
inductive KPat where
  | Wild : KPat
  | Var : String → KPat
  | IntLit : Int → KPat
  | DecLit : Int → KPat
  | HexLit : String → KPat
  | FloatLit : String → KPat
  | BoolTrue : KPat
  | BoolFalse : KPat
  | StrLit : String → KPat
  | Unit : KPat
  | Tuple : KPat → KPatList → KPat
  | List : KListPatElemList → KPat
  | CtorTuple : String → String → KPatList → KPat
  | CtorStruct : String → String → KFieldPatList → KPat
  | CtorUnit : String → String → KPat
  | Struct : String → KFieldPatList → KPat
  | AnonStruct : KFieldPatList → KPat
  | Bits : KBitFieldList → KPat
  | At : String → KPat → KPat
  | Or : KPat → KPat → KPat
inductive KPatList where
  | Nil : KPatList
  | Single : KPat → KPatList
  | Cons : KPat → KPatList → KPatList
end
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
def __kayo_eq_KFieldPat (x y : KFieldPat) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (a0 == b0)
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (__kayo_eq_KPat a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldPatList (x y : KFieldPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Rest, .Rest => true
  | .Single a0, .Single b0 => (__kayo_eq_KFieldPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KFieldPat a0 b0) && (__kayo_eq_KFieldPatList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListPatElem (x y : KListPatElem) : Bool :=
  match x, y with
  | .Elem a0, .Elem b0 => (__kayo_eq_KPat a0 b0)
  | .RestWild, .RestWild => true
  | .RestBind a0, .RestBind b0 => (a0 == b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListPatElemList (x y : KListPatElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KListPatElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KListPatElem a0 b0) && (__kayo_eq_KListPatElemList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KPat (x y : KPat) : Bool :=
  match x, y with
  | .Wild, .Wild => true
  | .Var a0, .Var b0 => (a0 == b0)
  | .IntLit a0, .IntLit b0 => (a0 == b0)
  | .DecLit a0, .DecLit b0 => (a0 == b0)
  | .HexLit a0, .HexLit b0 => (a0 == b0)
  | .FloatLit a0, .FloatLit b0 => (a0 == b0)
  | .BoolTrue, .BoolTrue => true
  | .BoolFalse, .BoolFalse => true
  | .StrLit a0, .StrLit b0 => (a0 == b0)
  | .Unit, .Unit => true
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPatList a1 b1)
  | .List a0, .List b0 => (__kayo_eq_KListPatElemList a0 b0)
  | .CtorTuple a0 a1 a2, .CtorTuple b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KPatList a2 b2)
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KFieldPatList a2 b2)
  | .CtorUnit a0 a1, .CtorUnit b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (__kayo_eq_KFieldPatList a1 b1)
  | .AnonStruct a0, .AnonStruct b0 => (__kayo_eq_KFieldPatList a0 b0)
  | .Bits a0, .Bits b0 => (a0 == b0)
  | .At a0 a1, .At b0 b1 => (a0 == b0) && (__kayo_eq_KPat a1 b1)
  | .Or a0 a1, .Or b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPat a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KPatList (x y : KPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KPat a0 b0) && (__kayo_eq_KPatList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KFieldPat := ⟨__kayo_eq_KFieldPat⟩
instance : BEq KFieldPatList := ⟨__kayo_eq_KFieldPatList⟩
instance : BEq KListPatElem := ⟨__kayo_eq_KListPatElem⟩
instance : BEq KListPatElemList := ⟨__kayo_eq_KListPatElemList⟩
instance : BEq KPat := ⟨__kayo_eq_KPat⟩
instance : BEq KPatList := ⟨__kayo_eq_KPatList⟩
def __kayo_tag_KFieldPat : KFieldPat → Nat
  | .Shorthand _ => 0
  | .Field _ _ => 1
def __kayo_tag_KFieldPatList : KFieldPatList → Nat
  | .Nil => 0
  | .Rest => 1
  | .Single _ => 2
  | .Cons _ _ => 3
def __kayo_tag_KListPatElem : KListPatElem → Nat
  | .Elem _ => 0
  | .RestWild => 1
  | .RestBind _ => 2
def __kayo_tag_KListPatElemList : KListPatElemList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KPat : KPat → Nat
  | .Wild => 0
  | .Var _ => 1
  | .IntLit _ => 2
  | .DecLit _ => 3
  | .HexLit _ => 4
  | .FloatLit _ => 5
  | .BoolTrue => 6
  | .BoolFalse => 7
  | .StrLit _ => 8
  | .Unit => 9
  | .Tuple _ _ => 10
  | .List _ => 11
  | .CtorTuple _ _ _ => 12
  | .CtorStruct _ _ _ => 13
  | .CtorUnit _ _ => 14
  | .Struct _ _ => 15
  | .AnonStruct _ => 16
  | .Bits _ => 17
  | .At _ _ => 18
  | .Or _ _ => 19
def __kayo_tag_KPatList : KPatList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KFieldPat (x y : KFieldPat) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (KayoKeyOrd.kLt a0 b0)
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (__kayo_lt_KPat a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFieldPat x' < __kayo_tag_KFieldPat y'
termination_by structural x
def __kayo_lt_KFieldPatList (x y : KFieldPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Rest, .Rest => false
  | .Single a0, .Single b0 => (__kayo_lt_KFieldPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldPatList a1 b1) else (__kayo_lt_KFieldPat a0 b0))
  | x', y' => __kayo_tag_KFieldPatList x' < __kayo_tag_KFieldPatList y'
termination_by structural x
def __kayo_lt_KListPatElem (x y : KListPatElem) : Bool :=
  match x, y with
  | .Elem a0, .Elem b0 => (__kayo_lt_KPat a0 b0)
  | .RestWild, .RestWild => false
  | .RestBind a0, .RestBind b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KListPatElem x' < __kayo_tag_KListPatElem y'
termination_by structural x
def __kayo_lt_KListPatElemList (x y : KListPatElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KListPatElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KListPatElemList a1 b1) else (__kayo_lt_KListPatElem a0 b0))
  | x', y' => __kayo_tag_KListPatElemList x' < __kayo_tag_KListPatElemList y'
termination_by structural x
def __kayo_lt_KPat (x y : KPat) : Bool :=
  match x, y with
  | .Wild, .Wild => false
  | .Var a0, .Var b0 => (KayoKeyOrd.kLt a0 b0)
  | .IntLit a0, .IntLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .DecLit a0, .DecLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .HexLit a0, .HexLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatLit a0, .FloatLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .BoolTrue, .BoolTrue => false
  | .BoolFalse, .BoolFalse => false
  | .StrLit a0, .StrLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Unit, .Unit => false
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (__kayo_lt_KPatList a1 b1) else (__kayo_lt_KPat a0 b0))
  | .List a0, .List b0 => (__kayo_lt_KListPatElemList a0 b0)
  | .CtorTuple a0 a1 a2, .CtorTuple b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KPatList a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KFieldPatList a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .CtorUnit a0 a1, .CtorUnit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Struct a0 a1, .Struct b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldPatList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .AnonStruct a0, .AnonStruct b0 => (__kayo_lt_KFieldPatList a0 b0)
  | .Bits a0, .Bits b0 => (KayoKeyOrd.kLt a0 b0)
  | .At a0 a1, .At b0 b1 => (if (a0 == b0) then (__kayo_lt_KPat a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Or a0 a1, .Or b0 b1 => (if (a0 == b0) then (__kayo_lt_KPat a1 b1) else (__kayo_lt_KPat a0 b0))
  | x', y' => __kayo_tag_KPat x' < __kayo_tag_KPat y'
termination_by structural x
def __kayo_lt_KPatList (x y : KPatList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KPat a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KPatList a1 b1) else (__kayo_lt_KPat a0 b0))
  | x', y' => __kayo_tag_KPatList x' < __kayo_tag_KPatList y'
termination_by structural x
end
instance : KayoKeyOrd KFieldPat := ⟨__kayo_lt_KFieldPat⟩
instance : KayoKeyOrd KFieldPatList := ⟨__kayo_lt_KFieldPatList⟩
instance : KayoKeyOrd KListPatElem := ⟨__kayo_lt_KListPatElem⟩
instance : KayoKeyOrd KListPatElemList := ⟨__kayo_lt_KListPatElemList⟩
instance : KayoKeyOrd KPat := ⟨__kayo_lt_KPat⟩
instance : KayoKeyOrd KPatList := ⟨__kayo_lt_KPatList⟩
inductive KStatePat where
  | Unit : String → KStatePat
  | Tuple : String → KPatList → KStatePat
  | Struct : String → KFieldPatList → KStatePat
def __kayo_canon_KStatePat (x : KStatePat) : String :=
  match x with
  | .Unit a0 => "ctor(KStatePat::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStatePat::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStatePat::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KStatePat := ⟨__kayo_canon_KStatePat⟩
instance : Repr KStatePat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KStatePat (x y : KStatePat) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KStatePat := ⟨__kayo_eq_KStatePat⟩
def __kayo_tag_KStatePat : KStatePat → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
def __kayo_lt_KStatePat (x y : KStatePat) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Struct a0 a1, .Struct b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KStatePat x' < __kayo_tag_KStatePat y'
instance : KayoKeyOrd KStatePat := ⟨__kayo_lt_KStatePat⟩
mutual
inductive KBlock where
  | Empty : KBlock
  | Tail : KExpr → KBlock
  | ExprSeq : KExpr → KBlock → KBlock
  | StmtSeq : KStmt → KBlock → KBlock
inductive KCondExpr where
  | Wrap : KExpr → KCondExpr
inductive KExpr where
  | Unconstrained : KType → KExpr
  | Unit : KExpr
  | IntLit : Int → KExpr
  | FixedLit : KType → Int → KExpr
  | HexLit : String → KExpr
  | FloatLit : String → KExpr
  | BoolTrue : KExpr
  | BoolFalse : KExpr
  | StrLit : String → KExpr
  | Var : String → KExpr
  | Block : KBlock → KExpr
  | Tuple : KExpr → KExprList → KExpr
  | List : KListElemList → KExpr
  | StructLit : String → KFieldInitList → KExpr
  | Call : String → KExprList → KExpr
  | QualPath : String → String → KExpr
  | QualCall : String → String → KExprList → KExpr
  | QualStruct : String → String → KFieldInitList → KExpr
  | MachineInit : String → KFieldInitList → KExpr
  | MachineRun : String → KFieldInitList → KExpr
  | Field : KExpr → String → KExpr
  | Index : KExpr → Int → KExpr
  | MethodCall : KExpr → String → KExprList → KExpr
  | Try : KExpr → KExpr
  | Handle : KExpr → KHandleArmList → KExpr
  | HandleEffect : KExpr → KEffectBindList → KExpr
  | IsPat : KExpr → KPat → KExpr
  | Neg : KExpr → KExpr
  | Not : KExpr → KExpr
  | Mul : KExpr → KExpr → KExpr
  | Div : KExpr → KExpr → KExpr
  | Rem : KExpr → KExpr → KExpr
  | Add : KExpr → KExpr → KExpr
  | Sub : KExpr → KExpr → KExpr
  | Concat : KExpr → KExpr → KExpr
  | Shl : KExpr → KExpr → KExpr
  | Shr : KExpr → KExpr → KExpr
  | BitAnd : KExpr → KExpr → KExpr
  | BitXor : KExpr → KExpr → KExpr
  | BitOr : KExpr → KExpr → KExpr
  | Eq : KExpr → KExpr → KExpr
  | Ne : KExpr → KExpr → KExpr
  | Lt : KExpr → KExpr → KExpr
  | Le : KExpr → KExpr → KExpr
  | Gt : KExpr → KExpr → KExpr
  | Ge : KExpr → KExpr → KExpr
  | And : KExpr → KExpr → KExpr
  | Or : KExpr → KExpr → KExpr
  | Implies : KExpr → KExpr → KExpr
  | Pipe : KExpr → KExpr → KExpr
  | If : KCondExpr → KBlock → (Option KExpr) → KExpr
  | Match : KCondExpr → KMatchArmList → KExpr
  | Lambda : KPatList → KExpr → KExpr
  | Forall : String → String → KExpr → KExpr
  | Exists : String → String → KExpr → KExpr
  | Let : KPat → (Option KType) → KExpr → KExpr → KExpr
inductive KExprList where
  | Nil : KExprList
  | Single : KExpr → KExprList
  | Cons : KExpr → KExprList → KExprList
inductive KFieldInit where
  | Shorthand : String → KFieldInit
  | Init : String → KExpr → KFieldInit
  | Spread : KExpr → KFieldInit
inductive KFieldInitList where
  | Nil : KFieldInitList
  | Single : KFieldInit → KFieldInitList
  | Cons : KFieldInit → KFieldInitList → KFieldInitList
inductive KHandleArm where
  | Arm : KStatePat → KExpr → KHandleArm
inductive KHandleArmList where
  | Nil : KHandleArmList
  | Single : KHandleArm → KHandleArmList
  | Cons : KHandleArm → KHandleArmList → KHandleArmList
inductive KListElem where
  | Expr : KExpr → KListElem
  | Spread : KExpr → KListElem
inductive KListElemList where
  | Nil : KListElemList
  | Single : KListElem → KListElemList
  | Cons : KListElem → KListElemList → KListElemList
inductive KMatchArm where
  | Arm : KPat → (Option KBlock) → KExpr → KMatchArm
inductive KMatchArmList where
  | Nil : KMatchArmList
  | Single : KMatchArm → KMatchArmList
  | Cons : KMatchArm → KMatchArmList → KMatchArmList
inductive KStmt where
  | Let : KPat → (Option KType) → KExpr → KStmt
  | Requires : KExpr → KStmt
  | Emit : KExpr → KStmt
  | Discard : KExpr → KStmt
  | Expr : KExpr → KStmt
end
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
  | .Tuple a0 a1 => "ctor(KExpr::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .List a0 => "ctor(KExpr::List(" ++ String.intercalate ", " [(__kayo_canon_KListElemList a0)] ++ "))"
  | .StructLit a0 a1 => "ctor(KExpr::StructLit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Call a0 a1 => "ctor(KExpr::Call(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExprList a1)] ++ "))"
  | .QualPath a0 a1 => "ctor(KExpr::QualPath(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .QualCall a0 a1 a2 => "ctor(KExpr::QualCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .QualStruct a0 a1 a2 => "ctor(KExpr::QualStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KFieldInitList a2)] ++ "))"
  | .MachineInit a0 a1 => "ctor(KExpr::MachineInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .MachineRun a0 a1 => "ctor(KExpr::MachineRun(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
  | .Field a0 a1 => "ctor(KExpr::Field(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Index a0 a1 => "ctor(KExpr::Index(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1)] ++ "))"
  | .MethodCall a0 a1 a2 => "ctor(KExpr::MethodCall(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (KayoCanon.kCanon a1), (__kayo_canon_KExprList a2)] ++ "))"
  | .Try a0 => "ctor(KExpr::Try(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Handle a0 a1 => "ctor(KExpr::Handle(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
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
  | .If a0 a1 a2 => "ctor(KExpr::If(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KBlock a1), (__kayo_canon_KBlock_nested0 a2)] ++ "))"
  | .Match a0 a1 => "ctor(KExpr::Match(" ++ String.intercalate ", " [(__kayo_canon_KCondExpr a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
  | .Lambda a0 a1 => "ctor(KExpr::Lambda(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Forall a0 a1 a2 => "ctor(KExpr::Forall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Exists a0 a1 a2 => "ctor(KExpr::Exists(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Let a0 a1 a2 a3 => "ctor(KExpr::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2), (__kayo_canon_KExpr a3)] ++ "))"
termination_by structural x
def __kayo_canon_KExprList (x : KExprList) : String :=
  match x with
  | .Nil => "ctor(KExprList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KExprList::Single(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KExprList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0), (__kayo_canon_KExprList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInit (x : KFieldInit) : String :=
  match x with
  | .Shorthand a0 => "ctor(KFieldInit::Shorthand(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Init a0 a1 => "ctor(KFieldInit::Init(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
  | .Spread a0 => "ctor(KFieldInit::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KFieldInitList (x : KFieldInitList) : String :=
  match x with
  | .Nil => "ctor(KFieldInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldInitList::Single(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldInitList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KFieldInit a0), (__kayo_canon_KFieldInitList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArm (x : KHandleArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KHandleArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KHandleArmList (x : KHandleArmList) : String :=
  match x with
  | .Nil => "ctor(KHandleArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHandleArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHandleArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KHandleArm a0), (__kayo_canon_KHandleArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KListElem (x : KListElem) : String :=
  match x with
  | .Expr a0 => "ctor(KListElem::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Spread a0 => "ctor(KListElem::Spread(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KListElemList (x : KListElemList) : String :=
  match x with
  | .Nil => "ctor(KListElemList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KListElemList::Single(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KListElemList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KListElem a0), (__kayo_canon_KListElemList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArm (x : KMatchArm) : String :=
  match x with
  | .Arm a0 a1 a2 => "ctor(KMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KBlock_nested1 a1), (__kayo_canon_KExpr a2)] ++ "))"
termination_by structural x
def __kayo_canon_KMatchArmList (x : KMatchArmList) : String :=
  match x with
  | .Nil => "ctor(KMatchArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KMatchArm a0), (__kayo_canon_KMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStmt (x : KStmt) : String :=
  match x with
  | .Let a0 a1 a2 => "ctor(KStmt::Let(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KExpr a2)] ++ "))"
  | .Requires a0 => "ctor(KStmt::Requires(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Emit a0 => "ctor(KStmt::Emit(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Discard a0 => "ctor(KStmt::Discard(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
  | .Expr a0 => "ctor(KStmt::Expr(" ++ String.intercalate ", " [(__kayo_canon_KExpr a0)] ++ "))"
termination_by structural x
def __kayo_canon_KBlock_nested0 (x : (Option KExpr)) : String :=
  match x with
  | none => "none"
  | some a => "some(" ++ (__kayo_canon_KExpr a) ++ ")"
termination_by structural x
def __kayo_canon_KBlock_nested1 (x : (Option KBlock)) : String :=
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
instance : KayoCanon KExprList := ⟨__kayo_canon_KExprList⟩
instance : Repr KExprList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInit := ⟨__kayo_canon_KFieldInit⟩
instance : Repr KFieldInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KFieldInitList := ⟨__kayo_canon_KFieldInitList⟩
instance : Repr KFieldInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArm := ⟨__kayo_canon_KHandleArm⟩
instance : Repr KHandleArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KHandleArmList := ⟨__kayo_canon_KHandleArmList⟩
instance : Repr KHandleArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElem := ⟨__kayo_canon_KListElem⟩
instance : Repr KListElem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KListElemList := ⟨__kayo_canon_KListElemList⟩
instance : Repr KListElemList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArm := ⟨__kayo_canon_KMatchArm⟩
instance : Repr KMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KMatchArmList := ⟨__kayo_canon_KMatchArmList⟩
instance : Repr KMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStmt := ⟨__kayo_canon_KStmt⟩
instance : Repr KStmt where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KBlock (x y : KBlock) : Bool :=
  match x, y with
  | .Empty, .Empty => true
  | .Tail a0, .Tail b0 => (__kayo_eq_KExpr a0 b0)
  | .ExprSeq a0 a1, .ExprSeq b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KBlock a1 b1)
  | .StmtSeq a0 a1, .StmtSeq b0 b1 => (__kayo_eq_KStmt a0 b0) && (__kayo_eq_KBlock a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KCondExpr (x y : KCondExpr) : Bool :=
  match x, y with
  | .Wrap a0, .Wrap b0 => (__kayo_eq_KExpr a0 b0)
termination_by structural x
def __kayo_eq_KExpr (x y : KExpr) : Bool :=
  match x, y with
  | .Unconstrained a0, .Unconstrained b0 => (a0 == b0)
  | .Unit, .Unit => true
  | .IntLit a0, .IntLit b0 => (a0 == b0)
  | .FixedLit a0 a1, .FixedLit b0 b1 => (a0 == b0) && (a1 == b1)
  | .HexLit a0, .HexLit b0 => (a0 == b0)
  | .FloatLit a0, .FloatLit b0 => (a0 == b0)
  | .BoolTrue, .BoolTrue => true
  | .BoolFalse, .BoolFalse => true
  | .StrLit a0, .StrLit b0 => (a0 == b0)
  | .Var a0, .Var b0 => (a0 == b0)
  | .Block a0, .Block b0 => (__kayo_eq_KBlock a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExprList a1 b1)
  | .List a0, .List b0 => (__kayo_eq_KListElemList a0 b0)
  | .StructLit a0 a1, .StructLit b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .Call a0 a1, .Call b0 b1 => (a0 == b0) && (__kayo_eq_KExprList a1 b1)
  | .QualPath a0 a1, .QualPath b0 b1 => (a0 == b0) && (a1 == b1)
  | .QualCall a0 a1 a2, .QualCall b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExprList a2 b2)
  | .QualStruct a0 a1 a2, .QualStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KFieldInitList a2 b2)
  | .MachineInit a0 a1, .MachineInit b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .MachineRun a0 a1, .MachineRun b0 b1 => (a0 == b0) && (__kayo_eq_KFieldInitList a1 b1)
  | .Field a0 a1, .Field b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .Index a0 a1, .Index b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .MethodCall a0 a1 a2, .MethodCall b0 b1 b2 => (__kayo_eq_KExpr a0 b0) && (a1 == b1) && (__kayo_eq_KExprList a2 b2)
  | .Try a0, .Try b0 => (__kayo_eq_KExpr a0 b0)
  | .Handle a0 a1, .Handle b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KHandleArmList a1 b1)
  | .HandleEffect a0 a1, .HandleEffect b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .IsPat a0 a1, .IsPat b0 b1 => (__kayo_eq_KExpr a0 b0) && (a1 == b1)
  | .Neg a0, .Neg b0 => (__kayo_eq_KExpr a0 b0)
  | .Not a0, .Not b0 => (__kayo_eq_KExpr a0 b0)
  | .Mul a0 a1, .Mul b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Div a0 a1, .Div b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Rem a0 a1, .Rem b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Add a0 a1, .Add b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Sub a0 a1, .Sub b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Concat a0 a1, .Concat b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Shl a0 a1, .Shl b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Shr a0 a1, .Shr b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitAnd a0 a1, .BitAnd b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitXor a0 a1, .BitXor b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .BitOr a0 a1, .BitOr b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Eq a0 a1, .Eq b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Ne a0 a1, .Ne b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Lt a0 a1, .Lt b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Le a0 a1, .Le b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Gt a0 a1, .Gt b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Ge a0 a1, .Ge b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .And a0 a1, .And b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Or a0 a1, .Or b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Implies a0 a1, .Implies b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .Pipe a0 a1, .Pipe b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExpr a1 b1)
  | .If a0 a1 a2, .If b0 b1 b2 => (__kayo_eq_KCondExpr a0 b0) && (__kayo_eq_KBlock a1 b1) && (__kayo_eq_KBlock_nested0 a2 b2)
  | .Match a0 a1, .Match b0 b1 => (__kayo_eq_KCondExpr a0 b0) && (__kayo_eq_KMatchArmList a1 b1)
  | .Lambda a0 a1, .Lambda b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
  | .Forall a0 a1 a2, .Forall b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Exists a0 a1 a2, .Exists b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Let a0 a1 a2 a3, .Let b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2) && (__kayo_eq_KExpr a3 b3)
  | _, _ => false
termination_by structural x
def __kayo_eq_KExprList (x y : KExprList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KExpr a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KExpr a0 b0) && (__kayo_eq_KExprList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldInit (x y : KFieldInit) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (a0 == b0)
  | .Init a0 a1, .Init b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
  | .Spread a0, .Spread b0 => (__kayo_eq_KExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFieldInitList (x y : KFieldInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KFieldInit a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KFieldInit a0 b0) && (__kayo_eq_KFieldInitList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KHandleArm (x y : KHandleArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (__kayo_eq_KExpr a1 b1)
termination_by structural x
def __kayo_eq_KHandleArmList (x y : KHandleArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KHandleArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KHandleArm a0 b0) && (__kayo_eq_KHandleArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListElem (x y : KListElem) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (__kayo_eq_KExpr a0 b0)
  | .Spread a0, .Spread b0 => (__kayo_eq_KExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KListElemList (x y : KListElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KListElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KListElem a0 b0) && (__kayo_eq_KListElemList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KMatchArm (x y : KMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1 a2, .Arm b0 b1 b2 => (a0 == b0) && (__kayo_eq_KBlock_nested1 a1 b1) && (__kayo_eq_KExpr a2 b2)
termination_by structural x
def __kayo_eq_KMatchArmList (x y : KMatchArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (__kayo_eq_KMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KMatchArm a0 b0) && (__kayo_eq_KMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KStmt (x y : KStmt) : Bool :=
  match x, y with
  | .Let a0 a1 a2, .Let b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KExpr a2 b2)
  | .Requires a0, .Requires b0 => (__kayo_eq_KExpr a0 b0)
  | .Emit a0, .Emit b0 => (__kayo_eq_KExpr a0 b0)
  | .Discard a0, .Discard b0 => (__kayo_eq_KExpr a0 b0)
  | .Expr a0, .Expr b0 => (__kayo_eq_KExpr a0 b0)
  | _, _ => false
termination_by structural x
def __kayo_eq_KBlock_nested0 (x y : (Option KExpr)) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => (__kayo_eq_KExpr a b)
  | _, _ => false
termination_by structural x
def __kayo_eq_KBlock_nested1 (x y : (Option KBlock)) : Bool :=
  match x, y with
  | none, none => true
  | some a, some b => (__kayo_eq_KBlock a b)
  | _, _ => false
termination_by structural x
end
instance : BEq KBlock := ⟨__kayo_eq_KBlock⟩
instance : BEq KCondExpr := ⟨__kayo_eq_KCondExpr⟩
instance : BEq KExpr := ⟨__kayo_eq_KExpr⟩
instance : BEq KExprList := ⟨__kayo_eq_KExprList⟩
instance : BEq KFieldInit := ⟨__kayo_eq_KFieldInit⟩
instance : BEq KFieldInitList := ⟨__kayo_eq_KFieldInitList⟩
instance : BEq KHandleArm := ⟨__kayo_eq_KHandleArm⟩
instance : BEq KHandleArmList := ⟨__kayo_eq_KHandleArmList⟩
instance : BEq KListElem := ⟨__kayo_eq_KListElem⟩
instance : BEq KListElemList := ⟨__kayo_eq_KListElemList⟩
instance : BEq KMatchArm := ⟨__kayo_eq_KMatchArm⟩
instance : BEq KMatchArmList := ⟨__kayo_eq_KMatchArmList⟩
instance : BEq KStmt := ⟨__kayo_eq_KStmt⟩
def __kayo_tag_KBlock : KBlock → Nat
  | .Empty => 0
  | .Tail _ => 1
  | .ExprSeq _ _ => 2
  | .StmtSeq _ _ => 3
def __kayo_tag_KExpr : KExpr → Nat
  | .Unconstrained _ => 0
  | .Unit => 1
  | .IntLit _ => 2
  | .FixedLit _ _ => 3
  | .HexLit _ => 4
  | .FloatLit _ => 5
  | .BoolTrue => 6
  | .BoolFalse => 7
  | .StrLit _ => 8
  | .Var _ => 9
  | .Block _ => 10
  | .Tuple _ _ => 11
  | .List _ => 12
  | .StructLit _ _ => 13
  | .Call _ _ => 14
  | .QualPath _ _ => 15
  | .QualCall _ _ _ => 16
  | .QualStruct _ _ _ => 17
  | .MachineInit _ _ => 18
  | .MachineRun _ _ => 19
  | .Field _ _ => 20
  | .Index _ _ => 21
  | .MethodCall _ _ _ => 22
  | .Try _ => 23
  | .Handle _ _ => 24
  | .HandleEffect _ _ => 25
  | .IsPat _ _ => 26
  | .Neg _ => 27
  | .Not _ => 28
  | .Mul _ _ => 29
  | .Div _ _ => 30
  | .Rem _ _ => 31
  | .Add _ _ => 32
  | .Sub _ _ => 33
  | .Concat _ _ => 34
  | .Shl _ _ => 35
  | .Shr _ _ => 36
  | .BitAnd _ _ => 37
  | .BitXor _ _ => 38
  | .BitOr _ _ => 39
  | .Eq _ _ => 40
  | .Ne _ _ => 41
  | .Lt _ _ => 42
  | .Le _ _ => 43
  | .Gt _ _ => 44
  | .Ge _ _ => 45
  | .And _ _ => 46
  | .Or _ _ => 47
  | .Implies _ _ => 48
  | .Pipe _ _ => 49
  | .If _ _ _ => 50
  | .Match _ _ => 51
  | .Lambda _ _ => 52
  | .Forall _ _ _ => 53
  | .Exists _ _ _ => 54
  | .Let _ _ _ _ => 55
def __kayo_tag_KExprList : KExprList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KFieldInit : KFieldInit → Nat
  | .Shorthand _ => 0
  | .Init _ _ => 1
  | .Spread _ => 2
def __kayo_tag_KFieldInitList : KFieldInitList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KHandleArmList : KHandleArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KListElem : KListElem → Nat
  | .Expr _ => 0
  | .Spread _ => 1
def __kayo_tag_KListElemList : KListElemList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KMatchArmList : KMatchArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
def __kayo_tag_KStmt : KStmt → Nat
  | .Let _ _ _ => 0
  | .Requires _ => 1
  | .Emit _ => 2
  | .Discard _ => 3
  | .Expr _ => 4
mutual
def __kayo_lt_KBlock (x y : KBlock) : Bool :=
  match x, y with
  | .Empty, .Empty => false
  | .Tail a0, .Tail b0 => (__kayo_lt_KExpr a0 b0)
  | .ExprSeq a0 a1, .ExprSeq b0 b1 => (if (a0 == b0) then (__kayo_lt_KBlock a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .StmtSeq a0 a1, .StmtSeq b0 b1 => (if (a0 == b0) then (__kayo_lt_KBlock a1 b1) else (__kayo_lt_KStmt a0 b0))
  | x', y' => __kayo_tag_KBlock x' < __kayo_tag_KBlock y'
termination_by structural x
def __kayo_lt_KCondExpr (x y : KCondExpr) : Bool :=
  match x, y with
  | .Wrap a0, .Wrap b0 => (__kayo_lt_KExpr a0 b0)
termination_by structural x
def __kayo_lt_KExpr (x y : KExpr) : Bool :=
  match x, y with
  | .Unconstrained a0, .Unconstrained b0 => (KayoKeyOrd.kLt a0 b0)
  | .Unit, .Unit => false
  | .IntLit a0, .IntLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .FixedLit a0 a1, .FixedLit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .HexLit a0, .HexLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .FloatLit a0, .FloatLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .BoolTrue, .BoolTrue => false
  | .BoolFalse, .BoolFalse => false
  | .StrLit a0, .StrLit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Var a0, .Var b0 => (KayoKeyOrd.kLt a0 b0)
  | .Block a0, .Block b0 => (__kayo_lt_KBlock a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (__kayo_lt_KExprList a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .List a0, .List b0 => (__kayo_lt_KListElemList a0 b0)
  | .StructLit a0 a1, .StructLit b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldInitList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Call a0 a1, .Call b0 b1 => (if (a0 == b0) then (__kayo_lt_KExprList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .QualPath a0 a1, .QualPath b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .QualCall a0 a1 a2, .QualCall b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExprList a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .QualStruct a0 a1 a2, .QualStruct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KFieldInitList a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .MachineInit a0 a1, .MachineInit b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldInitList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .MachineRun a0 a1, .MachineRun b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldInitList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Index a0 a1, .Index b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .MethodCall a0 a1 a2, .MethodCall b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExprList a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (__kayo_lt_KExpr a0 b0))
  | .Try a0, .Try b0 => (__kayo_lt_KExpr a0 b0)
  | .Handle a0 a1, .Handle b0 b1 => (if (a0 == b0) then (__kayo_lt_KHandleArmList a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .HandleEffect a0 a1, .HandleEffect b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .IsPat a0 a1, .IsPat b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Neg a0, .Neg b0 => (__kayo_lt_KExpr a0 b0)
  | .Not a0, .Not b0 => (__kayo_lt_KExpr a0 b0)
  | .Mul a0 a1, .Mul b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Div a0 a1, .Div b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Rem a0 a1, .Rem b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Add a0 a1, .Add b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Sub a0 a1, .Sub b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Concat a0 a1, .Concat b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Shl a0 a1, .Shl b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Shr a0 a1, .Shr b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .BitAnd a0 a1, .BitAnd b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .BitXor a0 a1, .BitXor b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .BitOr a0 a1, .BitOr b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Eq a0 a1, .Eq b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Ne a0 a1, .Ne b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Lt a0 a1, .Lt b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Le a0 a1, .Le b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Gt a0 a1, .Gt b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Ge a0 a1, .Ge b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .And a0 a1, .And b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Or a0 a1, .Or b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Implies a0 a1, .Implies b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .Pipe a0 a1, .Pipe b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (__kayo_lt_KExpr a0 b0))
  | .If a0 a1 a2, .If b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KBlock_nested0 a2 b2) else (__kayo_lt_KBlock a1 b1)) else (__kayo_lt_KCondExpr a0 b0))
  | .Match a0 a1, .Match b0 b1 => (if (a0 == b0) then (__kayo_lt_KMatchArmList a1 b1) else (__kayo_lt_KCondExpr a0 b0))
  | .Lambda a0 a1, .Lambda b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Forall a0 a1 a2, .Forall b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExpr a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Exists a0 a1 a2, .Exists b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExpr a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Let a0 a1 a2 a3, .Let b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (__kayo_lt_KExpr a3 b3) else (__kayo_lt_KExpr a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KExpr x' < __kayo_tag_KExpr y'
termination_by structural x
def __kayo_lt_KExprList (x y : KExprList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KExpr a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KExprList a1 b1) else (__kayo_lt_KExpr a0 b0))
  | x', y' => __kayo_tag_KExprList x' < __kayo_tag_KExprList y'
termination_by structural x
def __kayo_lt_KFieldInit (x y : KFieldInit) : Bool :=
  match x, y with
  | .Shorthand a0, .Shorthand b0 => (KayoKeyOrd.kLt a0 b0)
  | .Init a0 a1, .Init b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Spread a0, .Spread b0 => (__kayo_lt_KExpr a0 b0)
  | x', y' => __kayo_tag_KFieldInit x' < __kayo_tag_KFieldInit y'
termination_by structural x
def __kayo_lt_KFieldInitList (x y : KFieldInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KFieldInit a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldInitList a1 b1) else (__kayo_lt_KFieldInit a0 b0))
  | x', y' => __kayo_tag_KFieldInitList x' < __kayo_tag_KFieldInitList y'
termination_by structural x
def __kayo_lt_KHandleArm (x y : KHandleArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (if (a0 == b0) then (__kayo_lt_KExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_KHandleArmList (x y : KHandleArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KHandleArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KHandleArmList a1 b1) else (__kayo_lt_KHandleArm a0 b0))
  | x', y' => __kayo_tag_KHandleArmList x' < __kayo_tag_KHandleArmList y'
termination_by structural x
def __kayo_lt_KListElem (x y : KListElem) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (__kayo_lt_KExpr a0 b0)
  | .Spread a0, .Spread b0 => (__kayo_lt_KExpr a0 b0)
  | x', y' => __kayo_tag_KListElem x' < __kayo_tag_KListElem y'
termination_by structural x
def __kayo_lt_KListElemList (x y : KListElemList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KListElem a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KListElemList a1 b1) else (__kayo_lt_KListElem a0 b0))
  | x', y' => __kayo_tag_KListElemList x' < __kayo_tag_KListElemList y'
termination_by structural x
def __kayo_lt_KMatchArm (x y : KMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1 a2, .Arm b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExpr a2 b2) else (__kayo_lt_KBlock_nested1 a1 b1)) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_KMatchArmList (x y : KMatchArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (__kayo_lt_KMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KMatchArmList a1 b1) else (__kayo_lt_KMatchArm a0 b0))
  | x', y' => __kayo_tag_KMatchArmList x' < __kayo_tag_KMatchArmList y'
termination_by structural x
def __kayo_lt_KStmt (x y : KStmt) : Bool :=
  match x, y with
  | .Let a0 a1 a2, .Let b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KExpr a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Requires a0, .Requires b0 => (__kayo_lt_KExpr a0 b0)
  | .Emit a0, .Emit b0 => (__kayo_lt_KExpr a0 b0)
  | .Discard a0, .Discard b0 => (__kayo_lt_KExpr a0 b0)
  | .Expr a0, .Expr b0 => (__kayo_lt_KExpr a0 b0)
  | x', y' => __kayo_tag_KStmt x' < __kayo_tag_KStmt y'
termination_by structural x
def __kayo_lt_KBlock_nested0 (x y : (Option KExpr)) : Bool :=
  match x, y with
  | some a, some b => (__kayo_lt_KExpr a b)
  | some _, none => true
  | none, _ => false
termination_by structural x
def __kayo_lt_KBlock_nested1 (x y : (Option KBlock)) : Bool :=
  match x, y with
  | some a, some b => (__kayo_lt_KBlock a b)
  | some _, none => true
  | none, _ => false
termination_by structural x
end
instance : KayoKeyOrd KBlock := ⟨__kayo_lt_KBlock⟩
instance : KayoKeyOrd KCondExpr := ⟨__kayo_lt_KCondExpr⟩
instance : KayoKeyOrd KExpr := ⟨__kayo_lt_KExpr⟩
instance : KayoKeyOrd KExprList := ⟨__kayo_lt_KExprList⟩
instance : KayoKeyOrd KFieldInit := ⟨__kayo_lt_KFieldInit⟩
instance : KayoKeyOrd KFieldInitList := ⟨__kayo_lt_KFieldInitList⟩
instance : KayoKeyOrd KHandleArm := ⟨__kayo_lt_KHandleArm⟩
instance : KayoKeyOrd KHandleArmList := ⟨__kayo_lt_KHandleArmList⟩
instance : KayoKeyOrd KListElem := ⟨__kayo_lt_KListElem⟩
instance : KayoKeyOrd KListElemList := ⟨__kayo_lt_KListElemList⟩
instance : KayoKeyOrd KMatchArm := ⟨__kayo_lt_KMatchArm⟩
instance : KayoKeyOrd KMatchArmList := ⟨__kayo_lt_KMatchArmList⟩
instance : KayoKeyOrd KStmt := ⟨__kayo_lt_KStmt⟩
inductive KParam where
  | Param : String → KType → KParam
def __kayo_canon_KParam (x : KParam) : String :=
  match x with
  | .Param a0 a1 => "ctor(KParam::Param(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KParam := ⟨__kayo_canon_KParam⟩
instance : Repr KParam where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KParam (x y : KParam) : Bool :=
  match x, y with
  | .Param a0 a1, .Param b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KParam := ⟨__kayo_eq_KParam⟩
def __kayo_lt_KParam (x y : KParam) : Bool :=
  match x, y with
  | .Param a0 a1, .Param b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KParam := ⟨__kayo_lt_KParam⟩
inductive KParamList where
  | Nil : KParamList
  | Single : KParam → KParamList
  | Cons : KParam → KParamList → KParamList
mutual
def __kayo_canon_KParamList (x : KParamList) : String :=
  match x with
  | .Nil => "ctor(KParamList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KParamList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KParamList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KParamList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KParamList := ⟨__kayo_canon_KParamList⟩
instance : Repr KParamList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KParamList (x y : KParamList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KParamList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KParamList := ⟨__kayo_eq_KParamList⟩
def __kayo_tag_KParamList : KParamList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KParamList (x y : KParamList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KParamList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KParamList x' < __kayo_tag_KParamList y'
termination_by structural x
end
instance : KayoKeyOrd KParamList := ⟨__kayo_lt_KParamList⟩
inductive KTapeDiff where
  | Read : String → KPat → KTapeDiff
  | Write : String → KPat → KExpr → KTapeDiff
def __kayo_canon_KTapeDiff (x : KTapeDiff) : String :=
  match x with
  | .Read a0 a1 => "ctor(KTapeDiff::Read(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Write a0 a1 a2 => "ctor(KTapeDiff::Write(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTapeDiff := ⟨__kayo_canon_KTapeDiff⟩
instance : Repr KTapeDiff where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeDiff (x y : KTapeDiff) : Bool :=
  match x, y with
  | .Read a0 a1, .Read b0 b1 => (a0 == b0) && (a1 == b1)
  | .Write a0 a1 a2, .Write b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | _, _ => false
instance : BEq KTapeDiff := ⟨__kayo_eq_KTapeDiff⟩
def __kayo_tag_KTapeDiff : KTapeDiff → Nat
  | .Read _ _ => 0
  | .Write _ _ _ => 1
def __kayo_lt_KTapeDiff (x y : KTapeDiff) : Bool :=
  match x, y with
  | .Read a0 a1, .Read b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Write a0 a1 a2, .Write b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTapeDiff x' < __kayo_tag_KTapeDiff y'
instance : KayoKeyOrd KTapeDiff := ⟨__kayo_lt_KTapeDiff⟩
inductive KTapeDiffList where
  | Nil : KTapeDiffList
  | Single : KTapeDiff → KTapeDiffList
  | Cons : KTapeDiff → KTapeDiffList → KTapeDiffList
mutual
def __kayo_canon_KTapeDiffList (x : KTapeDiffList) : String :=
  match x with
  | .Nil => "ctor(KTapeDiffList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDiffList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDiffList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDiffList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDiffList := ⟨__kayo_canon_KTapeDiffList⟩
instance : Repr KTapeDiffList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeDiffList (x y : KTapeDiffList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeDiffList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeDiffList := ⟨__kayo_eq_KTapeDiffList⟩
def __kayo_tag_KTapeDiffList : KTapeDiffList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KTapeDiffList (x y : KTapeDiffList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KTapeDiffList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTapeDiffList x' < __kayo_tag_KTapeDiffList y'
termination_by structural x
end
instance : KayoKeyOrd KTapeDiffList := ⟨__kayo_lt_KTapeDiffList⟩
inductive KRuleSecondBrace where
  | None : KRuleSecondBrace
  | Diffs : KTapeDiffList → KRuleSecondBrace
def __kayo_canon_KRuleSecondBrace (x : KRuleSecondBrace) : String :=
  match x with
  | .None => "ctor(KRuleSecondBrace::None" ++ String.intercalate ", " [] ++ ")"
  | .Diffs a0 => "ctor(KRuleSecondBrace::Diffs(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KRuleSecondBrace := ⟨__kayo_canon_KRuleSecondBrace⟩
instance : Repr KRuleSecondBrace where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleSecondBrace (x y : KRuleSecondBrace) : Bool :=
  match x, y with
  | .None, .None => true
  | .Diffs a0, .Diffs b0 => (a0 == b0)
  | _, _ => false
instance : BEq KRuleSecondBrace := ⟨__kayo_eq_KRuleSecondBrace⟩
def __kayo_tag_KRuleSecondBrace : KRuleSecondBrace → Nat
  | .None => 0
  | .Diffs _ => 1
def __kayo_lt_KRuleSecondBrace (x y : KRuleSecondBrace) : Bool :=
  match x, y with
  | .None, .None => false
  | .Diffs a0, .Diffs b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KRuleSecondBrace x' < __kayo_tag_KRuleSecondBrace y'
instance : KayoKeyOrd KRuleSecondBrace := ⟨__kayo_lt_KRuleSecondBrace⟩
mutual
inductive KStateExpr where
  | Unit : String → KStateExpr
  | Tuple : String → KExprList → KStateExpr
  | Struct : String → KFieldInitList → KStateExpr
  | If : KCondExpr → KStateExpr → KStateExpr → KStateExpr
  | Match : KCondExpr → KStateMatchArmList → KStateExpr
inductive KStateMatchArm where
  | Arm : KPat → KStateExpr → KStateMatchArm
inductive KStateMatchArmList where
  | Single : KStateMatchArm → KStateMatchArmList
  | Cons : KStateMatchArm → KStateMatchArmList → KStateMatchArmList
end
mutual
def __kayo_canon_KStateExpr (x : KStateExpr) : String :=
  match x with
  | .Unit a0 => "ctor(KStateExpr::Unit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KStateExpr::Tuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Struct a0 a1 => "ctor(KStateExpr::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .If a0 a1 a2 => "ctor(KStateExpr::If(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1), (__kayo_canon_KStateExpr a2)] ++ "))"
  | .Match a0 a1 => "ctor(KStateExpr::Match(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArm (x : KStateMatchArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KStateMatchArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStateExpr a1)] ++ "))"
termination_by structural x
def __kayo_canon_KStateMatchArmList (x : KStateMatchArmList) : String :=
  match x with
  | .Single a0 => "ctor(KStateMatchArmList::Single(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KStateMatchArmList::Cons(" ++ String.intercalate ", " [(__kayo_canon_KStateMatchArm a0), (__kayo_canon_KStateMatchArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KStateExpr := ⟨__kayo_canon_KStateExpr⟩
instance : Repr KStateExpr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArm := ⟨__kayo_canon_KStateMatchArm⟩
instance : Repr KStateMatchArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
instance : KayoCanon KStateMatchArmList := ⟨__kayo_canon_KStateMatchArmList⟩
instance : Repr KStateMatchArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KStateExpr (x y : KStateExpr) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | .If a0 a1 a2, .If b0 b1 b2 => (a0 == b0) && (__kayo_eq_KStateExpr a1 b1) && (__kayo_eq_KStateExpr a2 b2)
  | .Match a0 a1, .Match b0 b1 => (a0 == b0) && (__kayo_eq_KStateMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KStateMatchArm (x y : KStateMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (__kayo_eq_KStateExpr a1 b1)
termination_by structural x
def __kayo_eq_KStateMatchArmList (x y : KStateMatchArmList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (__kayo_eq_KStateMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (__kayo_eq_KStateMatchArm a0 b0) && (__kayo_eq_KStateMatchArmList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KStateExpr := ⟨__kayo_eq_KStateExpr⟩
instance : BEq KStateMatchArm := ⟨__kayo_eq_KStateMatchArm⟩
instance : BEq KStateMatchArmList := ⟨__kayo_eq_KStateMatchArmList⟩
def __kayo_tag_KStateExpr : KStateExpr → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
  | .If _ _ _ => 3
  | .Match _ _ => 4
def __kayo_tag_KStateMatchArmList : KStateMatchArmList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_lt_KStateExpr (x y : KStateExpr) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Struct a0 a1, .Struct b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .If a0 a1 a2, .If b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KStateExpr a2 b2) else (__kayo_lt_KStateExpr a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Match a0 a1, .Match b0 b1 => (if (a0 == b0) then (__kayo_lt_KStateMatchArmList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KStateExpr x' < __kayo_tag_KStateExpr y'
termination_by structural x
def __kayo_lt_KStateMatchArm (x y : KStateMatchArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (if (a0 == b0) then (__kayo_lt_KStateExpr a1 b1) else (KayoKeyOrd.kLt a0 b0))
termination_by structural x
def __kayo_lt_KStateMatchArmList (x y : KStateMatchArmList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (__kayo_lt_KStateMatchArm a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KStateMatchArmList a1 b1) else (__kayo_lt_KStateMatchArm a0 b0))
  | x', y' => __kayo_tag_KStateMatchArmList x' < __kayo_tag_KStateMatchArmList y'
termination_by structural x
end
instance : KayoKeyOrd KStateExpr := ⟨__kayo_lt_KStateExpr⟩
instance : KayoKeyOrd KStateMatchArm := ⟨__kayo_lt_KStateMatchArm⟩
instance : KayoKeyOrd KStateMatchArmList := ⟨__kayo_lt_KStateMatchArmList⟩
inductive KTapeOrInit where
  | ReadOrInit : String → KExpr → KTapeOrInit
  | ReadWild : String → KTapeOrInit
  | WriteExpr : String → KExpr → KExpr → KTapeOrInit
  | WriteWild : String → KExpr → KTapeOrInit
def __kayo_canon_KTapeOrInit (x : KTapeOrInit) : String :=
  match x with
  | .ReadOrInit a0 a1 => "ctor(KTapeOrInit::ReadOrInit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .ReadWild a0 => "ctor(KTapeOrInit::ReadWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .WriteExpr a0 a1 a2 => "ctor(KTapeOrInit::WriteExpr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .WriteWild a0 a1 => "ctor(KTapeOrInit::WriteWild(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KTapeOrInit := ⟨__kayo_canon_KTapeOrInit⟩
instance : Repr KTapeOrInit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeOrInit (x y : KTapeOrInit) : Bool :=
  match x, y with
  | .ReadOrInit a0 a1, .ReadOrInit b0 b1 => (a0 == b0) && (a1 == b1)
  | .ReadWild a0, .ReadWild b0 => (a0 == b0)
  | .WriteExpr a0 a1 a2, .WriteExpr b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .WriteWild a0 a1, .WriteWild b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KTapeOrInit := ⟨__kayo_eq_KTapeOrInit⟩
def __kayo_tag_KTapeOrInit : KTapeOrInit → Nat
  | .ReadOrInit _ _ => 0
  | .ReadWild _ => 1
  | .WriteExpr _ _ _ => 2
  | .WriteWild _ _ => 3
def __kayo_lt_KTapeOrInit (x y : KTapeOrInit) : Bool :=
  match x, y with
  | .ReadOrInit a0 a1, .ReadOrInit b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .ReadWild a0, .ReadWild b0 => (KayoKeyOrd.kLt a0 b0)
  | .WriteExpr a0 a1 a2, .WriteExpr b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .WriteWild a0 a1, .WriteWild b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTapeOrInit x' < __kayo_tag_KTapeOrInit y'
instance : KayoKeyOrd KTapeOrInit := ⟨__kayo_lt_KTapeOrInit⟩
inductive KTapeOrInitList where
  | Nil : KTapeOrInitList
  | Single : KTapeOrInit → KTapeOrInitList
  | Cons : KTapeOrInit → KTapeOrInitList → KTapeOrInitList
mutual
def __kayo_canon_KTapeOrInitList (x : KTapeOrInitList) : String :=
  match x with
  | .Nil => "ctor(KTapeOrInitList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeOrInitList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeOrInitList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeOrInitList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeOrInitList := ⟨__kayo_canon_KTapeOrInitList⟩
instance : Repr KTapeOrInitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeOrInitList (x y : KTapeOrInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeOrInitList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeOrInitList := ⟨__kayo_eq_KTapeOrInitList⟩
def __kayo_tag_KTapeOrInitList : KTapeOrInitList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KTapeOrInitList (x y : KTapeOrInitList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KTapeOrInitList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTapeOrInitList x' < __kayo_tag_KTapeOrInitList y'
termination_by structural x
end
instance : KayoKeyOrd KTapeOrInitList := ⟨__kayo_lt_KTapeOrInitList⟩
inductive KRuleBody where
  | Plain : KTapeDiffList → KRuleBody
  | TransTuple : KStatePat → String → KExprList → KTapeDiffList → KRuleBody
  | TransIf : KStatePat → KCondExpr → KStateExpr → KStateExpr → KTapeDiffList → KRuleBody
  | TransMatch : KStatePat → KCondExpr → KStateMatchArmList → KTapeDiffList → KRuleBody
  | TransBrace : KStatePat → String → KTapeOrInitList → KRuleSecondBrace → KRuleBody
def __kayo_canon_KRuleBody (x : KRuleBody) : String :=
  match x with
  | .Plain a0 => "ctor(KRuleBody::Plain(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .TransTuple a0 a1 a2 a3 => "ctor(KRuleBody::TransTuple(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransIf a0 a1 a2 a3 a4 => "ctor(KRuleBody::TransIf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .TransMatch a0 a1 a2 a3 => "ctor(KRuleBody::TransMatch(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .TransBrace a0 a1 a2 a3 => "ctor(KRuleBody::TransBrace(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KRuleBody := ⟨__kayo_canon_KRuleBody⟩
instance : Repr KRuleBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleBody (x y : KRuleBody) : Bool :=
  match x, y with
  | .Plain a0, .Plain b0 => (a0 == b0)
  | .TransTuple a0 a1 a2 a3, .TransTuple b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TransIf a0 a1 a2 a3 a4, .TransIf b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | .TransMatch a0 a1 a2 a3, .TransMatch b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TransBrace a0 a1 a2 a3, .TransBrace b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false
instance : BEq KRuleBody := ⟨__kayo_eq_KRuleBody⟩
def __kayo_tag_KRuleBody : KRuleBody → Nat
  | .Plain _ => 0
  | .TransTuple _ _ _ _ => 1
  | .TransIf _ _ _ _ _ => 2
  | .TransMatch _ _ _ _ => 3
  | .TransBrace _ _ _ _ => 4
def __kayo_lt_KRuleBody (x y : KRuleBody) : Bool :=
  match x, y with
  | .Plain a0, .Plain b0 => (KayoKeyOrd.kLt a0 b0)
  | .TransTuple a0 a1 a2 a3, .TransTuple b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TransIf a0 a1 a2 a3 a4, .TransIf b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (KayoKeyOrd.kLt a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TransMatch a0 a1 a2 a3, .TransMatch b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TransBrace a0 a1 a2 a3, .TransBrace b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KRuleBody x' < __kayo_tag_KRuleBody y'
instance : KayoKeyOrd KRuleBody := ⟨__kayo_lt_KRuleBody⟩
inductive KRuleDecl where
  | Rule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
  | OverrideRule : String → (Option KParamList) → (Option KType) → KRuleBody → (Option KBlock) → KRuleDecl
def __kayo_canon_KRuleDecl (x : KRuleDecl) : String :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
  | .OverrideRule a0 a1 a2 a3 a4 => "ctor(KRuleDecl::OverrideRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KRuleDecl := ⟨__kayo_canon_KRuleDecl⟩
instance : Repr KRuleDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KRuleDecl (x y : KRuleDecl) : Bool :=
  match x, y with
  | .Rule a0 a1 a2 a3 a4, .Rule b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | .OverrideRule a0 a1 a2 a3 a4, .OverrideRule b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | _, _ => false
instance : BEq KRuleDecl := ⟨__kayo_eq_KRuleDecl⟩
def __kayo_tag_KRuleDecl : KRuleDecl → Nat
  | .Rule _ _ _ _ _ => 0
  | .OverrideRule _ _ _ _ _ => 1
def __kayo_lt_KRuleDecl (x y : KRuleDecl) : Bool :=
  match x, y with
  | .Rule a0 a1 a2 a3 a4, .Rule b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (KayoKeyOrd.kLt a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .OverrideRule a0 a1 a2 a3 a4, .OverrideRule b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (KayoKeyOrd.kLt a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KRuleDecl x' < __kayo_tag_KRuleDecl y'
instance : KayoKeyOrd KRuleDecl := ⟨__kayo_lt_KRuleDecl⟩
inductive KFieldDecl where
  | Field : String → KType → KFieldDecl
def __kayo_canon_KFieldDecl (x : KFieldDecl) : String :=
  match x with
  | .Field a0 a1 => "ctor(KFieldDecl::Field(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFieldDecl := ⟨__kayo_canon_KFieldDecl⟩
instance : Repr KFieldDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFieldDecl (x y : KFieldDecl) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KFieldDecl := ⟨__kayo_eq_KFieldDecl⟩
def __kayo_lt_KFieldDecl (x y : KFieldDecl) : Bool :=
  match x, y with
  | .Field a0 a1, .Field b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KFieldDecl := ⟨__kayo_lt_KFieldDecl⟩
inductive KTapeDecl where
  | Rw : String → KType → KTapeDecl
  | Ro : String → KType → KTapeDecl
  | Spread : String → KTapeDecl
def __kayo_canon_KTapeDecl (x : KTapeDecl) : String :=
  match x with
  | .Rw a0 a1 => "ctor(KTapeDecl::Rw(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Ro a0 a1 => "ctor(KTapeDecl::Ro(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Spread a0 => "ctor(KTapeDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KTapeDecl := ⟨__kayo_canon_KTapeDecl⟩
instance : Repr KTapeDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTapeDecl (x y : KTapeDecl) : Bool :=
  match x, y with
  | .Rw a0 a1, .Rw b0 b1 => (a0 == b0) && (a1 == b1)
  | .Ro a0 a1, .Ro b0 b1 => (a0 == b0) && (a1 == b1)
  | .Spread a0, .Spread b0 => (a0 == b0)
  | _, _ => false
instance : BEq KTapeDecl := ⟨__kayo_eq_KTapeDecl⟩
def __kayo_tag_KTapeDecl : KTapeDecl → Nat
  | .Rw _ _ => 0
  | .Ro _ _ => 1
  | .Spread _ => 2
def __kayo_lt_KTapeDecl (x y : KTapeDecl) : Bool :=
  match x, y with
  | .Rw a0 a1, .Rw b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Ro a0 a1, .Ro b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Spread a0, .Spread b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KTapeDecl x' < __kayo_tag_KTapeDecl y'
instance : KayoKeyOrd KTapeDecl := ⟨__kayo_lt_KTapeDecl⟩
inductive KTapeDeclList where
  | Nil : KTapeDeclList
  | Single : KTapeDecl → KTapeDeclList
  | Cons : KTapeDecl → KTapeDeclList → KTapeDeclList
mutual
def __kayo_canon_KTapeDeclList (x : KTapeDeclList) : String :=
  match x with
  | .Nil => "ctor(KTapeDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTapeDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTapeDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTapeDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTapeDeclList := ⟨__kayo_canon_KTapeDeclList⟩
instance : Repr KTapeDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTapeDeclList (x y : KTapeDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTapeDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTapeDeclList := ⟨__kayo_eq_KTapeDeclList⟩
def __kayo_tag_KTapeDeclList : KTapeDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KTapeDeclList (x y : KTapeDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KTapeDeclList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTapeDeclList x' < __kayo_tag_KTapeDeclList y'
termination_by structural x
end
instance : KayoKeyOrd KTapeDeclList := ⟨__kayo_lt_KTapeDeclList⟩
inductive KFieldDeclList where
  | Nil : KFieldDeclList
  | Single : KFieldDecl → KFieldDeclList
  | Cons : KFieldDecl → KFieldDeclList → KFieldDeclList
mutual
def __kayo_canon_KFieldDeclList (x : KFieldDeclList) : String :=
  match x with
  | .Nil => "ctor(KFieldDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KFieldDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFieldDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFieldDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFieldDeclList := ⟨__kayo_canon_KFieldDeclList⟩
instance : Repr KFieldDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KFieldDeclList (x y : KFieldDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KFieldDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KFieldDeclList := ⟨__kayo_eq_KFieldDeclList⟩
def __kayo_tag_KFieldDeclList : KFieldDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KFieldDeclList (x y : KFieldDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KFieldDeclList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFieldDeclList x' < __kayo_tag_KFieldDeclList y'
termination_by structural x
end
instance : KayoKeyOrd KFieldDeclList := ⟨__kayo_lt_KFieldDeclList⟩
inductive KVariantDecl where
  | Unit : String → KVariantDecl
  | Tuple : String → KTypeList → KVariantDecl
  | Struct : String → KFieldDeclList → KVariantDecl
  | TermUnit : String → KVariantDecl
  | TermTuple : String → KTypeList → KVariantDecl
  | TermStruct : String → KFieldDeclList → KVariantDecl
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
def __kayo_eq_KVariantDecl (x y : KVariantDecl) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (a0 == b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (a1 == b1)
  | .TermUnit a0, .TermUnit b0 => (a0 == b0)
  | .TermTuple a0 a1, .TermTuple b0 b1 => (a0 == b0) && (a1 == b1)
  | .TermStruct a0 a1, .TermStruct b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KVariantDecl := ⟨__kayo_eq_KVariantDecl⟩
def __kayo_tag_KVariantDecl : KVariantDecl → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
  | .TermUnit _ => 3
  | .TermTuple _ _ => 4
  | .TermStruct _ _ => 5
def __kayo_lt_KVariantDecl (x y : KVariantDecl) : Bool :=
  match x, y with
  | .Unit a0, .Unit b0 => (KayoKeyOrd.kLt a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Struct a0 a1, .Struct b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TermUnit a0, .TermUnit b0 => (KayoKeyOrd.kLt a0 b0)
  | .TermTuple a0 a1, .TermTuple b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TermStruct a0 a1, .TermStruct b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KVariantDecl x' < __kayo_tag_KVariantDecl y'
instance : KayoKeyOrd KVariantDecl := ⟨__kayo_lt_KVariantDecl⟩
inductive KVariantList where
  | Nil : KVariantList
  | Single : KVariantDecl → KVariantList
  | Cons : KVariantDecl → KVariantList → KVariantList
mutual
def __kayo_canon_KVariantList (x : KVariantList) : String :=
  match x with
  | .Nil => "ctor(KVariantList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KVariantList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KVariantList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVariantList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KVariantList := ⟨__kayo_canon_KVariantList⟩
instance : Repr KVariantList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KVariantList (x y : KVariantList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KVariantList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KVariantList := ⟨__kayo_eq_KVariantList⟩
def __kayo_tag_KVariantList : KVariantList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KVariantList (x y : KVariantList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KVariantList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KVariantList x' < __kayo_tag_KVariantList y'
termination_by structural x
end
instance : KayoKeyOrd KVariantList := ⟨__kayo_lt_KVariantList⟩
inductive KMachineItem where
  | Tapes : KTapeDeclList → KMachineItem
  | States : KVariantList → KMachineItem
  | Rule : KRuleDecl → KMachineItem
  | RemoveRule : String → KMachineItem
def __kayo_canon_KMachineItem (x : KMachineItem) : String :=
  match x with
  | .Tapes a0 => "ctor(KMachineItem::Tapes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .States a0 => "ctor(KMachineItem::States(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Rule a0 => "ctor(KMachineItem::Rule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .RemoveRule a0 => "ctor(KMachineItem::RemoveRule(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KMachineItem := ⟨__kayo_canon_KMachineItem⟩
instance : Repr KMachineItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMachineItem (x y : KMachineItem) : Bool :=
  match x, y with
  | .Tapes a0, .Tapes b0 => (a0 == b0)
  | .States a0, .States b0 => (a0 == b0)
  | .Rule a0, .Rule b0 => (a0 == b0)
  | .RemoveRule a0, .RemoveRule b0 => (a0 == b0)
  | _, _ => false
instance : BEq KMachineItem := ⟨__kayo_eq_KMachineItem⟩
def __kayo_tag_KMachineItem : KMachineItem → Nat
  | .Tapes _ => 0
  | .States _ => 1
  | .Rule _ => 2
  | .RemoveRule _ => 3
def __kayo_lt_KMachineItem (x y : KMachineItem) : Bool :=
  match x, y with
  | .Tapes a0, .Tapes b0 => (KayoKeyOrd.kLt a0 b0)
  | .States a0, .States b0 => (KayoKeyOrd.kLt a0 b0)
  | .Rule a0, .Rule b0 => (KayoKeyOrd.kLt a0 b0)
  | .RemoveRule a0, .RemoveRule b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KMachineItem x' < __kayo_tag_KMachineItem y'
instance : KayoKeyOrd KMachineItem := ⟨__kayo_lt_KMachineItem⟩
inductive KLawBody where
  | Expr : KExpr → KLawBody
  | ForallSlice : KListPatElemList → String → String → KExpr → KLawBody
  | ForallVals : KParamList → KExpr → KLawBody
def __kayo_canon_KLawBody (x : KLawBody) : String :=
  match x with
  | .Expr a0 => "ctor(KLawBody::Expr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .ForallSlice a0 a1 a2 a3 => "ctor(KLawBody::ForallSlice(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .ForallVals a0 a1 => "ctor(KLawBody::ForallVals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawBody := ⟨__kayo_canon_KLawBody⟩
instance : Repr KLawBody where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KLawBody (x y : KLawBody) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (a0 == b0)
  | .ForallSlice a0 a1 a2 a3, .ForallSlice b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .ForallVals a0 a1, .ForallVals b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KLawBody := ⟨__kayo_eq_KLawBody⟩
def __kayo_tag_KLawBody : KLawBody → Nat
  | .Expr _ => 0
  | .ForallSlice _ _ _ _ => 1
  | .ForallVals _ _ => 2
def __kayo_lt_KLawBody (x y : KLawBody) : Bool :=
  match x, y with
  | .Expr a0, .Expr b0 => (KayoKeyOrd.kLt a0 b0)
  | .ForallSlice a0 a1 a2 a3, .ForallSlice b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .ForallVals a0 a1, .ForallVals b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KLawBody x' < __kayo_tag_KLawBody y'
instance : KayoKeyOrd KLawBody := ⟨__kayo_lt_KLawBody⟩
inductive KMappingArm where
  | Arm : KPat → KPat → KMappingArm
def __kayo_canon_KMappingArm (x : KMappingArm) : String :=
  match x with
  | .Arm a0 a1 => "ctor(KMappingArm::Arm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KMappingArm := ⟨__kayo_canon_KMappingArm⟩
instance : Repr KMappingArm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMappingArm (x y : KMappingArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KMappingArm := ⟨__kayo_eq_KMappingArm⟩
def __kayo_lt_KMappingArm (x y : KMappingArm) : Bool :=
  match x, y with
  | .Arm a0 a1, .Arm b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KMappingArm := ⟨__kayo_lt_KMappingArm⟩
inductive KAttr where
  | Flag : String → KAttr
  | Arg : String → String → KAttr
  | Decreases : KExpr → KAttr
def __kayo_canon_KAttr (x : KAttr) : String :=
  match x with
  | .Flag a0 => "ctor(KAttr::Flag(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Arg a0 a1 => "ctor(KAttr::Arg(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Decreases a0 => "ctor(KAttr::Decreases(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KAttr := ⟨__kayo_canon_KAttr⟩
instance : Repr KAttr where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KAttr (x y : KAttr) : Bool :=
  match x, y with
  | .Flag a0, .Flag b0 => (a0 == b0)
  | .Arg a0 a1, .Arg b0 b1 => (a0 == b0) && (a1 == b1)
  | .Decreases a0, .Decreases b0 => (a0 == b0)
  | _, _ => false
instance : BEq KAttr := ⟨__kayo_eq_KAttr⟩
def __kayo_tag_KAttr : KAttr → Nat
  | .Flag _ => 0
  | .Arg _ _ => 1
  | .Decreases _ => 2
def __kayo_lt_KAttr (x y : KAttr) : Bool :=
  match x, y with
  | .Flag a0, .Flag b0 => (KayoKeyOrd.kLt a0 b0)
  | .Arg a0 a1, .Arg b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Decreases a0, .Decreases b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KAttr x' < __kayo_tag_KAttr y'
instance : KayoKeyOrd KAttr := ⟨__kayo_lt_KAttr⟩
inductive KIdList where
  | Nil : KIdList
  | Single : String → KIdList
  | Cons : String → KIdList → KIdList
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
def __kayo_eq_KIdList (x y : KIdList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KIdList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KIdList := ⟨__kayo_eq_KIdList⟩
def __kayo_tag_KIdList : KIdList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KIdList (x y : KIdList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KIdList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KIdList x' < __kayo_tag_KIdList y'
termination_by structural x
end
instance : KayoKeyOrd KIdList := ⟨__kayo_lt_KIdList⟩
inductive KOptTypeParams where
  | None : KOptTypeParams
  | Some : KIdList → KOptTypeParams
def __kayo_canon_KOptTypeParams (x : KOptTypeParams) : String :=
  match x with
  | .None => "ctor(KOptTypeParams::None" ++ String.intercalate ", " [] ++ ")"
  | .Some a0 => "ctor(KOptTypeParams::Some(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KOptTypeParams := ⟨__kayo_canon_KOptTypeParams⟩
instance : Repr KOptTypeParams where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KOptTypeParams (x y : KOptTypeParams) : Bool :=
  match x, y with
  | .None, .None => true
  | .Some a0, .Some b0 => (a0 == b0)
  | _, _ => false
instance : BEq KOptTypeParams := ⟨__kayo_eq_KOptTypeParams⟩
def __kayo_tag_KOptTypeParams : KOptTypeParams → Nat
  | .None => 0
  | .Some _ => 1
def __kayo_lt_KOptTypeParams (x y : KOptTypeParams) : Bool :=
  match x, y with
  | .None, .None => false
  | .Some a0, .Some b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KOptTypeParams x' < __kayo_tag_KOptTypeParams y'
instance : KayoKeyOrd KOptTypeParams := ⟨__kayo_lt_KOptTypeParams⟩
inductive KFnDecl where
  | Fn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
  | PartialFn : (List KAttr) → String → KOptTypeParams → KParamList → KType → (Option KExpr) → KBlock → KFnDecl
def __kayo_canon_KFnDecl (x : KFnDecl) : String :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::Fn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => "ctor(KFnDecl::PartialFn(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4), (KayoCanon.kCanon a5), (KayoCanon.kCanon a6)] ++ "))"
instance : KayoCanon KFnDecl := ⟨__kayo_canon_KFnDecl⟩
instance : Repr KFnDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFnDecl (x y : KFnDecl) : Bool :=
  match x, y with
  | .Fn a0 a1 a2 a3 a4 a5 a6, .Fn b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
  | .PartialFn a0 a1 a2 a3 a4 a5 a6, .PartialFn b0 b1 b2 b3 b4 b5 b6 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4) && (a5 == b5) && (a6 == b6)
  | _, _ => false
instance : BEq KFnDecl := ⟨__kayo_eq_KFnDecl⟩
def __kayo_tag_KFnDecl : KFnDecl → Nat
  | .Fn _ _ _ _ _ _ _ => 0
  | .PartialFn _ _ _ _ _ _ _ => 1
def __kayo_lt_KFnDecl (x y : KFnDecl) : Bool :=
  match x, y with
  | .Fn a0 a1 a2 a3 a4 a5 a6, .Fn b0 b1 b2 b3 b4 b5 b6 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (if (a4 == b4) then (if (a5 == b5) then (KayoKeyOrd.kLt a6 b6) else (KayoKeyOrd.kLt a5 b5)) else (KayoKeyOrd.kLt a4 b4)) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .PartialFn a0 a1 a2 a3 a4 a5 a6, .PartialFn b0 b1 b2 b3 b4 b5 b6 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (if (a4 == b4) then (if (a5 == b5) then (KayoKeyOrd.kLt a6 b6) else (KayoKeyOrd.kLt a5 b5)) else (KayoKeyOrd.kLt a4 b4)) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFnDecl x' < __kayo_tag_KFnDecl y'
instance : KayoKeyOrd KFnDecl := ⟨__kayo_lt_KFnDecl⟩
inductive KFormatTarget where
  | NonTerm : String → KFormatTarget
  | Ctor : String → String → KFormatTarget
  | CtorField : String → String → String → KFormatTarget
def __kayo_canon_KFormatTarget (x : KFormatTarget) : String :=
  match x with
  | .NonTerm a0 => "ctor(KFormatTarget::NonTerm(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Ctor a0 a1 => "ctor(KFormatTarget::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .CtorField a0 a1 a2 => "ctor(KFormatTarget::CtorField(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KFormatTarget := ⟨__kayo_canon_KFormatTarget⟩
instance : Repr KFormatTarget where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFormatTarget (x y : KFormatTarget) : Bool :=
  match x, y with
  | .NonTerm a0, .NonTerm b0 => (a0 == b0)
  | .Ctor a0 a1, .Ctor b0 b1 => (a0 == b0) && (a1 == b1)
  | .CtorField a0 a1 a2, .CtorField b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | _, _ => false
instance : BEq KFormatTarget := ⟨__kayo_eq_KFormatTarget⟩
def __kayo_tag_KFormatTarget : KFormatTarget → Nat
  | .NonTerm _ => 0
  | .Ctor _ _ => 1
  | .CtorField _ _ _ => 2
def __kayo_lt_KFormatTarget (x y : KFormatTarget) : Bool :=
  match x, y with
  | .NonTerm a0, .NonTerm b0 => (KayoKeyOrd.kLt a0 b0)
  | .Ctor a0 a1, .Ctor b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .CtorField a0 a1 a2, .CtorField b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFormatTarget x' < __kayo_tag_KFormatTarget y'
instance : KayoKeyOrd KFormatTarget := ⟨__kayo_lt_KFormatTarget⟩
inductive KFormatTargetList where
  | Single : KFormatTarget → KFormatTargetList
  | Cons : KFormatTarget → KFormatTargetList → KFormatTargetList
mutual
def __kayo_canon_KFormatTargetList (x : KFormatTargetList) : String :=
  match x with
  | .Single a0 => "ctor(KFormatTargetList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KFormatTargetList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KFormatTargetList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KFormatTargetList := ⟨__kayo_canon_KFormatTargetList⟩
instance : Repr KFormatTargetList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KFormatTargetList (x y : KFormatTargetList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KFormatTargetList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KFormatTargetList := ⟨__kayo_eq_KFormatTargetList⟩
def __kayo_tag_KFormatTargetList : KFormatTargetList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_lt_KFormatTargetList (x y : KFormatTargetList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KFormatTargetList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFormatTargetList x' < __kayo_tag_KFormatTargetList y'
termination_by structural x
end
instance : KayoKeyOrd KFormatTargetList := ⟨__kayo_lt_KFormatTargetList⟩
inductive KStrLitList where
  | Single : String → KStrLitList
  | Cons : String → KStrLitList → KStrLitList
mutual
def __kayo_canon_KStrLitList (x : KStrLitList) : String :=
  match x with
  | .Single a0 => "ctor(KStrLitList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KStrLitList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KStrLitList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KStrLitList := ⟨__kayo_canon_KStrLitList⟩
instance : Repr KStrLitList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KStrLitList (x y : KStrLitList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KStrLitList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KStrLitList := ⟨__kayo_eq_KStrLitList⟩
def __kayo_tag_KStrLitList : KStrLitList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_lt_KStrLitList (x y : KStrLitList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KStrLitList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KStrLitList x' < __kayo_tag_KStrLitList y'
termination_by structural x
end
instance : KayoKeyOrd KStrLitList := ⟨__kayo_lt_KStrLitList⟩
inductive KFormatArgs where
  | Lits : KStrLitList → KFormatArgs
  | Inside : String → String → KFormatArgs
  | Targets : KFormatTargetList → KFormatArgs
  | OptTargets : String → KFormatTargetList → KFormatArgs
def __kayo_canon_KFormatArgs (x : KFormatArgs) : String :=
  match x with
  | .Lits a0 => "ctor(KFormatArgs::Lits(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Inside a0 a1 => "ctor(KFormatArgs::Inside(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Targets a0 => "ctor(KFormatArgs::Targets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .OptTargets a0 a1 => "ctor(KFormatArgs::OptTargets(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KFormatArgs := ⟨__kayo_canon_KFormatArgs⟩
instance : Repr KFormatArgs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KFormatArgs (x y : KFormatArgs) : Bool :=
  match x, y with
  | .Lits a0, .Lits b0 => (a0 == b0)
  | .Inside a0 a1, .Inside b0 b1 => (a0 == b0) && (a1 == b1)
  | .Targets a0, .Targets b0 => (a0 == b0)
  | .OptTargets a0 a1, .OptTargets b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
instance : BEq KFormatArgs := ⟨__kayo_eq_KFormatArgs⟩
def __kayo_tag_KFormatArgs : KFormatArgs → Nat
  | .Lits _ => 0
  | .Inside _ _ => 1
  | .Targets _ => 2
  | .OptTargets _ _ => 3
def __kayo_lt_KFormatArgs (x y : KFormatArgs) : Bool :=
  match x, y with
  | .Lits a0, .Lits b0 => (KayoKeyOrd.kLt a0 b0)
  | .Inside a0 a1, .Inside b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Targets a0, .Targets b0 => (KayoKeyOrd.kLt a0 b0)
  | .OptTargets a0 a1, .OptTargets b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFormatArgs x' < __kayo_tag_KFormatArgs y'
instance : KayoKeyOrd KFormatArgs := ⟨__kayo_lt_KFormatArgs⟩
inductive KFormatDir where
  | Scoped : KFormatTargetList → (List KFormatDir) → KFormatDir
  | Rule : String → KFormatArgs → KFormatDir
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
def __kayo_eq_KFormatDir (x y : KFormatDir) : Bool :=
  match x, y with
  | .Scoped a0 a1, .Scoped b0 b1 => (a0 == b0) && (__kayo_eq_KFormatDir_nested0 a1 b1)
  | .Rule a0 a1, .Rule b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KFormatDir_nested0 (x y : (List KFormatDir)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KFormatDir a b) && __kayo_eq_KFormatDir_nested0 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq KFormatDir := ⟨__kayo_eq_KFormatDir⟩
def __kayo_tag_KFormatDir : KFormatDir → Nat
  | .Scoped _ _ => 0
  | .Rule _ _ => 1
mutual
def __kayo_lt_KFormatDir (x y : KFormatDir) : Bool :=
  match x, y with
  | .Scoped a0 a1, .Scoped b0 b1 => (if (a0 == b0) then (__kayo_lt_KFormatDir_nested0 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Rule a0 a1, .Rule b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KFormatDir x' < __kayo_tag_KFormatDir y'
termination_by structural x
def __kayo_lt_KFormatDir_nested0 (x y : (List KFormatDir)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KFormatDir_nested0 xs ys else (__kayo_lt_KFormatDir a b)
termination_by structural x
end
instance : KayoKeyOrd KFormatDir := ⟨__kayo_lt_KFormatDir⟩
inductive KGrammarRhs where
  | Ctor : String → String → KIdList → KGrammarRhs
  | UnitCtor : String → String → KGrammarRhs
  | BracketVar : String → KGrammarRhs
def __kayo_canon_KGrammarRhs (x : KGrammarRhs) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(KGrammarRhs::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(KGrammarRhs::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .BracketVar a0 => "ctor(KGrammarRhs::BracketVar(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KGrammarRhs := ⟨__kayo_canon_KGrammarRhs⟩
instance : Repr KGrammarRhs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KGrammarRhs (x y : KGrammarRhs) : Bool :=
  match x, y with
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .UnitCtor a0 a1, .UnitCtor b0 b1 => (a0 == b0) && (a1 == b1)
  | .BracketVar a0, .BracketVar b0 => (a0 == b0)
  | _, _ => false
instance : BEq KGrammarRhs := ⟨__kayo_eq_KGrammarRhs⟩
def __kayo_tag_KGrammarRhs : KGrammarRhs → Nat
  | .Ctor _ _ _ => 0
  | .UnitCtor _ _ => 1
  | .BracketVar _ => 2
def __kayo_lt_KGrammarRhs (x y : KGrammarRhs) : Bool :=
  match x, y with
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .UnitCtor a0 a1, .UnitCtor b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .BracketVar a0, .BracketVar b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KGrammarRhs x' < __kayo_tag_KGrammarRhs y'
instance : KayoKeyOrd KGrammarRhs := ⟨__kayo_lt_KGrammarRhs⟩
inductive KGrammarSym where
  | Lit : String → KGrammarSym
  | TokCap : String → String → KGrammarSym
  | TokVariant : String → String → KIdList → KGrammarSym
  | NonTerm : String → KGrammarSym
  | TypedOne : String → String → KGrammarSym
  | TypedOpt : String → String → KGrammarSym
  | TypedMany0 : String → String → KGrammarSym
  | TypedMany1 : String → String → KGrammarSym
  | TypedSep0 : String → String → String → KGrammarSym
  | TypedSep1 : String → String → String → KGrammarSym
  | TypedCall : String → String → KExprList → KGrammarSym
  | ByteRead : String → String → String → KExprList → KGrammarSym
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
  | .TypedCall a0 a1 a2 => "ctor(KGrammarSym::TypedCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .ByteRead a0 a1 a2 a3 => "ctor(KGrammarSym::ByteRead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KGrammarSym := ⟨__kayo_canon_KGrammarSym⟩
instance : Repr KGrammarSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KGrammarSym (x y : KGrammarSym) : Bool :=
  match x, y with
  | .Lit a0, .Lit b0 => (a0 == b0)
  | .TokCap a0 a1, .TokCap b0 b1 => (a0 == b0) && (a1 == b1)
  | .TokVariant a0 a1 a2, .TokVariant b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .NonTerm a0, .NonTerm b0 => (a0 == b0)
  | .TypedOne a0 a1, .TypedOne b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedOpt a0 a1, .TypedOpt b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedMany0 a0 a1, .TypedMany0 b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedMany1 a0 a1, .TypedMany1 b0 b1 => (a0 == b0) && (a1 == b1)
  | .TypedSep0 a0 a1 a2, .TypedSep0 b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedSep1 a0 a1 a2, .TypedSep1 b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedCall a0 a1 a2, .TypedCall b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .ByteRead a0 a1 a2 a3, .ByteRead b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false
instance : BEq KGrammarSym := ⟨__kayo_eq_KGrammarSym⟩
def __kayo_tag_KGrammarSym : KGrammarSym → Nat
  | .Lit _ => 0
  | .TokCap _ _ => 1
  | .TokVariant _ _ _ => 2
  | .NonTerm _ => 3
  | .TypedOne _ _ => 4
  | .TypedOpt _ _ => 5
  | .TypedMany0 _ _ => 6
  | .TypedMany1 _ _ => 7
  | .TypedSep0 _ _ _ => 8
  | .TypedSep1 _ _ _ => 9
  | .TypedCall _ _ _ => 10
  | .ByteRead _ _ _ _ => 11
def __kayo_lt_KGrammarSym (x y : KGrammarSym) : Bool :=
  match x, y with
  | .Lit a0, .Lit b0 => (KayoKeyOrd.kLt a0 b0)
  | .TokCap a0 a1, .TokCap b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TokVariant a0 a1 a2, .TokVariant b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .NonTerm a0, .NonTerm b0 => (KayoKeyOrd.kLt a0 b0)
  | .TypedOne a0 a1, .TypedOne b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TypedOpt a0 a1, .TypedOpt b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TypedMany0 a0 a1, .TypedMany0 b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TypedMany1 a0 a1, .TypedMany1 b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .TypedSep0 a0 a1 a2, .TypedSep0 b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedSep1 a0 a1 a2, .TypedSep1 b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedCall a0 a1 a2, .TypedCall b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .ByteRead a0 a1 a2 a3, .ByteRead b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KGrammarSym x' < __kayo_tag_KGrammarSym y'
instance : KayoKeyOrd KGrammarSym := ⟨__kayo_lt_KGrammarSym⟩
inductive KQualCtor where
  | Ctor : String → String → KQualCtor
def __kayo_canon_KQualCtor (x : KQualCtor) : String :=
  match x with
  | .Ctor a0 a1 => "ctor(KQualCtor::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KQualCtor := ⟨__kayo_canon_KQualCtor⟩
instance : Repr KQualCtor where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KQualCtor (x y : KQualCtor) : Bool :=
  match x, y with
  | .Ctor a0 a1, .Ctor b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KQualCtor := ⟨__kayo_eq_KQualCtor⟩
def __kayo_lt_KQualCtor (x y : KQualCtor) : Bool :=
  match x, y with
  | .Ctor a0 a1, .Ctor b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KQualCtor := ⟨__kayo_lt_KQualCtor⟩
inductive KQualCtorList where
  | Single : KQualCtor → KQualCtorList
  | Cons : KQualCtor → KQualCtorList → KQualCtorList
mutual
def __kayo_canon_KQualCtorList (x : KQualCtorList) : String :=
  match x with
  | .Single a0 => "ctor(KQualCtorList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KQualCtorList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KQualCtorList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KQualCtorList := ⟨__kayo_canon_KQualCtorList⟩
instance : Repr KQualCtorList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KQualCtorList (x y : KQualCtorList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KQualCtorList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KQualCtorList := ⟨__kayo_eq_KQualCtorList⟩
def __kayo_tag_KQualCtorList : KQualCtorList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_lt_KQualCtorList (x y : KQualCtorList) : Bool :=
  match x, y with
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KQualCtorList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KQualCtorList x' < __kayo_tag_KQualCtorList y'
termination_by structural x
end
instance : KayoKeyOrd KQualCtorList := ⟨__kayo_lt_KQualCtorList⟩
inductive KPrecLevel where
  | Left : KQualCtorList → KPrecLevel
  | Right : KQualCtorList → KPrecLevel
  | NonAssoc : KQualCtorList → KPrecLevel
  | Default : KQualCtorList → KPrecLevel
def __kayo_canon_KPrecLevel (x : KPrecLevel) : String :=
  match x with
  | .Left a0 => "ctor(KPrecLevel::Left(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Right a0 => "ctor(KPrecLevel::Right(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NonAssoc a0 => "ctor(KPrecLevel::NonAssoc(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Default a0 => "ctor(KPrecLevel::Default(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KPrecLevel := ⟨__kayo_canon_KPrecLevel⟩
instance : Repr KPrecLevel where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KPrecLevel (x y : KPrecLevel) : Bool :=
  match x, y with
  | .Left a0, .Left b0 => (a0 == b0)
  | .Right a0, .Right b0 => (a0 == b0)
  | .NonAssoc a0, .NonAssoc b0 => (a0 == b0)
  | .Default a0, .Default b0 => (a0 == b0)
  | _, _ => false
instance : BEq KPrecLevel := ⟨__kayo_eq_KPrecLevel⟩
def __kayo_tag_KPrecLevel : KPrecLevel → Nat
  | .Left _ => 0
  | .Right _ => 1
  | .NonAssoc _ => 2
  | .Default _ => 3
def __kayo_lt_KPrecLevel (x y : KPrecLevel) : Bool :=
  match x, y with
  | .Left a0, .Left b0 => (KayoKeyOrd.kLt a0 b0)
  | .Right a0, .Right b0 => (KayoKeyOrd.kLt a0 b0)
  | .NonAssoc a0, .NonAssoc b0 => (KayoKeyOrd.kLt a0 b0)
  | .Default a0, .Default b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KPrecLevel x' < __kayo_tag_KPrecLevel y'
instance : KayoKeyOrd KPrecLevel := ⟨__kayo_lt_KPrecLevel⟩
mutual
inductive KGrammarIdentTail where
  | NonTermBlock : String → (List KGrammarItemDecl) → KGrammarIdentTail
  | NonTermBlockSelf : (List KGrammarItemDecl) → KGrammarIdentTail
  | ParamNonTermBlock : KParamList → String → (List KGrammarItemDecl) → KGrammarIdentTail
  | TokCapRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TokVariantRule : String → KIdList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOneRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedOptRule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany0Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedMany1Rule : String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep0Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedSep1Rule : String → String → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | TypedCallRule : String → KExprList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | ByteReadRule : String → String → KExprList → (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
  | NonTermRule : (List KGrammarSym) → KGrammarRhs → KGrammarIdentTail
inductive KGrammarItemDecl where
  | InlineToken : (List KAttr) → String → (Option KType) → String → KGrammarItemDecl
  | Precedence : (List KPrecLevel) → KGrammarItemDecl
  | Format : (List KFormatDir) → KGrammarItemDecl
  | RuleEmpty : KGrammarRhs → KGrammarItemDecl
  | RuleLead : KGrammarSym → (List KGrammarSym) → KGrammarRhs → KGrammarItemDecl
  | IdentRule : String → KGrammarIdentTail → KGrammarItemDecl
end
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
mutual
def __kayo_eq_KGrammarIdentTail (x y : KGrammarIdentTail) : Bool :=
  match x, y with
  | .NonTermBlock a0 a1, .NonTermBlock b0 b1 => (a0 == b0) && (__kayo_eq_KGrammarIdentTail_nested0 a1 b1)
  | .NonTermBlockSelf a0, .NonTermBlockSelf b0 => (__kayo_eq_KGrammarIdentTail_nested0 a0 b0)
  | .ParamNonTermBlock a0 a1 a2, .ParamNonTermBlock b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KGrammarIdentTail_nested0 a2 b2)
  | .TokCapRule a0 a1 a2, .TokCapRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TokVariantRule a0 a1 a2 a3, .TokVariantRule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TypedOneRule a0 a1 a2, .TypedOneRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedOptRule a0 a1 a2, .TypedOptRule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedMany0Rule a0 a1 a2, .TypedMany0Rule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedMany1Rule a0 a1 a2, .TypedMany1Rule b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .TypedSep0Rule a0 a1 a2 a3, .TypedSep0Rule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TypedSep1Rule a0 a1 a2 a3, .TypedSep1Rule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TypedCallRule a0 a1 a2 a3, .TypedCallRule b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .ByteReadRule a0 a1 a2 a3 a4, .ByteReadRule b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
  | .NonTermRule a0 a1, .NonTermRule b0 b1 => (a0 == b0) && (a1 == b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KGrammarItemDecl (x y : KGrammarItemDecl) : Bool :=
  match x, y with
  | .InlineToken a0 a1 a2 a3, .InlineToken b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Precedence a0, .Precedence b0 => (a0 == b0)
  | .Format a0, .Format b0 => (a0 == b0)
  | .RuleEmpty a0, .RuleEmpty b0 => (a0 == b0)
  | .RuleLead a0 a1 a2, .RuleLead b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .IdentRule a0 a1, .IdentRule b0 b1 => (a0 == b0) && (__kayo_eq_KGrammarIdentTail a1 b1)
  | _, _ => false
termination_by structural x
def __kayo_eq_KGrammarIdentTail_nested0 (x y : (List KGrammarItemDecl)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KGrammarItemDecl a b) && __kayo_eq_KGrammarIdentTail_nested0 xs ys
  | _, _ => false
termination_by structural x
end
instance : BEq KGrammarIdentTail := ⟨__kayo_eq_KGrammarIdentTail⟩
instance : BEq KGrammarItemDecl := ⟨__kayo_eq_KGrammarItemDecl⟩
def __kayo_tag_KGrammarIdentTail : KGrammarIdentTail → Nat
  | .NonTermBlock _ _ => 0
  | .NonTermBlockSelf _ => 1
  | .ParamNonTermBlock _ _ _ => 2
  | .TokCapRule _ _ _ => 3
  | .TokVariantRule _ _ _ _ => 4
  | .TypedOneRule _ _ _ => 5
  | .TypedOptRule _ _ _ => 6
  | .TypedMany0Rule _ _ _ => 7
  | .TypedMany1Rule _ _ _ => 8
  | .TypedSep0Rule _ _ _ _ => 9
  | .TypedSep1Rule _ _ _ _ => 10
  | .TypedCallRule _ _ _ _ => 11
  | .ByteReadRule _ _ _ _ _ => 12
  | .NonTermRule _ _ => 13
def __kayo_tag_KGrammarItemDecl : KGrammarItemDecl → Nat
  | .InlineToken _ _ _ _ => 0
  | .Precedence _ => 1
  | .Format _ => 2
  | .RuleEmpty _ => 3
  | .RuleLead _ _ _ => 4
  | .IdentRule _ _ => 5
mutual
def __kayo_lt_KGrammarIdentTail (x y : KGrammarIdentTail) : Bool :=
  match x, y with
  | .NonTermBlock a0 a1, .NonTermBlock b0 b1 => (if (a0 == b0) then (__kayo_lt_KGrammarIdentTail_nested0 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .NonTermBlockSelf a0, .NonTermBlockSelf b0 => (__kayo_lt_KGrammarIdentTail_nested0 a0 b0)
  | .ParamNonTermBlock a0 a1 a2, .ParamNonTermBlock b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KGrammarIdentTail_nested0 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TokCapRule a0 a1 a2, .TokCapRule b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TokVariantRule a0 a1 a2 a3, .TokVariantRule b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedOneRule a0 a1 a2, .TypedOneRule b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedOptRule a0 a1 a2, .TypedOptRule b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedMany0Rule a0 a1 a2, .TypedMany0Rule b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedMany1Rule a0 a1 a2, .TypedMany1Rule b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedSep0Rule a0 a1 a2 a3, .TypedSep0Rule b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedSep1Rule a0 a1 a2 a3, .TypedSep1Rule b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TypedCallRule a0 a1 a2 a3, .TypedCallRule b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .ByteReadRule a0 a1 a2 a3 a4, .ByteReadRule b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (KayoKeyOrd.kLt a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .NonTermRule a0 a1, .NonTermRule b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KGrammarIdentTail x' < __kayo_tag_KGrammarIdentTail y'
termination_by structural x
def __kayo_lt_KGrammarItemDecl (x y : KGrammarItemDecl) : Bool :=
  match x, y with
  | .InlineToken a0 a1 a2 a3, .InlineToken b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Precedence a0, .Precedence b0 => (KayoKeyOrd.kLt a0 b0)
  | .Format a0, .Format b0 => (KayoKeyOrd.kLt a0 b0)
  | .RuleEmpty a0, .RuleEmpty b0 => (KayoKeyOrd.kLt a0 b0)
  | .RuleLead a0 a1 a2, .RuleLead b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .IdentRule a0 a1, .IdentRule b0 b1 => (if (a0 == b0) then (__kayo_lt_KGrammarIdentTail a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KGrammarItemDecl x' < __kayo_tag_KGrammarItemDecl y'
termination_by structural x
def __kayo_lt_KGrammarIdentTail_nested0 (x y : (List KGrammarItemDecl)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KGrammarIdentTail_nested0 xs ys else (__kayo_lt_KGrammarItemDecl a b)
termination_by structural x
end
instance : KayoKeyOrd KGrammarIdentTail := ⟨__kayo_lt_KGrammarIdentTail⟩
instance : KayoKeyOrd KGrammarItemDecl := ⟨__kayo_lt_KGrammarItemDecl⟩
inductive KHookBind where
  | Bind : String → String → KExprList → KExpr → KHookBind
def __kayo_canon_KHookBind (x : KHookBind) : String :=
  match x with
  | .Bind a0 a1 a2 a3 => "ctor(KHookBind::Bind(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KHookBind := ⟨__kayo_canon_KHookBind⟩
instance : Repr KHookBind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KHookBind (x y : KHookBind) : Bool :=
  match x, y with
  | .Bind a0 a1 a2 a3, .Bind b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
instance : BEq KHookBind := ⟨__kayo_eq_KHookBind⟩
def __kayo_lt_KHookBind (x y : KHookBind) : Bool :=
  match x, y with
  | .Bind a0 a1 a2 a3, .Bind b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KHookBind := ⟨__kayo_lt_KHookBind⟩
inductive KHookBindList where
  | Nil : KHookBindList
  | Single : KHookBind → KHookBindList
  | Cons : KHookBind → KHookBindList → KHookBindList
mutual
def __kayo_canon_KHookBindList (x : KHookBindList) : String :=
  match x with
  | .Nil => "ctor(KHookBindList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KHookBindList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KHookBindList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KHookBindList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KHookBindList := ⟨__kayo_canon_KHookBindList⟩
instance : Repr KHookBindList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KHookBindList (x y : KHookBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KHookBindList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KHookBindList := ⟨__kayo_eq_KHookBindList⟩
def __kayo_tag_KHookBindList : KHookBindList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KHookBindList (x y : KHookBindList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KHookBindList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KHookBindList x' < __kayo_tag_KHookBindList y'
termination_by structural x
end
instance : KayoKeyOrd KHookBindList := ⟨__kayo_lt_KHookBindList⟩
inductive KLawDecl where
  | Law : String → KLawBody → KLawDecl
def __kayo_canon_KLawDecl (x : KLawDecl) : String :=
  match x with
  | .Law a0 a1 => "ctor(KLawDecl::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KLawDecl := ⟨__kayo_canon_KLawDecl⟩
instance : Repr KLawDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KLawDecl (x y : KLawDecl) : Bool :=
  match x, y with
  | .Law a0 a1, .Law b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KLawDecl := ⟨__kayo_eq_KLawDecl⟩
def __kayo_lt_KLawDecl (x y : KLawDecl) : Bool :=
  match x, y with
  | .Law a0 a1, .Law b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KLawDecl := ⟨__kayo_lt_KLawDecl⟩
inductive KHookItem where
  | FnSig : String → KParamList → KType → KHookItem
  | Law : KLawDecl → KHookItem
def __kayo_canon_KHookItem (x : KHookItem) : String :=
  match x with
  | .FnSig a0 a1 a2 => "ctor(KHookItem::FnSig(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Law a0 => "ctor(KHookItem::Law(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon KHookItem := ⟨__kayo_canon_KHookItem⟩
instance : Repr KHookItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KHookItem (x y : KHookItem) : Bool :=
  match x, y with
  | .FnSig a0 a1 a2, .FnSig b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Law a0, .Law b0 => (a0 == b0)
  | _, _ => false
instance : BEq KHookItem := ⟨__kayo_eq_KHookItem⟩
def __kayo_tag_KHookItem : KHookItem → Nat
  | .FnSig _ _ _ => 0
  | .Law _ => 1
def __kayo_lt_KHookItem (x y : KHookItem) : Bool :=
  match x, y with
  | .FnSig a0 a1 a2, .FnSig b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Law a0, .Law b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_KHookItem x' < __kayo_tag_KHookItem y'
instance : KayoKeyOrd KHookItem := ⟨__kayo_lt_KHookItem⟩
inductive KMachineDecl where
  | Machine : String → (Option KIdList) → (Option String) → (Option String) → (List KMachineItem) → KMachineDecl
def __kayo_canon_KMachineDecl (x : KMachineDecl) : String :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => "ctor(KMachineDecl::Machine(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3), (KayoCanon.kCanon a4)] ++ "))"
instance : KayoCanon KMachineDecl := ⟨__kayo_canon_KMachineDecl⟩
instance : Repr KMachineDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KMachineDecl (x y : KMachineDecl) : Bool :=
  match x, y with
  | .Machine a0 a1 a2 a3 a4, .Machine b0 b1 b2 b3 b4 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3) && (a4 == b4)
instance : BEq KMachineDecl := ⟨__kayo_eq_KMachineDecl⟩
def __kayo_lt_KMachineDecl (x y : KMachineDecl) : Bool :=
  match x, y with
  | .Machine a0 a1 a2 a3 a4, .Machine b0 b1 b2 b3 b4 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (if (a3 == b3) then (KayoKeyOrd.kLt a4 b4) else (KayoKeyOrd.kLt a3 b3)) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KMachineDecl := ⟨__kayo_lt_KMachineDecl⟩
inductive KMappingArmList where
  | Nil : KMappingArmList
  | Single : KMappingArm → KMappingArmList
  | Cons : KMappingArm → KMappingArmList → KMappingArmList
mutual
def __kayo_canon_KMappingArmList (x : KMappingArmList) : String :=
  match x with
  | .Nil => "ctor(KMappingArmList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KMappingArmList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KMappingArmList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KMappingArmList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KMappingArmList := ⟨__kayo_canon_KMappingArmList⟩
instance : Repr KMappingArmList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KMappingArmList (x y : KMappingArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KMappingArmList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KMappingArmList := ⟨__kayo_eq_KMappingArmList⟩
def __kayo_tag_KMappingArmList : KMappingArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KMappingArmList (x y : KMappingArmList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KMappingArmList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KMappingArmList x' < __kayo_tag_KMappingArmList y'
termination_by structural x
end
instance : KayoKeyOrd KMappingArmList := ⟨__kayo_lt_KMappingArmList⟩
inductive KTestDecl where
  | Test : String → (Option KHookBindList) → KBlock → KTestDecl
def __kayo_canon_KTestDecl (x : KTestDecl) : String :=
  match x with
  | .Test a0 a1 a2 => "ctor(KTestDecl::Test(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon KTestDecl := ⟨__kayo_canon_KTestDecl⟩
instance : Repr KTestDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTestDecl (x y : KTestDecl) : Bool :=
  match x, y with
  | .Test a0 a1 a2, .Test b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
instance : BEq KTestDecl := ⟨__kayo_eq_KTestDecl⟩
def __kayo_lt_KTestDecl (x y : KTestDecl) : Bool :=
  match x, y with
  | .Test a0 a1 a2, .Test b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KTestDecl := ⟨__kayo_lt_KTestDecl⟩
inductive KTokenDecl where
  | Spread : String → KTokenDecl
  | Token : (List KAttr) → String → (Option KType) → String → KTokenDecl
def __kayo_canon_KTokenDecl (x : KTokenDecl) : String :=
  match x with
  | .Spread a0 => "ctor(KTokenDecl::Spread(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Token a0 a1 a2 a3 => "ctor(KTokenDecl::Token(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon KTokenDecl := ⟨__kayo_canon_KTokenDecl⟩
instance : Repr KTokenDecl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KTokenDecl (x y : KTokenDecl) : Bool :=
  match x, y with
  | .Spread a0, .Spread b0 => (a0 == b0)
  | .Token a0 a1 a2 a3, .Token b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | _, _ => false
instance : BEq KTokenDecl := ⟨__kayo_eq_KTokenDecl⟩
def __kayo_tag_KTokenDecl : KTokenDecl → Nat
  | .Spread _ => 0
  | .Token _ _ _ _ => 1
def __kayo_lt_KTokenDecl (x y : KTokenDecl) : Bool :=
  match x, y with
  | .Spread a0, .Spread b0 => (KayoKeyOrd.kLt a0 b0)
  | .Token a0 a1 a2 a3, .Token b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTokenDecl x' < __kayo_tag_KTokenDecl y'
instance : KayoKeyOrd KTokenDecl := ⟨__kayo_lt_KTokenDecl⟩
inductive KTokenDeclList where
  | Nil : KTokenDeclList
  | Single : KTokenDecl → KTokenDeclList
  | Cons : KTokenDecl → KTokenDeclList → KTokenDeclList
mutual
def __kayo_canon_KTokenDeclList (x : KTokenDeclList) : String :=
  match x with
  | .Nil => "ctor(KTokenDeclList::Nil" ++ String.intercalate ", " [] ++ ")"
  | .Single a0 => "ctor(KTokenDeclList::Single(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cons a0 a1 => "ctor(KTokenDeclList::Cons(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KTokenDeclList a1)] ++ "))"
termination_by structural x
end
instance : KayoCanon KTokenDeclList := ⟨__kayo_canon_KTokenDeclList⟩
instance : Repr KTokenDeclList where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTokenDeclList (x y : KTokenDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => true
  | .Single a0, .Single b0 => (a0 == b0)
  | .Cons a0 a1, .Cons b0 b1 => (a0 == b0) && (__kayo_eq_KTokenDeclList a1 b1)
  | _, _ => false
termination_by structural x
end
instance : BEq KTokenDeclList := ⟨__kayo_eq_KTokenDeclList⟩
def __kayo_tag_KTokenDeclList : KTokenDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_lt_KTokenDeclList (x y : KTokenDeclList) : Bool :=
  match x, y with
  | .Nil, .Nil => false
  | .Single a0, .Single b0 => (KayoKeyOrd.kLt a0 b0)
  | .Cons a0 a1, .Cons b0 b1 => (if (a0 == b0) then (__kayo_lt_KTokenDeclList a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KTokenDeclList x' < __kayo_tag_KTokenDeclList y'
termination_by structural x
end
instance : KayoKeyOrd KTokenDeclList := ⟨__kayo_lt_KTokenDeclList⟩
inductive KTopItem where
  | Import : String → KIdList → KTopItem
  | Const : String → KType → KExpr → KTopItem
  | Struct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | LinearStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | AffineStruct : String → KOptTypeParams → KFieldDeclList → KTopItem
  | Enum : String → KOptTypeParams → KVariantList → KTopItem
  | Fn : KFnDecl → KTopItem
  | TapesGroup : String → KTapeDeclList → KTopItem
  | Machine : KMachineDecl → KTopItem
  | Effect : String → (List KHookItem) → KTopItem
  | Law : KLawDecl → KTopItem
  | Mapping : String → KType → KType → KMappingArmList → KTopItem
  | TokensGroup : String → KTokenDeclList → KTopItem
  | Grammar : String → String → String → (List KGrammarItemDecl) → KTopItem
  | Query : String → KParamList → KType → KBlock → KTopItem
  | Pub : KTopItem → KTopItem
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
termination_by structural x
end
instance : KayoCanon KTopItem := ⟨__kayo_canon_KTopItem⟩
instance : Repr KTopItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KTopItem (x y : KTopItem) : Bool :=
  match x, y with
  | .Import a0 a1, .Import b0 b1 => (a0 == b0) && (a1 == b1)
  | .Const a0 a1 a2, .Const b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Struct a0 a1 a2, .Struct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .LinearStruct a0 a1 a2, .LinearStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .AffineStruct a0 a1 a2, .AffineStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Enum a0 a1 a2, .Enum b0 b1 b2 => (a0 == b0) && (a1 == b1) && (a2 == b2)
  | .Fn a0, .Fn b0 => (a0 == b0)
  | .TapesGroup a0 a1, .TapesGroup b0 b1 => (a0 == b0) && (a1 == b1)
  | .Machine a0, .Machine b0 => (a0 == b0)
  | .Effect a0 a1, .Effect b0 b1 => (a0 == b0) && (a1 == b1)
  | .Law a0, .Law b0 => (a0 == b0)
  | .Mapping a0 a1 a2 a3, .Mapping b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .TokensGroup a0 a1, .TokensGroup b0 b1 => (a0 == b0) && (a1 == b1)
  | .Grammar a0 a1 a2 a3, .Grammar b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Query a0 a1 a2 a3, .Query b0 b1 b2 b3 => (a0 == b0) && (a1 == b1) && (a2 == b2) && (a3 == b3)
  | .Pub a0, .Pub b0 => (__kayo_eq_KTopItem a0 b0)
  | _, _ => false
termination_by structural x
end
instance : BEq KTopItem := ⟨__kayo_eq_KTopItem⟩
def __kayo_tag_KTopItem : KTopItem → Nat
  | .Import _ _ => 0
  | .Const _ _ _ => 1
  | .Struct _ _ _ => 2
  | .LinearStruct _ _ _ => 3
  | .AffineStruct _ _ _ => 4
  | .Enum _ _ _ => 5
  | .Fn _ => 6
  | .TapesGroup _ _ => 7
  | .Machine _ => 8
  | .Effect _ _ => 9
  | .Law _ => 10
  | .Mapping _ _ _ _ => 11
  | .TokensGroup _ _ => 12
  | .Grammar _ _ _ _ => 13
  | .Query _ _ _ _ => 14
  | .Pub _ => 15
mutual
def __kayo_lt_KTopItem (x y : KTopItem) : Bool :=
  match x, y with
  | .Import a0 a1, .Import b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Const a0 a1 a2, .Const b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Struct a0 a1 a2, .Struct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .LinearStruct a0 a1 a2, .LinearStruct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .AffineStruct a0 a1 a2, .AffineStruct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Enum a0 a1 a2, .Enum b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (KayoKeyOrd.kLt a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Fn a0, .Fn b0 => (KayoKeyOrd.kLt a0 b0)
  | .TapesGroup a0 a1, .TapesGroup b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Machine a0, .Machine b0 => (KayoKeyOrd.kLt a0 b0)
  | .Effect a0 a1, .Effect b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Law a0, .Law b0 => (KayoKeyOrd.kLt a0 b0)
  | .Mapping a0 a1 a2 a3, .Mapping b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .TokensGroup a0 a1, .TokensGroup b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Grammar a0 a1 a2 a3, .Grammar b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Query a0 a1 a2 a3, .Query b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (KayoKeyOrd.kLt a3 b3) else (KayoKeyOrd.kLt a2 b2)) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Pub a0, .Pub b0 => (__kayo_lt_KTopItem a0 b0)
  | x', y' => __kayo_tag_KTopItem x' < __kayo_tag_KTopItem y'
termination_by structural x
end
instance : KayoKeyOrd KTopItem := ⟨__kayo_lt_KTopItem⟩
inductive KProgram where
  | Program : (List KTopItem) → (List KTestDecl) → KProgram
def __kayo_canon_KProgram (x : KProgram) : String :=
  match x with
  | .Program a0 a1 => "ctor(KProgram::Program(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon KProgram := ⟨__kayo_canon_KProgram⟩
instance : Repr KProgram where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KProgram (x y : KProgram) : Bool :=
  match x, y with
  | .Program a0 a1, .Program b0 b1 => (a0 == b0) && (a1 == b1)
instance : BEq KProgram := ⟨__kayo_eq_KProgram⟩
def __kayo_lt_KProgram (x y : KProgram) : Bool :=
  match x, y with
  | .Program a0 a1, .Program b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
instance : KayoKeyOrd KProgram := ⟨__kayo_lt_KProgram⟩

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

end KayoSpec
