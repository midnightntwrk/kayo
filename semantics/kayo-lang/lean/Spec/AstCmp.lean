module
public import Spec.AstDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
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
def __kayo_cmp_KType (x y : KType) : Ordering :=
  match x with
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 0 (__kayo_tag_KType y)
  | .Bool => match y with | .Bool => Ordering.eq | _ => compare 1 (__kayo_tag_KType y)
  | .U8 => match y with | .U8 => Ordering.eq | _ => compare 2 (__kayo_tag_KType y)
  | .U16 => match y with | .U16 => Ordering.eq | _ => compare 3 (__kayo_tag_KType y)
  | .U32 => match y with | .U32 => Ordering.eq | _ => compare 4 (__kayo_tag_KType y)
  | .U64 => match y with | .U64 => Ordering.eq | _ => compare 5 (__kayo_tag_KType y)
  | .I64 => match y with | .I64 => Ordering.eq | _ => compare 6 (__kayo_tag_KType y)
  | .U256 => match y with | .U256 => Ordering.eq | _ => compare 7 (__kayo_tag_KType y)
  | .F32 => match y with | .F32 => Ordering.eq | _ => compare 8 (__kayo_tag_KType y)
  | .F64 => match y with | .F64 => Ordering.eq | _ => compare 9 (__kayo_tag_KType y)
  | .Int => match y with | .Int => Ordering.eq | _ => compare 10 (__kayo_tag_KType y)
  | .Str => match y with | .Str => Ordering.eq | _ => compare 11 (__kayo_tag_KType y)
  | .Bytes => match y with | .Bytes => Ordering.eq | _ => compare 12 (__kayo_tag_KType y)
  | .Named a0 => match y with | .Named b0 => (KayoCmp.kCmp a0 b0) | _ => compare 13 (__kayo_tag_KType y)
  | .LiteralRange a0 a1 => match y with | .LiteralRange b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KType y)
  | .Any => match y with | .Any => Ordering.eq | _ => compare 15 (__kayo_tag_KType y)
  | .Conflict => match y with | .Conflict => Ordering.eq | _ => compare 16 (__kayo_tag_KType y)
  | .MachineStep a0 => match y with | .MachineStep b0 => (__kayo_cmp_KType a0 b0) | _ => compare 17 (__kayo_tag_KType y)
  | .MachineTapes a0 => match y with | .MachineTapes b0 => (__kayo_cmp_KType a0 b0) | _ => compare 18 (__kayo_tag_KType y)
  | .Generic a0 a1 => match y with | .Generic b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KType y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KType a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 20 (__kayo_tag_KType y)
termination_by structural x
def __kayo_cmp_KTypeList (x y : KTypeList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTypeList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KType a0 b0) | _ => compare 1 (__kayo_tag_KTypeList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KType a0 b0) with | .eq => (__kayo_cmp_KTypeList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTypeList y)
termination_by structural x
end
instance : KayoCmp KType := ⟨__kayo_cmp_KType⟩
instance : BEq KType := ⟨fun x y => __kayo_cmp_KType x y == .eq⟩
instance : KayoKeyOrd KType := ⟨fun x y => __kayo_cmp_KType x y == .lt⟩
instance : KayoCmp KTypeList := ⟨__kayo_cmp_KTypeList⟩
instance : BEq KTypeList := ⟨fun x y => __kayo_cmp_KTypeList x y == .eq⟩
instance : KayoKeyOrd KTypeList := ⟨fun x y => __kayo_cmp_KTypeList x y == .lt⟩
def __kayo_cmp_KEffectBind (x y : KEffectBind) : Ordering :=
  match x with
  | .Bind a0 a1 => match y with | .Bind b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KEffectBind := ⟨__kayo_cmp_KEffectBind⟩
instance : BEq KEffectBind := ⟨fun x y => __kayo_cmp_KEffectBind x y == .eq⟩
instance : KayoKeyOrd KEffectBind := ⟨fun x y => __kayo_cmp_KEffectBind x y == .lt⟩
def __kayo_tag_KEffectBindList : KEffectBindList → Nat
  | .Nil => 0
  | .One _ _ => 1
  | .Single _ => 2
  | .Cons _ _ => 3
mutual
def __kayo_cmp_KEffectBindList (x y : KEffectBindList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KEffectBindList y)
  | .One a0 a1 => match y with | .One b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KEffectBindList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KEffectBindList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KEffectBindList a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KEffectBindList y)
termination_by structural x
end
instance : KayoCmp KEffectBindList := ⟨__kayo_cmp_KEffectBindList⟩
instance : BEq KEffectBindList := ⟨fun x y => __kayo_cmp_KEffectBindList x y == .eq⟩
instance : KayoKeyOrd KEffectBindList := ⟨fun x y => __kayo_cmp_KEffectBindList x y == .lt⟩
def __kayo_tag_KBitField : KBitField → Nat
  | .Lit _ _ => 0
  | .HexLit _ _ => 1
  | .Var _ _ => 2
def __kayo_cmp_KBitField (x y : KBitField) : Ordering :=
  match x with
  | .Lit a0 a1 => match y with | .Lit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KBitField y)
  | .HexLit a0 a1 => match y with | .HexLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KBitField y)
  | .Var a0 a1 => match y with | .Var b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBitField y)
instance : KayoCmp KBitField := ⟨__kayo_cmp_KBitField⟩
instance : BEq KBitField := ⟨fun x y => __kayo_cmp_KBitField x y == .eq⟩
instance : KayoKeyOrd KBitField := ⟨fun x y => __kayo_cmp_KBitField x y == .lt⟩
def __kayo_tag_KBitFieldList : KBitFieldList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KBitFieldList (x y : KBitFieldList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KBitFieldList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KBitFieldList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KBitFieldList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBitFieldList y)
termination_by structural x
end
instance : KayoCmp KBitFieldList := ⟨__kayo_cmp_KBitFieldList⟩
instance : BEq KBitFieldList := ⟨fun x y => __kayo_cmp_KBitFieldList x y == .eq⟩
instance : KayoKeyOrd KBitFieldList := ⟨fun x y => __kayo_cmp_KBitFieldList x y == .lt⟩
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
def __kayo_cmp_KFieldPat (x y : KFieldPat) : Ordering :=
  match x with
  | .Shorthand a0 => match y with | .Shorthand b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFieldPat y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFieldPat y)
termination_by structural x
def __kayo_cmp_KFieldPatList (x y : KFieldPatList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldPatList y)
  | .Rest => match y with | .Rest => Ordering.eq | _ => compare 1 (__kayo_tag_KFieldPatList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KFieldPat a0 b0) | _ => compare 2 (__kayo_tag_KFieldPatList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KFieldPat a0 b0) with | .eq => (__kayo_cmp_KFieldPatList a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KFieldPatList y)
termination_by structural x
def __kayo_cmp_KListPatElem (x y : KListPatElem) : Ordering :=
  match x with
  | .Elem a0 => match y with | .Elem b0 => (__kayo_cmp_KPat a0 b0) | _ => compare 0 (__kayo_tag_KListPatElem y)
  | .RestWild => match y with | .RestWild => Ordering.eq | _ => compare 1 (__kayo_tag_KListPatElem y)
  | .RestBind a0 => match y with | .RestBind b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KListPatElem y)
termination_by structural x
def __kayo_cmp_KListPatElemList (x y : KListPatElemList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KListPatElemList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KListPatElem a0 b0) | _ => compare 1 (__kayo_tag_KListPatElemList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KListPatElem a0 b0) with | .eq => (__kayo_cmp_KListPatElemList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KListPatElemList y)
termination_by structural x
def __kayo_cmp_KPat (x y : KPat) : Ordering :=
  match x with
  | .Wild => match y with | .Wild => Ordering.eq | _ => compare 0 (__kayo_tag_KPat y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KPat y)
  | .IntLit a0 => match y with | .IntLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KPat y)
  | .DecLit a0 => match y with | .DecLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KPat y)
  | .HexLit a0 => match y with | .HexLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KPat y)
  | .FloatLit a0 => match y with | .FloatLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KPat y)
  | .BoolTrue => match y with | .BoolTrue => Ordering.eq | _ => compare 6 (__kayo_tag_KPat y)
  | .BoolFalse => match y with | .BoolFalse => Ordering.eq | _ => compare 7 (__kayo_tag_KPat y)
  | .StrLit a0 => match y with | .StrLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KPat y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 9 (__kayo_tag_KPat y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPatList a1 b1) | o => o) | _ => compare 10 (__kayo_tag_KPat y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_KListPatElemList a0 b0) | _ => compare 11 (__kayo_tag_KPat y)
  | .CtorTuple a0 a1 a2 => match y with | .CtorTuple b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KPatList a2 b2) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KPat y)
  | .CtorStruct a0 a1 a2 => match y with | .CtorStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KFieldPatList a2 b2) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KPat y)
  | .CtorUnit a0 a1 => match y with | .CtorUnit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KPat y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldPatList a1 b1) | o => o) | _ => compare 15 (__kayo_tag_KPat y)
  | .AnonStruct a0 => match y with | .AnonStruct b0 => (__kayo_cmp_KFieldPatList a0 b0) | _ => compare 16 (__kayo_tag_KPat y)
  | .Bits a0 => match y with | .Bits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 17 (__kayo_tag_KPat y)
  | .At a0 a1 => match y with | .At b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 18 (__kayo_tag_KPat y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPat a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KPat y)
termination_by structural x
def __kayo_cmp_KPatList (x y : KPatList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KPatList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KPat a0 b0) | _ => compare 1 (__kayo_tag_KPatList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KPat a0 b0) with | .eq => (__kayo_cmp_KPatList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KPatList y)
termination_by structural x
end
instance : KayoCmp KFieldPat := ⟨__kayo_cmp_KFieldPat⟩
instance : BEq KFieldPat := ⟨fun x y => __kayo_cmp_KFieldPat x y == .eq⟩
instance : KayoKeyOrd KFieldPat := ⟨fun x y => __kayo_cmp_KFieldPat x y == .lt⟩
instance : KayoCmp KFieldPatList := ⟨__kayo_cmp_KFieldPatList⟩
instance : BEq KFieldPatList := ⟨fun x y => __kayo_cmp_KFieldPatList x y == .eq⟩
instance : KayoKeyOrd KFieldPatList := ⟨fun x y => __kayo_cmp_KFieldPatList x y == .lt⟩
instance : KayoCmp KListPatElem := ⟨__kayo_cmp_KListPatElem⟩
instance : BEq KListPatElem := ⟨fun x y => __kayo_cmp_KListPatElem x y == .eq⟩
instance : KayoKeyOrd KListPatElem := ⟨fun x y => __kayo_cmp_KListPatElem x y == .lt⟩
instance : KayoCmp KListPatElemList := ⟨__kayo_cmp_KListPatElemList⟩
instance : BEq KListPatElemList := ⟨fun x y => __kayo_cmp_KListPatElemList x y == .eq⟩
instance : KayoKeyOrd KListPatElemList := ⟨fun x y => __kayo_cmp_KListPatElemList x y == .lt⟩
instance : KayoCmp KPat := ⟨__kayo_cmp_KPat⟩
instance : BEq KPat := ⟨fun x y => __kayo_cmp_KPat x y == .eq⟩
instance : KayoKeyOrd KPat := ⟨fun x y => __kayo_cmp_KPat x y == .lt⟩
instance : KayoCmp KPatList := ⟨__kayo_cmp_KPatList⟩
instance : BEq KPatList := ⟨fun x y => __kayo_cmp_KPatList x y == .eq⟩
instance : KayoKeyOrd KPatList := ⟨fun x y => __kayo_cmp_KPatList x y == .lt⟩
def __kayo_tag_KStatePat : KStatePat → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
def __kayo_cmp_KStatePat (x y : KStatePat) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStatePat y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStatePat y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KStatePat y)
instance : KayoCmp KStatePat := ⟨__kayo_cmp_KStatePat⟩
instance : BEq KStatePat := ⟨fun x y => __kayo_cmp_KStatePat x y == .eq⟩
instance : KayoKeyOrd KStatePat := ⟨fun x y => __kayo_cmp_KStatePat x y == .lt⟩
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
def __kayo_cmp_KBlock (x y : KBlock) : Ordering :=
  match x with
  | .Empty => match y with | .Empty => Ordering.eq | _ => compare 0 (__kayo_tag_KBlock y)
  | .Tail a0 => match y with | .Tail b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KBlock y)
  | .ExprSeq a0 a1 => match y with | .ExprSeq b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KBlock a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KBlock y)
  | .StmtSeq a0 a1 => match y with | .StmtSeq b0 b1 => (match (__kayo_cmp_KStmt a0 b0) with | .eq => (__kayo_cmp_KBlock a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KBlock y)
termination_by structural x
def __kayo_cmp_KCondExpr (x y : KCondExpr) : Ordering :=
  match x with
  | .Wrap a0 => match y with | .Wrap b0 => (__kayo_cmp_KExpr a0 b0)
termination_by structural x
def __kayo_cmp_KExpr (x y : KExpr) : Ordering :=
  match x with
  | .Unconstrained a0 => match y with | .Unconstrained b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KExpr y)
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 1 (__kayo_tag_KExpr y)
  | .IntLit a0 => match y with | .IntLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KExpr y)
  | .FixedLit a0 a1 => match y with | .FixedLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KExpr y)
  | .HexLit a0 => match y with | .HexLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KExpr y)
  | .FloatLit a0 => match y with | .FloatLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KExpr y)
  | .BoolTrue => match y with | .BoolTrue => Ordering.eq | _ => compare 6 (__kayo_tag_KExpr y)
  | .BoolFalse => match y with | .BoolFalse => Ordering.eq | _ => compare 7 (__kayo_tag_KExpr y)
  | .StrLit a0 => match y with | .StrLit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KExpr y)
  | .Var a0 => match y with | .Var b0 => (KayoCmp.kCmp a0 b0) | _ => compare 9 (__kayo_tag_KExpr y)
  | .Block a0 => match y with | .Block b0 => (__kayo_cmp_KBlock a0 b0) | _ => compare 10 (__kayo_tag_KExpr y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 11 (__kayo_tag_KExpr y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_KListElemList a0 b0) | _ => compare 12 (__kayo_tag_KExpr y)
  | .StructLit a0 a1 => match y with | .StructLit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 13 (__kayo_tag_KExpr y)
  | .Call a0 a1 => match y with | .Call b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 14 (__kayo_tag_KExpr y)
  | .QualPath a0 a1 => match y with | .QualPath b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 15 (__kayo_tag_KExpr y)
  | .QualCall a0 a1 a2 => match y with | .QualCall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExprList a2 b2) | o => o) | o => o) | _ => compare 16 (__kayo_tag_KExpr y)
  | .QualStruct a0 a1 a2 => match y with | .QualStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KFieldInitList a2 b2) | o => o) | o => o) | _ => compare 17 (__kayo_tag_KExpr y)
  | .MachineInit a0 a1 => match y with | .MachineInit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 18 (__kayo_tag_KExpr y)
  | .MachineRun a0 a1 => match y with | .MachineRun b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 19 (__kayo_tag_KExpr y)
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 20 (__kayo_tag_KExpr y)
  | .Index a0 a1 => match y with | .Index b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 21 (__kayo_tag_KExpr y)
  | .MethodCall a0 a1 a2 => match y with | .MethodCall b0 b1 b2 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExprList a2 b2) | o => o) | o => o) | _ => compare 22 (__kayo_tag_KExpr y)
  | .Try a0 => match y with | .Try b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 23 (__kayo_tag_KExpr y)
  | .Handle a0 a1 => match y with | .Handle b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KHandleArmList a1 b1) | o => o) | _ => compare 24 (__kayo_tag_KExpr y)
  | .HandleEffect a0 a1 => match y with | .HandleEffect b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 25 (__kayo_tag_KExpr y)
  | .IsPat a0 a1 => match y with | .IsPat b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 26 (__kayo_tag_KExpr y)
  | .Neg a0 => match y with | .Neg b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 27 (__kayo_tag_KExpr y)
  | .Not a0 => match y with | .Not b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 28 (__kayo_tag_KExpr y)
  | .Mul a0 a1 => match y with | .Mul b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 29 (__kayo_tag_KExpr y)
  | .Div a0 a1 => match y with | .Div b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 30 (__kayo_tag_KExpr y)
  | .Rem a0 a1 => match y with | .Rem b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 31 (__kayo_tag_KExpr y)
  | .Add a0 a1 => match y with | .Add b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 32 (__kayo_tag_KExpr y)
  | .Sub a0 a1 => match y with | .Sub b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 33 (__kayo_tag_KExpr y)
  | .Concat a0 a1 => match y with | .Concat b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 34 (__kayo_tag_KExpr y)
  | .Shl a0 a1 => match y with | .Shl b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 35 (__kayo_tag_KExpr y)
  | .Shr a0 a1 => match y with | .Shr b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 36 (__kayo_tag_KExpr y)
  | .BitAnd a0 a1 => match y with | .BitAnd b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 37 (__kayo_tag_KExpr y)
  | .BitXor a0 a1 => match y with | .BitXor b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 38 (__kayo_tag_KExpr y)
  | .BitOr a0 a1 => match y with | .BitOr b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 39 (__kayo_tag_KExpr y)
  | .Eq a0 a1 => match y with | .Eq b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 40 (__kayo_tag_KExpr y)
  | .Ne a0 a1 => match y with | .Ne b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 41 (__kayo_tag_KExpr y)
  | .Lt a0 a1 => match y with | .Lt b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 42 (__kayo_tag_KExpr y)
  | .Le a0 a1 => match y with | .Le b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 43 (__kayo_tag_KExpr y)
  | .Gt a0 a1 => match y with | .Gt b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 44 (__kayo_tag_KExpr y)
  | .Ge a0 a1 => match y with | .Ge b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 45 (__kayo_tag_KExpr y)
  | .And a0 a1 => match y with | .And b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 46 (__kayo_tag_KExpr y)
  | .Or a0 a1 => match y with | .Or b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 47 (__kayo_tag_KExpr y)
  | .Implies a0 a1 => match y with | .Implies b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 48 (__kayo_tag_KExpr y)
  | .Pipe a0 a1 => match y with | .Pipe b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 49 (__kayo_tag_KExpr y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (__kayo_cmp_KCondExpr a0 b0) with | .eq => (match (__kayo_cmp_KBlock a1 b1) with | .eq => (__kayo_cmp_KBlock_nested0 a2 b2) | o => o) | o => o) | _ => compare 50 (__kayo_tag_KExpr y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (__kayo_cmp_KCondExpr a0 b0) with | .eq => (__kayo_cmp_KMatchArmList a1 b1) | o => o) | _ => compare 51 (__kayo_tag_KExpr y)
  | .Lambda a0 a1 => match y with | .Lambda b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 52 (__kayo_tag_KExpr y)
  | .Forall a0 a1 a2 => match y with | .Forall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 53 (__kayo_tag_KExpr y)
  | .Exists a0 a1 a2 => match y with | .Exists b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 54 (__kayo_tag_KExpr y)
  | .Let a0 a1 a2 a3 => match y with | .Let b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (__kayo_cmp_KExpr a2 b2) with | .eq => (__kayo_cmp_KExpr a3 b3) | o => o) | o => o) | o => o) | _ => compare 55 (__kayo_tag_KExpr y)
termination_by structural x
def __kayo_cmp_KExprList (x y : KExprList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KExprList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KExprList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KExpr a0 b0) with | .eq => (__kayo_cmp_KExprList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KExprList y)
termination_by structural x
def __kayo_cmp_KFieldInit (x y : KFieldInit) : Ordering :=
  match x with
  | .Shorthand a0 => match y with | .Shorthand b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFieldInit y)
  | .Init a0 a1 => match y with | .Init b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFieldInit y)
  | .Spread a0 => match y with | .Spread b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 2 (__kayo_tag_KFieldInit y)
termination_by structural x
def __kayo_cmp_KFieldInitList (x y : KFieldInitList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldInitList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KFieldInit a0 b0) | _ => compare 1 (__kayo_tag_KFieldInitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KFieldInit a0 b0) with | .eq => (__kayo_cmp_KFieldInitList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KFieldInitList y)
termination_by structural x
def __kayo_cmp_KHandleArm (x y : KHandleArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_KHandleArmList (x y : KHandleArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KHandleArmList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KHandleArm a0 b0) | _ => compare 1 (__kayo_tag_KHandleArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KHandleArm a0 b0) with | .eq => (__kayo_cmp_KHandleArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KHandleArmList y)
termination_by structural x
def __kayo_cmp_KListElem (x y : KListElem) : Ordering :=
  match x with
  | .Expr a0 => match y with | .Expr b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 0 (__kayo_tag_KListElem y)
  | .Spread a0 => match y with | .Spread b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KListElem y)
termination_by structural x
def __kayo_cmp_KListElemList (x y : KListElemList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KListElemList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KListElem a0 b0) | _ => compare 1 (__kayo_tag_KListElemList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KListElem a0 b0) with | .eq => (__kayo_cmp_KListElemList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KListElemList y)
termination_by structural x
def __kayo_cmp_KMatchArm (x y : KMatchArm) : Ordering :=
  match x with
  | .Arm a0 a1 a2 => match y with | .Arm b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KBlock_nested1 a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o)
termination_by structural x
def __kayo_cmp_KMatchArmList (x y : KMatchArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KMatchArmList y)
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KMatchArm a0 b0) | _ => compare 1 (__kayo_tag_KMatchArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KMatchArm a0 b0) with | .eq => (__kayo_cmp_KMatchArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KMatchArmList y)
termination_by structural x
def __kayo_cmp_KStmt (x y : KStmt) : Ordering :=
  match x with
  | .Let a0 a1 a2 => match y with | .Let b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KExpr a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KStmt y)
  | .Requires a0 => match y with | .Requires b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 1 (__kayo_tag_KStmt y)
  | .Emit a0 => match y with | .Emit b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 2 (__kayo_tag_KStmt y)
  | .Discard a0 => match y with | .Discard b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 3 (__kayo_tag_KStmt y)
  | .Expr a0 => match y with | .Expr b0 => (__kayo_cmp_KExpr a0 b0) | _ => compare 4 (__kayo_tag_KStmt y)
termination_by structural x
def __kayo_cmp_KBlock_nested0 (x y : (Option KExpr)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_KExpr a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
def __kayo_cmp_KBlock_nested1 (x y : (Option KBlock)) : Ordering :=
  match x, y with
  | some a, some b => (__kayo_cmp_KBlock a b)
  | some _, none => .lt
  | none, some _ => .gt
  | none, none => .eq
termination_by structural x
end
instance : KayoCmp KBlock := ⟨__kayo_cmp_KBlock⟩
instance : BEq KBlock := ⟨fun x y => __kayo_cmp_KBlock x y == .eq⟩
instance : KayoKeyOrd KBlock := ⟨fun x y => __kayo_cmp_KBlock x y == .lt⟩
instance : KayoCmp KCondExpr := ⟨__kayo_cmp_KCondExpr⟩
instance : BEq KCondExpr := ⟨fun x y => __kayo_cmp_KCondExpr x y == .eq⟩
instance : KayoKeyOrd KCondExpr := ⟨fun x y => __kayo_cmp_KCondExpr x y == .lt⟩
instance : KayoCmp KExpr := ⟨__kayo_cmp_KExpr⟩
instance : BEq KExpr := ⟨fun x y => __kayo_cmp_KExpr x y == .eq⟩
instance : KayoKeyOrd KExpr := ⟨fun x y => __kayo_cmp_KExpr x y == .lt⟩
instance : KayoCmp KExprList := ⟨__kayo_cmp_KExprList⟩
instance : BEq KExprList := ⟨fun x y => __kayo_cmp_KExprList x y == .eq⟩
instance : KayoKeyOrd KExprList := ⟨fun x y => __kayo_cmp_KExprList x y == .lt⟩
instance : KayoCmp KFieldInit := ⟨__kayo_cmp_KFieldInit⟩
instance : BEq KFieldInit := ⟨fun x y => __kayo_cmp_KFieldInit x y == .eq⟩
instance : KayoKeyOrd KFieldInit := ⟨fun x y => __kayo_cmp_KFieldInit x y == .lt⟩
instance : KayoCmp KFieldInitList := ⟨__kayo_cmp_KFieldInitList⟩
instance : BEq KFieldInitList := ⟨fun x y => __kayo_cmp_KFieldInitList x y == .eq⟩
instance : KayoKeyOrd KFieldInitList := ⟨fun x y => __kayo_cmp_KFieldInitList x y == .lt⟩
instance : KayoCmp KHandleArm := ⟨__kayo_cmp_KHandleArm⟩
instance : BEq KHandleArm := ⟨fun x y => __kayo_cmp_KHandleArm x y == .eq⟩
instance : KayoKeyOrd KHandleArm := ⟨fun x y => __kayo_cmp_KHandleArm x y == .lt⟩
instance : KayoCmp KHandleArmList := ⟨__kayo_cmp_KHandleArmList⟩
instance : BEq KHandleArmList := ⟨fun x y => __kayo_cmp_KHandleArmList x y == .eq⟩
instance : KayoKeyOrd KHandleArmList := ⟨fun x y => __kayo_cmp_KHandleArmList x y == .lt⟩
instance : KayoCmp KListElem := ⟨__kayo_cmp_KListElem⟩
instance : BEq KListElem := ⟨fun x y => __kayo_cmp_KListElem x y == .eq⟩
instance : KayoKeyOrd KListElem := ⟨fun x y => __kayo_cmp_KListElem x y == .lt⟩
instance : KayoCmp KListElemList := ⟨__kayo_cmp_KListElemList⟩
instance : BEq KListElemList := ⟨fun x y => __kayo_cmp_KListElemList x y == .eq⟩
instance : KayoKeyOrd KListElemList := ⟨fun x y => __kayo_cmp_KListElemList x y == .lt⟩
instance : KayoCmp KMatchArm := ⟨__kayo_cmp_KMatchArm⟩
instance : BEq KMatchArm := ⟨fun x y => __kayo_cmp_KMatchArm x y == .eq⟩
instance : KayoKeyOrd KMatchArm := ⟨fun x y => __kayo_cmp_KMatchArm x y == .lt⟩
instance : KayoCmp KMatchArmList := ⟨__kayo_cmp_KMatchArmList⟩
instance : BEq KMatchArmList := ⟨fun x y => __kayo_cmp_KMatchArmList x y == .eq⟩
instance : KayoKeyOrd KMatchArmList := ⟨fun x y => __kayo_cmp_KMatchArmList x y == .lt⟩
instance : KayoCmp KStmt := ⟨__kayo_cmp_KStmt⟩
instance : BEq KStmt := ⟨fun x y => __kayo_cmp_KStmt x y == .eq⟩
instance : KayoKeyOrd KStmt := ⟨fun x y => __kayo_cmp_KStmt x y == .lt⟩
def __kayo_cmp_KParam (x y : KParam) : Ordering :=
  match x with
  | .Param a0 a1 => match y with | .Param b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KParam := ⟨__kayo_cmp_KParam⟩
instance : BEq KParam := ⟨fun x y => __kayo_cmp_KParam x y == .eq⟩
instance : KayoKeyOrd KParam := ⟨fun x y => __kayo_cmp_KParam x y == .lt⟩
def __kayo_tag_KParamList : KParamList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KParamList (x y : KParamList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KParamList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KParamList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KParamList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KParamList y)
termination_by structural x
end
instance : KayoCmp KParamList := ⟨__kayo_cmp_KParamList⟩
instance : BEq KParamList := ⟨fun x y => __kayo_cmp_KParamList x y == .eq⟩
instance : KayoKeyOrd KParamList := ⟨fun x y => __kayo_cmp_KParamList x y == .lt⟩
def __kayo_tag_KTapeDiff : KTapeDiff → Nat
  | .Read _ _ => 0
  | .Write _ _ _ => 1
def __kayo_cmp_KTapeDiff (x y : KTapeDiff) : Ordering :=
  match x with
  | .Read a0 a1 => match y with | .Read b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeDiff y)
  | .Write a0 a1 a2 => match y with | .Write b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTapeDiff y)
instance : KayoCmp KTapeDiff := ⟨__kayo_cmp_KTapeDiff⟩
instance : BEq KTapeDiff := ⟨fun x y => __kayo_cmp_KTapeDiff x y == .eq⟩
instance : KayoKeyOrd KTapeDiff := ⟨fun x y => __kayo_cmp_KTapeDiff x y == .lt⟩
def __kayo_tag_KTapeDiffList : KTapeDiffList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeDiffList (x y : KTapeDiffList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeDiffList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeDiffList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeDiffList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeDiffList y)
termination_by structural x
end
instance : KayoCmp KTapeDiffList := ⟨__kayo_cmp_KTapeDiffList⟩
instance : BEq KTapeDiffList := ⟨fun x y => __kayo_cmp_KTapeDiffList x y == .eq⟩
instance : KayoKeyOrd KTapeDiffList := ⟨fun x y => __kayo_cmp_KTapeDiffList x y == .lt⟩
def __kayo_tag_KRuleSecondBrace : KRuleSecondBrace → Nat
  | .None => 0
  | .Diffs _ => 1
def __kayo_cmp_KRuleSecondBrace (x y : KRuleSecondBrace) : Ordering :=
  match x with
  | .None => match y with | .None => Ordering.eq | _ => compare 0 (__kayo_tag_KRuleSecondBrace y)
  | .Diffs a0 => match y with | .Diffs b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KRuleSecondBrace y)
instance : KayoCmp KRuleSecondBrace := ⟨__kayo_cmp_KRuleSecondBrace⟩
instance : BEq KRuleSecondBrace := ⟨fun x y => __kayo_cmp_KRuleSecondBrace x y == .eq⟩
instance : KayoKeyOrd KRuleSecondBrace := ⟨fun x y => __kayo_cmp_KRuleSecondBrace x y == .lt⟩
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
def __kayo_cmp_KStateExpr (x y : KStateExpr) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStateExpr y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStateExpr y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KStateExpr y)
  | .If a0 a1 a2 => match y with | .If b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KStateExpr a1 b1) with | .eq => (__kayo_cmp_KStateExpr a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KStateExpr y)
  | .Match a0 a1 => match y with | .Match b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStateMatchArmList a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KStateExpr y)
termination_by structural x
def __kayo_cmp_KStateMatchArm (x y : KStateMatchArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStateExpr a1 b1) | o => o)
termination_by structural x
def __kayo_cmp_KStateMatchArmList (x y : KStateMatchArmList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (__kayo_cmp_KStateMatchArm a0 b0) | _ => compare 0 (__kayo_tag_KStateMatchArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (__kayo_cmp_KStateMatchArm a0 b0) with | .eq => (__kayo_cmp_KStateMatchArmList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStateMatchArmList y)
termination_by structural x
end
instance : KayoCmp KStateExpr := ⟨__kayo_cmp_KStateExpr⟩
instance : BEq KStateExpr := ⟨fun x y => __kayo_cmp_KStateExpr x y == .eq⟩
instance : KayoKeyOrd KStateExpr := ⟨fun x y => __kayo_cmp_KStateExpr x y == .lt⟩
instance : KayoCmp KStateMatchArm := ⟨__kayo_cmp_KStateMatchArm⟩
instance : BEq KStateMatchArm := ⟨fun x y => __kayo_cmp_KStateMatchArm x y == .eq⟩
instance : KayoKeyOrd KStateMatchArm := ⟨fun x y => __kayo_cmp_KStateMatchArm x y == .lt⟩
instance : KayoCmp KStateMatchArmList := ⟨__kayo_cmp_KStateMatchArmList⟩
instance : BEq KStateMatchArmList := ⟨fun x y => __kayo_cmp_KStateMatchArmList x y == .eq⟩
instance : KayoKeyOrd KStateMatchArmList := ⟨fun x y => __kayo_cmp_KStateMatchArmList x y == .lt⟩
def __kayo_tag_KTapeOrInit : KTapeOrInit → Nat
  | .ReadOrInit _ _ => 0
  | .ReadWild _ => 1
  | .WriteExpr _ _ _ => 2
  | .WriteWild _ _ => 3
def __kayo_cmp_KTapeOrInit (x y : KTapeOrInit) : Ordering :=
  match x with
  | .ReadOrInit a0 a1 => match y with | .ReadOrInit b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeOrInit y)
  | .ReadWild a0 => match y with | .ReadWild b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeOrInit y)
  | .WriteExpr a0 a1 a2 => match y with | .WriteExpr b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KTapeOrInit y)
  | .WriteWild a0 a1 => match y with | .WriteWild b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KTapeOrInit y)
instance : KayoCmp KTapeOrInit := ⟨__kayo_cmp_KTapeOrInit⟩
instance : BEq KTapeOrInit := ⟨fun x y => __kayo_cmp_KTapeOrInit x y == .eq⟩
instance : KayoKeyOrd KTapeOrInit := ⟨fun x y => __kayo_cmp_KTapeOrInit x y == .lt⟩
def __kayo_tag_KTapeOrInitList : KTapeOrInitList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeOrInitList (x y : KTapeOrInitList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeOrInitList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeOrInitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeOrInitList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeOrInitList y)
termination_by structural x
end
instance : KayoCmp KTapeOrInitList := ⟨__kayo_cmp_KTapeOrInitList⟩
instance : BEq KTapeOrInitList := ⟨fun x y => __kayo_cmp_KTapeOrInitList x y == .eq⟩
instance : KayoKeyOrd KTapeOrInitList := ⟨fun x y => __kayo_cmp_KTapeOrInitList x y == .lt⟩
def __kayo_tag_KRuleBody : KRuleBody → Nat
  | .Plain _ => 0
  | .TransTuple _ _ _ _ => 1
  | .TransIf _ _ _ _ _ => 2
  | .TransMatch _ _ _ _ => 3
  | .TransBrace _ _ _ _ => 4
def __kayo_cmp_KRuleBody (x y : KRuleBody) : Ordering :=
  match x with
  | .Plain a0 => match y with | .Plain b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KRuleBody y)
  | .TransTuple a0 a1 a2 a3 => match y with | .TransTuple b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KRuleBody y)
  | .TransIf a0 a1 a2 a3 a4 => match y with | .TransIf b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KRuleBody y)
  | .TransMatch a0 a1 a2 a3 => match y with | .TransMatch b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KRuleBody y)
  | .TransBrace a0 a1 a2 a3 => match y with | .TransBrace b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KRuleBody y)
instance : KayoCmp KRuleBody := ⟨__kayo_cmp_KRuleBody⟩
instance : BEq KRuleBody := ⟨fun x y => __kayo_cmp_KRuleBody x y == .eq⟩
instance : KayoKeyOrd KRuleBody := ⟨fun x y => __kayo_cmp_KRuleBody x y == .lt⟩
def __kayo_tag_KRuleDecl : KRuleDecl → Nat
  | .Rule _ _ _ _ _ => 0
  | .OverrideRule _ _ _ _ _ => 1
def __kayo_cmp_KRuleDecl (x y : KRuleDecl) : Ordering :=
  match x with
  | .Rule a0 a1 a2 a3 a4 => match y with | .Rule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KRuleDecl y)
  | .OverrideRule a0 a1 a2 a3 a4 => match y with | .OverrideRule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KRuleDecl y)
instance : KayoCmp KRuleDecl := ⟨__kayo_cmp_KRuleDecl⟩
instance : BEq KRuleDecl := ⟨fun x y => __kayo_cmp_KRuleDecl x y == .eq⟩
instance : KayoKeyOrd KRuleDecl := ⟨fun x y => __kayo_cmp_KRuleDecl x y == .lt⟩
def __kayo_cmp_KFieldDecl (x y : KFieldDecl) : Ordering :=
  match x with
  | .Field a0 a1 => match y with | .Field b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KFieldDecl := ⟨__kayo_cmp_KFieldDecl⟩
instance : BEq KFieldDecl := ⟨fun x y => __kayo_cmp_KFieldDecl x y == .eq⟩
instance : KayoKeyOrd KFieldDecl := ⟨fun x y => __kayo_cmp_KFieldDecl x y == .lt⟩
def __kayo_tag_KTapeDecl : KTapeDecl → Nat
  | .Rw _ _ => 0
  | .Ro _ _ => 1
  | .Spread _ => 2
def __kayo_cmp_KTapeDecl (x y : KTapeDecl) : Ordering :=
  match x with
  | .Rw a0 a1 => match y with | .Rw b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTapeDecl y)
  | .Ro a0 a1 => match y with | .Ro b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KTapeDecl y)
  | .Spread a0 => match y with | .Spread b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KTapeDecl y)
instance : KayoCmp KTapeDecl := ⟨__kayo_cmp_KTapeDecl⟩
instance : BEq KTapeDecl := ⟨fun x y => __kayo_cmp_KTapeDecl x y == .eq⟩
instance : KayoKeyOrd KTapeDecl := ⟨fun x y => __kayo_cmp_KTapeDecl x y == .lt⟩
def __kayo_tag_KTapeDeclList : KTapeDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTapeDeclList (x y : KTapeDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTapeDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTapeDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTapeDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTapeDeclList y)
termination_by structural x
end
instance : KayoCmp KTapeDeclList := ⟨__kayo_cmp_KTapeDeclList⟩
instance : BEq KTapeDeclList := ⟨fun x y => __kayo_cmp_KTapeDeclList x y == .eq⟩
instance : KayoKeyOrd KTapeDeclList := ⟨fun x y => __kayo_cmp_KTapeDeclList x y == .lt⟩
def __kayo_tag_KFieldDeclList : KFieldDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KFieldDeclList (x y : KFieldDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KFieldDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KFieldDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFieldDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KFieldDeclList y)
termination_by structural x
end
instance : KayoCmp KFieldDeclList := ⟨__kayo_cmp_KFieldDeclList⟩
instance : BEq KFieldDeclList := ⟨fun x y => __kayo_cmp_KFieldDeclList x y == .eq⟩
instance : KayoKeyOrd KFieldDeclList := ⟨fun x y => __kayo_cmp_KFieldDeclList x y == .lt⟩
def __kayo_tag_KVariantDecl : KVariantDecl → Nat
  | .Unit _ => 0
  | .Tuple _ _ => 1
  | .Struct _ _ => 2
  | .TermUnit _ => 3
  | .TermTuple _ _ => 4
  | .TermStruct _ _ => 5
def __kayo_cmp_KVariantDecl (x y : KVariantDecl) : Ordering :=
  match x with
  | .Unit a0 => match y with | .Unit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KVariantDecl y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KVariantDecl y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KVariantDecl y)
  | .TermUnit a0 => match y with | .TermUnit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KVariantDecl y)
  | .TermTuple a0 a1 => match y with | .TermTuple b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KVariantDecl y)
  | .TermStruct a0 a1 => match y with | .TermStruct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KVariantDecl y)
instance : KayoCmp KVariantDecl := ⟨__kayo_cmp_KVariantDecl⟩
instance : BEq KVariantDecl := ⟨fun x y => __kayo_cmp_KVariantDecl x y == .eq⟩
instance : KayoKeyOrd KVariantDecl := ⟨fun x y => __kayo_cmp_KVariantDecl x y == .lt⟩
def __kayo_tag_KVariantList : KVariantList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KVariantList (x y : KVariantList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KVariantList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KVariantList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KVariantList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KVariantList y)
termination_by structural x
end
instance : KayoCmp KVariantList := ⟨__kayo_cmp_KVariantList⟩
instance : BEq KVariantList := ⟨fun x y => __kayo_cmp_KVariantList x y == .eq⟩
instance : KayoKeyOrd KVariantList := ⟨fun x y => __kayo_cmp_KVariantList x y == .lt⟩
def __kayo_tag_KMachineItem : KMachineItem → Nat
  | .Tapes _ => 0
  | .States _ => 1
  | .Rule _ => 2
  | .RemoveRule _ => 3
def __kayo_cmp_KMachineItem (x y : KMachineItem) : Ordering :=
  match x with
  | .Tapes a0 => match y with | .Tapes b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KMachineItem y)
  | .States a0 => match y with | .States b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KMachineItem y)
  | .Rule a0 => match y with | .Rule b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KMachineItem y)
  | .RemoveRule a0 => match y with | .RemoveRule b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KMachineItem y)
instance : KayoCmp KMachineItem := ⟨__kayo_cmp_KMachineItem⟩
instance : BEq KMachineItem := ⟨fun x y => __kayo_cmp_KMachineItem x y == .eq⟩
instance : KayoKeyOrd KMachineItem := ⟨fun x y => __kayo_cmp_KMachineItem x y == .lt⟩
def __kayo_tag_KLawBody : KLawBody → Nat
  | .Expr _ => 0
  | .ForallSlice _ _ _ _ => 1
  | .ForallVals _ _ => 2
def __kayo_cmp_KLawBody (x y : KLawBody) : Ordering :=
  match x with
  | .Expr a0 => match y with | .Expr b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KLawBody y)
  | .ForallSlice a0 a1 a2 a3 => match y with | .ForallSlice b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KLawBody y)
  | .ForallVals a0 a1 => match y with | .ForallVals b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KLawBody y)
instance : KayoCmp KLawBody := ⟨__kayo_cmp_KLawBody⟩
instance : BEq KLawBody := ⟨fun x y => __kayo_cmp_KLawBody x y == .eq⟩
instance : KayoKeyOrd KLawBody := ⟨fun x y => __kayo_cmp_KLawBody x y == .lt⟩
def __kayo_cmp_KMappingArm (x y : KMappingArm) : Ordering :=
  match x with
  | .Arm a0 a1 => match y with | .Arm b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KMappingArm := ⟨__kayo_cmp_KMappingArm⟩
instance : BEq KMappingArm := ⟨fun x y => __kayo_cmp_KMappingArm x y == .eq⟩
instance : KayoKeyOrd KMappingArm := ⟨fun x y => __kayo_cmp_KMappingArm x y == .lt⟩
def __kayo_tag_KAttr : KAttr → Nat
  | .Flag _ => 0
  | .Arg _ _ => 1
  | .Decreases _ => 2
def __kayo_cmp_KAttr (x y : KAttr) : Ordering :=
  match x with
  | .Flag a0 => match y with | .Flag b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KAttr y)
  | .Arg a0 a1 => match y with | .Arg b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KAttr y)
  | .Decreases a0 => match y with | .Decreases b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KAttr y)
instance : KayoCmp KAttr := ⟨__kayo_cmp_KAttr⟩
instance : BEq KAttr := ⟨fun x y => __kayo_cmp_KAttr x y == .eq⟩
instance : KayoKeyOrd KAttr := ⟨fun x y => __kayo_cmp_KAttr x y == .lt⟩
def __kayo_cmp_KHookBind (x y : KHookBind) : Ordering :=
  match x with
  | .Bind a0 a1 a2 a3 => match y with | .Bind b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp KHookBind := ⟨__kayo_cmp_KHookBind⟩
instance : BEq KHookBind := ⟨fun x y => __kayo_cmp_KHookBind x y == .eq⟩
instance : KayoKeyOrd KHookBind := ⟨fun x y => __kayo_cmp_KHookBind x y == .lt⟩
def __kayo_tag_KHookBindList : KHookBindList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KHookBindList (x y : KHookBindList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KHookBindList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KHookBindList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KHookBindList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KHookBindList y)
termination_by structural x
end
instance : KayoCmp KHookBindList := ⟨__kayo_cmp_KHookBindList⟩
instance : BEq KHookBindList := ⟨fun x y => __kayo_cmp_KHookBindList x y == .eq⟩
instance : KayoKeyOrd KHookBindList := ⟨fun x y => __kayo_cmp_KHookBindList x y == .lt⟩
def __kayo_cmp_KTestDecl (x y : KTestDecl) : Ordering :=
  match x with
  | .Test a0 a1 a2 => match y with | .Test b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o)
instance : KayoCmp KTestDecl := ⟨__kayo_cmp_KTestDecl⟩
instance : BEq KTestDecl := ⟨fun x y => __kayo_cmp_KTestDecl x y == .eq⟩
instance : KayoKeyOrd KTestDecl := ⟨fun x y => __kayo_cmp_KTestDecl x y == .lt⟩
def __kayo_tag_KIdList : KIdList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KIdList (x y : KIdList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KIdList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KIdList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KIdList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KIdList y)
termination_by structural x
end
instance : KayoCmp KIdList := ⟨__kayo_cmp_KIdList⟩
instance : BEq KIdList := ⟨fun x y => __kayo_cmp_KIdList x y == .eq⟩
instance : KayoKeyOrd KIdList := ⟨fun x y => __kayo_cmp_KIdList x y == .lt⟩
def __kayo_tag_KOptTypeParams : KOptTypeParams → Nat
  | .None => 0
  | .Some _ => 1
def __kayo_cmp_KOptTypeParams (x y : KOptTypeParams) : Ordering :=
  match x with
  | .None => match y with | .None => Ordering.eq | _ => compare 0 (__kayo_tag_KOptTypeParams y)
  | .Some a0 => match y with | .Some b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KOptTypeParams y)
instance : KayoCmp KOptTypeParams := ⟨__kayo_cmp_KOptTypeParams⟩
instance : BEq KOptTypeParams := ⟨fun x y => __kayo_cmp_KOptTypeParams x y == .eq⟩
instance : KayoKeyOrd KOptTypeParams := ⟨fun x y => __kayo_cmp_KOptTypeParams x y == .lt⟩
def __kayo_tag_KFnDecl : KFnDecl → Nat
  | .Fn _ _ _ _ _ _ _ => 0
  | .PartialFn _ _ _ _ _ _ _ => 1
def __kayo_cmp_KFnDecl (x y : KFnDecl) : Ordering :=
  match x with
  | .Fn a0 a1 a2 a3 a4 a5 a6 => match y with | .Fn b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KFnDecl y)
  | .PartialFn a0 a1 a2 a3 a4 a5 a6 => match y with | .PartialFn b0 b1 b2 b3 b4 b5 b6 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (match (KayoCmp.kCmp a4 b4) with | .eq => (match (KayoCmp.kCmp a5 b5) with | .eq => (KayoCmp.kCmp a6 b6) | o => o) | o => o) | o => o) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KFnDecl y)
instance : KayoCmp KFnDecl := ⟨__kayo_cmp_KFnDecl⟩
instance : BEq KFnDecl := ⟨fun x y => __kayo_cmp_KFnDecl x y == .eq⟩
instance : KayoKeyOrd KFnDecl := ⟨fun x y => __kayo_cmp_KFnDecl x y == .lt⟩
def __kayo_tag_KFormatTarget : KFormatTarget → Nat
  | .NonTerm _ => 0
  | .Ctor _ _ => 1
  | .CtorField _ _ _ => 2
def __kayo_cmp_KFormatTarget (x y : KFormatTarget) : Ordering :=
  match x with
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatTarget y)
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatTarget y)
  | .CtorField a0 a1 a2 => match y with | .CtorField b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KFormatTarget y)
instance : KayoCmp KFormatTarget := ⟨__kayo_cmp_KFormatTarget⟩
instance : BEq KFormatTarget := ⟨fun x y => __kayo_cmp_KFormatTarget x y == .eq⟩
instance : KayoKeyOrd KFormatTarget := ⟨fun x y => __kayo_cmp_KFormatTarget x y == .lt⟩
def __kayo_tag_KFormatTargetList : KFormatTargetList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KFormatTargetList (x y : KFormatTargetList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatTargetList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFormatTargetList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatTargetList y)
termination_by structural x
end
instance : KayoCmp KFormatTargetList := ⟨__kayo_cmp_KFormatTargetList⟩
instance : BEq KFormatTargetList := ⟨fun x y => __kayo_cmp_KFormatTargetList x y == .eq⟩
instance : KayoKeyOrd KFormatTargetList := ⟨fun x y => __kayo_cmp_KFormatTargetList x y == .lt⟩
def __kayo_tag_KStrLitList : KStrLitList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KStrLitList (x y : KStrLitList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KStrLitList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KStrLitList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KStrLitList y)
termination_by structural x
end
instance : KayoCmp KStrLitList := ⟨__kayo_cmp_KStrLitList⟩
instance : BEq KStrLitList := ⟨fun x y => __kayo_cmp_KStrLitList x y == .eq⟩
instance : KayoKeyOrd KStrLitList := ⟨fun x y => __kayo_cmp_KStrLitList x y == .lt⟩
def __kayo_tag_KFormatArgs : KFormatArgs → Nat
  | .Lits _ => 0
  | .Inside _ _ => 1
  | .Targets _ => 2
  | .OptTargets _ _ => 3
def __kayo_cmp_KFormatArgs (x y : KFormatArgs) : Ordering :=
  match x with
  | .Lits a0 => match y with | .Lits b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KFormatArgs y)
  | .Inside a0 a1 => match y with | .Inside b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatArgs y)
  | .Targets a0 => match y with | .Targets b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KFormatArgs y)
  | .OptTargets a0 a1 => match y with | .OptTargets b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 3 (__kayo_tag_KFormatArgs y)
instance : KayoCmp KFormatArgs := ⟨__kayo_cmp_KFormatArgs⟩
instance : BEq KFormatArgs := ⟨fun x y => __kayo_cmp_KFormatArgs x y == .eq⟩
instance : KayoKeyOrd KFormatArgs := ⟨fun x y => __kayo_cmp_KFormatArgs x y == .lt⟩
def __kayo_tag_KFormatDir : KFormatDir → Nat
  | .Scoped _ _ => 0
  | .Rule _ _ => 1
mutual
def __kayo_cmp_KFormatDir (x y : KFormatDir) : Ordering :=
  match x with
  | .Scoped a0 a1 => match y with | .Scoped b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KFormatDir_nested0 a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KFormatDir y)
  | .Rule a0 a1 => match y with | .Rule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KFormatDir y)
termination_by structural x
def __kayo_cmp_KFormatDir_nested0 (x y : (List KFormatDir)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KFormatDir a b) with | .eq => __kayo_cmp_KFormatDir_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KFormatDir := ⟨__kayo_cmp_KFormatDir⟩
instance : BEq KFormatDir := ⟨fun x y => __kayo_cmp_KFormatDir x y == .eq⟩
instance : KayoKeyOrd KFormatDir := ⟨fun x y => __kayo_cmp_KFormatDir x y == .lt⟩
def __kayo_tag_KGrammarRhs : KGrammarRhs → Nat
  | .Ctor _ _ _ => 0
  | .UnitCtor _ _ => 1
  | .BracketVar _ => 2
def __kayo_cmp_KGrammarRhs (x y : KGrammarRhs) : Ordering :=
  match x with
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KGrammarRhs y)
  | .UnitCtor a0 a1 => match y with | .UnitCtor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KGrammarRhs y)
  | .BracketVar a0 => match y with | .BracketVar b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KGrammarRhs y)
instance : KayoCmp KGrammarRhs := ⟨__kayo_cmp_KGrammarRhs⟩
instance : BEq KGrammarRhs := ⟨fun x y => __kayo_cmp_KGrammarRhs x y == .eq⟩
instance : KayoKeyOrd KGrammarRhs := ⟨fun x y => __kayo_cmp_KGrammarRhs x y == .lt⟩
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
  | .TypedSep0Trailing _ _ _ => 10
  | .TypedSep1Trailing _ _ _ => 11
  | .TypedCall _ _ _ => 12
  | .ByteRead _ _ _ _ => 13
def __kayo_cmp_KGrammarSym (x y : KGrammarSym) : Ordering :=
  match x with
  | .Lit a0 => match y with | .Lit b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KGrammarSym y)
  | .TokCap a0 a1 => match y with | .TokCap b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KGrammarSym y)
  | .TokVariant a0 a1 a2 => match y with | .TokVariant b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KGrammarSym y)
  | .NonTerm a0 => match y with | .NonTerm b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KGrammarSym y)
  | .TypedOne a0 a1 => match y with | .TypedOne b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 4 (__kayo_tag_KGrammarSym y)
  | .TypedOpt a0 a1 => match y with | .TypedOpt b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KGrammarSym y)
  | .TypedMany0 a0 a1 => match y with | .TypedMany0 b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 6 (__kayo_tag_KGrammarSym y)
  | .TypedMany1 a0 a1 => match y with | .TypedMany1 b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 7 (__kayo_tag_KGrammarSym y)
  | .TypedSep0 a0 a1 a2 => match y with | .TypedSep0 b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 8 (__kayo_tag_KGrammarSym y)
  | .TypedSep1 a0 a1 a2 => match y with | .TypedSep1 b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 9 (__kayo_tag_KGrammarSym y)
  | .TypedSep0Trailing a0 a1 a2 => match y with | .TypedSep0Trailing b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 10 (__kayo_tag_KGrammarSym y)
  | .TypedSep1Trailing a0 a1 a2 => match y with | .TypedSep1Trailing b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KGrammarSym y)
  | .TypedCall a0 a1 a2 => match y with | .TypedCall b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KGrammarSym y)
  | .ByteRead a0 a1 a2 a3 => match y with | .ByteRead b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KGrammarSym y)
instance : KayoCmp KGrammarSym := ⟨__kayo_cmp_KGrammarSym⟩
instance : BEq KGrammarSym := ⟨fun x y => __kayo_cmp_KGrammarSym x y == .eq⟩
instance : KayoKeyOrd KGrammarSym := ⟨fun x y => __kayo_cmp_KGrammarSym x y == .lt⟩
def __kayo_cmp_KQualCtor (x y : KQualCtor) : Ordering :=
  match x with
  | .Ctor a0 a1 => match y with | .Ctor b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KQualCtor := ⟨__kayo_cmp_KQualCtor⟩
instance : BEq KQualCtor := ⟨fun x y => __kayo_cmp_KQualCtor x y == .eq⟩
instance : KayoKeyOrd KQualCtor := ⟨fun x y => __kayo_cmp_KQualCtor x y == .lt⟩
def __kayo_tag_KQualCtorList : KQualCtorList → Nat
  | .Single _ => 0
  | .Cons _ _ => 1
mutual
def __kayo_cmp_KQualCtorList (x y : KQualCtorList) : Ordering :=
  match x with
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KQualCtorList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KQualCtorList a1 b1) | o => o) | _ => compare 1 (__kayo_tag_KQualCtorList y)
termination_by structural x
end
instance : KayoCmp KQualCtorList := ⟨__kayo_cmp_KQualCtorList⟩
instance : BEq KQualCtorList := ⟨fun x y => __kayo_cmp_KQualCtorList x y == .eq⟩
instance : KayoKeyOrd KQualCtorList := ⟨fun x y => __kayo_cmp_KQualCtorList x y == .lt⟩
def __kayo_tag_KPrecLevel : KPrecLevel → Nat
  | .Left _ => 0
  | .Right _ => 1
  | .NonAssoc _ => 2
  | .Default _ => 3
def __kayo_cmp_KPrecLevel (x y : KPrecLevel) : Ordering :=
  match x with
  | .Left a0 => match y with | .Left b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KPrecLevel y)
  | .Right a0 => match y with | .Right b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KPrecLevel y)
  | .NonAssoc a0 => match y with | .NonAssoc b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KPrecLevel y)
  | .Default a0 => match y with | .Default b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KPrecLevel y)
instance : KayoCmp KPrecLevel := ⟨__kayo_cmp_KPrecLevel⟩
instance : BEq KPrecLevel := ⟨fun x y => __kayo_cmp_KPrecLevel x y == .eq⟩
instance : KayoKeyOrd KPrecLevel := ⟨fun x y => __kayo_cmp_KPrecLevel x y == .lt⟩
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
  | .TypedSep0TrailingRule _ _ _ _ => 11
  | .TypedSep1TrailingRule _ _ _ _ => 12
  | .TypedCallRule _ _ _ _ => 13
  | .ByteReadRule _ _ _ _ _ => 14
  | .NonTermRule _ _ => 15
def __kayo_tag_KGrammarItemDecl : KGrammarItemDecl → Nat
  | .InlineToken _ _ _ _ => 0
  | .Precedence _ => 1
  | .Format _ => 2
  | .RuleEmpty _ => 3
  | .RuleLead _ _ _ => 4
  | .IdentRule _ _ => 5
mutual
def __kayo_cmp_KGrammarIdentTail (x y : KGrammarIdentTail) : Ordering :=
  match x with
  | .NonTermBlock a0 a1 => match y with | .NonTermBlock b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KGrammarIdentTail_nested0 a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KGrammarIdentTail y)
  | .NonTermBlockSelf a0 => match y with | .NonTermBlockSelf b0 => (__kayo_cmp_KGrammarIdentTail_nested0 a0 b0) | _ => compare 1 (__kayo_tag_KGrammarIdentTail y)
  | .ParamNonTermBlock a0 a1 a2 => match y with | .ParamNonTermBlock b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KGrammarIdentTail_nested0 a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KGrammarIdentTail y)
  | .TokCapRule a0 a1 a2 => match y with | .TokCapRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KGrammarIdentTail y)
  | .TokVariantRule a0 a1 a2 a3 => match y with | .TokVariantRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KGrammarIdentTail y)
  | .TypedOneRule a0 a1 a2 => match y with | .TypedOneRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 5 (__kayo_tag_KGrammarIdentTail y)
  | .TypedOptRule a0 a1 a2 => match y with | .TypedOptRule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 6 (__kayo_tag_KGrammarIdentTail y)
  | .TypedMany0Rule a0 a1 a2 => match y with | .TypedMany0Rule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 7 (__kayo_tag_KGrammarIdentTail y)
  | .TypedMany1Rule a0 a1 a2 => match y with | .TypedMany1Rule b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 8 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep0Rule a0 a1 a2 a3 => match y with | .TypedSep0Rule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 9 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep1Rule a0 a1 a2 a3 => match y with | .TypedSep1Rule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 10 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep0TrailingRule a0 a1 a2 a3 => match y with | .TypedSep0TrailingRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KGrammarIdentTail y)
  | .TypedSep1TrailingRule a0 a1 a2 a3 => match y with | .TypedSep1TrailingRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 12 (__kayo_tag_KGrammarIdentTail y)
  | .TypedCallRule a0 a1 a2 a3 => match y with | .TypedCallRule b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KGrammarIdentTail y)
  | .ByteReadRule a0 a1 a2 a3 a4 => match y with | .ByteReadRule b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o) | _ => compare 14 (__kayo_tag_KGrammarIdentTail y)
  | .NonTermRule a0 a1 => match y with | .NonTermRule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 15 (__kayo_tag_KGrammarIdentTail y)
termination_by structural x
def __kayo_cmp_KGrammarItemDecl (x y : KGrammarItemDecl) : Ordering :=
  match x with
  | .InlineToken a0 a1 a2 a3 => match y with | .InlineToken b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KGrammarItemDecl y)
  | .Precedence a0 => match y with | .Precedence b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KGrammarItemDecl y)
  | .Format a0 => match y with | .Format b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_KGrammarItemDecl y)
  | .RuleEmpty a0 => match y with | .RuleEmpty b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KGrammarItemDecl y)
  | .RuleLead a0 a1 a2 => match y with | .RuleLead b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KGrammarItemDecl y)
  | .IdentRule a0 a1 => match y with | .IdentRule b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KGrammarIdentTail a1 b1) | o => o) | _ => compare 5 (__kayo_tag_KGrammarItemDecl y)
termination_by structural x
def __kayo_cmp_KGrammarIdentTail_nested0 (x y : (List KGrammarItemDecl)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KGrammarItemDecl a b) with | .eq => __kayo_cmp_KGrammarIdentTail_nested0 xs ys | o => o
termination_by structural x
end
instance : KayoCmp KGrammarIdentTail := ⟨__kayo_cmp_KGrammarIdentTail⟩
instance : BEq KGrammarIdentTail := ⟨fun x y => __kayo_cmp_KGrammarIdentTail x y == .eq⟩
instance : KayoKeyOrd KGrammarIdentTail := ⟨fun x y => __kayo_cmp_KGrammarIdentTail x y == .lt⟩
instance : KayoCmp KGrammarItemDecl := ⟨__kayo_cmp_KGrammarItemDecl⟩
instance : BEq KGrammarItemDecl := ⟨fun x y => __kayo_cmp_KGrammarItemDecl x y == .eq⟩
instance : KayoKeyOrd KGrammarItemDecl := ⟨fun x y => __kayo_cmp_KGrammarItemDecl x y == .lt⟩
def __kayo_cmp_KLawDecl (x y : KLawDecl) : Ordering :=
  match x with
  | .Law a0 a1 => match y with | .Law b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KLawDecl := ⟨__kayo_cmp_KLawDecl⟩
instance : BEq KLawDecl := ⟨fun x y => __kayo_cmp_KLawDecl x y == .eq⟩
instance : KayoKeyOrd KLawDecl := ⟨fun x y => __kayo_cmp_KLawDecl x y == .lt⟩
def __kayo_tag_KHookItem : KHookItem → Nat
  | .FnSig _ _ _ => 0
  | .Law _ => 1
def __kayo_cmp_KHookItem (x y : KHookItem) : Ordering :=
  match x with
  | .FnSig a0 a1 a2 => match y with | .FnSig b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 0 (__kayo_tag_KHookItem y)
  | .Law a0 => match y with | .Law b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KHookItem y)
instance : KayoCmp KHookItem := ⟨__kayo_cmp_KHookItem⟩
instance : BEq KHookItem := ⟨fun x y => __kayo_cmp_KHookItem x y == .eq⟩
instance : KayoKeyOrd KHookItem := ⟨fun x y => __kayo_cmp_KHookItem x y == .lt⟩
def __kayo_cmp_KMachineDecl (x y : KMachineDecl) : Ordering :=
  match x with
  | .Machine a0 a1 a2 a3 a4 => match y with | .Machine b0 b1 b2 b3 b4 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (match (KayoCmp.kCmp a3 b3) with | .eq => (KayoCmp.kCmp a4 b4) | o => o) | o => o) | o => o) | o => o)
instance : KayoCmp KMachineDecl := ⟨__kayo_cmp_KMachineDecl⟩
instance : BEq KMachineDecl := ⟨fun x y => __kayo_cmp_KMachineDecl x y == .eq⟩
instance : KayoKeyOrd KMachineDecl := ⟨fun x y => __kayo_cmp_KMachineDecl x y == .lt⟩
def __kayo_tag_KMappingArmList : KMappingArmList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KMappingArmList (x y : KMappingArmList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KMappingArmList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KMappingArmList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KMappingArmList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KMappingArmList y)
termination_by structural x
end
instance : KayoCmp KMappingArmList := ⟨__kayo_cmp_KMappingArmList⟩
instance : BEq KMappingArmList := ⟨fun x y => __kayo_cmp_KMappingArmList x y == .eq⟩
instance : KayoKeyOrd KMappingArmList := ⟨fun x y => __kayo_cmp_KMappingArmList x y == .lt⟩
def __kayo_tag_KTokenDecl : KTokenDecl → Nat
  | .Spread _ => 0
  | .Token _ _ _ _ => 1
def __kayo_cmp_KTokenDecl (x y : KTokenDecl) : Ordering :=
  match x with
  | .Spread a0 => match y with | .Spread b0 => (KayoCmp.kCmp a0 b0) | _ => compare 0 (__kayo_tag_KTokenDecl y)
  | .Token a0 a1 a2 a3 => match y with | .Token b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTokenDecl y)
instance : KayoCmp KTokenDecl := ⟨__kayo_cmp_KTokenDecl⟩
instance : BEq KTokenDecl := ⟨fun x y => __kayo_cmp_KTokenDecl x y == .eq⟩
instance : KayoKeyOrd KTokenDecl := ⟨fun x y => __kayo_cmp_KTokenDecl x y == .lt⟩
def __kayo_tag_KTokenDeclList : KTokenDeclList → Nat
  | .Nil => 0
  | .Single _ => 1
  | .Cons _ _ => 2
mutual
def __kayo_cmp_KTokenDeclList (x y : KTokenDeclList) : Ordering :=
  match x with
  | .Nil => match y with | .Nil => Ordering.eq | _ => compare 0 (__kayo_tag_KTokenDeclList y)
  | .Single a0 => match y with | .Single b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KTokenDeclList y)
  | .Cons a0 a1 => match y with | .Cons b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KTokenDeclList a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KTokenDeclList y)
termination_by structural x
end
instance : KayoCmp KTokenDeclList := ⟨__kayo_cmp_KTokenDeclList⟩
instance : BEq KTokenDeclList := ⟨fun x y => __kayo_cmp_KTokenDeclList x y == .eq⟩
instance : KayoKeyOrd KTokenDeclList := ⟨fun x y => __kayo_cmp_KTokenDeclList x y == .lt⟩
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
def __kayo_cmp_KTopItem (x y : KTopItem) : Ordering :=
  match x with
  | .Import a0 a1 => match y with | .Import b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 0 (__kayo_tag_KTopItem y)
  | .Const a0 a1 a2 => match y with | .Const b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 1 (__kayo_tag_KTopItem y)
  | .Struct a0 a1 a2 => match y with | .Struct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 2 (__kayo_tag_KTopItem y)
  | .LinearStruct a0 a1 a2 => match y with | .LinearStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 3 (__kayo_tag_KTopItem y)
  | .AffineStruct a0 a1 a2 => match y with | .AffineStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 4 (__kayo_tag_KTopItem y)
  | .Enum a0 a1 a2 => match y with | .Enum b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (KayoCmp.kCmp a2 b2) | o => o) | o => o) | _ => compare 5 (__kayo_tag_KTopItem y)
  | .Fn a0 => match y with | .Fn b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_KTopItem y)
  | .TapesGroup a0 a1 => match y with | .TapesGroup b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 7 (__kayo_tag_KTopItem y)
  | .Machine a0 => match y with | .Machine b0 => (KayoCmp.kCmp a0 b0) | _ => compare 8 (__kayo_tag_KTopItem y)
  | .Effect a0 a1 => match y with | .Effect b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 9 (__kayo_tag_KTopItem y)
  | .Law a0 => match y with | .Law b0 => (KayoCmp.kCmp a0 b0) | _ => compare 10 (__kayo_tag_KTopItem y)
  | .Mapping a0 a1 a2 a3 => match y with | .Mapping b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 11 (__kayo_tag_KTopItem y)
  | .TokensGroup a0 a1 => match y with | .TokensGroup b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 12 (__kayo_tag_KTopItem y)
  | .Grammar a0 a1 a2 a3 => match y with | .Grammar b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 13 (__kayo_tag_KTopItem y)
  | .Query a0 a1 a2 a3 => match y with | .Query b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o) | _ => compare 14 (__kayo_tag_KTopItem y)
  | .Pub a0 => match y with | .Pub b0 => (__kayo_cmp_KTopItem a0 b0) | _ => compare 15 (__kayo_tag_KTopItem y)
termination_by structural x
end
instance : KayoCmp KTopItem := ⟨__kayo_cmp_KTopItem⟩
instance : BEq KTopItem := ⟨fun x y => __kayo_cmp_KTopItem x y == .eq⟩
instance : KayoKeyOrd KTopItem := ⟨fun x y => __kayo_cmp_KTopItem x y == .lt⟩
def __kayo_cmp_KProgram (x y : KProgram) : Ordering :=
  match x with
  | .Program a0 a1 => match y with | .Program b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp KProgram := ⟨__kayo_cmp_KProgram⟩
instance : BEq KProgram := ⟨fun x y => __kayo_cmp_KProgram x y == .eq⟩
instance : KayoKeyOrd KProgram := ⟨fun x y => __kayo_cmp_KProgram x y == .lt⟩

end KayoSpec
