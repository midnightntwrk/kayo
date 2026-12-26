module
public import Spec.HelpersDecls
public import Spec.AstCmp

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_cmp_DeclOrder (x y : DeclOrder) : Ordering :=
  match x with
  | .mk a0 a1 => match y with | .mk b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o)
instance : KayoCmp DeclOrder := ⟨__kayo_cmp_DeclOrder⟩
instance : BEq DeclOrder := ⟨fun x y => __kayo_cmp_DeclOrder x y == .eq⟩
instance : KayoKeyOrd DeclOrder := ⟨fun x y => __kayo_cmp_DeclOrder x y == .lt⟩
def __kayo_tag_KWidth : KWidth → Nat
  | .U8 => 0
  | .U16 => 1
  | .U32 => 2
  | .U64 => 3
  | .I64 => 4
  | .U256 => 5
  | .Int => 6
def __kayo_cmp_KWidth (x y : KWidth) : Ordering :=
  compare (__kayo_tag_KWidth x) (__kayo_tag_KWidth y)
instance : KayoCmp KWidth := ⟨__kayo_cmp_KWidth⟩
def __kayo_cmp_KWidth.beq (x y : KWidth) : Bool := __kayo_tag_KWidth x == __kayo_tag_KWidth y
theorem __kayo_cmp_KWidth.beq_eq (x y : KWidth) : __kayo_cmp_KWidth.beq x y = (__kayo_cmp_KWidth x y == .eq) := Std.compare_beq_eq_beq.symm
instance : BEq KWidth := ⟨__kayo_cmp_KWidth.beq⟩
instance : KayoKeyOrd KWidth := ⟨fun x y => __kayo_cmp_KWidth x y == .lt⟩
def __kayo_tag_KVal : KVal → Nat
  | .Unit => 0
  | .Bool _ => 1
  | .Int _ _ => 2
  | .U256Val _ => 3
  | .F32Val _ => 4
  | .F64Val _ => 5
  | .Str _ => 6
  | .Bytes _ => 7
  | .NoneVal => 8
  | .SomeVal _ => 9
  | .OkVal _ => 10
  | .ErrVal _ => 11
  | .Tuple _ _ => 12
  | .NTuple _ => 13
  | .List _ => 14
  | .Map _ => 15
  | .Set _ => 16
  | .Struct _ _ => 17
  | .Ctor _ _ _ => 18
  | .CtorStruct _ _ _ => 19
  | .Step _ _ _ _ => 20
  | .Pool _ _ _ => 21
  | .Closure _ _ _ => 22
mutual
def __kayo_cmp_KVal (x y : KVal) : Ordering :=
  match x with
  | .Unit => match y with | .Unit => Ordering.eq | _ => compare 0 (__kayo_tag_KVal y)
  | .Bool a0 => match y with | .Bool b0 => (KayoCmp.kCmp a0 b0) | _ => compare 1 (__kayo_tag_KVal y)
  | .Int a0 a1 => match y with | .Int b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (KayoCmp.kCmp a1 b1) | o => o) | _ => compare 2 (__kayo_tag_KVal y)
  | .U256Val a0 => match y with | .U256Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_KVal y)
  | .F32Val a0 => match y with | .F32Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 4 (__kayo_tag_KVal y)
  | .F64Val a0 => match y with | .F64Val b0 => (KayoCmp.kCmp a0 b0) | _ => compare 5 (__kayo_tag_KVal y)
  | .Str a0 => match y with | .Str b0 => (KayoCmp.kCmp a0 b0) | _ => compare 6 (__kayo_tag_KVal y)
  | .Bytes a0 => match y with | .Bytes b0 => (KayoCmp.kCmp a0 b0) | _ => compare 7 (__kayo_tag_KVal y)
  | .NoneVal => match y with | .NoneVal => Ordering.eq | _ => compare 8 (__kayo_tag_KVal y)
  | .SomeVal a0 => match y with | .SomeVal b0 => (__kayo_cmp_KVal a0 b0) | _ => compare 9 (__kayo_tag_KVal y)
  | .OkVal a0 => match y with | .OkVal b0 => (__kayo_cmp_KVal a0 b0) | _ => compare 10 (__kayo_tag_KVal y)
  | .ErrVal a0 => match y with | .ErrVal b0 => (__kayo_cmp_KVal a0 b0) | _ => compare 11 (__kayo_tag_KVal y)
  | .Tuple a0 a1 => match y with | .Tuple b0 b1 => (match (__kayo_cmp_KVal a0 b0) with | .eq => (__kayo_cmp_KVal a1 b1) | o => o) | _ => compare 12 (__kayo_tag_KVal y)
  | .NTuple a0 => match y with | .NTuple b0 => (__kayo_cmp_KVal_nested0 a0 b0) | _ => compare 13 (__kayo_tag_KVal y)
  | .List a0 => match y with | .List b0 => (__kayo_cmp_KVal_nested0 a0 b0) | _ => compare 14 (__kayo_tag_KVal y)
  | .Map a0 => match y with | .Map b0 => (__kayo_cmp_KVal_nested1 a0 b0) | _ => compare 15 (__kayo_tag_KVal y)
  | .Set a0 => match y with | .Set b0 => (__kayo_cmp_KVal_nested2 a0 b0) | _ => compare 16 (__kayo_tag_KVal y)
  | .Struct a0 a1 => match y with | .Struct b0 b1 => (match (KayoCmp.kCmp a0 b0) with | .eq => (__kayo_cmp_KVal_nested3 a1 b1) | o => o) | _ => compare 17 (__kayo_tag_KVal y)
  | .Ctor a0 a1 a2 => match y with | .Ctor b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KVal_nested0 a2 b2) | o => o) | o => o) | _ => compare 18 (__kayo_tag_KVal y)
  | .CtorStruct a0 a1 a2 => match y with | .CtorStruct b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KVal_nested3 a2 b2) | o => o) | o => o) | _ => compare 19 (__kayo_tag_KVal y)
  | .Step a0 a1 a2 a3 => match y with | .Step b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (__kayo_cmp_KVal_nested3 a1 b1) with | .eq => (match (__kayo_cmp_KVal a2 b2) with | .eq => (__kayo_cmp_KVal a3 b3) | o => o) | o => o) | o => o) | _ => compare 20 (__kayo_tag_KVal y)
  | .Pool a0 a1 a2 => match y with | .Pool b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KVal_nested4 a2 b2) | o => o) | o => o) | _ => compare 21 (__kayo_tag_KVal y)
  | .Closure a0 a1 a2 => match y with | .Closure b0 b1 b2 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (__kayo_cmp_KVal_nested3 a2 b2) | o => o) | o => o) | _ => compare 22 (__kayo_tag_KVal y)
termination_by structural x
def __kayo_cmp_KVal_nested0 (x y : (List KVal)) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KVal a b) with | .eq => __kayo_cmp_KVal_nested0 xs ys | o => o
termination_by structural x
def __kayo_cmp_KVal_nested1 (x y : (KayoMap KVal KVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_KVal_nested5 a b)
termination_by structural x
def __kayo_cmp_KVal_nested2 (x y : (KayoMap KVal Bool)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_KVal_nested6 a b)
termination_by structural x
def __kayo_cmp_KVal_nested3 (x y : (KayoMap String KVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_KVal_nested7 a b)
termination_by structural x
def __kayo_cmp_KVal_nested4 (x y : (KayoMap Int KVal)) : Ordering :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_cmp_KVal_nested8 a b)
termination_by structural x
def __kayo_cmp_KVal_nested5 (x y : (List (KVal × KVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KVal_nested9 a b) with | .eq => __kayo_cmp_KVal_nested5 xs ys | o => o
termination_by structural x
def __kayo_cmp_KVal_nested6 (x y : (List (KVal × Bool))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KVal_nested10 a b) with | .eq => __kayo_cmp_KVal_nested6 xs ys | o => o
termination_by structural x
def __kayo_cmp_KVal_nested7 (x y : (List (String × KVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KVal_nested11 a b) with | .eq => __kayo_cmp_KVal_nested7 xs ys | o => o
termination_by structural x
def __kayo_cmp_KVal_nested8 (x y : (List (Int × KVal))) : Ordering :=
  match x, y with
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: xs, b :: ys => match (__kayo_cmp_KVal_nested12 a b) with | .eq => __kayo_cmp_KVal_nested8 xs ys | o => o
termination_by structural x
def __kayo_cmp_KVal_nested9 (x y : (KVal × KVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (__kayo_cmp_KVal a b) with | .eq => (__kayo_cmp_KVal c d) | o => o
termination_by structural x
def __kayo_cmp_KVal_nested10 (x y : (KVal × Bool)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (__kayo_cmp_KVal a b) with | .eq => (KayoCmp.kCmp c d) | o => o
termination_by structural x
def __kayo_cmp_KVal_nested11 (x y : (String × KVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_KVal c d) | o => o
termination_by structural x
def __kayo_cmp_KVal_nested12 (x y : (Int × KVal)) : Ordering :=
  match x, y with
  | (a,c), (b,d) => match (KayoCmp.kCmp a b) with | .eq => (__kayo_cmp_KVal c d) | o => o
termination_by structural x
end
instance : KayoCmp KVal := ⟨__kayo_cmp_KVal⟩
instance : BEq KVal := ⟨fun x y => __kayo_cmp_KVal x y == .eq⟩
instance : KayoKeyOrd KVal := ⟨fun x y => __kayo_cmp_KVal x y == .lt⟩
def __kayo_cmp_KCrashParts (x y : KCrashParts) : Ordering :=
  match x with
  | .mk a0 a1 a2 a3 => match y with | .mk b0 b1 b2 b3 => (match (KayoCmp.kCmp a0 b0) with | .eq => (match (KayoCmp.kCmp a1 b1) with | .eq => (match (KayoCmp.kCmp a2 b2) with | .eq => (KayoCmp.kCmp a3 b3) | o => o) | o => o) | o => o)
instance : KayoCmp KCrashParts := ⟨__kayo_cmp_KCrashParts⟩
instance : BEq KCrashParts := ⟨fun x y => __kayo_cmp_KCrashParts x y == .eq⟩
instance : KayoKeyOrd KCrashParts := ⟨fun x y => __kayo_cmp_KCrashParts x y == .lt⟩
def __kayo_tag_WidthHint : WidthHint → Nat
  | .Unknown => 0
  | .Binding => 1
  | .Fixed _ => 2
  | .Required _ => 3
def __kayo_cmp_WidthHint (x y : WidthHint) : Ordering :=
  match x with
  | .Unknown => match y with | .Unknown => Ordering.eq | _ => compare 0 (__kayo_tag_WidthHint y)
  | .Binding => match y with | .Binding => Ordering.eq | _ => compare 1 (__kayo_tag_WidthHint y)
  | .Fixed a0 => match y with | .Fixed b0 => (KayoCmp.kCmp a0 b0) | _ => compare 2 (__kayo_tag_WidthHint y)
  | .Required a0 => match y with | .Required b0 => (KayoCmp.kCmp a0 b0) | _ => compare 3 (__kayo_tag_WidthHint y)
instance : KayoCmp WidthHint := ⟨__kayo_cmp_WidthHint⟩
instance : BEq WidthHint := ⟨fun x y => __kayo_cmp_WidthHint x y == .eq⟩
instance : KayoKeyOrd WidthHint := ⟨fun x y => __kayo_cmp_WidthHint x y == .lt⟩

end KayoSpec
