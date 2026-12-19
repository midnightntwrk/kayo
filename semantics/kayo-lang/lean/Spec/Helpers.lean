module
public import Spec.Types
public import Spec.Ast

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
inductive KWidth where
  | U8 : KWidth
  | U16 : KWidth
  | U32 : KWidth
  | U64 : KWidth
  | I64 : KWidth
  | U256 : KWidth
  | Int : KWidth
def __kayo_canon_KWidth (x : KWidth) : String :=
  match x with
  | .U8 => "ctor(KWidth::U8" ++ String.intercalate ", " [] ++ ")"
  | .U16 => "ctor(KWidth::U16" ++ String.intercalate ", " [] ++ ")"
  | .U32 => "ctor(KWidth::U32" ++ String.intercalate ", " [] ++ ")"
  | .U64 => "ctor(KWidth::U64" ++ String.intercalate ", " [] ++ ")"
  | .I64 => "ctor(KWidth::I64" ++ String.intercalate ", " [] ++ ")"
  | .U256 => "ctor(KWidth::U256" ++ String.intercalate ", " [] ++ ")"
  | .Int => "ctor(KWidth::Int" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon KWidth := ⟨__kayo_canon_KWidth⟩
instance : Repr KWidth where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_KWidth (x y : KWidth) : Bool :=
  match x, y with
  | .U8, .U8 => true
  | .U16, .U16 => true
  | .U32, .U32 => true
  | .U64, .U64 => true
  | .I64, .I64 => true
  | .U256, .U256 => true
  | .Int, .Int => true
  | _, _ => false
instance : BEq KWidth := ⟨__kayo_eq_KWidth⟩
def __kayo_tag_KWidth : KWidth → Nat
  | .U8 => 0
  | .U16 => 1
  | .U32 => 2
  | .U64 => 3
  | .I64 => 4
  | .U256 => 5
  | .Int => 6
def __kayo_lt_KWidth (x y : KWidth) : Bool :=
  match x, y with
  | .U8, .U8 => false
  | .U16, .U16 => false
  | .U32, .U32 => false
  | .U64, .U64 => false
  | .I64, .I64 => false
  | .U256, .U256 => false
  | .Int, .Int => false
  | x', y' => __kayo_tag_KWidth x' < __kayo_tag_KWidth y'
instance : KayoKeyOrd KWidth := ⟨__kayo_lt_KWidth⟩
inductive KVal where
  | Unit : KVal
  | Bool : Bool → KVal
  | Int : KWidth → Int → KVal
  | U256Val : KayoU256 → KVal
  | F32Val : KayoF32 → KVal
  | F64Val : KayoF64 → KVal
  | Str : String → KVal
  | Bytes : KayoBytes → KVal
  | NoneVal : KVal
  | SomeVal : KVal → KVal
  | OkVal : KVal → KVal
  | ErrVal : KVal → KVal
  | Tuple : KVal → KVal → KVal
  | NTuple : (List KVal) → KVal
  | List : (List KVal) → KVal
  | Map : (KayoMap KVal KVal) → KVal
  | Set : (KayoMap KVal Bool) → KVal
  | Struct : String → (KayoMap String KVal) → KVal
  | Ctor : String → String → (List KVal) → KVal
  | CtorStruct : String → String → (KayoMap String KVal) → KVal
  | Step : String → (KayoMap String KVal) → KVal → KVal → KVal
  | Pool : String → Int → (KayoMap Int KVal) → KVal
  | Closure : (List KPat) → KExpr → (KayoMap String KVal) → KVal
mutual
def __kayo_canon_KVal (x : KVal) : String :=
  match x with
  | .Unit => "ctor(KVal::Unit" ++ String.intercalate ", " [] ++ ")"
  | .Bool a0 => "ctor(KVal::Bool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Int a0 a1 => "ctor(KVal::Int(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .U256Val a0 => "ctor(KVal::U256Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .F32Val a0 => "ctor(KVal::F32Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .F64Val a0 => "ctor(KVal::F64Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Str a0 => "ctor(KVal::Str(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Bytes a0 => "ctor(KVal::Bytes(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoneVal => "ctor(KVal::NoneVal" ++ String.intercalate ", " [] ++ ")"
  | .SomeVal a0 => "ctor(KVal::SomeVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .OkVal a0 => "ctor(KVal::OkVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .ErrVal a0 => "ctor(KVal::ErrVal(" ++ String.intercalate ", " [(__kayo_canon_KVal a0)] ++ "))"
  | .Tuple a0 a1 => "ctor(KVal::Tuple(" ++ String.intercalate ", " [(__kayo_canon_KVal a0), (__kayo_canon_KVal a1)] ++ "))"
  | .NTuple a0 => "ctor(KVal::NTuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a0) ++ "])" )] ++ "))"
  | .List a0 => "ctor(KVal::List(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a0) ++ "])" )] ++ "))"
  | .Map a0 => "ctor(KVal::Map(" ++ String.intercalate ", " [(__kayo_canon_KVal_nested1 a0)] ++ "))"
  | .Set a0 => "ctor(KVal::Set(" ++ String.intercalate ", " [(__kayo_canon_KVal_nested2 a0)] ++ "))"
  | .Struct a0 a1 => "ctor(KVal::Struct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVal_nested3 a1)] ++ "))"
  | .Ctor a0 a1 a2 => "ctor(KVal::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), ("list([" ++ String.intercalate ", " (__kayo_canon_KVal_nested0 a2) ++ "])" )] ++ "))"
  | .CtorStruct a0 a1 a2 => "ctor(KVal::CtorStruct(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested3 a2)] ++ "))"
  | .Step a0 a1 a2 a3 => "ctor(KVal::Step(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (__kayo_canon_KVal_nested3 a1), (__kayo_canon_KVal a2), (__kayo_canon_KVal a3)] ++ "))"
  | .Pool a0 a1 a2 => "ctor(KVal::Pool(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested4 a2)] ++ "))"
  | .Closure a0 a1 a2 => "ctor(KVal::Closure(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (__kayo_canon_KVal_nested3 a2)] ++ "))"
termination_by structural x
def __kayo_canon_KVal_nested0 (x : (List KVal)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_KVal a) :: __kayo_canon_KVal_nested0 xs
termination_by structural x
def __kayo_canon_KVal_nested1 (x : (KayoMap KVal KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested1_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested1_entries (x : List (KVal × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_KVal a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested1_entries xs
termination_by structural x
def __kayo_canon_KVal_nested2 (x : (KayoMap KVal Bool)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested2_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested2_entries (x : List (KVal × Bool)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((__kayo_canon_KVal a) ++ " => " ++ (KayoCanon.kCanon b)) :: __kayo_canon_KVal_nested2_entries xs
termination_by structural x
def __kayo_canon_KVal_nested3 (x : (KayoMap String KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested3_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested3_entries (x : List (String × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested3_entries xs
termination_by structural x
def __kayo_canon_KVal_nested4 (x : (KayoMap Int KVal)) : String :=
  match x with
  | ⟨a⟩ => "map({" ++ String.intercalate ", " (__kayo_canon_KVal_nested4_entries a) ++ "})"
termination_by structural x
def __kayo_canon_KVal_nested4_entries (x : List (Int × KVal)) : List String :=
  match x with
  | [] => []
  | (a,b) :: xs => ((KayoCanon.kCanon a) ++ " => " ++ (__kayo_canon_KVal b)) :: __kayo_canon_KVal_nested4_entries xs
termination_by structural x
end
instance : KayoCanon KVal := ⟨__kayo_canon_KVal⟩
instance : Repr KVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_eq_KVal (x y : KVal) : Bool :=
  match x, y with
  | .Unit, .Unit => true
  | .Bool a0, .Bool b0 => (a0 == b0)
  | .Int a0 a1, .Int b0 b1 => (a0 == b0) && (a1 == b1)
  | .U256Val a0, .U256Val b0 => (a0 == b0)
  | .F32Val a0, .F32Val b0 => (a0 == b0)
  | .F64Val a0, .F64Val b0 => (a0 == b0)
  | .Str a0, .Str b0 => (a0 == b0)
  | .Bytes a0, .Bytes b0 => (a0 == b0)
  | .NoneVal, .NoneVal => true
  | .SomeVal a0, .SomeVal b0 => (__kayo_eq_KVal a0 b0)
  | .OkVal a0, .OkVal b0 => (__kayo_eq_KVal a0 b0)
  | .ErrVal a0, .ErrVal b0 => (__kayo_eq_KVal a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (__kayo_eq_KVal a0 b0) && (__kayo_eq_KVal a1 b1)
  | .NTuple a0, .NTuple b0 => (__kayo_eq_KVal_nested0 a0 b0)
  | .List a0, .List b0 => (__kayo_eq_KVal_nested0 a0 b0)
  | .Map a0, .Map b0 => (__kayo_eq_KVal_nested1 a0 b0)
  | .Set a0, .Set b0 => (__kayo_eq_KVal_nested2 a0 b0)
  | .Struct a0 a1, .Struct b0 b1 => (a0 == b0) && (__kayo_eq_KVal_nested3 a1 b1)
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested0 a2 b2)
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested3 a2 b2)
  | .Step a0 a1 a2 a3, .Step b0 b1 b2 b3 => (a0 == b0) && (__kayo_eq_KVal_nested3 a1 b1) && (__kayo_eq_KVal a2 b2) && (__kayo_eq_KVal a3 b3)
  | .Pool a0 a1 a2, .Pool b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested4 a2 b2)
  | .Closure a0 a1 a2, .Closure b0 b1 b2 => (a0 == b0) && (a1 == b1) && (__kayo_eq_KVal_nested3 a2 b2)
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested0 (x y : (List KVal)) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal a b) && __kayo_eq_KVal_nested0 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested1 (x y : (KayoMap KVal KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested5 a b)
termination_by structural x
def __kayo_eq_KVal_nested2 (x y : (KayoMap KVal Bool)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested6 a b)
termination_by structural x
def __kayo_eq_KVal_nested3 (x y : (KayoMap String KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested7 a b)
termination_by structural x
def __kayo_eq_KVal_nested4 (x y : (KayoMap Int KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_eq_KVal_nested8 a b)
termination_by structural x
def __kayo_eq_KVal_nested5 (x y : (List (KVal × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested9 a b) && __kayo_eq_KVal_nested5 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested6 (x y : (List (KVal × Bool))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested10 a b) && __kayo_eq_KVal_nested6 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested7 (x y : (List (String × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested11 a b) && __kayo_eq_KVal_nested7 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested8 (x y : (List (Int × KVal))) : Bool :=
  match x, y with
  | [], [] => true
  | a :: xs, b :: ys => (__kayo_eq_KVal_nested12 a b) && __kayo_eq_KVal_nested8 xs ys
  | _, _ => false
termination_by structural x
def __kayo_eq_KVal_nested9 (x y : (KVal × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (__kayo_eq_KVal a b) && (__kayo_eq_KVal c d)
termination_by structural x
def __kayo_eq_KVal_nested10 (x y : (KVal × Bool)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (__kayo_eq_KVal a b) && (c == d)
termination_by structural x
def __kayo_eq_KVal_nested11 (x y : (String × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_KVal c d)
termination_by structural x
def __kayo_eq_KVal_nested12 (x y : (Int × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => (a == b) && (__kayo_eq_KVal c d)
termination_by structural x
end
instance : BEq KVal := ⟨__kayo_eq_KVal⟩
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
def __kayo_lt_KVal (x y : KVal) : Bool :=
  match x, y with
  | .Unit, .Unit => false
  | .Bool a0, .Bool b0 => (KayoKeyOrd.kLt a0 b0)
  | .Int a0 a1, .Int b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .U256Val a0, .U256Val b0 => (KayoKeyOrd.kLt a0 b0)
  | .F32Val a0, .F32Val b0 => (KayoKeyOrd.kLt a0 b0)
  | .F64Val a0, .F64Val b0 => (KayoKeyOrd.kLt a0 b0)
  | .Str a0, .Str b0 => (KayoKeyOrd.kLt a0 b0)
  | .Bytes a0, .Bytes b0 => (KayoKeyOrd.kLt a0 b0)
  | .NoneVal, .NoneVal => false
  | .SomeVal a0, .SomeVal b0 => (__kayo_lt_KVal a0 b0)
  | .OkVal a0, .OkVal b0 => (__kayo_lt_KVal a0 b0)
  | .ErrVal a0, .ErrVal b0 => (__kayo_lt_KVal a0 b0)
  | .Tuple a0 a1, .Tuple b0 b1 => (if (a0 == b0) then (__kayo_lt_KVal a1 b1) else (__kayo_lt_KVal a0 b0))
  | .NTuple a0, .NTuple b0 => (__kayo_lt_KVal_nested0 a0 b0)
  | .List a0, .List b0 => (__kayo_lt_KVal_nested0 a0 b0)
  | .Map a0, .Map b0 => (__kayo_lt_KVal_nested1 a0 b0)
  | .Set a0, .Set b0 => (__kayo_lt_KVal_nested2 a0 b0)
  | .Struct a0 a1, .Struct b0 b1 => (if (a0 == b0) then (__kayo_lt_KVal_nested3 a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Ctor a0 a1 a2, .Ctor b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KVal_nested0 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .CtorStruct a0 a1 a2, .CtorStruct b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KVal_nested3 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Step a0 a1 a2 a3, .Step b0 b1 b2 b3 => (if (a0 == b0) then (if (a1 == b1) then (if (a2 == b2) then (__kayo_lt_KVal a3 b3) else (__kayo_lt_KVal a2 b2)) else (__kayo_lt_KVal_nested3 a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Pool a0 a1 a2, .Pool b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KVal_nested4 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | .Closure a0 a1 a2, .Closure b0 b1 b2 => (if (a0 == b0) then (if (a1 == b1) then (__kayo_lt_KVal_nested3 a2 b2) else (KayoKeyOrd.kLt a1 b1)) else (KayoKeyOrd.kLt a0 b0))
  | x', y' => __kayo_tag_KVal x' < __kayo_tag_KVal y'
termination_by structural x
def __kayo_lt_KVal_nested0 (x y : (List KVal)) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KVal_nested0 xs ys else (__kayo_lt_KVal a b)
termination_by structural x
def __kayo_lt_KVal_nested1 (x y : (KayoMap KVal KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_KVal_nested5 a b)
termination_by structural x
def __kayo_lt_KVal_nested2 (x y : (KayoMap KVal Bool)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_KVal_nested6 a b)
termination_by structural x
def __kayo_lt_KVal_nested3 (x y : (KayoMap String KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_KVal_nested7 a b)
termination_by structural x
def __kayo_lt_KVal_nested4 (x y : (KayoMap Int KVal)) : Bool :=
  match x, y with
  | ⟨a⟩, ⟨b⟩ => (__kayo_lt_KVal_nested8 a b)
termination_by structural x
def __kayo_lt_KVal_nested5 (x y : (List (KVal × KVal))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KVal_nested5 xs ys else (__kayo_lt_KVal_nested9 a b)
termination_by structural x
def __kayo_lt_KVal_nested6 (x y : (List (KVal × Bool))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KVal_nested6 xs ys else (__kayo_lt_KVal_nested10 a b)
termination_by structural x
def __kayo_lt_KVal_nested7 (x y : (List (String × KVal))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KVal_nested7 xs ys else (__kayo_lt_KVal_nested11 a b)
termination_by structural x
def __kayo_lt_KVal_nested8 (x y : (List (Int × KVal))) : Bool :=
  match x, y with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a == b then __kayo_lt_KVal_nested8 xs ys else (__kayo_lt_KVal_nested12 a b)
termination_by structural x
def __kayo_lt_KVal_nested9 (x y : (KVal × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (__kayo_lt_KVal c d) else (__kayo_lt_KVal a b)
termination_by structural x
def __kayo_lt_KVal_nested10 (x y : (KVal × Bool)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (KayoKeyOrd.kLt c d) else (__kayo_lt_KVal a b)
termination_by structural x
def __kayo_lt_KVal_nested11 (x y : (String × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (__kayo_lt_KVal c d) else (KayoKeyOrd.kLt a b)
termination_by structural x
def __kayo_lt_KVal_nested12 (x y : (Int × KVal)) : Bool :=
  match x, y with
  | (a,c), (b,d) => if a == b then (__kayo_lt_KVal c d) else (KayoKeyOrd.kLt a b)
termination_by structural x
end
instance : KayoKeyOrd KVal := ⟨__kayo_lt_KVal⟩
inductive WidthHint where
  | Unknown : WidthHint
  | Binding : WidthHint
  | Fixed : KType → WidthHint
  | Required : KType → WidthHint
def __kayo_canon_WidthHint (x : WidthHint) : String :=
  match x with
  | .Unknown => "ctor(WidthHint::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Binding => "ctor(WidthHint::Binding" ++ String.intercalate ", " [] ++ ")"
  | .Fixed a0 => "ctor(WidthHint::Fixed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Required a0 => "ctor(WidthHint::Required(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WidthHint := ⟨__kayo_canon_WidthHint⟩
instance : Repr WidthHint where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_WidthHint (x y : WidthHint) : Bool :=
  match x, y with
  | .Unknown, .Unknown => true
  | .Binding, .Binding => true
  | .Fixed a0, .Fixed b0 => (a0 == b0)
  | .Required a0, .Required b0 => (a0 == b0)
  | _, _ => false
instance : BEq WidthHint := ⟨__kayo_eq_WidthHint⟩
def __kayo_tag_WidthHint : WidthHint → Nat
  | .Unknown => 0
  | .Binding => 1
  | .Fixed _ => 2
  | .Required _ => 3
def __kayo_lt_WidthHint (x y : WidthHint) : Bool :=
  match x, y with
  | .Unknown, .Unknown => false
  | .Binding, .Binding => false
  | .Fixed a0, .Fixed b0 => (KayoKeyOrd.kLt a0 b0)
  | .Required a0, .Required b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_WidthHint x' < __kayo_tag_WidthHint y'
instance : KayoKeyOrd WidthHint := ⟨__kayo_lt_WidthHint⟩
def __kayo_fn_list_contains_str (xs : (List String)) (target : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (h :: t) => (if (h == target) then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str t target))))
def __kayo_fn_type_list_vec (xs : KTypeList) : (List KType) :=
  (match xs with | (KTypeList.Nil ) => [] | (KTypeList.Single x) => [x] | (KTypeList.Cons x rest) => (x :: (__kayo_fn_type_list_vec rest)))
termination_by structural xs
def __kayo_fn_effect_bind_list_vec (xs : KEffectBindList) : KayoRes (List (String × String)) :=
  (match xs with | (KEffectBindList.Nil ) => (pure ([] : List (String × String))) | (KEffectBindList.One e h) => (pure [(e, h)]) | (KEffectBindList.Single (KEffectBind.Bind e h)) => (pure [(e, h)]) | (KEffectBindList.Cons (KEffectBind.Bind e h) rest) => (do let __k_a_0 ← (pure [(e, h)]); let __k_b_1 ← (KayoLift.kLift (__kayo_fn_effect_bind_list_vec rest)); pure (__k_a_0 ++ __k_b_1)))
termination_by structural xs
def __kayo_fn_bit_field_list_vec (xs : KBitFieldList) : (List KBitField) :=
  (match xs with | (KBitFieldList.Nil ) => [] | (KBitFieldList.Single x) => [x] | (KBitFieldList.Cons x rest) => (x :: (__kayo_fn_bit_field_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_pat_list_unpack (xs : KFieldPatList) : ((List KFieldPat) × Bool) :=
  (match xs with | (KFieldPatList.Nil ) => ([], false) | (KFieldPatList.Rest ) => ([], true) | (KFieldPatList.Single x) => ([x], false) | (KFieldPatList.Cons x rest) => (match (__kayo_fn_field_pat_list_unpack rest) with | (ys, has_rest) => ((x :: ys), has_rest)))
termination_by structural xs
inductive kayo_hex_integer_loopIn where
  | call_hex_integer_loop (text : String) (pos : UInt64) (acc : Int)
inductive kayo_hex_integer_loopOut where
  | ret_hex_integer_loop : Int → kayo_hex_integer_loopOut
def __kayo_body_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty Int :=
  (do let __k_scrut_2 ← (do let __k_s_0 ← (pure text); let __k_i_1 ← (pure pos); pure (kayoStrByteAt __k_s_0 __k_i_1)); (match __k_scrut_2 with | Option.none => (pure acc) | (Option.some 95) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (do let __ans ← KayoBody.request (.call_hex_integer_loop text __k_arg_3 acc); match __ans with | .ret_hex_integer_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (Option.some byte) => (do let __k_lv_5 ← (do let __k_w0_4 ← (pure byte); pure (Int.ofNat __k_w0_4.toNat)); (let c := __k_lv_5; (do let __k_lv_6 ← (if (decide (c >= (97 : Int))) then (KayoLift.kLift (KayoInt.kSub c (87 : Int))) else (if (decide (c >= (65 : Int))) then (KayoLift.kLift (KayoInt.kSub c (55 : Int))) else (KayoLift.kLift (KayoInt.kSub c (48 : Int))))); (let digit := __k_lv_6; (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_9 ← (do let __k_a_8 ← (KayoLift.kLift (KayoInt.kMul acc (16 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_8 digit)); (do let __ans ← KayoBody.request (.call_hex_integer_loop text __k_arg_7 __k_arg_9); match __ans with | .ret_hex_integer_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))))))))
def kayo_hex_integer_loop_body : kayo_hex_integer_loopIn → KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty kayo_hex_integer_loopOut
  | .call_hex_integer_loop text pos acc => do let v ← __kayo_body_hex_integer_loop text pos acc; pure (.ret_hex_integer_loop v)
def kayo_hex_integer_loop_step (r : kayo_hex_integer_loopIn → Outcome kayo_hex_integer_loopOut) (s : kayo_hex_integer_loopIn) := (kayo_hex_integer_loop_body s).run r
theorem kayo_hex_integer_loop_fuel_mono : FuelMono (runFuel kayo_hex_integer_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_integer_loop_body)
def __kayo_fn_hex_integer_loop_fuel (fuel : Nat) (text : String) (pos : UInt64) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_hex_integer_loop_step fuel (.call_hex_integer_loop text pos acc) with
  | .ret_hex_integer_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : Outcome Int := __kayo_fn_hex_integer_loop_fuel defaultFuel text pos acc
def __kayo_fn_hex_integer (text : String) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_hex_integer_loop text (2 : UInt64) (0 : Int))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_list_pat_elem_list_vec (xs : KListPatElemList) : (List KListPatElem) :=
  (match xs with | (KListPatElemList.Nil ) => [] | (KListPatElemList.Single x) => [x] | (KListPatElemList.Cons x rest) => (x :: (__kayo_fn_list_pat_elem_list_vec rest)))
termination_by structural xs
inductive kayo_parse_dec_exp_digitsIn where
  | call_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int)
inductive kayo_parse_dec_exp_digitsOut where
  | ret_parse_dec_exp_digits : Int → kayo_parse_dec_exp_digitsOut
def __kayo_body_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_dec_exp_digitsIn kayo_parse_dec_exp_digitsOut Empty Int :=
  (if (decide (pos >= len)) then (pure acc) else (do let __k_scrut_2 ← (do let __k_s_0 ← (pure s); let __k_i_1 ← (pure pos); pure (kayoStrByteAt __k_s_0 __k_i_1)); (match __k_scrut_2 with | (Option.some 95) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (do let __ans ← KayoBody.request (.call_parse_dec_exp_digits s __k_arg_3 len acc); match __ans with | .ret_parse_dec_exp_digits v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (Option.some b) => (do let __k_if_4 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_4 then (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_10 ← (do let __k_a_6 ← (KayoLift.kLift (KayoInt.kMul acc (10 : Int))); let __k_b_9 ← (do let __k_a_8 ← (do let __k_w0_7 ← (pure b); pure (Int.ofNat __k_w0_7.toNat)); KayoLift.kLift (KayoInt.kSub __k_a_8 (48 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_6 __k_b_9)); (do let __ans ← KayoBody.request (.call_parse_dec_exp_digits s __k_arg_5 len __k_arg_10); match __ans with | .ret_parse_dec_exp_digits v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (pure acc)) | Option.none => (pure acc))))
def kayo_parse_dec_exp_digits_body : kayo_parse_dec_exp_digitsIn → KayoBody kayo_parse_dec_exp_digitsIn kayo_parse_dec_exp_digitsOut Empty kayo_parse_dec_exp_digitsOut
  | .call_parse_dec_exp_digits s pos len acc => do let v ← __kayo_body_parse_dec_exp_digits s pos len acc; pure (.ret_parse_dec_exp_digits v)
def kayo_parse_dec_exp_digits_step (r : kayo_parse_dec_exp_digitsIn → Outcome kayo_parse_dec_exp_digitsOut) (s : kayo_parse_dec_exp_digitsIn) := (kayo_parse_dec_exp_digits_body s).run r
theorem kayo_parse_dec_exp_digits_fuel_mono : FuelMono (runFuel kayo_parse_dec_exp_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_dec_exp_digits_body)
def __kayo_fn_parse_dec_exp_digits_fuel (fuel : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_parse_dec_exp_digits_step fuel (.call_parse_dec_exp_digits s pos len acc) with
  | .ret_parse_dec_exp_digits v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : Outcome Int := __kayo_fn_parse_dec_exp_digits_fuel defaultFuel s pos len acc
inductive kayo_parse_dec_float_digitsIn where
  | call_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int)
inductive kayo_parse_dec_float_digitsOut where
  | ret_parse_dec_float_digits : (Int × (Int × UInt64)) → kayo_parse_dec_float_digitsOut
def __kayo_body_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : KayoBody kayo_parse_dec_float_digitsIn kayo_parse_dec_float_digitsOut Empty (Int × (Int × UInt64)) :=
  (if (decide (pos >= len)) then (pure (mant, (frac_digits, pos))) else (do let __k_scrut_2 ← (do let __k_s_0 ← (pure s); let __k_i_1 ← (pure pos); pure (kayoStrByteAt __k_s_0 __k_i_1)); (match __k_scrut_2 with | (Option.some 95) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (do let __ans ← KayoBody.request (.call_parse_dec_float_digits s __k_arg_3 len in_frac mant frac_digits); match __ans with | .ret_parse_dec_float_digits v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (Option.some 46) => (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (do let __ans ← KayoBody.request (.call_parse_dec_float_digits s __k_arg_4 len true mant frac_digits); match __ans with | .ret_parse_dec_float_digits v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (Option.some b) => (do let __k_if_5 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_5 then (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_11 ← (do let __k_a_7 ← (KayoLift.kLift (KayoInt.kMul mant (10 : Int))); let __k_b_10 ← (do let __k_a_9 ← (do let __k_w0_8 ← (pure b); pure (Int.ofNat __k_w0_8.toNat)); KayoLift.kLift (KayoInt.kSub __k_a_9 (48 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_7 __k_b_10)); let __k_arg_12 ← (if in_frac then (KayoLift.kLift (KayoInt.kAdd frac_digits (1 : Int))) else (pure frac_digits)); (do let __ans ← KayoBody.request (.call_parse_dec_float_digits s __k_arg_6 len in_frac __k_arg_11 __k_arg_12); match __ans with | .ret_parse_dec_float_digits v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (pure (mant, (frac_digits, pos)))) | Option.none => (pure (mant, (frac_digits, pos))))))
def kayo_parse_dec_float_digits_body : kayo_parse_dec_float_digitsIn → KayoBody kayo_parse_dec_float_digitsIn kayo_parse_dec_float_digitsOut Empty kayo_parse_dec_float_digitsOut
  | .call_parse_dec_float_digits s pos len in_frac mant frac_digits => do let v ← __kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits; pure (.ret_parse_dec_float_digits v)
def kayo_parse_dec_float_digits_step (r : kayo_parse_dec_float_digitsIn → Outcome kayo_parse_dec_float_digitsOut) (s : kayo_parse_dec_float_digitsIn) := (kayo_parse_dec_float_digits_body s).run r
theorem kayo_parse_dec_float_digits_fuel_mono : FuelMono (runFuel kayo_parse_dec_float_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_dec_float_digits_body)
def __kayo_fn_parse_dec_float_digits_fuel (fuel : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : Outcome (Int × (Int × UInt64)) := do
  match ← runFuel kayo_parse_dec_float_digits_step fuel (.call_parse_dec_float_digits s pos len in_frac mant frac_digits) with
  | .ret_parse_dec_float_digits v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : Outcome (Int × (Int × UInt64)) := __kayo_fn_parse_dec_float_digits_fuel defaultFuel s pos len in_frac mant frac_digits
inductive kayo_pow_natIn where
  | call_pow_nat (base : Int) (exp : Int)
inductive kayo_pow_natOut where
  | ret_pow_nat : Int → kayo_pow_natOut
def __kayo_body_pow_nat (base : Int) (exp : Int) : KayoBody kayo_pow_natIn kayo_pow_natOut Empty Int :=
  (if (decide (exp <= (0 : Int))) then (pure (1 : Int)) else (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem exp (2 : Int))); pure (__k_cmp_0 == (0 : Int))); if __k_if_1 then (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kDiv exp (2 : Int))); (do let __ans ← KayoBody.request (.call_pow_nat base __k_arg_2); match __ans with | .ret_pow_nat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); (let half := __k_lv_3; (KayoLift.kLift (KayoInt.kMul half half)))) else (do let __k_b_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub exp (1 : Int))); (do let __ans ← KayoBody.request (.call_pow_nat base __k_arg_4); match __ans with | .ret_pow_nat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); KayoLift.kLift (KayoInt.kMul base __k_b_5))))
def kayo_pow_nat_body : kayo_pow_natIn → KayoBody kayo_pow_natIn kayo_pow_natOut Empty kayo_pow_natOut
  | .call_pow_nat base exp => do let v ← __kayo_body_pow_nat base exp; pure (.ret_pow_nat v)
def kayo_pow_nat_step (r : kayo_pow_natIn → Outcome kayo_pow_natOut) (s : kayo_pow_natIn) := (kayo_pow_nat_body s).run r
theorem kayo_pow_nat_fuel_mono : FuelMono (runFuel kayo_pow_nat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pow_nat_body)
def __kayo_fn_pow_nat_fuel (fuel : Nat) (base : Int) (exp : Int) : Outcome Int := do
  match ← runFuel kayo_pow_nat_step fuel (.call_pow_nat base exp) with
  | .ret_pow_nat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_pow_nat (base : Int) (exp : Int) : Outcome Int := __kayo_fn_pow_nat_fuel defaultFuel base exp
inductive kayo_bit_len_posIn where
  | call_bit_len_pos (n : Int)
inductive kayo_bit_len_posOut where
  | ret_bit_len_pos : Int → kayo_bit_len_posOut
def __kayo_body_bit_len_pos (n : Int) : KayoBody kayo_bit_len_posIn kayo_bit_len_posOut Empty Int :=
  (if (decide (n <= (0 : Int))) then (pure (0 : Int)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); (do let __ans ← KayoBody.request (.call_bit_len_pos __k_arg_0); match __ans with | .ret_bit_len_pos v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_1)))
def kayo_bit_len_pos_body : kayo_bit_len_posIn → KayoBody kayo_bit_len_posIn kayo_bit_len_posOut Empty kayo_bit_len_posOut
  | .call_bit_len_pos n => do let v ← __kayo_body_bit_len_pos n; pure (.ret_bit_len_pos v)
def kayo_bit_len_pos_step (r : kayo_bit_len_posIn → Outcome kayo_bit_len_posOut) (s : kayo_bit_len_posIn) := (kayo_bit_len_pos_body s).run r
theorem kayo_bit_len_pos_fuel_mono : FuelMono (runFuel kayo_bit_len_pos_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bit_len_pos_body)
def __kayo_fn_bit_len_pos_fuel (fuel : Nat) (n : Int) : Outcome Int := do
  match ← runFuel kayo_bit_len_pos_step fuel (.call_bit_len_pos n) with
  | .ret_bit_len_pos v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_bit_len_pos (n : Int) : Outcome Int := __kayo_fn_bit_len_pos_fuel defaultFuel n
inductive kayo_round_pos_ratio_to_ieee_bitsIn where
  | call_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int)
inductive kayo_round_pos_ratio_to_ieee_bitsOut where
  | ret_round_pos_ratio_to_ieee_bits : Int → kayo_round_pos_ratio_to_ieee_bitsOut
def __kayo_body_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int) : KayoBody kayo_round_pos_ratio_to_ieee_bitsIn kayo_round_pos_ratio_to_ieee_bitsOut Empty Int :=
  (if (num == (0 : Int)) then (pure (0 : Int)) else (do let __k_lv_0 ← (KayoLift.kLift (KayoInt.kSub (1 : Int) emax)); (let emin := __k_lv_0; (do let __k_lv_1 ← (KayoLift.kLift (KayoInt.kSub prec (1 : Int))); (let frac_bits := __k_lv_1; (do let __k_lv_2 ← (if (prec == (24 : Int)) then (pure (8 : Int)) else (pure (11 : Int))); (let ebits := __k_lv_2; (do let __k_lv_4 ← (do let __k_a_3 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) ebits)); KayoLift.kLift (KayoInt.kSub __k_a_3 (1 : Int))); (let max_exp := __k_lv_4; (do let __k_lv_5 ← (KayoLift.kLift (KayoInt.kSub emin frac_bits)); (let min_sub := __k_lv_5; (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_bit_len_pos num)); (let bl_n := __k_lv_6; (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_bit_len_pos den)); (let bl_d := __k_lv_7; (do let __k_lv_8 ← (KayoLift.kLift (KayoInt.kSub bl_n bl_d)); (let est := __k_lv_8; (do let __k_lv_16 ← (if (decide (est >= (0 : Int))) then (do let __k_if_11 ← (do let __k_cmp_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) est)); KayoLift.kLift (KayoInt.kMul den __k_b_9)); pure (decide (num >= __k_cmp_10))); if __k_if_11 then (pure est) else (KayoLift.kLift (KayoInt.kSub est (1 : Int)))) else (do let __k_if_15 ← (do let __k_cmp_14 ← (do let __k_b_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kNeg est)); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_12)); KayoLift.kLift (KayoInt.kMul num __k_b_13)); pure (decide (__k_cmp_14 >= den))); if __k_if_15 then (pure est) else (KayoLift.kLift (KayoInt.kSub est (1 : Int))))); (let floor_log2 := __k_lv_16; (if (decide (floor_log2 > emax)) then (do let __k_b_17 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_17)) else (do let __k_if_19 ← (do let __k_cmp_18 ← (KayoLift.kLift (KayoInt.kSub min_sub (1 : Int))); pure (decide (floor_log2 < __k_cmp_18))); if __k_if_19 then (pure (0 : Int)) else (do let __k_lv_24 ← (do let __k_if_22 ← (do let __k_cmp_21 ← (do let __k_a_20 ← (KayoLift.kLift (KayoInt.kSub floor_log2 prec)); KayoLift.kLift (KayoInt.kAdd __k_a_20 (1 : Int))); pure (decide (__k_cmp_21 > min_sub))); if __k_if_22 then (do let __k_a_23 ← (KayoLift.kLift (KayoInt.kSub floor_log2 prec)); KayoLift.kLift (KayoInt.kAdd __k_a_23 (1 : Int))) else (pure min_sub)); (let target_exp := __k_lv_24; (do let __k_lv_27 ← (if (decide (target_exp < (0 : Int))) then (do let __k_b_26 ← (do let __k_arg_25 ← (KayoLift.kLift (KayoInt.kNeg target_exp)); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_25)); KayoLift.kLift (KayoInt.kMul num __k_b_26)) else (pure num)); (let scaled_num := __k_lv_27; (do let __k_lv_29 ← (if (decide (target_exp > (0 : Int))) then (do let __k_b_28 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) target_exp)); KayoLift.kLift (KayoInt.kMul den __k_b_28)) else (pure den)); (let scaled_den := __k_lv_29; (do let __k_lv_30 ← (KayoLift.kLift (KayoInt.kDiv scaled_num scaled_den)); (let q0 := __k_lv_30; (do let __k_lv_31 ← (KayoLift.kLift (KayoInt.kRem scaled_num scaled_den)); (let rem := __k_lv_31; (do let __k_lv_32 ← (KayoLift.kLift (KayoInt.kMul rem (2 : Int))); (let twice_rem := __k_lv_32; (do let __k_lv_34 ← (if (decide (twice_rem > scaled_den)) then pure true else (if (twice_rem == scaled_den) then (do let __k_cmp_33 ← (KayoLift.kLift (KayoInt.kRem q0 (2 : Int))); pure (__k_cmp_33 == (1 : Int))) else pure false)); (let round_up := __k_lv_34; (do let __k_lv_35 ← (if round_up then (KayoLift.kLift (KayoInt.kAdd q0 (1 : Int))) else (pure q0)); (let q1 := __k_lv_35; (do let __k_lv_36 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) prec)); (let top := __k_lv_36; (do let __k_lv_39 ← (if (decide (q1 >= top)) then (do let __k_t1_37 ← (KayoLift.kLift (KayoInt.kDiv q1 (2 : Int))); let __k_t2_38 ← (KayoLift.kLift (KayoInt.kAdd target_exp (1 : Int))); pure (__k_t1_37, __k_t2_38)) else (pure (q1, target_exp))); (let __k_p1_49 := (__k_lv_39).1; let __k_p2_50 := (__k_lv_39).2; (let sig := __k_p1_49; (let exp_final := __k_p2_50; (do let __k_lv_41 ← (do let __k_a_40 ← (KayoLift.kLift (KayoInt.kAdd exp_final frac_bits)); KayoLift.kLift (KayoInt.kAdd __k_a_40 emax)); (let biased := __k_lv_41; (if (decide (biased >= max_exp)) then (do let __k_b_42 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_42)) else (do let __k_if_44 ← (if (exp_final == min_sub) then (do let __k_cmp_43 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); pure (decide (sig < __k_cmp_43))) else pure false); if __k_if_44 then (pure sig) else (do let __k_a_46 ← (do let __k_b_45 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul biased __k_b_45)); let __k_b_48 ← (do let __k_b_47 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kRem sig __k_b_47)); KayoLift.kLift (KayoInt.kAdd __k_a_46 __k_b_48)))))))))))))))))))))))))))))))))))))))))))))))))
def kayo_round_pos_ratio_to_ieee_bits_body : kayo_round_pos_ratio_to_ieee_bitsIn → KayoBody kayo_round_pos_ratio_to_ieee_bitsIn kayo_round_pos_ratio_to_ieee_bitsOut Empty kayo_round_pos_ratio_to_ieee_bitsOut
  | .call_round_pos_ratio_to_ieee_bits num den prec emax => do let v ← __kayo_body_round_pos_ratio_to_ieee_bits num den prec emax; pure (.ret_round_pos_ratio_to_ieee_bits v)
def kayo_round_pos_ratio_to_ieee_bits_step (r : kayo_round_pos_ratio_to_ieee_bitsIn → Outcome kayo_round_pos_ratio_to_ieee_bitsOut) (s : kayo_round_pos_ratio_to_ieee_bitsIn) := (kayo_round_pos_ratio_to_ieee_bits_body s).run r
theorem kayo_round_pos_ratio_to_ieee_bits_fuel_mono : FuelMono (runFuel kayo_round_pos_ratio_to_ieee_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_round_pos_ratio_to_ieee_bits_body)
def __kayo_fn_round_pos_ratio_to_ieee_bits_fuel (fuel : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) : Outcome Int := do
  match ← runFuel kayo_round_pos_ratio_to_ieee_bits_step fuel (.call_round_pos_ratio_to_ieee_bits num den prec emax) with
  | .ret_round_pos_ratio_to_ieee_bits v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int) : Outcome Int := __kayo_fn_round_pos_ratio_to_ieee_bits_fuel defaultFuel num den prec emax
inductive kayo_parse_float_lit_bitsIn where
  | call_parse_float_lit_bits (text : String) (is_f32 : Bool)
inductive kayo_parse_float_lit_bitsOut where
  | ret_parse_float_lit_bits : Int → kayo_parse_float_lit_bitsOut
def __kayo_body_parse_float_lit_bits (text : String) (is_f32 : Bool) : KayoBody kayo_parse_float_lit_bitsIn kayo_parse_float_lit_bitsOut Empty Int :=
  (do let __k_lv_6 ← (do let __k_scrut_2 ← (do let __k_sa_0 ← (pure text); let __k_sb_1 ← (pure "f32"); pure (kayoStrStripSuffix __k_sa_0 __k_sb_1)); (match __k_scrut_2 with | (Option.some b) => (pure b) | Option.none => (do let __k_scrut_5 ← (do let __k_sa_3 ← (pure text); let __k_sb_4 ← (pure "f64"); pure (kayoStrStripSuffix __k_sa_3 __k_sb_4)); (match __k_scrut_5 with | (Option.some b) => (pure b) | Option.none => (pure text))))); (let body := __k_lv_6; (do let __k_lv_8 ← (do let __k_s_7 ← (pure body); pure (UInt64.ofNat __k_s_7.utf8ByteSize)); (let len := __k_lv_8; (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_parse_dec_float_digits body (0 : UInt64) len false (0 : Int) (0 : Int))); (let __k_p1_31 := (__k_lv_9).1; let __k_p2_32 := (__k_lv_9).2; (let mant := __k_p1_31; (let __k_p1_33 := (__k_p2_32).1; let __k_p2_34 := (__k_p2_32).2; (let frac_digits := __k_p1_33; (let pos := __k_p2_34; (do let __k_lv_21 ← (if (decide (pos < len)) then (do let __k_lv_10 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (let p1 := __k_lv_10; (do let __k_lv_16 ← (do let __k_scrut_13 ← (do let __k_s_11 ← (pure body); let __k_i_12 ← (pure p1); pure (kayoStrByteAt __k_s_11 __k_i_12)); (match __k_scrut_13 with | (Option.some 45) => (do let __k_t2_14 ← (KayoLift.kLift (KayoInt.kAdd p1 (1 : UInt64))); pure (true, __k_t2_14)) | (Option.some 43) => (do let __k_t2_15 ← (KayoLift.kLift (KayoInt.kAdd p1 (1 : UInt64))); pure (false, __k_t2_15)) | _ => (pure (false, p1)))); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let neg_exp := __k_p1_19; (let p2 := __k_p2_20; (do let __k_lv_17 ← (KayoBody.lift (__kayo_fn_parse_dec_exp_digits body p2 len (0 : Int))); (let mag := __k_lv_17; (do let __k_a_18 ← (if neg_exp then (KayoLift.kLift (KayoInt.kNeg mag)) else (pure mag)); KayoLift.kLift (KayoInt.kSub __k_a_18 frac_digits)))))))))) else (KayoLift.kLift (KayoInt.kNeg frac_digits))); (let exp10 := __k_lv_21; (do let __k_lv_22 ← (if is_f32 then (pure (24 : Int)) else (pure (53 : Int))); (let prec := __k_lv_22; (do let __k_lv_23 ← (if is_f32 then (pure (127 : Int)) else (pure (1023 : Int))); (let emax := __k_lv_23; (if (mant == (0 : Int)) then (pure (0 : Int)) else (if (decide (exp10 > (400 : Int))) then (do let __k_lv_24 ← (if is_f32 then (pure (255 : Int)) else (pure (2047 : Int))); (let max_exp := __k_lv_24; (do let __k_b_26 ← (do let __k_arg_25 ← (KayoLift.kLift (KayoInt.kSub prec (1 : Int))); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_25)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_26)))) else (if (decide (exp10 < ((-400) : Int))) then (pure (0 : Int)) else (if (decide (exp10 >= (0 : Int))) then (do let __k_arg_28 ← (do let __k_b_27 ← (KayoBody.lift (__kayo_fn_pow_nat (10 : Int) exp10)); KayoLift.kLift (KayoInt.kMul mant __k_b_27)); KayoBody.lift (__kayo_fn_round_pos_ratio_to_ieee_bits __k_arg_28 (1 : Int) prec emax)) else (do let __k_arg_30 ← (do let __k_arg_29 ← (KayoLift.kLift (KayoInt.kNeg exp10)); KayoBody.lift (__kayo_fn_pow_nat (10 : Int) __k_arg_29)); KayoBody.lift (__kayo_fn_round_pos_ratio_to_ieee_bits mant __k_arg_30 prec emax))))))))))))))))))))))
def kayo_parse_float_lit_bits_body : kayo_parse_float_lit_bitsIn → KayoBody kayo_parse_float_lit_bitsIn kayo_parse_float_lit_bitsOut Empty kayo_parse_float_lit_bitsOut
  | .call_parse_float_lit_bits text is_f32 => do let v ← __kayo_body_parse_float_lit_bits text is_f32; pure (.ret_parse_float_lit_bits v)
def kayo_parse_float_lit_bits_step (r : kayo_parse_float_lit_bitsIn → Outcome kayo_parse_float_lit_bitsOut) (s : kayo_parse_float_lit_bitsIn) := (kayo_parse_float_lit_bits_body s).run r
theorem kayo_parse_float_lit_bits_fuel_mono : FuelMono (runFuel kayo_parse_float_lit_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_float_lit_bits_body)
def __kayo_fn_parse_float_lit_bits_fuel (fuel : Nat) (text : String) (is_f32 : Bool) : Outcome Int := do
  match ← runFuel kayo_parse_float_lit_bits_step fuel (.call_parse_float_lit_bits text is_f32) with
  | .ret_parse_float_lit_bits v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_parse_float_lit_bits (text : String) (is_f32 : Bool) : Outcome Int := __kayo_fn_parse_float_lit_bits_fuel defaultFuel text is_f32
def __kayo_fn_pat_list_vec (xs : KPatList) : (List KPat) :=
  (match xs with | (KPatList.Nil ) => [] | (KPatList.Single x) => [x] | (KPatList.Cons x rest) => (x :: (__kayo_fn_pat_list_vec rest)))
termination_by structural xs
inductive kayo_escape_canon_str_loopIn where
  | call_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64)
inductive kayo_escape_canon_str_loopOut where
  | ret_escape_canon_str_loop : String → kayo_escape_canon_str_loopOut
def __kayo_body_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty String :=
  (do let __k_if_2 ← (do let __k_cmp_1 ← (do let __k_s_0 ← (pure s); pure (UInt64.ofNat __k_s_0.utf8ByteSize)); pure (decide (idx >= __k_cmp_1))); if __k_if_2 then (do let __k_s_3 ← (pure s); let __k_a_4 ← (pure start); let __k_b_5 ← (pure idx); pure (kayoStrSlice __k_s_3 __k_a_4 __k_b_5)) else (do let __k_lv_9 ← (do let __k_scrut_8 ← (do let __k_s_6 ← (pure s); let __k_i_7 ← (pure idx); pure (kayoStrByteAt __k_s_6 __k_i_7)); (match __k_scrut_8 with | (Option.some 92) => (pure "\\\\") | (Option.some 34) => (pure "\\\"") | (Option.some 10) => (pure "\\n") | (Option.some 13) => (pure "\\r") | (Option.some 9) => (pure "\\t") | (Option.some 0) => (pure "\\0") | _ => (pure ""))); (let piece := __k_lv_9; (if (piece == "") then (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (do let __ans ← KayoBody.request (.call_escape_canon_str_loop s start __k_arg_10); match __ans with | .ret_escape_canon_str_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (do let __k_a_15 ← (do let __k_a_14 ← (do let __k_s_11 ← (pure s); let __k_a_12 ← (pure start); let __k_b_13 ← (pure idx); pure (kayoStrSlice __k_s_11 __k_a_12 __k_b_13)); pure (KayoConcat.kConcat __k_a_14 piece)); let __k_b_18 ← (do let __k_arg_16 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_17 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (do let __ans ← KayoBody.request (.call_escape_canon_str_loop s __k_arg_16 __k_arg_17); match __ans with | .ret_escape_canon_str_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_15 __k_b_18))))))
def kayo_escape_canon_str_loop_body : kayo_escape_canon_str_loopIn → KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty kayo_escape_canon_str_loopOut
  | .call_escape_canon_str_loop s start idx => do let v ← __kayo_body_escape_canon_str_loop s start idx; pure (.ret_escape_canon_str_loop v)
def kayo_escape_canon_str_loop_step (r : kayo_escape_canon_str_loopIn → Outcome kayo_escape_canon_str_loopOut) (s : kayo_escape_canon_str_loopIn) := (kayo_escape_canon_str_loop_body s).run r
theorem kayo_escape_canon_str_loop_fuel_mono : FuelMono (runFuel kayo_escape_canon_str_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_escape_canon_str_loop_body)
def __kayo_fn_escape_canon_str_loop_fuel (fuel : Nat) (s : String) (start : UInt64) (idx : UInt64) : Outcome String := do
  match ← runFuel kayo_escape_canon_str_loop_step fuel (.call_escape_canon_str_loop s start idx) with
  | .ret_escape_canon_str_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : Outcome String := __kayo_fn_escape_canon_str_loop_fuel defaultFuel s start idx
def __kayo_fn_join_strs (xs : (List String)) (sep : String) : KayoRes String :=
  (match xs with | [] => (pure "") | [x] => (pure x) | (x :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_join_strs rest sep)); pure (KayoConcat.kConcat (KayoConcat.kConcat x sep) __k_b_0)))
inductive kayo_format_bytes_decIn where
  | call_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String))
inductive kayo_format_bytes_decOut where
  | ret_format_bytes_dec : String → kayo_format_bytes_decOut
def __kayo_body_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty String :=
  (if (decide (idx >= len)) then (KayoLift.kLift (__kayo_fn_join_strs acc ", ")) else (do let __k_lv_3 ← (do let __k_b_0 ← (pure bs); let __k_i_1 ← (pure idx); let __k_d_2 ← (pure (0 : UInt8)); pure (KayoBytes.getOr __k_b_0 __k_i_1 __k_d_2)); (let b := __k_lv_3; (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_8 ← (do let __k_l_5 ← (pure acc); let __k_e_6 ← (do let __k_w0_7 ← (pure b); pure (toString (__k_w0_7 : UInt8))); pure (__k_l_5 ++ [__k_e_6])); (do let __ans ← KayoBody.request (.call_format_bytes_dec bs __k_arg_4 len __k_arg_8); match __ans with | .ret_format_bytes_dec v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))))
def kayo_format_bytes_dec_body : kayo_format_bytes_decIn → KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty kayo_format_bytes_decOut
  | .call_format_bytes_dec bs idx len acc => do let v ← __kayo_body_format_bytes_dec bs idx len acc; pure (.ret_format_bytes_dec v)
def kayo_format_bytes_dec_step (r : kayo_format_bytes_decIn → Outcome kayo_format_bytes_decOut) (s : kayo_format_bytes_decIn) := (kayo_format_bytes_dec_body s).run r
theorem kayo_format_bytes_dec_fuel_mono : FuelMono (runFuel kayo_format_bytes_dec_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_bytes_dec_body)
def __kayo_fn_format_bytes_dec_fuel (fuel : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := do
  match ← runFuel kayo_format_bytes_dec_step fuel (.call_format_bytes_dec bs idx len acc) with
  | .ret_format_bytes_dec v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := __kayo_fn_format_bytes_dec_fuel defaultFuel bs idx len acc
def __kayo_fn_hex_digit_lower (d : Int) : String :=
  (match d with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | 10 => "a" | 11 => "b" | 12 => "c" | 13 => "d" | 14 => "e" | _ => "f")
inductive kayo_hex_fixed_lowerIn where
  | call_hex_fixed_lower (n : Int) (digits : Int)
inductive kayo_hex_fixed_lowerOut where
  | ret_hex_fixed_lower : String → kayo_hex_fixed_lowerOut
def __kayo_body_hex_fixed_lower (n : Int) (digits : Int) : KayoBody kayo_hex_fixed_lowerIn kayo_hex_fixed_lowerOut Empty String :=
  (if (decide (digits <= (0 : Int))) then (pure "") else (do let __k_a_2 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (16 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub digits (1 : Int))); (do let __ans ← KayoBody.request (.call_hex_fixed_lower __k_arg_0 __k_arg_1); match __ans with | .ret_hex_fixed_lower v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_b_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kRem n (16 : Int))); pure (__kayo_fn_hex_digit_lower __k_arg_3)); pure (KayoConcat.kConcat __k_a_2 __k_b_4)))
def kayo_hex_fixed_lower_body : kayo_hex_fixed_lowerIn → KayoBody kayo_hex_fixed_lowerIn kayo_hex_fixed_lowerOut Empty kayo_hex_fixed_lowerOut
  | .call_hex_fixed_lower n digits => do let v ← __kayo_body_hex_fixed_lower n digits; pure (.ret_hex_fixed_lower v)
def kayo_hex_fixed_lower_step (r : kayo_hex_fixed_lowerIn → Outcome kayo_hex_fixed_lowerOut) (s : kayo_hex_fixed_lowerIn) := (kayo_hex_fixed_lower_body s).run r
theorem kayo_hex_fixed_lower_fuel_mono : FuelMono (runFuel kayo_hex_fixed_lower_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_fixed_lower_body)
def __kayo_fn_hex_fixed_lower_fuel (fuel : Nat) (n : Int) (digits : Int) : Outcome String := do
  match ← runFuel kayo_hex_fixed_lower_step fuel (.call_hex_fixed_lower n digits) with
  | .ret_hex_fixed_lower v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_hex_fixed_lower (n : Int) (digits : Int) : Outcome String := __kayo_fn_hex_fixed_lower_fuel defaultFuel n digits
inductive kayo_byte_key_beforeIn where
  | call_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64)
inductive kayo_byte_key_beforeOut where
  | ret_byte_key_before : Bool → kayo_byte_key_beforeOut
def __kayo_body_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty Bool :=
  (do let __k_scrut_6 ← (do let __k_t1_2 ← (do let __k_b_0 ← (pure a); let __k_i_1 ← (pure i); pure (KayoBytes.get __k_b_0 __k_i_1)); let __k_t2_5 ← (do let __k_b_3 ← (pure b); let __k_i_4 ← (pure i); pure (KayoBytes.get __k_b_3 __k_i_4)); pure (__k_t1_2, __k_t2_5)); (match __k_scrut_6 with | ((Option.some x), (Option.some y)) => (if (x == y) then (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (do let __ans ← KayoBody.request (.call_byte_key_before a b __k_arg_7); match __ans with | .ret_byte_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else (pure (decide (x < y)))) | _ => (do let __k_cmp_9 ← (do let __k_b_8 ← (pure a); pure (KayoBytes.len __k_b_8)); let __k_cmp_11 ← (do let __k_b_10 ← (pure b); pure (KayoBytes.len __k_b_10)); pure (decide (__k_cmp_9 < __k_cmp_11)))))
def kayo_byte_key_before_body : kayo_byte_key_beforeIn → KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty kayo_byte_key_beforeOut
  | .call_byte_key_before a b i => do let v ← __kayo_body_byte_key_before a b i; pure (.ret_byte_key_before v)
def kayo_byte_key_before_step (r : kayo_byte_key_beforeIn → Outcome kayo_byte_key_beforeOut) (s : kayo_byte_key_beforeIn) := (kayo_byte_key_before_body s).run r
theorem kayo_byte_key_before_fuel_mono : FuelMono (runFuel kayo_byte_key_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_byte_key_before_body)
def __kayo_fn_byte_key_before_fuel (fuel : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := do
  match ← runFuel kayo_byte_key_before_step fuel (.call_byte_key_before a b i) with
  | .ret_byte_key_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := __kayo_fn_byte_key_before_fuel defaultFuel a b i
inductive kayo_keys_beforeIn where
  | call_keys_before (xs : (List KVal)) (ys : (List KVal))
  | call_key_before (a : KVal) (b : KVal)
inductive kayo_keys_beforeOut where
  | ret_keys_before : Bool → kayo_keys_beforeOut
  | ret_key_before : Bool → kayo_keys_beforeOut
def __kayo_body_keys_before (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty Bool :=
  (do let __k_scrut_0 ← (pure (xs, ys)); (match __k_scrut_0 with | ((x :: rest), (y :: tail)) => (if (x == y) then ((do let __ans ← KayoBody.request (.call_keys_before rest tail); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | _ => (do let __k_cmp_2 ← (do let __k_l_1 ← (pure xs); pure (UInt64.ofNat __k_l_1.length)); let __k_cmp_4 ← (do let __k_l_3 ← (pure ys); pure (UInt64.ofNat __k_l_3.length)); pure (decide (__k_cmp_2 < __k_cmp_4)))))
def __kayo_body_key_before (a : KVal) (b : KVal) : KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty Bool :=
  (do let __k_scrut_0 ← (pure (a, b)); (match __k_scrut_0 with | ((KVal.Int _ x), (KVal.Int _ y)) => (pure (decide (x < y))) | ((KVal.U256Val x), (KVal.U256Val y)) => (pure (decide (x < y))) | ((KVal.F32Val x), (KVal.F32Val y)) => (pure (decide (x < y))) | ((KVal.F64Val x), (KVal.F64Val y)) => (pure (decide (x < y))) | ((KVal.Bytes x), (KVal.Bytes y)) => (KayoBody.lift (__kayo_fn_byte_key_before x y (0 : UInt64))) | ((KVal.SomeVal _), (KVal.NoneVal )) | ((KVal.OkVal _), (KVal.ErrVal _)) => (pure true) | ((KVal.SomeVal x), (KVal.SomeVal y)) | ((KVal.OkVal x), (KVal.OkVal y)) | ((KVal.ErrVal x), (KVal.ErrVal y)) => ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | ((KVal.Tuple x u), (KVal.Tuple y v)) => (if (x == y) then ((do let __ans ← KayoBody.request (.call_key_before u v); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) else ((do let __ans ← KayoBody.request (.call_key_before x y); match __ans with | .ret_key_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | ((KVal.List xs), (KVal.List ys)) | ((KVal.NTuple xs), (KVal.NTuple ys)) => ((do let __ans ← KayoBody.request (.call_keys_before xs ys); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | ((KVal.Struct _ xs), (KVal.Struct _ ys)) => (do let __k_arg_7 ← (do let __k_fl_1 ← (do let __k_m_3 ← (pure xs); pure __k_m_3.entries); let __k_fi_2 ← (pure ([] : List KVal)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_l_5 ← (pure __fold_acc_0); let __k_e_6 ← (pure (p).snd); pure (__k_l_5 ++ [__k_e_6])))) __k_fi_2); let __k_arg_14 ← (do let __k_fl_8 ← (do let __k_m_10 ← (pure ys); pure __k_m_10.entries); let __k_fi_9 ← (pure ([] : List KVal)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let p := __fold_el_3; (do let __k_l_12 ← (pure __fold_acc_2); let __k_e_13 ← (pure (p).snd); pure (__k_l_12 ++ [__k_e_13])))) __k_fi_9); (do let __ans ← KayoBody.request (.call_keys_before __k_arg_7 __k_arg_14); match __ans with | .ret_keys_before v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure false)))
def kayo_keys_before_body : kayo_keys_beforeIn → KayoBody kayo_keys_beforeIn kayo_keys_beforeOut Empty kayo_keys_beforeOut
  | .call_keys_before xs ys => do let v ← __kayo_body_keys_before xs ys; pure (.ret_keys_before v)
  | .call_key_before a b => do let v ← __kayo_body_key_before a b; pure (.ret_key_before v)
def kayo_keys_before_step (r : kayo_keys_beforeIn → Outcome kayo_keys_beforeOut) (s : kayo_keys_beforeIn) := (kayo_keys_before_body s).run r
theorem kayo_keys_before_fuel_mono : FuelMono (runFuel kayo_keys_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_keys_before_body)
def __kayo_fn_keys_before_fuel (fuel : Nat) (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := do
  match ← runFuel kayo_keys_before_step fuel (.call_keys_before xs ys) with
  | .ret_keys_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_keys_before (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := __kayo_fn_keys_before_fuel defaultFuel xs ys
def __kayo_fn_key_before_fuel (fuel : Nat) (a : KVal) (b : KVal) : Outcome Bool := do
  match ← runFuel kayo_keys_before_step fuel (.call_key_before a b) with
  | .ret_key_before v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_key_before (a : KVal) (b : KVal) : Outcome Bool := __kayo_fn_key_before_fuel defaultFuel a b
def __kayo_fn_insert_entry {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] (pair : (KVal × V)) (entries : (List (KVal × V))) : Outcome (List (KVal × V)) :=
  ((match entries with | [] => (pure [pair]) | (head :: rest) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_key_before (pair).fst (head).fst)); if __k_if_0 then (do let __k_a_1 ← (pure [pair]); let __k_b_2 ← (pure entries); pure (__k_a_1 ++ __k_b_2)) else (do let __k_a_3 ← (pure [head]); let __k_b_4 ← (KayoBody.lift (__kayo_fn_insert_entry pair rest)); pure (__k_a_3 ++ __k_b_4)))) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
def __kayo_fn_ordered_entries {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] (m : (KayoMap KVal V)) : Outcome (List (KVal × V)) :=
  ((do let __k_fl_0 ← (do let __k_m_2 ← (pure m); pure __k_m_2.entries); let __k_fi_1 ← (pure ([] : List (KVal × V))); __k_fl_0.foldlM (fun acc pair => (KayoBody.lift (__kayo_fn_insert_entry pair acc))) __k_fi_1) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
inductive kayo_format_val_listIn where
  | call_format_val_list (xs : (List KVal))
  | call_format_set_entries (entries : (List (KVal × Bool)))
  | call_format_struct_fields (entries : (List (String × KVal)))
  | call_format_pool_item (v : KVal)
  | call_format_pool_entries (entries : (List (Int × KVal)))
  | call_format_ntuple (xs : (List KVal))
  | call_format_map_entries (entries : (List (KVal × KVal)))
  | call_format_val (v : KVal)
inductive kayo_format_val_listOut where
  | ret_format_val_list : String → kayo_format_val_listOut
  | ret_format_set_entries : String → kayo_format_val_listOut
  | ret_format_struct_fields : String → kayo_format_val_listOut
  | ret_format_pool_item : String → kayo_format_val_listOut
  | ret_format_pool_entries : String → kayo_format_val_listOut
  | ret_format_ntuple : String → kayo_format_val_listOut
  | ret_format_map_entries : String → kayo_format_val_listOut
  | ret_format_val : String → kayo_format_val_listOut
def __kayo_body_format_val_list (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_5 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_l_3 ← (pure __fold_acc_0); let __k_e_4 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__k_l_3 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_5 ", "))
def __kayo_body_format_set_entries (entries : (List (KVal × Bool))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_5 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_l_3 ← (pure __fold_acc_0); let __k_e_4 ← (match p with | (k, _) => ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))); pure (__k_l_3 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_5 ", "))
def __kayo_body_format_struct_fields (entries : (List (String × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_6 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_l_3 ← (pure __fold_acc_0); let __k_e_4 ← (match p with | (k, v) => (do let __k_b_5 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat k ": ") __k_b_5))); pure (__k_l_3 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_6 ", "))
def __kayo_body_format_pool_item (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.List steps) => (do let __k_scrut_1 ← (do let __k_l_0 ← (pure steps); pure __k_l_0.reverse); (match __k_scrut_1 with | ((KVal.Step mname tps st _) :: _) => (match st with | (KVal.Unit ) => (do let __k_a_5 ← (do let __k_b_4 ← (do let __k_arg_3 ← (do let __k_m_2 ← (pure tps); pure __k_m_2.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_3); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" mname) "__Inst{") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 "})")) | (KVal.Ctor en vn _) => (do let __k_lv_9 ← (do let __k_m_6 ← (pure tps); let __k_k_7 ← (pure "__state"); let __k_v_8 ← (pure (KVal.Ctor (KayoConcat.kConcat en "__State") vn ([] : List KVal))); pure (KayoMap.insert __k_m_6 __k_k_7 __k_v_8)); (let with_st := __k_lv_9; (do let __k_a_13 ← (do let __k_b_12 ← (do let __k_arg_11 ← (do let __k_m_10 ← (pure with_st); pure __k_m_10.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_11); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" mname) "__Inst{") __k_b_12)); pure (KayoConcat.kConcat __k_a_13 "})")))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))
def __kayo_body_format_pool_entries (entries : (List (Int × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_10 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_l_3 ← (pure __fold_acc_0); let __k_e_4 ← (match p with | (k, v) => (do let __k_a_8 ← (do let __k_a_7 ← (do let __k_b_6 ← (do let __k_iv_5 ← (pure k); pure (toString (__k_iv_5 : Int))); pure (KayoConcat.kConcat "int(" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 ") => ")); let __k_b_9 ← ((do let __ans ← KayoBody.request (.call_format_pool_item v); match __ans with | .ret_format_pool_item v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_8 __k_b_9))); pure (__k_l_3 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_10 ", "))
def __kayo_body_format_ntuple (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match xs with | [] => (pure "unit") | [x] => ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (x :: rest) => (do let __k_a_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_b_0 ← ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "tuple(" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ", ")); let __k_b_3 ← ((do let __ans ← KayoBody.request (.call_format_ntuple rest); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")))
def __kayo_body_format_map_entries (entries : (List (KVal × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_8 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_l_3 ← (pure __fold_acc_0); let __k_e_4 ← (match p with | (k, v) => (do let __k_a_6 ← (do let __k_a_5 ← ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_5 " => ")); let __k_b_7 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_6 __k_b_7))); pure (__k_l_3 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_8 ", "))
def __kayo_body_format_val (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.Unit ) => (pure "unit") | (KVal.Bool b) => (if b then (pure "bool(true)") else (pure "bool(false)")) | (KVal.Int _ n) => (do let __k_a_2 ← (do let __k_b_1 ← (do let __k_iv_0 ← (pure n); pure (toString (__k_iv_0 : Int))); pure (KayoConcat.kConcat "int(" __k_b_1)); pure (KayoConcat.kConcat __k_a_2 ")")) | (KVal.U256Val u) => (do let __k_a_5 ← (do let __k_b_4 ← (do let __k_w0_3 ← (pure u); pure (KayoU256.toStr __k_w0_3)); pure (KayoConcat.kConcat "int(" __k_b_4)); pure (KayoConcat.kConcat __k_a_5 ")")) | (KVal.F32Val f) => (do let __k_a_10 ← (do let __k_b_9 ← (do let __k_arg_8 ← (do let __k_w0_6 ← (do let __k_f0_7 ← (pure f); pure (KayoF32.toBits __k_f0_7)); pure (Int.ofNat __k_w0_6.toNat)); KayoBody.lift (__kayo_fn_hex_fixed_lower __k_arg_8 (8 : Int))); pure (KayoConcat.kConcat "f32(0x" __k_b_9)); pure (KayoConcat.kConcat __k_a_10 ")")) | (KVal.F64Val f) => (do let __k_a_15 ← (do let __k_b_14 ← (do let __k_arg_13 ← (do let __k_w0_11 ← (do let __k_f0_12 ← (pure f); pure (KayoF64.toBits __k_f0_12)); pure (Int.ofNat __k_w0_11.toNat)); KayoBody.lift (__kayo_fn_hex_fixed_lower __k_arg_13 (16 : Int))); pure (KayoConcat.kConcat "f64(0x" __k_b_14)); pure (KayoConcat.kConcat __k_a_15 ")")) | (KVal.Str s) => (do let __k_a_17 ← (do let __k_b_16 ← (KayoBody.lift (__kayo_fn_escape_canon_str_loop s (0 : UInt64) (0 : UInt64))); pure (KayoConcat.kConcat "str(\"" __k_b_16)); pure (KayoConcat.kConcat __k_a_17 "\")")) | (KVal.Bytes bs) => (do let __k_a_21 ← (do let __k_b_20 ← (do let __k_arg_19 ← (do let __k_b_18 ← (pure bs); pure (KayoBytes.len __k_b_18)); KayoBody.lift (__kayo_fn_format_bytes_dec bs (0 : UInt64) __k_arg_19 ([] : List String))); pure (KayoConcat.kConcat "bytes([" __k_b_20)); pure (KayoConcat.kConcat __k_a_21 "])")) | (KVal.NoneVal ) => (pure "none") | (KVal.SomeVal inner) => (do let __k_a_23 ← (do let __k_b_22 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "some(" __k_b_22)); pure (KayoConcat.kConcat __k_a_23 ")")) | (KVal.OkVal inner) => (do let __k_a_25 ← (do let __k_b_24 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "ok(" __k_b_24)); pure (KayoConcat.kConcat __k_a_25 ")")) | (KVal.ErrVal inner) => (do let __k_a_27 ← (do let __k_b_26 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "err(" __k_b_26)); pure (KayoConcat.kConcat __k_a_27 ")")) | (KVal.Tuple a b) => (do let __k_a_32 ← (do let __k_a_30 ← (do let __k_a_29 ← (do let __k_b_28 ← ((do let __ans ← KayoBody.request (.call_format_val a); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "tuple(" __k_b_28)); pure (KayoConcat.kConcat __k_a_29 ", ")); let __k_b_31 ← ((do let __ans ← KayoBody.request (.call_format_val b); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_30 __k_b_31)); pure (KayoConcat.kConcat __k_a_32 ")")) | (KVal.NTuple xs) => ((do let __ans ← KayoBody.request (.call_format_ntuple xs); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KVal.List xs) => (do let __k_a_34 ← (do let __k_b_33 ← ((do let __ans ← KayoBody.request (.call_format_val_list xs); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "list([" __k_b_33)); pure (KayoConcat.kConcat __k_a_34 "])")) | (KVal.Map m) => (do let __k_a_37 ← (do let __k_b_36 ← (do let __k_arg_35 ← (KayoBody.lift (__kayo_fn_ordered_entries m)); (do let __ans ← KayoBody.request (.call_format_map_entries __k_arg_35); match __ans with | .ret_format_map_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "map({" __k_b_36)); pure (KayoConcat.kConcat __k_a_37 "})")) | (KVal.Set s) => (do let __k_a_40 ← (do let __k_b_39 ← (do let __k_arg_38 ← (KayoBody.lift (__kayo_fn_ordered_entries s)); (do let __ans ← KayoBody.request (.call_format_set_entries __k_arg_38); match __ans with | .ret_format_set_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat "set({" __k_b_39)); pure (KayoConcat.kConcat __k_a_40 "})")) | (KVal.Struct name fs) => (do let __k_a_44 ← (do let __k_b_43 ← (do let __k_arg_42 ← (do let __k_m_41 ← (pure fs); pure __k_m_41.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_42); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" name) "{") __k_b_43)); pure (KayoConcat.kConcat __k_a_44 "})")) | (KVal.Ctor en vn args) => (do let __k_if_47 ← (do let __k_cmp_46 ← (do let __k_l_45 ← (pure args); pure (UInt64.ofNat __k_l_45.length)); pure (__k_cmp_46 == (0 : UInt64))); if __k_if_47 then (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor(" en) "::") vn) ")")) else (do let __k_a_49 ← (do let __k_b_48 ← ((do let __ans ← KayoBody.request (.call_format_val_list args); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor(" en) "::") vn) "(") __k_b_48)); pure (KayoConcat.kConcat __k_a_49 "))"))) | (KVal.CtorStruct en vn fs) => (do let __k_a_53 ← (do let __k_b_52 ← (do let __k_arg_51 ← (do let __k_m_50 ← (pure fs); pure __k_m_50.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_51); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor_struct(" en) "::") vn) "{") __k_b_52)); pure (KayoConcat.kConcat __k_a_53 "})")) | (KVal.Step m tps st ev) => (do let __k_a_63 ← (do let __k_a_61 ← (do let __k_a_60 ← (do let __k_a_56 ← (do let __k_a_55 ← (do let __k_b_54 ← ((do let __ans ← KayoBody.request (.call_format_val st); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "step(" m) ", state=") __k_b_54)); pure (KayoConcat.kConcat __k_a_55 ", tapes={")); let __k_b_59 ← (do let __k_arg_58 ← (do let __k_m_57 ← (pure tps); pure __k_m_57.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_58); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_56 __k_b_59)); pure (KayoConcat.kConcat __k_a_60 "}, event=")); let __k_b_62 ← ((do let __ans ← KayoBody.request (.call_format_val ev); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_a_61 __k_b_62)); pure (KayoConcat.kConcat __k_a_63 ")")) | (KVal.Pool m next_id items) => (do let __k_a_71 ← (do let __k_a_68 ← (do let __k_a_67 ← (do let __k_b_66 ← (do let __k_arg_65 ← (do let __k_m_64 ← (pure items); pure __k_m_64.entries); (do let __ans ← KayoBody.request (.call_format_pool_entries __k_arg_65); match __ans with | .ret_format_pool_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(Pool__" m) "{items: map({") __k_b_66)); pure (KayoConcat.kConcat __k_a_67 "}), next_id: int(")); let __k_b_70 ← (do let __k_iv_69 ← (pure next_id); pure (toString (__k_iv_69 : Int))); pure (KayoConcat.kConcat __k_a_68 __k_b_70)); pure (KayoConcat.kConcat __k_a_71 ")})")) | (KVal.Closure _ _ _) => (pure "closure"))
def kayo_format_val_list_body : kayo_format_val_listIn → KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty kayo_format_val_listOut
  | .call_format_val_list xs => do let v ← __kayo_body_format_val_list xs; pure (.ret_format_val_list v)
  | .call_format_set_entries entries => do let v ← __kayo_body_format_set_entries entries; pure (.ret_format_set_entries v)
  | .call_format_struct_fields entries => do let v ← __kayo_body_format_struct_fields entries; pure (.ret_format_struct_fields v)
  | .call_format_pool_item v => do let v ← __kayo_body_format_pool_item v; pure (.ret_format_pool_item v)
  | .call_format_pool_entries entries => do let v ← __kayo_body_format_pool_entries entries; pure (.ret_format_pool_entries v)
  | .call_format_ntuple xs => do let v ← __kayo_body_format_ntuple xs; pure (.ret_format_ntuple v)
  | .call_format_map_entries entries => do let v ← __kayo_body_format_map_entries entries; pure (.ret_format_map_entries v)
  | .call_format_val v => do let v ← __kayo_body_format_val v; pure (.ret_format_val v)
def kayo_format_val_list_step (r : kayo_format_val_listIn → Outcome kayo_format_val_listOut) (s : kayo_format_val_listIn) := (kayo_format_val_list_body s).run r
theorem kayo_format_val_list_fuel_mono : FuelMono (runFuel kayo_format_val_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_val_list_body)
def __kayo_fn_format_val_list_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val_list xs) with
  | .ret_format_val_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val_list (xs : (List KVal)) : Outcome String := __kayo_fn_format_val_list_fuel defaultFuel xs
def __kayo_fn_format_set_entries_fuel (fuel : Nat) (entries : (List (KVal × Bool))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_set_entries entries) with
  | .ret_format_set_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_set_entries (entries : (List (KVal × Bool))) : Outcome String := __kayo_fn_format_set_entries_fuel defaultFuel entries
def __kayo_fn_format_struct_fields_fuel (fuel : Nat) (entries : (List (String × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_struct_fields entries) with
  | .ret_format_struct_fields v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_struct_fields (entries : (List (String × KVal))) : Outcome String := __kayo_fn_format_struct_fields_fuel defaultFuel entries
def __kayo_fn_format_pool_item_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_item v) with
  | .ret_format_pool_item v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_item (v : KVal) : Outcome String := __kayo_fn_format_pool_item_fuel defaultFuel v
def __kayo_fn_format_pool_entries_fuel (fuel : Nat) (entries : (List (Int × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_entries entries) with
  | .ret_format_pool_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_entries (entries : (List (Int × KVal))) : Outcome String := __kayo_fn_format_pool_entries_fuel defaultFuel entries
def __kayo_fn_format_ntuple_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_ntuple xs) with
  | .ret_format_ntuple v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_ntuple (xs : (List KVal)) : Outcome String := __kayo_fn_format_ntuple_fuel defaultFuel xs
def __kayo_fn_format_map_entries_fuel (fuel : Nat) (entries : (List (KVal × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_map_entries entries) with
  | .ret_format_map_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_map_entries (entries : (List (KVal × KVal))) : Outcome String := __kayo_fn_format_map_entries_fuel defaultFuel entries
def __kayo_fn_format_val_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val v) with
  | .ret_format_val v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val (v : KVal) : Outcome String := __kayo_fn_format_val_fuel defaultFuel v
def __kayo_fn_join_hint (a : WidthHint) (b : WidthHint) : WidthHint :=
  Id.run ((do let __k_scrut_0 ← (pure (a, b)); (match __k_scrut_0 with | ((WidthHint.Required _), _) => (pure a) | (_, (WidthHint.Required _)) => (pure b) | ((WidthHint.Binding ), (WidthHint.Fixed t)) | ((WidthHint.Fixed t), (WidthHint.Binding )) => (pure (WidthHint.Required t)) | ((WidthHint.Unknown ), _) => (pure b) | _ => (pure a))) : Id WidthHint)
def __kayo_fn_only_constraint (h : WidthHint) : WidthHint :=
  (match h with | (WidthHint.Required _) => h | _ => (WidthHint.Unknown ))
inductive kayo_resolve_returnIn where
  | call_resolve_return (b : KBlock) (ty : KType)
  | call_resolve_list_literals (xs : KListElemList) (t : KType)
  | call_fixed_literals (e : KExpr) (t : KType)
  | call_resolve_literals (e : KExpr) (expected : (Option KType))
inductive kayo_resolve_returnOut where
  | ret_resolve_return : KBlock → kayo_resolve_returnOut
  | ret_resolve_list_literals : KListElemList → kayo_resolve_returnOut
  | ret_fixed_literals : KExpr → kayo_resolve_returnOut
  | ret_resolve_literals : KExpr → kayo_resolve_returnOut
def __kayo_body_resolve_return (b : KBlock) (ty : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KBlock :=
  (match b with | (KBlock.Tail e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_resolve_literals e (Option.some ty)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.Tail __k_ca_0)) | (KBlock.StmtSeq (KStmt.Let (KPat.Var n) Option.none value) (KBlock.Tail (KExpr.Var result))) => (if (n == result) then (pure (KBlock.StmtSeq (KStmt.Let (KPat.Var n) (Option.some ty) value) (KBlock.Tail (KExpr.Var result)))) else (pure b)) | (KBlock.StmtSeq stmt rest) => (do let __k_ca_1 ← ((do let __ans ← KayoBody.request (.call_resolve_return rest ty); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.StmtSeq stmt __k_ca_1)) | (KBlock.ExprSeq e rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_resolve_return rest ty); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KBlock.ExprSeq e __k_ca_2)) | (KBlock.Empty ) => (pure b))
def __kayo_body_resolve_list_literals (xs : KListElemList) (t : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KListElemList :=
  (match xs with | (KListElemList.Single (KListElem.Expr x)) => (do let __k_ca_1 ← (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_resolve_literals x (Option.some t)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElem.Expr __k_ca_0)); pure (KListElemList.Single __k_ca_1)) | (KListElemList.Cons x rest) => (do let __k_lv_3 ← (match x with | (KListElem.Expr e) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_resolve_literals e (Option.some t)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElem.Expr __k_ca_2)) | (KListElem.Spread _) => (pure x)); (let head := __k_lv_3; (do let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_resolve_list_literals rest t); match __ans with | .ret_resolve_list_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListElemList.Cons head __k_ca_4)))) | _ => (pure xs))
def __kayo_body_fixed_literals (e : KExpr) (t : KType) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KExpr :=
  (match e with | (KExpr.If _ _ _) | (KExpr.Block _) => ((do let __ans ← KayoBody.request (.call_resolve_literals e (Option.some t)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.IntLit n) => (pure (KExpr.FixedLit t n)) | (KExpr.HexLit h) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (KExpr.FixedLit t __k_ca_0)) | (KExpr.Neg (KExpr.IntLit n)) => (do let __k_ca_1 ← (KayoLift.kLift (KayoInt.kNeg n)); pure (KExpr.FixedLit t __k_ca_1)) | (KExpr.Neg (KExpr.HexLit h)) => (do let __k_ca_3 ← (do let __k_ng_2 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (KayoInt.kNeg __k_ng_2)); pure (KExpr.FixedLit t __k_ca_3)) | (KExpr.Add a b) => (do let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_5 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Add __k_ca_4 __k_ca_5)) | (KExpr.Sub a b) => (do let __k_ca_6 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_7 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Sub __k_ca_6 __k_ca_7)) | (KExpr.Mul a b) => (do let __k_ca_8 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_9 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Mul __k_ca_8 __k_ca_9)) | (KExpr.Div a b) => (do let __k_ca_10 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_11 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Div __k_ca_10 __k_ca_11)) | (KExpr.Rem a b) => (do let __k_ca_12 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_13 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Rem __k_ca_12 __k_ca_13)) | (KExpr.BitAnd a b) => (do let __k_ca_14 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_15 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitAnd __k_ca_14 __k_ca_15)) | (KExpr.BitOr a b) => (do let __k_ca_16 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_17 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitOr __k_ca_16 __k_ca_17)) | (KExpr.BitXor a b) => (do let __k_ca_18 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_19 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.BitXor __k_ca_18 __k_ca_19)) | (KExpr.Shl a b) => (do let __k_ca_20 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_21 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Shl __k_ca_20 __k_ca_21)) | (KExpr.Shr a b) => (do let __k_ca_22 ← ((do let __ans ← KayoBody.request (.call_fixed_literals a t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_23 ← ((do let __ans ← KayoBody.request (.call_fixed_literals b t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Shr __k_ca_22 __k_ca_23)) | _ => (pure e))
def __kayo_body_resolve_literals (e : KExpr) (expected : (Option KType)) : KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty KExpr :=
  (match expected with | Option.none => (pure e) | (Option.some t) => (match e with | (KExpr.Block b) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_resolve_return b t); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.Block __k_ca_0)) | (KExpr.If c yes no) => (do let __k_ca_1 ← ((do let __ans ← KayoBody.request (.call_resolve_return yes t); match __ans with | .ret_resolve_return v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_3 ← (match no with | (Option.some other) => (do let __k_arg_2 ← ((do let __ans ← KayoBody.request (.call_resolve_literals other expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (Option.some __k_arg_2)) | Option.none => (pure Option.none)); pure (KExpr.If c __k_ca_1 __k_ca_3)) | _ => (do let __k_scrut_4 ← (pure (t, e)); (match __k_scrut_4 with | ((KType.Generic "Map" (KTypeList.Cons kt (KTypeList.Single vt))), (KExpr.QualCall "Map" "insert" (KExprList.Cons m (KExprList.Cons k (KExprList.Single v))))) => (do let __k_ca_10 ← (do let __k_ca_5 ← ((do let __ans ← KayoBody.request (.call_resolve_literals m expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_9 ← (do let __k_ca_6 ← ((do let __ans ← KayoBody.request (.call_resolve_literals k (Option.some kt)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_8 ← (do let __k_ca_7 ← ((do let __ans ← KayoBody.request (.call_resolve_literals v (Option.some vt)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExprList.Single __k_ca_7)); pure (KExprList.Cons __k_ca_6 __k_ca_8)); pure (KExprList.Cons __k_ca_5 __k_ca_9)); pure (KExpr.QualCall "Map" "insert" __k_ca_10)) | ((KType.Generic "Set" (KTypeList.Single et)), (KExpr.QualCall "Set" "insert" (KExprList.Cons s (KExprList.Single x)))) => (do let __k_ca_14 ← (do let __k_ca_11 ← ((do let __ans ← KayoBody.request (.call_resolve_literals s expected); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_13 ← (do let __k_ca_12 ← ((do let __ans ← KayoBody.request (.call_resolve_literals x (Option.some et)); match __ans with | .ret_resolve_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExprList.Single __k_ca_12)); pure (KExprList.Cons __k_ca_11 __k_ca_13)); pure (KExpr.QualCall "Set" "insert" __k_ca_14)) | ((KType.Generic "List" (KTypeList.Single et)), (KExpr.List xs)) => (do let __k_ca_15 ← ((do let __ans ← KayoBody.request (.call_resolve_list_literals xs et); match __ans with | .ret_resolve_list_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KExpr.List __k_ca_15)) | _ => (match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => ((do let __ans ← KayoBody.request (.call_fixed_literals e t); match __ans with | .ret_fixed_literals v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure e))))))
def kayo_resolve_return_body : kayo_resolve_returnIn → KayoBody kayo_resolve_returnIn kayo_resolve_returnOut Empty kayo_resolve_returnOut
  | .call_resolve_return b ty => do let v ← __kayo_body_resolve_return b ty; pure (.ret_resolve_return v)
  | .call_resolve_list_literals xs t => do let v ← __kayo_body_resolve_list_literals xs t; pure (.ret_resolve_list_literals v)
  | .call_fixed_literals e t => do let v ← __kayo_body_fixed_literals e t; pure (.ret_fixed_literals v)
  | .call_resolve_literals e expected => do let v ← __kayo_body_resolve_literals e expected; pure (.ret_resolve_literals v)
def kayo_resolve_return_step (r : kayo_resolve_returnIn → Outcome kayo_resolve_returnOut) (s : kayo_resolve_returnIn) := (kayo_resolve_return_body s).run r
theorem kayo_resolve_return_fuel_mono : FuelMono (runFuel kayo_resolve_return_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_return_body)
def __kayo_fn_resolve_return_fuel (fuel : Nat) (b : KBlock) (ty : KType) : Outcome KBlock := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_return b ty) with
  | .ret_resolve_return v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_return (b : KBlock) (ty : KType) : Outcome KBlock := __kayo_fn_resolve_return_fuel defaultFuel b ty
def __kayo_fn_resolve_list_literals_fuel (fuel : Nat) (xs : KListElemList) (t : KType) : Outcome KListElemList := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_list_literals xs t) with
  | .ret_resolve_list_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_list_literals (xs : KListElemList) (t : KType) : Outcome KListElemList := __kayo_fn_resolve_list_literals_fuel defaultFuel xs t
def __kayo_fn_fixed_literals_fuel (fuel : Nat) (e : KExpr) (t : KType) : Outcome KExpr := do
  match ← runFuel kayo_resolve_return_step fuel (.call_fixed_literals e t) with
  | .ret_fixed_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_fixed_literals (e : KExpr) (t : KType) : Outcome KExpr := __kayo_fn_fixed_literals_fuel defaultFuel e t
def __kayo_fn_resolve_literals_fuel (fuel : Nat) (e : KExpr) (expected : (Option KType)) : Outcome KExpr := do
  match ← runFuel kayo_resolve_return_step fuel (.call_resolve_literals e expected) with
  | .ret_resolve_literals v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_resolve_literals (e : KExpr) (expected : (Option KType)) : Outcome KExpr := __kayo_fn_resolve_literals_fuel defaultFuel e expected
def __kayo_fn_value_hint (v : KVal) : WidthHint :=
  (match v with | (KVal.Int (KWidth.U8 ) _) => (WidthHint.Fixed (KType.U8 )) | (KVal.Int (KWidth.U16 ) _) => (WidthHint.Fixed (KType.U16 )) | (KVal.Int (KWidth.U32 ) _) => (WidthHint.Fixed (KType.U32 )) | (KVal.Int (KWidth.U64 ) _) => (WidthHint.Fixed (KType.U64 )) | (KVal.Int (KWidth.I64 ) _) => (WidthHint.Fixed (KType.I64 )) | (KVal.U256Val _) => (WidthHint.Fixed (KType.U256 )) | _ => (WidthHint.Unknown ))
def __kayo_fn_fixed_hint (t : KType) : WidthHint :=
  Id.run ((match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => (pure (WidthHint.Fixed t)) | _ => (pure WidthHint.Unknown)) : Id WidthHint)
inductive kayo_width_hintIn where
  | call_width_hint (e : KExpr) (scope : (KayoMap String WidthHint))
inductive kayo_width_hintOut where
  | ret_width_hint : WidthHint → kayo_width_hintOut
def __kayo_body_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : KayoBody kayo_width_hintIn kayo_width_hintOut Empty WidthHint :=
  (match e with | (KExpr.Var x) => (do let __k_m_0 ← (pure scope); let __k_k_1 ← (pure x); let __k_d_2 ← (pure WidthHint.Unknown); pure (KayoMap.getOr __k_m_0 __k_k_1 __k_d_2)) | (KExpr.FixedLit t _) => (pure (__kayo_fn_fixed_hint t)) | (KExpr.Neg x) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Not x) => (do let __k_arg_3 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_3)) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.BitAnd a b) | (KExpr.BitOr a b) | (KExpr.BitXor a b) | (KExpr.Shl a b) | (KExpr.Shr a b) => (do let __k_arg_4 ← ((do let __ans ← KayoBody.request (.call_width_hint a scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_arg_5 ← ((do let __ans ← KayoBody.request (.call_width_hint b scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_4 __k_arg_5)) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (do let __k_arg_8 ← (do let __k_arg_6 ← ((do let __ans ← KayoBody.request (.call_width_hint a scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_arg_7 ← ((do let __ans ← KayoBody.request (.call_width_hint b scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_6 __k_arg_7)); pure (__kayo_fn_only_constraint __k_arg_8)) | (KExpr.If (KCondExpr.Wrap c) yes no) => (do let __k_lv_9 ← (match no with | (Option.some x) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | _ => (pure WidthHint.Unknown)); (let alt := __k_lv_9; (do let __k_arg_11 ← (do let __k_arg_10 ← ((do let __ans ← KayoBody.request (.call_width_hint c scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_10)); let __k_arg_13 ← (do let __k_arg_12 ← ((do let __ans ← KayoBody.request (.call_width_hint (KExpr.Block yes) scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_12 alt)); pure (__kayo_fn_join_hint __k_arg_11 __k_arg_13)))) | (KExpr.Block (KBlock.Tail x)) => ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Block (KBlock.StmtSeq (KStmt.Let p ty x) rest)) => ((do let __ans ← KayoBody.request (.call_width_hint (KExpr.Let p ty x (KExpr.Block rest)) scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KExpr.Block (KBlock.ExprSeq x rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Requires x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Expr x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Emit x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Discard x) rest)) => (do let __k_arg_15 ← (do let __k_arg_14 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_only_constraint __k_arg_14)); let __k_arg_16 ← ((do let __ans ← KayoBody.request (.call_width_hint (KExpr.Block rest) scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_15 __k_arg_16)) | (KExpr.Let p ty x body) => (do let __k_lv_17 ← ((do let __ans ← KayoBody.request (.call_width_hint x scope); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); (let h := __k_lv_17; (do let __k_lv_19 ← (match ty with | (Option.some t) => (do let __k_arg_18 ← (pure (__kayo_fn_fixed_hint t)); pure (__kayo_fn_join_hint h __k_arg_18)) | _ => (pure h)); (let bound := __k_lv_19; (do let __k_lv_23 ← (match p with | (KPat.Var n) => (do let __k_m_20 ← (pure scope); let __k_k_21 ← (pure n); let __k_v_22 ← (pure bound); pure (KayoMap.insert __k_m_20 __k_k_21 __k_v_22)) | _ => (pure scope)); (let inner := __k_lv_23; (do let __k_arg_24 ← (pure (__kayo_fn_only_constraint bound)); let __k_arg_25 ← ((do let __ans ← KayoBody.request (.call_width_hint body inner); match __ans with | .ret_width_hint v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__kayo_fn_join_hint __k_arg_24 __k_arg_25)))))))) | _ => (pure WidthHint.Unknown))
def kayo_width_hint_body : kayo_width_hintIn → KayoBody kayo_width_hintIn kayo_width_hintOut Empty kayo_width_hintOut
  | .call_width_hint e scope => do let v ← __kayo_body_width_hint e scope; pure (.ret_width_hint v)
def kayo_width_hint_step (r : kayo_width_hintIn → Outcome kayo_width_hintOut) (s : kayo_width_hintIn) := (kayo_width_hint_body s).run r
theorem kayo_width_hint_fuel_mono : FuelMono (runFuel kayo_width_hint_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_width_hint_body)
def __kayo_fn_width_hint_fuel (fuel : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := do
  match ← runFuel kayo_width_hint_step fuel (.call_width_hint e scope) with
  | .ret_width_hint v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := __kayo_fn_width_hint_fuel defaultFuel e scope
def __kayo_fn_resolve_binding (p : KPat) (ty : (Option KType)) (value : KExpr) (body : KExpr) (env : (KayoMap String KVal)) : Outcome KExpr :=
  ((do let __k_scrut_0 ← (pure (p, ty)); (match __k_scrut_0 with | ((KPat.Var n), Option.none) => (do let __k_lv_7 ← (do let __k_fl_1 ← (do let __k_m_3 ← (pure env); pure __k_m_3.entries); let __k_fi_2 ← (pure (KayoMap.empty : KayoMap String WidthHint)); __k_fl_1.foldlM (fun acc pair => (do let __k_m_4 ← (pure acc); let __k_k_5 ← (pure (pair).fst); let __k_v_6 ← (pure (__kayo_fn_value_hint (pair).snd)); pure (KayoMap.insert __k_m_4 __k_k_5 __k_v_6))) __k_fi_2); (let scope := __k_lv_7; (do let __k_lv_13 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (do let __k_m_8 ← (pure scope); let __k_k_9 ← (pure n); let __k_v_10 ← (pure WidthHint.Binding); pure (KayoMap.insert __k_m_8 __k_k_9 __k_v_10)); KayoBody.lift (__kayo_fn_width_hint body __k_arg_11)); pure (__kayo_fn_only_constraint __k_arg_12)); (let constraint := __k_lv_13; (do let __k_lv_16 ← (do let __k_scrut_15 ← (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_width_hint value scope)); pure (__kayo_fn_join_hint constraint __k_arg_14)); (match __k_scrut_15 with | (WidthHint.Required t) | (WidthHint.Fixed t) => (pure (Option.some t)) | _ => (pure Option.none))); (let expected := __k_lv_16; (KayoBody.lift (__kayo_fn_resolve_literals value expected)))))))) | _ => (KayoBody.lift (__kayo_fn_resolve_literals value ty)))) : KayoBody Unit Unit Empty KExpr).run (fun _ => .timeout)
def __kayo_fn_param_list_vec (xs : KParamList) : (List KParam) :=
  (match xs with | (KParamList.Nil ) => [] | (KParamList.Single x) => [x] | (KParamList.Cons x rest) => (x :: (__kayo_fn_param_list_vec rest)))
termination_by structural xs
def __kayo_fn_expr_list_vec (xs : KExprList) : (List KExpr) :=
  (match xs with | (KExprList.Nil ) => [] | (KExprList.Single x) => [x] | (KExprList.Cons x rest) => (x :: (__kayo_fn_expr_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_decl_list_vec (xs : KFieldDeclList) : (List KFieldDecl) :=
  (match xs with | (KFieldDeclList.Nil ) => [] | (KFieldDeclList.Single x) => [x] | (KFieldDeclList.Cons x rest) => (x :: (__kayo_fn_field_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_init_list_vec (xs : KFieldInitList) : (List KFieldInit) :=
  (match xs with | (KFieldInitList.Nil ) => [] | (KFieldInitList.Single x) => [x] | (KFieldInitList.Cons x rest) => (x :: (__kayo_fn_field_init_list_vec rest)))
termination_by structural xs
def __kayo_fn_handle_arm_list_vec (xs : KHandleArmList) : (List KHandleArm) :=
  (match xs with | (KHandleArmList.Nil ) => [] | (KHandleArmList.Single x) => [x] | (KHandleArmList.Cons x rest) => (x :: (__kayo_fn_handle_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_list_elem_list_vec (xs : KListElemList) : (List KListElem) :=
  (match xs with | (KListElemList.Nil ) => [] | (KListElemList.Single x) => [x] | (KListElemList.Cons x rest) => (x :: (__kayo_fn_list_elem_list_vec rest)))
termination_by structural xs
def __kayo_fn_match_arm_list_vec (xs : KMatchArmList) : (List KMatchArm) :=
  (match xs with | (KMatchArmList.Nil ) => [] | (KMatchArmList.Single x) => [x] | (KMatchArmList.Cons x rest) => (x :: (__kayo_fn_match_arm_list_vec rest)))
termination_by structural xs
inductive kayo_parse_float_lit_valIn where
  | call_parse_float_lit_val (text : String)
inductive kayo_parse_float_lit_valOut where
  | ret_parse_float_lit_val : KVal → kayo_parse_float_lit_valOut
def __kayo_body_parse_float_lit_val (text : String) : KayoBody kayo_parse_float_lit_valIn kayo_parse_float_lit_valOut Empty KVal :=
  (do let __k_if_2 ← (do let __k_sa_0 ← (pure text); let __k_sb_1 ← (pure "f32"); pure (kayoStrEndsWith __k_sa_0 __k_sb_1)); if __k_if_2 then (do let __k_ca_6 ← (do let __k_f0_3 ← (do let __k_w0_4 ← (do let __k_iv_5 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits text true)); pure (UInt64.ofInt __k_iv_5)); pure (UInt32.ofNat __k_w0_4.toNat)); pure (KayoF32.fromBits __k_f0_3)); pure (KVal.F32Val __k_ca_6)) else (do let __k_ca_9 ← (do let __k_f0_7 ← (do let __k_iv_8 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits text false)); pure (UInt64.ofInt __k_iv_8)); pure (KayoF64.fromBits __k_f0_7)); pure (KVal.F64Val __k_ca_9)))
def kayo_parse_float_lit_val_body : kayo_parse_float_lit_valIn → KayoBody kayo_parse_float_lit_valIn kayo_parse_float_lit_valOut Empty kayo_parse_float_lit_valOut
  | .call_parse_float_lit_val text => do let v ← __kayo_body_parse_float_lit_val text; pure (.ret_parse_float_lit_val v)
def kayo_parse_float_lit_val_step (r : kayo_parse_float_lit_valIn → Outcome kayo_parse_float_lit_valOut) (s : kayo_parse_float_lit_valIn) := (kayo_parse_float_lit_val_body s).run r
theorem kayo_parse_float_lit_val_fuel_mono : FuelMono (runFuel kayo_parse_float_lit_val_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_float_lit_val_body)
def __kayo_fn_parse_float_lit_val_fuel (fuel : Nat) (text : String) : Outcome KVal := do
  match ← runFuel kayo_parse_float_lit_val_step fuel (.call_parse_float_lit_val text) with
  | .ret_parse_float_lit_val v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_parse_float_lit_val (text : String) : Outcome KVal := __kayo_fn_parse_float_lit_val_fuel defaultFuel text
def __kayo_fn_mapping_arm_list_vec (xs : KMappingArmList) : (List KMappingArm) :=
  (match xs with | (KMappingArmList.Nil ) => [] | (KMappingArmList.Single x) => [x] | (KMappingArmList.Cons x rest) => (x :: (__kayo_fn_mapping_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_diff_list_vec (xs : KTapeDiffList) : (List KTapeDiff) :=
  (match xs with | (KTapeDiffList.Nil ) => [] | (KTapeDiffList.Single x) => [x] | (KTapeDiffList.Cons x rest) => (x :: (__kayo_fn_tape_diff_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_or_init_list_vec (xs : KTapeOrInitList) : (List KTapeOrInit) :=
  (match xs with | (KTapeOrInitList.Nil ) => [] | (KTapeOrInitList.Single x) => [x] | (KTapeOrInitList.Cons x rest) => (x :: (__kayo_fn_tape_or_init_list_vec rest)))
termination_by structural xs
inductive kayo_list_elem_to_patIn where
  | call_list_elem_to_pat (el : KListElem)
  | call_list_elems_to_pat_list (xs : KListElemList)
  | call_inits_to_field_pat_list (xs : KFieldInitList)
  | call_exprs_to_pat_list (xs : KExprList)
  | call_expr_to_pat (e : KExpr)
inductive kayo_list_elem_to_patOut where
  | ret_list_elem_to_pat : KListPatElem → kayo_list_elem_to_patOut
  | ret_list_elems_to_pat_list : KListPatElemList → kayo_list_elem_to_patOut
  | ret_inits_to_field_pat_list : KFieldPatList → kayo_list_elem_to_patOut
  | ret_exprs_to_pat_list : KPatList → kayo_list_elem_to_patOut
  | ret_expr_to_pat : KPat → kayo_list_elem_to_patOut
def __kayo_body_list_elem_to_pat (el : KListElem) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElem :=
  (match el with | (KListElem.Expr e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElem.Elem __k_ca_0)) | (KListElem.Spread (KExpr.Var r)) => (pure (KListPatElem.RestBind r)) | (KListElem.Spread _) => (pure KListPatElem.RestWild))
def __kayo_body_list_elems_to_pat_list (xs : KListElemList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElemList :=
  (match xs with | (KListElemList.Nil ) => (pure KListPatElemList.Nil) | (KListElemList.Single el) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Single __k_ca_0)) | (KListElemList.Cons el rest) => (do let __k_ca_1 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list rest); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Cons __k_ca_1 __k_ca_2)))
def __kayo_body_inits_to_field_pat_list (xs : KFieldInitList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KFieldPatList :=
  (match xs with | (KFieldInitList.Nil ) => (pure KFieldPatList.Nil) | (KFieldInitList.Single fi) => (match fi with | (KFieldInit.Shorthand n) => (pure (KFieldPatList.Single (KFieldPat.Shorthand n))) | (KFieldInit.Init n e) => (do let __k_ca_1 ← (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field n __k_ca_0)); pure (KFieldPatList.Single __k_ca_1)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)) | (KFieldInitList.Cons fi rest) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons (KFieldPat.Shorthand n) __k_ca_2)) | (KFieldInit.Init n e) => (do let __k_ca_4 ← (do let __k_ca_3 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field n __k_ca_3)); let __k_ca_5 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons __k_ca_4 __k_ca_5)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)))
def __kayo_body_exprs_to_pat_list (xs : KExprList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPatList :=
  (match xs with | (KExprList.Nil ) => (pure KPatList.Nil) | (KExprList.Single e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Single __k_ca_0)) | (KExprList.Cons e rest) => (do let __k_ca_1 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Cons __k_ca_1 __k_ca_2)))
def __kayo_body_expr_to_pat (e : KExpr) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPat :=
  (match e with | (KExpr.Var x) => (pure (KPat.Var x)) | (KExpr.IntLit n) => (pure (KPat.IntLit n)) | (KExpr.HexLit s) => (pure (KPat.HexLit s)) | (KExpr.FloatLit s) => (pure (KPat.FloatLit s)) | (KExpr.BoolTrue ) => (pure KPat.BoolTrue) | (KExpr.BoolFalse ) => (pure KPat.BoolFalse) | (KExpr.StrLit s) => (pure (KPat.StrLit s)) | (KExpr.Unit ) => (pure KPat.Unit) | (KExpr.QualPath en vn) => (pure (KPat.CtorUnit en vn)) | (KExpr.QualCall en vn args) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list args); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorTuple en vn __k_ca_0)) | (KExpr.QualStruct en vn fs) => (do let __k_ca_1 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list fs); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorStruct en vn __k_ca_1)) | (KExpr.Tuple a rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat a); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_3 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.Tuple __k_ca_2 __k_ca_3)) | (KExpr.List es) => (do let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list es); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.List __k_ca_4)) | _ => (pure KPat.Wild))
def kayo_list_elem_to_pat_body : kayo_list_elem_to_patIn → KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty kayo_list_elem_to_patOut
  | .call_list_elem_to_pat el => do let v ← __kayo_body_list_elem_to_pat el; pure (.ret_list_elem_to_pat v)
  | .call_list_elems_to_pat_list xs => do let v ← __kayo_body_list_elems_to_pat_list xs; pure (.ret_list_elems_to_pat_list v)
  | .call_inits_to_field_pat_list xs => do let v ← __kayo_body_inits_to_field_pat_list xs; pure (.ret_inits_to_field_pat_list v)
  | .call_exprs_to_pat_list xs => do let v ← __kayo_body_exprs_to_pat_list xs; pure (.ret_exprs_to_pat_list v)
  | .call_expr_to_pat e => do let v ← __kayo_body_expr_to_pat e; pure (.ret_expr_to_pat v)
def kayo_list_elem_to_pat_step (r : kayo_list_elem_to_patIn → Outcome kayo_list_elem_to_patOut) (s : kayo_list_elem_to_patIn) := (kayo_list_elem_to_pat_body s).run r
theorem kayo_list_elem_to_pat_fuel_mono : FuelMono (runFuel kayo_list_elem_to_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_list_elem_to_pat_body)
def __kayo_fn_list_elem_to_pat_fuel (fuel : Nat) (el : KListElem) : Outcome KListPatElem := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elem_to_pat el) with
  | .ret_list_elem_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elem_to_pat (el : KListElem) : Outcome KListPatElem := __kayo_fn_list_elem_to_pat_fuel defaultFuel el
def __kayo_fn_list_elems_to_pat_list_fuel (fuel : Nat) (xs : KListElemList) : Outcome KListPatElemList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elems_to_pat_list xs) with
  | .ret_list_elems_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elems_to_pat_list (xs : KListElemList) : Outcome KListPatElemList := __kayo_fn_list_elems_to_pat_list_fuel defaultFuel xs
def __kayo_fn_inits_to_field_pat_list_fuel (fuel : Nat) (xs : KFieldInitList) : Outcome KFieldPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_inits_to_field_pat_list xs) with
  | .ret_inits_to_field_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_inits_to_field_pat_list (xs : KFieldInitList) : Outcome KFieldPatList := __kayo_fn_inits_to_field_pat_list_fuel defaultFuel xs
def __kayo_fn_exprs_to_pat_list_fuel (fuel : Nat) (xs : KExprList) : Outcome KPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_exprs_to_pat_list xs) with
  | .ret_exprs_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_exprs_to_pat_list (xs : KExprList) : Outcome KPatList := __kayo_fn_exprs_to_pat_list_fuel defaultFuel xs
def __kayo_fn_expr_to_pat_fuel (fuel : Nat) (e : KExpr) : Outcome KPat := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_expr_to_pat e) with
  | .ret_expr_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_expr_to_pat (e : KExpr) : Outcome KPat := __kayo_fn_expr_to_pat_fuel defaultFuel e
def __kayo_fn_tape_or_inits_to_diffs (xs : (List KTapeOrInit)) : Outcome (List KTapeDiff) :=
  ((match xs with | [] => (pure ([] : List KTapeDiff)) | (h :: t) => (do let __k_lv_2 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_expr_to_pat e)); pure (KTapeDiff.Read n __k_ca_0)) | (KTapeOrInit.ReadWild n) => (pure (KTapeDiff.Read n KPat.Wild)) | (KTapeOrInit.WriteExpr n lhs rhs) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_expr_to_pat lhs)); pure (KTapeDiff.Write n __k_ca_1 rhs)) | (KTapeOrInit.WriteWild n rhs) => (pure (KTapeDiff.Write n KPat.Wild rhs))); (let d := __k_lv_2; (do let __k_a_3 ← (pure [d]); let __k_b_4 ← (KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs t)); pure (__k_a_3 ++ __k_b_4))))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_rule_body_diffs (rb : KRuleBody) : Outcome (List KTapeDiff) :=
  ((match rb with | (KRuleBody.Plain ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransTuple _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransIf _ _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransMatch _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransBrace _ _ first tail) => (match tail with | (KRuleSecondBrace.None ) => (do let __k_arg_0 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs __k_arg_0)) | (KRuleSecondBrace.Diffs ds) => (pure (__kayo_fn_tape_diff_list_vec ds)))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_tape_or_inits_to_field_inits (xs : (List KTapeOrInit)) : KayoRes (List KFieldInit) :=
  (match xs with | [] => (pure ([] : List KFieldInit)) | (h :: t) => (do let __k_lv_0 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (pure (KFieldInit.Init n e)) | _ => (pure (KFieldInit.Shorthand "_"))); (let fi := __k_lv_0; (do let __k_a_1 ← (pure [fi]); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits t)); pure (__k_a_1 ++ __k_b_2)))))
def __kayo_fn_vec_to_field_init_list (xs : (List KFieldInit)) : KayoRes KFieldInitList :=
  (match xs with | [] => (pure KFieldInitList.Nil) | [x] => (pure (KFieldInitList.Single x)) | (x :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_vec_to_field_init_list rest)); pure (KFieldInitList.Cons x __k_ca_0)))
def __kayo_fn_rule_body_trans (rb : KRuleBody) : KayoRes (Option (KStatePat × KStateExpr)) :=
  (match rb with | (KRuleBody.Plain _) => (pure Option.none) | (KRuleBody.TransTuple «from» «to» args _) => (pure (Option.some («from», (KStateExpr.Tuple «to» args)))) | (KRuleBody.TransIf «from» c t f _) => (pure (Option.some («from», (KStateExpr.If c t f)))) | (KRuleBody.TransMatch «from» scr arms _) => (pure (Option.some («from», (KStateExpr.Match scr arms)))) | (KRuleBody.TransBrace «from» «to» first tail) => (match tail with | (KRuleSecondBrace.None ) => (pure (Option.some («from», (KStateExpr.Unit «to»)))) | (KRuleSecondBrace.Diffs _) => (do let __k_arg_4 ← (do let __k_t2_3 ← (do let __k_ca_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits __k_arg_0)); KayoLift.kLift (__kayo_fn_vec_to_field_init_list __k_arg_1)); pure (KStateExpr.Struct «to» __k_ca_2)); pure («from», __k_t2_3)); pure (Option.some __k_arg_4))))
def __kayo_fn_tape_decl_list_vec (xs : KTapeDeclList) : (List KTapeDecl) :=
  (match xs with | (KTapeDeclList.Nil ) => [] | (KTapeDeclList.Single x) => [x] | (KTapeDeclList.Cons x rest) => (x :: (__kayo_fn_tape_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_variant_list_vec (xs : KVariantList) : (List KVariantDecl) :=
  (match xs with | (KVariantList.Nil ) => [] | (KVariantList.Single x) => [x] | (KVariantList.Cons x rest) => (x :: (__kayo_fn_variant_list_vec rest)))
termination_by structural xs
def __kayo_fn_qual_ctor_list_vec (xs : KQualCtorList) : (List KQualCtor) :=
  (match xs with | (KQualCtorList.Single x) => [x] | (KQualCtorList.Cons x rest) => (x :: (__kayo_fn_qual_ctor_list_vec rest)))
termination_by structural xs
def __kayo_fn_id_list_vec (xs : KIdList) : (List String) :=
  (match xs with | (KIdList.Nil ) => [] | (KIdList.Single x) => [x] | (KIdList.Cons x rest) => (x :: (__kayo_fn_id_list_vec rest)))
termination_by structural xs
def __kayo_fn_token_decl_list_vec (xs : KTokenDeclList) : (List KTokenDecl) :=
  (match xs with | (KTokenDeclList.Nil ) => [] | (KTokenDeclList.Single x) => [x] | (KTokenDeclList.Cons x rest) => (x :: (__kayo_fn_token_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_hook_bind_list_vec (xs : KHookBindList) : (List KHookBind) :=
  (match xs with | (KHookBindList.Nil ) => [] | (KHookBindList.Single x) => [x] | (KHookBindList.Cons x rest) => (x :: (__kayo_fn_hook_bind_list_vec rest)))
termination_by structural xs

end KayoSpec
