module
public import Spec.HelpersDecls
public import Spec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_DeclOrder (x : DeclOrder) : String :=
  match x with
  | .mk a0 a1 => "struct(DeclOrder{" ++ String.intercalate ", " [("fields: " ++ (KayoCanon.kCanon a1)), ("variants: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon DeclOrder := ⟨__kayo_canon_DeclOrder⟩
instance : Repr DeclOrder where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
def __kayo_canon_KCrashParts (x : KCrashParts) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(KCrashParts{" ++ String.intercalate ", " [("barrier: " ++ (KayoCanon.kCanon a2)), ("faults: " ++ (KayoCanon.kCanon a1)), ("persist: " ++ (KayoCanon.kCanon a0)), ("reboot: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon KCrashParts := ⟨__kayo_canon_KCrashParts⟩
instance : Repr KCrashParts where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_WidthHint (x : WidthHint) : String :=
  match x with
  | .Unknown => "ctor(WidthHint::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Binding => "ctor(WidthHint::Binding" ++ String.intercalate ", " [] ++ ")"
  | .Fixed a0 => "ctor(WidthHint::Fixed(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Required a0 => "ctor(WidthHint::Required(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WidthHint := ⟨__kayo_canon_WidthHint⟩
instance : Repr WidthHint where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
