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
  | .mk a0 a1 => "struct(DeclOrder{fields: " ++ (KayoCanon.kCanon a1) ++ ", variants: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon DeclOrder := ⟨__kayo_canon_DeclOrder⟩
instance : Repr DeclOrder where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KWidth (x : KWidth) : String :=
  match x with
  | .U8 => "ctor(KWidth::U8)"
  | .U16 => "ctor(KWidth::U16)"
  | .U32 => "ctor(KWidth::U32)"
  | .U64 => "ctor(KWidth::U64)"
  | .I64 => "ctor(KWidth::I64)"
  | .U256 => "ctor(KWidth::U256)"
  | .Int => "ctor(KWidth::Int)"
instance : KayoCanon KWidth := ⟨__kayo_canon_KWidth⟩
instance : Repr KWidth where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_KVal.build (x : KVal) : KayoCanon.Builder :=
  match x with
  | .Unit => kayoChunk "ctor(KVal::Unit)"
  | .Bool a0 => kayoChunk "ctor(KVal::Bool(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Int a0 a1 => kayoChunk "ctor(KVal::Int(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .U256Val a0 => kayoChunk "ctor(KVal::U256Val(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .F32Val a0 => kayoChunk "ctor(KVal::F32Val(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .F64Val a0 => kayoChunk "ctor(KVal::F64Val(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Str a0 => kayoChunk "ctor(KVal::Str(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Bytes a0 => kayoChunk "ctor(KVal::Bytes(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NoneVal => kayoChunk "ctor(KVal::NoneVal)"
  | .SomeVal a0 => kayoChunk "ctor(KVal::SomeVal(" ++ (__kayo_canon_KVal.build a0) ++ kayoChunk "))"
  | .OkVal a0 => kayoChunk "ctor(KVal::OkVal(" ++ (__kayo_canon_KVal.build a0) ++ kayoChunk "))"
  | .ErrVal a0 => kayoChunk "ctor(KVal::ErrVal(" ++ (__kayo_canon_KVal.build a0) ++ kayoChunk "))"
  | .Tuple a0 a1 => kayoChunk "ctor(KVal::Tuple(" ++ (__kayo_canon_KVal.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KVal.build a1) ++ kayoChunk "))"
  | .NTuple a0 => kayoChunk "ctor(KVal::NTuple(" ++ (kayoChunk "list([" ++ __kayo_canon_KVal_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .List a0 => kayoChunk "ctor(KVal::List(" ++ (kayoChunk "list([" ++ __kayo_canon_KVal_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Map a0 => kayoChunk "ctor(KVal::Map(" ++ (__kayo_canon_KVal_nested1.build a0) ++ kayoChunk "))"
  | .Set a0 => kayoChunk "ctor(KVal::Set(" ++ (__kayo_canon_KVal_nested2.build a0) ++ kayoChunk "))"
  | .Struct a0 a1 => kayoChunk "ctor(KVal::Struct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KVal_nested3.build a1) ++ kayoChunk "))"
  | .Ctor a0 a1 a2 => kayoChunk "ctor(KVal::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_KVal_nested0.build a2 ++ kayoChunk "])") ++ kayoChunk "))"
  | .CtorStruct a0 a1 a2 => kayoChunk "ctor(KVal::CtorStruct(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KVal_nested3.build a2) ++ kayoChunk "))"
  | .Step a0 a1 a2 a3 => kayoChunk "ctor(KVal::Step(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (__kayo_canon_KVal_nested3.build a1) ++ kayoChunk ", " ++ (__kayo_canon_KVal.build a2) ++ kayoChunk ", " ++ (__kayo_canon_KVal.build a3) ++ kayoChunk "))"
  | .Pool a0 a1 a2 => kayoChunk "ctor(KVal::Pool(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KVal_nested4.build a2) ++ kayoChunk "))"
  | .Closure a0 a1 a2 => kayoChunk "ctor(KVal::Closure(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ (__kayo_canon_KVal_nested3.build a2) ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_KVal_nested0.build (x : (List KVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_KVal.build a)) xs.isEmpty (__kayo_canon_KVal_nested0.build xs)
termination_by structural x
def __kayo_canon_KVal_nested1.build (x : (KayoMap KVal KVal)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_KVal_nested1.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_KVal_nested1.build_entries (x : List (KVal × KVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons ((__kayo_canon_KVal.build a) ++ kayoChunk " => " ++ (__kayo_canon_KVal.build b)) xs.isEmpty (__kayo_canon_KVal_nested1.build_entries xs)
termination_by structural x
def __kayo_canon_KVal_nested2.build (x : (KayoMap KVal Bool)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_KVal_nested2.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_KVal_nested2.build_entries (x : List (KVal × Bool)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons ((__kayo_canon_KVal.build a) ++ kayoChunk " => " ++ kayoChunk (KayoCanon.kCanon b)) xs.isEmpty (__kayo_canon_KVal_nested2.build_entries xs)
termination_by structural x
def __kayo_canon_KVal_nested3.build (x : (KayoMap String KVal)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_KVal_nested3.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_KVal_nested3.build_entries (x : List (String × KVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons (kayoChunk (KayoCanon.kCanon a) ++ kayoChunk " => " ++ (__kayo_canon_KVal.build b)) xs.isEmpty (__kayo_canon_KVal_nested3.build_entries xs)
termination_by structural x
def __kayo_canon_KVal_nested4.build (x : (KayoMap Int KVal)) : KayoCanon.Builder :=
  match x with
  | ⟨a⟩ => kayoChunk "map({" ++ __kayo_canon_KVal_nested4.build_entries a ++ kayoChunk "})"
termination_by structural x
def __kayo_canon_KVal_nested4.build_entries (x : List (Int × KVal)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | (a,b) :: xs => KayoCanon.Builder.cons (kayoChunk (KayoCanon.kCanon a) ++ kayoChunk " => " ++ (__kayo_canon_KVal.build b)) xs.isEmpty (__kayo_canon_KVal_nested4.build_entries xs)
termination_by structural x
end
def __kayo_canon_KVal (x : KVal) : String := (__kayo_canon_KVal.build x).render
instance : KayoCanon KVal := ⟨__kayo_canon_KVal⟩
instance : Repr KVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KCrashParts (x : KCrashParts) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(KCrashParts{barrier: " ++ (KayoCanon.kCanon a2) ++ ", faults: " ++ (KayoCanon.kCanon a1) ++ ", persist: " ++ (KayoCanon.kCanon a0) ++ ", reboot: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon KCrashParts := ⟨__kayo_canon_KCrashParts⟩
instance : Repr KCrashParts where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_WidthHint (x : WidthHint) : String :=
  match x with
  | .Unknown => "ctor(WidthHint::Unknown)"
  | .Binding => "ctor(WidthHint::Binding)"
  | .Fixed a0 => "ctor(WidthHint::Fixed(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Required a0 => "ctor(WidthHint::Required(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon WidthHint := ⟨__kayo_canon_WidthHint⟩
instance : Repr WidthHint where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
