module
public import Spec.BuiltinsFloatDecls
public import Spec.AstCanon
public import Spec.BuiltinsIntCanon
public import Spec.HookViewsCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Q (x : Q) : String :=
  match x with
  | .Q a0 a1 => "ctor(Q::Q(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Q := ⟨__kayo_canon_Q⟩
instance : Repr Q where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Encl (x : Encl) : String :=
  match x with
  | .Encl a0 a1 a2 => "ctor(Encl::Encl(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon Encl := ⟨__kayo_canon_Encl⟩
instance : Repr Encl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FV (x : FV) : String :=
  match x with
  | .Nan => "ctor(FV::Nan" ++ String.intercalate ", " [] ++ ")"
  | .Inf a0 => "ctor(FV::Inf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Fin a0 a1 a2 => "ctor(FV::Fin(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon FV := ⟨__kayo_canon_FV⟩
instance : Repr FV where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FP (x : FP) : String :=
  match x with
  | .FP a0 a1 a2 => "ctor(FP::FP(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon FP := ⟨__kayo_canon_FP⟩
instance : Repr FP where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Spread (x : Spread) : String :=
  match x with
  | .NoVal => "ctor(Spread::NoVal" ++ String.intercalate ", " [] ++ ")"
  | .One => "ctor(Spread::One" ++ String.intercalate ", " [] ++ ")"
  | .TotalOne => "ctor(Spread::TotalOne" ++ String.intercalate ", " [] ++ ")"
  | .Nan a0 a1 => "ctor(Spread::Nan(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Zero a0 a1 => "ctor(Spread::Zero(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .AnyNan a0 a1 => "ctor(Spread::AnyNan(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Spread := ⟨__kayo_canon_Spread⟩
instance : Repr Spread where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FD (x : FD) : String :=
  match x with
  | .F a0 => "ctor(FD::F(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .I a0 => "ctor(FD::I(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .B a0 => "ctor(FD::B(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .T a0 => "ctor(FD::T(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .S a0 => "ctor(FD::S(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon FD := ⟨__kayo_canon_FD⟩
instance : Repr FD where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FloatOut (x : FloatOut) : String :=
  match x with
  | .Val a0 => "ctor(FloatOut::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoVal => "ctor(FloatOut::NoVal" ++ String.intercalate ", " [] ++ ")"
  | .Unknown => "ctor(FloatOut::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Halt a0 => "ctor(FloatOut::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon FloatOut := ⟨__kayo_canon_FloatOut⟩
instance : Repr FloatOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Iv (x : Iv) : String :=
  match x with
  | .Iv a0 a1 => "ctor(Iv::Iv(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon Iv := ⟨__kayo_canon_Iv⟩
instance : Repr Iv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_LitClass (x : LitClass) : String :=
  match x with
  | .Below => "ctor(LitClass::Below" ++ String.intercalate ", " [] ++ ")"
  | .Near a0 a1 => "ctor(LitClass::Near(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Midway a0 a1 => "ctor(LitClass::Midway(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Above a0 => "ctor(LitClass::Above(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Unread => "ctor(LitClass::Unread" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon LitClass := ⟨__kayo_canon_LitClass⟩
instance : Repr LitClass where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Num (x : Num) : String :=
  match x with
  | .NNan => "ctor(Num::NNan" ++ String.intercalate ", " [] ++ ")"
  | .NNegInf => "ctor(Num::NNegInf" ++ String.intercalate ", " [] ++ ")"
  | .NPosInf => "ctor(Num::NPosInf" ++ String.intercalate ", " [] ++ ")"
  | .NFin a0 => "ctor(Num::NFin(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Num := ⟨__kayo_canon_Num⟩
instance : Repr Num where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Raw (x : Raw) : String :=
  match x with
  | .Dec a0 a1 a2 => "ctor(Raw::Dec(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Scaled a0 a1 a2 a3 => "ctor(Raw::Scaled(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .RNan => "ctor(Raw::RNan" ++ String.intercalate ", " [] ++ ")"
  | .RInf a0 => "ctor(Raw::RInf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Raw := ⟨__kayo_canon_Raw⟩
instance : Repr Raw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
