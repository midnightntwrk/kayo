module
public import Spec.BuiltinsFloatDecls
public import Spec.TheoryCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Q (x : Q) : String :=
  match x with
  | .Q a0 a1 => "ctor(Q::Q(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon Q := ⟨__kayo_canon_Q⟩
instance : Repr Q where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Encl (x : Encl) : String :=
  match x with
  | .Encl a0 a1 a2 => "ctor(Encl::Encl(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon Encl := ⟨__kayo_canon_Encl⟩
instance : Repr Encl where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FV (x : FV) : String :=
  match x with
  | .Nan => "ctor(FV::Nan)"
  | .Inf a0 => "ctor(FV::Inf(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Fin a0 a1 a2 => "ctor(FV::Fin(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon FV := ⟨__kayo_canon_FV⟩
instance : Repr FV where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FP (x : FP) : String :=
  match x with
  | .FP a0 a1 a2 => "ctor(FP::FP(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon FP := ⟨__kayo_canon_FP⟩
instance : Repr FP where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Spread (x : Spread) : String :=
  match x with
  | .NoVal => "ctor(Spread::NoVal)"
  | .One => "ctor(Spread::One)"
  | .TotalOne => "ctor(Spread::TotalOne)"
  | .Nan a0 a1 => "ctor(Spread::Nan(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Zero a0 a1 => "ctor(Spread::Zero(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .AnyNan a0 a1 => "ctor(Spread::AnyNan(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon Spread := ⟨__kayo_canon_Spread⟩
instance : Repr Spread where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FD (x : FD) : String :=
  match x with
  | .F a0 => "ctor(FD::F(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .I a0 => "ctor(FD::I(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .B a0 => "ctor(FD::B(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .T a0 => "ctor(FD::T(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .S a0 => "ctor(FD::S(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon FD := ⟨__kayo_canon_FD⟩
instance : Repr FD where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FloatOut (x : FloatOut) : String :=
  match x with
  | .Val a0 => "ctor(FloatOut::Val(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoVal => "ctor(FloatOut::NoVal)"
  | .Unknown => "ctor(FloatOut::Unknown)"
  | .Halt a0 => "ctor(FloatOut::Halt(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon FloatOut := ⟨__kayo_canon_FloatOut⟩
instance : Repr FloatOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Iv (x : Iv) : String :=
  match x with
  | .Iv a0 a1 => "ctor(Iv::Iv(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon Iv := ⟨__kayo_canon_Iv⟩
instance : Repr Iv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_LitClass (x : LitClass) : String :=
  match x with
  | .Below => "ctor(LitClass::Below)"
  | .Near a0 a1 => "ctor(LitClass::Near(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Midway a0 a1 => "ctor(LitClass::Midway(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Above a0 => "ctor(LitClass::Above(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unread => "ctor(LitClass::Unread)"
instance : KayoCanon LitClass := ⟨__kayo_canon_LitClass⟩
instance : Repr LitClass where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Num (x : Num) : String :=
  match x with
  | .NNan => "ctor(Num::NNan)"
  | .NNegInf => "ctor(Num::NNegInf)"
  | .NPosInf => "ctor(Num::NPosInf)"
  | .NFin a0 => "ctor(Num::NFin(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Num := ⟨__kayo_canon_Num⟩
instance : Repr Num where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Raw (x : Raw) : String :=
  match x with
  | .Dec a0 a1 a2 => "ctor(Raw::Dec(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Scaled a0 a1 a2 a3 => "ctor(Raw::Scaled(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
  | .RNan => "ctor(Raw::RNan)"
  | .RInf a0 => "ctor(Raw::RInf(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon Raw := ⟨__kayo_canon_Raw⟩
instance : Repr Raw where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
