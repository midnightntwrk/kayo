module
public import Spec.RefuteDecls
public import Spec.RefuteHooksCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_RfKb (x : RfKb) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => "struct(RfKb{ainj: " ++ (KayoCanon.kCanon a14) ++ ", apart: " ++ (KayoCanon.kCanon a15) ++ ", at_least_one: " ++ (KayoCanon.kCanon a25) ++ ", ctor_bears: " ++ (KayoCanon.kCanon a17) ++ ", ctor_mark: " ++ (KayoCanon.kCanon a2) ++ ", ctor_mode: " ++ (KayoCanon.kCanon a21) ++ ", family: " ++ (KayoCanon.kCanon a6) ++ ", fattr: " ++ (KayoCanon.kCanon a8) ++ ", fmark: " ++ (KayoCanon.kCanon a10) ++ ", fn_axiom: " ++ (KayoCanon.kCanon a23) ++ ", funcs: " ++ (KayoCanon.kCanon a0) ++ ", hooked: " ++ (KayoCanon.kCanon a1) ++ ", hsort: " ++ (KayoCanon.kCanon a20) ++ ", idem: " ++ (KayoCanon.kCanon a11) ++ ", inj_bears: " ++ (KayoCanon.kCanon a18) ++ ", inj_on: " ++ (KayoCanon.kCanon a22) ++ ", law: " ++ (KayoCanon.kCanon a5) ++ ", one_value: " ++ (KayoCanon.kCanon a24) ++ ", ovl: " ++ (KayoCanon.kCanon a19) ++ ", owise: " ++ (KayoCanon.kCanon a16) ++ ", paired: " ++ (KayoCanon.kCanon a7) ++ ", same: " ++ (KayoCanon.kCanon a27) ++ ", several: " ++ (KayoCanon.kCanon a26) ++ ", stable: " ++ (KayoCanon.kCanon a3) ++ ", tattr: " ++ (KayoCanon.kCanon a9) ++ ", term: " ++ (KayoCanon.kCanon a4) ++ ", wfun: " ++ (KayoCanon.kCanon a12) ++ ", winj: " ++ (KayoCanon.kCanon a13) ++ "})"
instance : KayoCanon RfKb := ⟨__kayo_canon_RfKb⟩
instance : Repr RfKb where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfEqv (x : RfEqv) : String :=
  match x with
  | .Fixed a0 => "ctor(RfEqv::Fixed(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unsure => "ctor(RfEqv::Unsure)"
instance : KayoCanon RfEqv := ⟨__kayo_canon_RfEqv⟩
instance : Repr RfEqv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfFinding (x : RfFinding) : String :=
  match x with
  | .Clash a0 a1 a2 => "ctor(RfFinding::Clash(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Many a0 a1 => "ctor(RfFinding::Many(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon RfFinding := ⟨__kayo_canon_RfFinding⟩
instance : Repr RfFinding where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfGd (x : RfGd) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(RfGd{args: " ++ (KayoCanon.kCanon a2) ++ ", attrs: " ++ (KayoCanon.kCanon a4) ++ ", name: " ++ (KayoCanon.kCanon a0) ++ ", params: " ++ (KayoCanon.kCanon a1) ++ ", result: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon RfGd := ⟨__kayo_canon_RfGd⟩
instance : Repr RfGd where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfHit (x : RfHit) : String :=
  match x with
  | .Applies a0 => "ctor(RfHit::Applies(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Off => "ctor(RfHit::Off)"
  | .Unknown => "ctor(RfHit::Unknown)"
instance : KayoCanon RfHit := ⟨__kayo_canon_RfHit⟩
instance : Repr RfHit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfLapse (x : RfLapse) : String :=
  match x with
  | .Lapse a0 a1 => "ctor(RfLapse::Lapse(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon RfLapse := ⟨__kayo_canon_RfLapse⟩
instance : Repr RfLapse where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RfRoute (x : RfRoute) : String :=
  match x with
  | .RfRoute a0 a1 => "ctor(RfRoute::RfRoute(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
instance : KayoCanon RfRoute := ⟨__kayo_canon_RfRoute⟩
instance : Repr RfRoute where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
