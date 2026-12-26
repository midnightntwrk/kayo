module
public import Spec.ProbeDecls
public import Spec.PointsCanon
public import Spec.RefuteGroundCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Ask (x : Ask) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(Ask{base: " ++ (KayoCanon.kCanon a4) ++ ", nmods: " ++ (KayoCanon.kCanon a0) ++ ", root: " ++ (KayoCanon.kCanon a1) ++ ", rs: " ++ (KayoCanon.kCanon a2) ++ ", start: " ++ (KayoCanon.kCanon a3) ++ "})"
instance : KayoCanon Ask := ⟨__kayo_canon_Ask⟩
instance : Repr Ask where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Loose (x : Loose) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(Loose{calls: " ++ (KayoCanon.kCanon a0) ++ ", marked: " ++ (KayoCanon.kCanon a1) ++ ", plain: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon Loose := ⟨__kayo_canon_Loose⟩
instance : Repr Loose where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Named (x : Named) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(Named{blocks: " ++ (KayoCanon.kCanon a4) ++ ", free: " ++ (KayoCanon.kCanon a6) ++ ", ids: " ++ (KayoCanon.kCanon a1) ++ ", keys: " ++ (KayoCanon.kCanon a0) ++ ", none: " ++ (KayoCanon.kCanon a3) ++ ", open: " ++ (KayoCanon.kCanon a7) ++ ", unsure: " ++ (KayoCanon.kCanon a5) ++ ", valued: " ++ (KayoCanon.kCanon a2) ++ "})"
instance : KayoCanon Named := ⟨__kayo_canon_Named⟩
instance : Repr Named where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Point (x : Point) : String :=
  match x with
  | .Point a0 a1 a2 a3 => "ctor(Point::Point(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ ", " ++ (KayoCanon.kCanon a3) ++ "))"
instance : KayoCanon Point := ⟨__kayo_canon_Point⟩
instance : Repr Point where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Probe (x : Probe) : String :=
  match x with
  | .Settled a0 => "ctor(Probe::Settled(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Refused => "ctor(Probe::Refused)"
  | .Unknown => "ctor(Probe::Unknown)"
instance : KayoCanon Probe := ⟨__kayo_canon_Probe⟩
instance : Repr Probe where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Seen (x : Seen) : String :=
  match x with
  | .mk a0 a1 => "struct(Seen{open: " ++ (KayoCanon.kCanon a1) ++ ", parts: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Seen := ⟨__kayo_canon_Seen⟩
instance : Repr Seen where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Traits (x : Traits) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => "struct(Traits{bare_total: " ++ (KayoCanon.kCanon a3) ++ ", covers: " ++ (KayoCanon.kCanon a4) ++ ", ctors: " ++ (KayoCanon.kCanon a0) ++ ", dvs: " ++ (KayoCanon.kCanon a9) ++ ", injective: " ++ (KayoCanon.kCanon a5) ++ ", lone_functional: " ++ (KayoCanon.kCanon a2) ++ ", loose_hook: " ++ (KayoCanon.kCanon a11) ++ ", odd: " ++ (KayoCanon.kCanon a7) ++ ", steps: " ++ (KayoCanon.kCanon a8) ++ ", two: " ++ (KayoCanon.kCanon a6) ++ ", unvalued: " ++ (KayoCanon.kCanon a1) ++ ", valued: " ++ (KayoCanon.kCanon a12) ++ ", zeros: " ++ (KayoCanon.kCanon a10) ++ "})"
instance : KayoCanon Traits := ⟨__kayo_canon_Traits⟩
instance : Repr Traits where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
