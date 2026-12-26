module
public import Spec.ConditionalDecls
public import Spec.FactsCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_CnOpen (x : CnOpen) : String :=
  match x with
  | .Side a0 => "ctor(CnOpen::Side(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Req a0 => "ctor(CnOpen::Req(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Told a0 => "ctor(CnOpen::Told(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon CnOpen := ⟨__kayo_canon_CnOpen⟩
instance : Repr CnOpen where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnState (x : CnState) : String :=
  match x with
  | .At a0 a1 a2 => "ctor(CnState::At(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
instance : KayoCanon CnState := ⟨__kayo_canon_CnState⟩
instance : Repr CnState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnVerdict (x : CnVerdict) : String :=
  match x with
  | .Taken => "ctor(CnVerdict::Taken)"
  | .Held a0 => "ctor(CnVerdict::Held(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Cut => "ctor(CnVerdict::Cut)"
  | .Fires => "ctor(CnVerdict::Fires)"
  | .Unknown => "ctor(CnVerdict::Unknown)"
  | .Bail => "ctor(CnVerdict::Bail)"
instance : KayoCanon CnVerdict := ⟨__kayo_canon_CnVerdict⟩
instance : Repr CnVerdict where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnVisit (x : CnVisit) : String :=
  match x with
  | .Final a0 => "ctor(CnVisit::Final(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Next a0 a1 => "ctor(CnVisit::Next(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ "))"
  | .Stop => "ctor(CnVisit::Stop)"
instance : KayoCanon CnVisit := ⟨__kayo_canon_CnVisit⟩
instance : Repr CnVisit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnWalk (x : CnWalk) : String :=
  match x with
  | .Walked a0 a1 a2 => "ctor(CnWalk::Walked(" ++ (KayoCanon.kCanon a0) ++ ", " ++ (KayoCanon.kCanon a1) ++ ", " ++ (KayoCanon.kCanon a2) ++ "))"
  | .Halted => "ctor(CnWalk::Halted)"
instance : KayoCanon CnWalk := ⟨__kayo_canon_CnWalk⟩
instance : Repr CnWalk where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Fired (x : Fired) : String :=
  match x with
  | .mk a0 a1 => "struct(Fired{masks: " ++ (KayoCanon.kCanon a0) ++ ", unsure: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Fired := ⟨__kayo_canon_Fired⟩
instance : Repr Fired where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Varied (x : Varied) : String :=
  match x with
  | .Same => "ctor(Varied::Same)"
  | .Parts a0 => "ctor(Varied::Parts(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Unsettled => "ctor(Varied::Unsettled)"
instance : KayoCanon Varied := ⟨__kayo_canon_Varied⟩
instance : Repr Varied where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
