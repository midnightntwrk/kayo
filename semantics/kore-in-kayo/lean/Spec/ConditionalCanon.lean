module
public import Spec.ConditionalDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.EvalCanon
public import Spec.FactsCanon
public import Spec.HookViewsCanon
public import Spec.HooksCanon
public import Spec.LooseCanon
public import Spec.MatchingCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.RefuteCanon
public import Spec.RefuteHooksCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.UnwrittenCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_CnOpen (x : CnOpen) : String :=
  match x with
  | .Side a0 => "ctor(CnOpen::Side(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Req a0 => "ctor(CnOpen::Req(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Told a0 => "ctor(CnOpen::Told(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CnOpen := ⟨__kayo_canon_CnOpen⟩
instance : Repr CnOpen where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnState (x : CnState) : String :=
  match x with
  | .At a0 a1 a2 => "ctor(CnState::At(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon CnState := ⟨__kayo_canon_CnState⟩
instance : Repr CnState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnVerdict (x : CnVerdict) : String :=
  match x with
  | .Taken => "ctor(CnVerdict::Taken" ++ String.intercalate ", " [] ++ ")"
  | .Held a0 => "ctor(CnVerdict::Held(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Cut => "ctor(CnVerdict::Cut" ++ String.intercalate ", " [] ++ ")"
  | .Fires => "ctor(CnVerdict::Fires" ++ String.intercalate ", " [] ++ ")"
  | .Unknown => "ctor(CnVerdict::Unknown" ++ String.intercalate ", " [] ++ ")"
  | .Bail => "ctor(CnVerdict::Bail" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon CnVerdict := ⟨__kayo_canon_CnVerdict⟩
instance : Repr CnVerdict where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnVisit (x : CnVisit) : String :=
  match x with
  | .Final a0 => "ctor(CnVisit::Final(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Next a0 a1 => "ctor(CnVisit::Next(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Stop => "ctor(CnVisit::Stop" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon CnVisit := ⟨__kayo_canon_CnVisit⟩
instance : Repr CnVisit where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CnWalk (x : CnWalk) : String :=
  match x with
  | .Walked a0 a1 a2 => "ctor(CnWalk::Walked(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Halted => "ctor(CnWalk::Halted" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon CnWalk := ⟨__kayo_canon_CnWalk⟩
instance : Repr CnWalk where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Fired (x : Fired) : String :=
  match x with
  | .mk a0 a1 => "struct(Fired{" ++ String.intercalate ", " [("masks: " ++ (KayoCanon.kCanon a0)), ("unsure: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Fired := ⟨__kayo_canon_Fired⟩
instance : Repr Fired where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Varied (x : Varied) : String :=
  match x with
  | .Same => "ctor(Varied::Same" ++ String.intercalate ", " [] ++ ")"
  | .Parts => "ctor(Varied::Parts" ++ String.intercalate ", " [] ++ ")"
  | .Unsettled => "ctor(Varied::Unsettled" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Varied := ⟨__kayo_canon_Varied⟩
instance : Repr Varied where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
