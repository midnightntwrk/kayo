module
public import Spec.EvalDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.HookViewsCanon
public import Spec.HooksCanon
public import Spec.LooseCanon
public import Spec.MatchingCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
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
def __kayo_canon_Ev (x : Ev) : String :=
  match x with
  | .Val a0 => "ctor(Ev::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Stop a0 => "ctor(Ev::Stop(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Ev := ⟨__kayo_canon_Ev⟩
instance : Repr Ev where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Evs (x : Evs) : String :=
  match x with
  | .Vals a0 => "ctor(Evs::Vals(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Halt a0 => "ctor(Evs::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Evs := ⟨__kayo_canon_Evs⟩
instance : Repr Evs where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Reached (x : Reached) : String :=
  match x with
  | .mk a0 a1 => "struct(Reached{" ++ String.intercalate ", " [("needs: " ++ (KayoCanon.kCanon a1)), ("term: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Reached := ⟨__kayo_canon_Reached⟩
instance : Repr Reached where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Explored (x : Explored) : String :=
  match x with
  | .Done a0 => "ctor(Explored::Done(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Halt a0 => "ctor(Explored::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Explored := ⟨__kayo_canon_Explored⟩
instance : Repr Explored where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Fire (x : Fire) : String :=
  match x with
  | .Skip => "ctor(Fire::Skip" ++ String.intercalate ", " [] ++ ")"
  | .Hit a0 a1 => "ctor(Fire::Hit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Dead a0 => "ctor(Fire::Dead(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Many a0 => "ctor(Fire::Many(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Halt a0 => "ctor(Fire::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Fire := ⟨__kayo_canon_Fire⟩
instance : Repr Fire where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Pick (x : Pick) : String :=
  match x with
  | .Scanning => "ctor(Pick::Scanning" ++ String.intercalate ", " [] ++ ")"
  | .Spanned a0 => "ctor(Pick::Spanned(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Found a0 a1 => "ctor(Pick::Found(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Halted a0 => "ctor(Pick::Halted(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Pick := ⟨__kayo_canon_Pick⟩
instance : Repr Pick where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_StepOut (x : StepOut) : String :=
  match x with
  | .Succ a0 => "ctor(StepOut::Succ(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Final => "ctor(StepOut::Final" ++ String.intercalate ", " [] ++ ")"
  | .Halt a0 => "ctor(StepOut::Halt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon StepOut := ⟨__kayo_canon_StepOut⟩
instance : Repr StepOut where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Truth (x : Truth) : String :=
  match x with
  | .Holds => "ctor(Truth::Holds" ++ String.intercalate ", " [] ++ ")"
  | .Fails => "ctor(Truth::Fails" ++ String.intercalate ", " [] ++ ")"
  | .Undecided a0 => "ctor(Truth::Undecided(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Truth := ⟨__kayo_canon_Truth⟩
instance : Repr Truth where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
