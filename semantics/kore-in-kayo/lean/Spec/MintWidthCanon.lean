module
public import Spec.MintWidthDecls
public import Spec.AstCanon
public import Spec.BuiltinsIntCanon
public import Spec.HookViewsCanon
public import Spec.SignatureCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Words (x : Words) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(Words{" ++ String.intercalate ", " [("conflicted: " ++ (KayoCanon.kCanon a4)), ("families: " ++ (KayoCanon.kCanon a1)), ("present: " ++ (KayoCanon.kCanon a0)), ("unsettled: " ++ (KayoCanon.kCanon a3)), ("widths: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon Words := ⟨__kayo_canon_Words⟩
instance : Repr Words where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Spelling (x : Spelling) : String :=
  match x with
  | .Keep => "ctor(Spelling::Keep" ++ String.intercalate ", " [] ++ ")"
  | .Respell a0 => "ctor(Spelling::Respell(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Ticket a0 => "ctor(Spelling::Ticket(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon Spelling := ⟨__kayo_canon_Spelling⟩
instance : Repr Spelling where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Suffixes (x : Suffixes) : String :=
  match x with
  | .mk a0 a1 => "struct(Suffixes{" ++ String.intercalate ", " [("all: " ++ (KayoCanon.kCanon a1)), ("known: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Suffixes := ⟨__kayo_canon_Suffixes⟩
instance : Repr Suffixes where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
