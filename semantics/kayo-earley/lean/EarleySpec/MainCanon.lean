module
public import EarleySpec.MainDecls
public import EarleySpec.AstCanon
public import EarleySpec.DisambigCanon
public import EarleySpec.EarleyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_canon_AttrAcc (x : AttrAcc) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(AttrAcc{" ++ String.intercalate ", " [("assoc: " ++ (KayoCanon.kCanon a0)), ("avoid: " ++ (KayoCanon.kCanon a2)), ("bracket: " ++ (KayoCanon.kCanon a3)), ("cost: " ++ (KayoCanon.kCanon a4)), ("prefer: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon AttrAcc := ⟨__kayo_canon_AttrAcc⟩
instance : Repr AttrAcc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CaseState (x : CaseState) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(CaseState{" ++ String.intercalate ", " [("has_start: " ++ (KayoCanon.kCanon a0)), ("left_reject: " ++ (KayoCanon.kCanon a5)), ("out: " ++ (KayoCanon.kCanon a7)), ("prio_reject: " ++ (KayoCanon.kCanon a4)), ("prod_ids: " ++ (KayoCanon.kCanon a3)), ("prods: " ++ (KayoCanon.kCanon a2)), ("right_reject: " ++ (KayoCanon.kCanon a6)), ("start: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CaseState := ⟨__kayo_canon_CaseState⟩
instance : Repr CaseState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.EarleySpec
