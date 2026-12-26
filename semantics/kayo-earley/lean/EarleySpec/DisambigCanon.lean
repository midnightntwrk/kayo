module
public import EarleySpec.DisambigDecls
public import EarleySpec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_canon_AltEval (x : AltEval) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(AltEval{" ++ String.intercalate ", " [("cost: " ++ (KayoCanon.kCanon a1)), ("count: " ++ (KayoCanon.kCanon a2)), ("pref: " ++ (KayoCanon.kCanon a0)), ("tree: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon AltEval := ⟨__kayo_canon_AltEval⟩
instance : Repr AltEval where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NodeEval (x : NodeEval) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(NodeEval{" ++ String.intercalate ", " [("best_cost: " ++ (KayoCanon.kCanon a2)), ("blocked: " ++ (KayoCanon.kCanon a3)), ("count: " ++ (KayoCanon.kCanon a0)), ("tree: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon NodeEval := ⟨__kayo_canon_NodeEval⟩
instance : Repr NodeEval where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ChildrenAcc (x : ChildrenAcc) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(ChildrenAcc{" ++ String.intercalate ", " [("alive: " ++ (KayoCanon.kCanon a0)), ("blocked: " ++ (KayoCanon.kCanon a4)), ("cost: " ++ (KayoCanon.kCanon a2)), ("count: " ++ (KayoCanon.kCanon a1)), ("memo: " ++ (KayoCanon.kCanon a5)), ("trees: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon ChildrenAcc := ⟨__kayo_canon_ChildrenAcc⟩
instance : Repr ChildrenAcc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_DisambigCtx (x : DisambigCtx) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(DisambigCtx{" ++ String.intercalate ", " [("left_set: " ++ (KayoCanon.kCanon a3)), ("nodes: " ++ (KayoCanon.kCanon a0)), ("prio_set: " ++ (KayoCanon.kCanon a2)), ("prods_by_id: " ++ (KayoCanon.kCanon a1)), ("right_set: " ++ (KayoCanon.kCanon a4))] ++ "})"
instance : KayoCanon DisambigCtx := ⟨__kayo_canon_DisambigCtx⟩
instance : Repr DisambigCtx where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_PackedLoopAcc (x : PackedLoopAcc) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(PackedLoopAcc{" ++ String.intercalate ", " [("alts: " ++ (KayoCanon.kCanon a0)), ("blocked: " ++ (KayoCanon.kCanon a1)), ("memo: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon PackedLoopAcc := ⟨__kayo_canon_PackedLoopAcc⟩
instance : Repr PackedLoopAcc where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.EarleySpec
