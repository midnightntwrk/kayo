module
public import EarleySpec.EarleyDecls
public import EarleySpec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec
def __kayo_canon_EarleyItem (x : EarleyItem) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(EarleyItem{" ++ String.intercalate ", " [("dot: " ++ (KayoCanon.kCanon a1)), ("node: " ++ (KayoCanon.kCanon a3)), ("origin: " ++ (KayoCanon.kCanon a2)), ("prod_id: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon EarleyItem := ⟨__kayo_canon_EarleyItem⟩
instance : Repr EarleyItem where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ColState (x : ColState) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(ColState{" ++ String.intercalate ", " [("completed: " ++ (KayoCanon.kCanon a3)), ("items: " ++ (KayoCanon.kCanon a0)), ("predicted: " ++ (KayoCanon.kCanon a2)), ("waiting: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ColState := ⟨__kayo_canon_ColState⟩
instance : Repr ColState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NodeKind (x : NodeKind) : String :=
  match x with
  | .TokK a0 a1 => "ctor(NodeKind::TokK(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .SymK a0 a1 a2 => "ctor(NodeKind::SymK(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .InterK a0 a1 a2 a3 => "ctor(NodeKind::InterK(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
instance : KayoCanon NodeKind := ⟨__kayo_canon_NodeKind⟩
instance : Repr NodeKind where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SppfState (x : SppfState) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(SppfState{" ++ String.intercalate ", " [("inter_map: " ++ (KayoCanon.kCanon a4)), ("inter_pairs: " ++ (KayoCanon.kCanon a6)), ("kinds: " ++ (KayoCanon.kCanon a1)), ("next_id: " ++ (KayoCanon.kCanon a0)), ("sym_map: " ++ (KayoCanon.kCanon a3)), ("sym_packed: " ++ (KayoCanon.kCanon a5)), ("tok_map: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon SppfState := ⟨__kayo_canon_SppfState⟩
instance : Repr SppfState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ColWork (x : ColWork) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(ColWork{" ++ String.intercalate ", " [("col: " ++ (KayoCanon.kCanon a0)), ("next_seeds: " ++ (KayoCanon.kCanon a2)), ("queue: " ++ (KayoCanon.kCanon a1)), ("sppf: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon ColWork := ⟨__kayo_canon_ColWork⟩
instance : Repr ColWork where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GrammarIndex (x : GrammarIndex) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(GrammarIndex{" ++ String.intercalate ", " [("nulls: " ++ (KayoCanon.kCanon a2)), ("prods_by_id: " ++ (KayoCanon.kCanon a0)), ("prods_by_lhs: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon GrammarIndex := ⟨__kayo_canon_GrammarIndex⟩
instance : Repr GrammarIndex where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.EarleySpec
