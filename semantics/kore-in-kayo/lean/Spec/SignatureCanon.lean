module
public import Spec.SignatureDecls
public import Spec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_SymInfo (x : SymInfo) : String :=
  match x with
  | .Sym a0 a1 a2 => "ctor(SymInfo::Sym(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon SymInfo := ⟨__kayo_canon_SymInfo⟩
instance : Repr SymInfo where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SortInfo (x : SortInfo) : String :=
  match x with
  | .Sort a0 a1 a2 => "ctor(SortInfo::Sort(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon SortInfo := ⟨__kayo_canon_SortInfo⟩
instance : Repr SortInfo where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Sig (x : Sig) : String :=
  match x with
  | .mk a0 a1 => "struct(Sig{" ++ String.intercalate ", " [("sorts: " ++ (KayoCanon.kCanon a0)), ("symbols: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Sig := ⟨__kayo_canon_Sig⟩
instance : Repr Sig where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
