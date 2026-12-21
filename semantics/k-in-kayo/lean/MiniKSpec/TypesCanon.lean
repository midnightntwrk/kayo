module
public import MiniKSpec.TypesDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.MiniKSpec
mutual
def __kayo_canon_KAst (x : KAst) : String :=
  match x with
  | .Rule a0 a1 => "ctor(KAst::Rule(" ++ String.intercalate ", " [(__kayo_canon_KAst a0), (__kayo_canon_KAst a1)] ++ "))"
  | .Add a0 a1 => "ctor(KAst::Add(" ++ String.intercalate ", " [(__kayo_canon_KAst a0), (__kayo_canon_KAst a1)] ++ "))"
  | .Lit a0 => "ctor(KAst::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Var a0 => "ctor(KAst::Var(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
end
instance : KayoCanon KAst := ⟨__kayo_canon_KAst⟩
instance : Repr KAst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.MiniKSpec
