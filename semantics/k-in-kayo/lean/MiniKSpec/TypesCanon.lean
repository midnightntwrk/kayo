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
def __kayo_canon_KAst.build (x : KAst) : KayoCanon.Builder :=
  match x with
  | .Rule a0 a1 => kayoChunk "ctor(KAst::Rule(" ++ (__kayo_canon_KAst.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KAst.build a1) ++ kayoChunk "))"
  | .Add a0 a1 => kayoChunk "ctor(KAst::Add(" ++ (__kayo_canon_KAst.build a0) ++ kayoChunk ", " ++ (__kayo_canon_KAst.build a1) ++ kayoChunk "))"
  | .Lit a0 => kayoChunk "ctor(KAst::Lit(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Var a0 => kayoChunk "ctor(KAst::Var(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
termination_by structural x
end
def __kayo_canon_KAst (x : KAst) : String := (__kayo_canon_KAst.build x).render
instance : KayoCanon KAst := ⟨__kayo_canon_KAst⟩
instance : Repr KAst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.MiniKSpec
