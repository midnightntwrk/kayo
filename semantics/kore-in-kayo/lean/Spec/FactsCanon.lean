module
public import Spec.FactsDecls
public import Spec.RefuteCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
mutual
def __kayo_canon_Fm.build (x : Fm) : KayoCanon.Builder :=
  match x with
  | .True => kayoChunk "ctor(Fm::True)"
  | .False => kayoChunk "ctor(Fm::False)"
  | .Same a0 a1 => kayoChunk "ctor(Fm::Same(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .SameId a0 a1 => kayoChunk "ctor(Fm::SameId(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk "))"
  | .Free a0 => kayoChunk "ctor(Fm::Free(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Neg a0 => kayoChunk "ctor(Fm::Neg(" ++ (__kayo_canon_Fm.build a0) ++ kayoChunk "))"
  | .All a0 => kayoChunk "ctor(Fm::All(" ++ (kayoChunk "list([" ++ __kayo_canon_Fm_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Any a0 => kayoChunk "ctor(Fm::Any(" ++ (kayoChunk "list([" ++ __kayo_canon_Fm_nested0.build a0 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_Fm_nested0.build (x : (List Fm)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_Fm.build a)) xs.isEmpty (__kayo_canon_Fm_nested0.build xs)
termination_by structural x
end
def __kayo_canon_Fm (x : Fm) : String := (__kayo_canon_Fm.build x).render
instance : KayoCanon Fm := ⟨__kayo_canon_Fm⟩
instance : Repr Fm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Known (x : Known) : String :=
  match x with
  | .mk a0 a1 => "struct(Known{eg: " ++ (KayoCanon.kCanon a0) ++ ", props: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Known := ⟨__kayo_canon_Known⟩
instance : Repr Known where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
