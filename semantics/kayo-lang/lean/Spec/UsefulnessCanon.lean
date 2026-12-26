module
public import Spec.UsefulnessDecls
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
mutual
def __kayo_canon_MPat.build (x : MPat) : KayoCanon.Builder :=
  match x with
  | .Wild => kayoChunk "ctor(MPat::Wild)"
  | .Ctor a0 a1 => kayoChunk "ctor(MPat::Ctor(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_MPat_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
  | .Rec a0 a1 => kayoChunk "ctor(MPat::Rec(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_MPat_nested1.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_MPat_nested0.build (x : (List MPat)) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_MPat.build a)) xs.isEmpty (__kayo_canon_MPat_nested0.build xs)
termination_by structural x
def __kayo_canon_MPat_nested1.build (x : (List (String × MPat))) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_MPat_nested2.build a)) xs.isEmpty (__kayo_canon_MPat_nested1.build xs)
termination_by structural x
def __kayo_canon_MPat_nested2.build (x : (String × MPat)) : KayoCanon.Builder :=
  match x with
  | (a,c) => kayoChunk "tuple(" ++ kayoChunk (KayoCanon.kCanon a) ++ kayoChunk ", " ++ (__kayo_canon_MPat.build c) ++ kayoChunk ")"
termination_by structural x
end
def __kayo_canon_MPat (x : MPat) : String := (__kayo_canon_MPat.build x).render
instance : KayoCanon MPat := ⟨__kayo_canon_MPat⟩
instance : Repr MPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
