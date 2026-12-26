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
def __kayo_canon_Classes (x : Classes) : String :=
  match x with
  | .mk a0 a1 => "struct(Classes{clash: " ++ (KayoCanon.kCanon a1) ++ ", reps: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Classes := ⟨__kayo_canon_Classes⟩
instance : Repr Classes where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Fm.build (x : Fm) : KayoCanon.Builder :=
  match x with
  | .True => kayoChunk "ctor(Fm::True)"
  | .False => kayoChunk "ctor(Fm::False)"
  | .Same a0 a1 a2 a3 => kayoChunk "ctor(Fm::Same(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a1) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a2) ++ kayoChunk ", " ++ kayoChunk (KayoCanon.kCanon a3) ++ kayoChunk "))"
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
  | .mk a0 a1 a2 a3 => "struct(Known{apart: " ++ (KayoCanon.kCanon a2) ++ ", joined: " ++ (KayoCanon.kCanon a1) ++ ", props: " ++ (KayoCanon.kCanon a3) ++ ", reps: " ++ (KayoCanon.kCanon a0) ++ "})"
instance : KayoCanon Known := ⟨__kayo_canon_Known⟩
instance : Repr Known where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Node (x : Node) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(Node{args: " ++ (KayoCanon.kCanon a2) ++ ", head: " ++ (KayoCanon.kCanon a1) ++ ", key: " ++ (KayoCanon.kCanon a0) ++ ", one: " ++ (KayoCanon.kCanon a4) ++ ", pat: " ++ (KayoCanon.kCanon a3) ++ ", way: " ++ (KayoCanon.kCanon a5) ++ "})"
instance : KayoCanon Node := ⟨__kayo_canon_Node⟩
instance : Repr Node where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Pass (x : Pass) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Pass{clash: " ++ (KayoCanon.kCanon a3) ++ ", held: " ++ (KayoCanon.kCanon a2) ++ ", reps: " ++ (KayoCanon.kCanon a0) ++ ", sigs: " ++ (KayoCanon.kCanon a1) ++ "})"
instance : KayoCanon Pass := ⟨__kayo_canon_Pass⟩
instance : Repr Pass where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
