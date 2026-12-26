module
public import Spec.BuiltinsIntDecls

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_HVal (x : HVal) : String :=
  match x with
  | .I a0 => "ctor(HVal::I(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .B a0 => "ctor(HVal::B(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .S a0 => "ctor(HVal::S(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .Y a0 => "ctor(HVal::Y(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .E a0 => "ctor(HVal::E(" ++ (KayoCanon.kCanon a0) ++ "))"
instance : KayoCanon HVal := ⟨__kayo_canon_HVal⟩
instance : Repr HVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Answer.build (x : Answer) : KayoCanon.Builder :=
  match x with
  | .Val a0 => kayoChunk "ctor(Answer::Val(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .NoValue => kayoChunk "ctor(Answer::NoValue)"
  | .Past => kayoChunk "ctor(Answer::Past)"
  | .Ticket a0 => kayoChunk "ctor(Answer::Ticket(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk "))"
  | .Choice a0 a1 => kayoChunk "ctor(Answer::Choice(" ++ kayoChunk (KayoCanon.kCanon a0) ++ kayoChunk ", " ++ (kayoChunk "list([" ++ __kayo_canon_Answer_nested0.build a1 ++ kayoChunk "])") ++ kayoChunk "))"
termination_by structural x
def __kayo_canon_Answer_nested0.build (x : (List (String × Answer))) : KayoCanon.Builder :=
  match x with
  | [] => kayoChunk ""
  | a :: xs => KayoCanon.Builder.cons ((__kayo_canon_Answer_nested1.build a)) xs.isEmpty (__kayo_canon_Answer_nested0.build xs)
termination_by structural x
def __kayo_canon_Answer_nested1.build (x : (String × Answer)) : KayoCanon.Builder :=
  match x with
  | (a,c) => kayoChunk "tuple(" ++ kayoChunk (KayoCanon.kCanon a) ++ kayoChunk ", " ++ (__kayo_canon_Answer.build c) ++ kayoChunk ")"
termination_by structural x
end
def __kayo_canon_Answer (x : Answer) : String := (__kayo_canon_Answer.build x).render
instance : KayoCanon Answer := ⟨__kayo_canon_Answer⟩
instance : Repr Answer where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_IntAnswer (x : IntAnswer) : String :=
  match x with
  | .Value a0 => "ctor(IntAnswer::Value(" ++ (KayoCanon.kCanon a0) ++ "))"
  | .NoValue => "ctor(IntAnswer::NoValue)"
  | .Past => "ctor(IntAnswer::Past)"
instance : KayoCanon IntAnswer := ⟨__kayo_canon_IntAnswer⟩
instance : Repr IntAnswer where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
