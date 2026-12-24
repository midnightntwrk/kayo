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
  | .I a0 => "ctor(HVal::I(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .B a0 => "ctor(HVal::B(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .S a0 => "ctor(HVal::S(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Y a0 => "ctor(HVal::Y(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .E a0 => "ctor(HVal::E(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon HVal := ⟨__kayo_canon_HVal⟩
instance : Repr HVal where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Answer (x : Answer) : String :=
  match x with
  | .Val a0 => "ctor(Answer::Val(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoValue => "ctor(Answer::NoValue" ++ String.intercalate ", " [] ++ ")"
  | .Past => "ctor(Answer::Past" ++ String.intercalate ", " [] ++ ")"
  | .Ticket a0 => "ctor(Answer::Ticket(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Choice a0 a1 => "ctor(Answer::Choice(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_Answer_nested0 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_Answer_nested0 (x : (List (String × Answer))) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_Answer_nested1 a) :: __kayo_canon_Answer_nested0 xs
termination_by structural x
def __kayo_canon_Answer_nested1 (x : (String × Answer)) : String :=
  match x with
  | (a,c) => "tuple(" ++ (KayoCanon.kCanon a) ++ ", " ++ (__kayo_canon_Answer c) ++ ")"
termination_by structural x
end
instance : KayoCanon Answer := ⟨__kayo_canon_Answer⟩
instance : Repr Answer where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_IntAnswer (x : IntAnswer) : String :=
  match x with
  | .Value a0 => "ctor(IntAnswer::Value(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NoValue => "ctor(IntAnswer::NoValue" ++ String.intercalate ", " [] ++ ")"
  | .Past => "ctor(IntAnswer::Past" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon IntAnswer := ⟨__kayo_canon_IntAnswer⟩
instance : Repr IntAnswer where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
