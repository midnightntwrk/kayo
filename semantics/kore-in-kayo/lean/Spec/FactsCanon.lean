module
public import Spec.FactsDecls
public import Spec.AstCanon
public import Spec.BuiltinsCollCanon
public import Spec.BuiltinsFloatCanon
public import Spec.BuiltinsIntCanon
public import Spec.BuiltinsJsonCanon
public import Spec.BuiltinsRangemapCanon
public import Spec.BuiltinsScalarCanon
public import Spec.BuiltinsWorldCanon
public import Spec.EvalCanon
public import Spec.HookViewsCanon
public import Spec.HooksCanon
public import Spec.LooseCanon
public import Spec.MatchingCanon
public import Spec.MintWidthCanon
public import Spec.NormalizeCanon
public import Spec.OverloadCanon
public import Spec.RefuteCanon
public import Spec.RefuteHooksCanon
public import Spec.SignatureCanon
public import Spec.TheoryCanon
public import Spec.UnwrittenCanon
public import Spec.ValidateCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_Classes (x : Classes) : String :=
  match x with
  | .mk a0 a1 => "struct(Classes{" ++ String.intercalate ", " [("clash: " ++ (KayoCanon.kCanon a1)), ("reps: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Classes := ⟨__kayo_canon_Classes⟩
instance : Repr Classes where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Fm (x : Fm) : String :=
  match x with
  | .True => "ctor(Fm::True" ++ String.intercalate ", " [] ++ ")"
  | .False => "ctor(Fm::False" ++ String.intercalate ", " [] ++ ")"
  | .Same a0 a1 a2 a3 => "ctor(Fm::Same(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .Free a0 => "ctor(Fm::Free(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Neg a0 => "ctor(Fm::Neg(" ++ String.intercalate ", " [(__kayo_canon_Fm a0)] ++ "))"
  | .All a0 => "ctor(Fm::All(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_Fm_nested0 a0) ++ "])" )] ++ "))"
  | .Any a0 => "ctor(Fm::Any(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_Fm_nested0 a0) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_Fm_nested0 (x : (List Fm)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_Fm a) :: __kayo_canon_Fm_nested0 xs
termination_by structural x
end
instance : KayoCanon Fm := ⟨__kayo_canon_Fm⟩
instance : Repr Fm where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Known (x : Known) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Known{" ++ String.intercalate ", " [("apart: " ++ (KayoCanon.kCanon a2)), ("joined: " ++ (KayoCanon.kCanon a1)), ("props: " ++ (KayoCanon.kCanon a3)), ("reps: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Known := ⟨__kayo_canon_Known⟩
instance : Repr Known where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Node (x : Node) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(Node{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("head: " ++ (KayoCanon.kCanon a1)), ("key: " ++ (KayoCanon.kCanon a0)), ("one: " ++ (KayoCanon.kCanon a4)), ("pat: " ++ (KayoCanon.kCanon a3)), ("way: " ++ (KayoCanon.kCanon a5))] ++ "})"
instance : KayoCanon Node := ⟨__kayo_canon_Node⟩
instance : Repr Node where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_Pass (x : Pass) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Pass{" ++ String.intercalate ", " [("clash: " ++ (KayoCanon.kCanon a3)), ("held: " ++ (KayoCanon.kCanon a2)), ("reps: " ++ (KayoCanon.kCanon a0)), ("sigs: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon Pass := ⟨__kayo_canon_Pass⟩
instance : Repr Pass where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
