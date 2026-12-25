module
public import RegexSpec.RegexDecls
public import RegexSpec.AstCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec
def __kayo_canon_ReBraceQuant (x : ReBraceQuant) : String :=
  match x with
  | .NotQuant => "ctor(ReBraceQuant::NotQuant" ++ String.intercalate ", " [] ++ ")"
  | .Valid a0 a1 a2 => "ctor(ReBraceQuant::Valid(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Invalid => "ctor(ReBraceQuant::Invalid" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon ReBraceQuant := ⟨__kayo_canon_ReBraceQuant⟩
instance : Repr ReBraceQuant where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReGroupHeader (x : ReGroupHeader) : String :=
  match x with
  | .Scoped a0 a1 a2 => "ctor(ReGroupHeader::Scoped(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Inline a0 a1 a2 => "ctor(ReGroupHeader::Inline(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
instance : KayoCanon ReGroupHeader := ⟨__kayo_canon_ReGroupHeader⟩
instance : Repr ReGroupHeader where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReParseFrame (x : ReParseFrame) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(ReParseFrame{" ++ String.intercalate ", " [("alts: " ++ (KayoCanon.kCanon a0)), ("ci: " ++ (KayoCanon.kCanon a2)), ("dot_nl: " ++ (KayoCanon.kCanon a3)), ("group_max_depth: " ++ (KayoCanon.kCanon a5)), ("group_nodes: " ++ (KayoCanon.kCanon a4)), ("prefix: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ReParseFrame := ⟨__kayo_canon_ReParseFrame⟩
instance : Repr ReParseFrame where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReParseState (x : ReParseState) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => "struct(ReParseState{" ++ String.intercalate ", " [("alts: " ++ (KayoCanon.kCanon a1)), ("ci: " ++ (KayoCanon.kCanon a4)), ("dot_nl: " ++ (KayoCanon.kCanon a5)), ("group_max_depth: " ++ (KayoCanon.kCanon a8)), ("group_nodes: " ++ (KayoCanon.kCanon a6)), ("idx: " ++ (KayoCanon.kCanon a0)), ("last: " ++ (KayoCanon.kCanon a3)), ("last_depth: " ++ (KayoCanon.kCanon a9)), ("last_nodes: " ++ (KayoCanon.kCanon a7)), ("prefix: " ++ (KayoCanon.kCanon a2)), ("stack: " ++ (KayoCanon.kCanon a11)), ("stack_len: " ++ (KayoCanon.kCanon a10))] ++ "})"
instance : KayoCanon ReParseState := ⟨__kayo_canon_ReParseState⟩
instance : Repr ReParseState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReParseStep (x : ReParseStep) : String :=
  match x with
  | .More a0 => "ctor(ReParseStep::More(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Done a0 => "ctor(ReParseStep::Done(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon ReParseStep := ⟨__kayo_canon_ReParseStep⟩
instance : Repr ReParseStep where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RePrefixState (x : RePrefixState) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(RePrefixState{" ++ String.intercalate ", " [("best_end: " ++ (KayoCanon.kCanon a4)), ("idx: " ++ (KayoCanon.kCanon a3)), ("prev_non_ascii: " ++ (KayoCanon.kCanon a1)), ("prev_w: " ++ (KayoCanon.kCanon a2)), ("rs: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon RePrefixState := ⟨__kayo_canon_RePrefixState⟩
instance : Repr RePrefixState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RePrefixRes (x : RePrefixRes) : String :=
  match x with
  | .More a0 => "ctor(RePrefixRes::More(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Done a0 => "ctor(RePrefixRes::Done(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon RePrefixRes := ⟨__kayo_canon_RePrefixRes⟩
instance : Repr RePrefixRes where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReStepState (x : ReStepState) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(ReStepState{" ++ String.intercalate ", " [("idx: " ++ (KayoCanon.kCanon a3)), ("prev_non_ascii: " ++ (KayoCanon.kCanon a1)), ("prev_w: " ++ (KayoCanon.kCanon a2)), ("rs: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon ReStepState := ⟨__kayo_canon_ReStepState⟩
instance : Repr ReStepState where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ReStepRes (x : ReStepRes) : String :=
  match x with
  | .More a0 => "ctor(ReStepRes::More(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Done a0 => "ctor(ReStepRes::Done(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon ReStepRes := ⟨__kayo_canon_ReStepRes⟩
instance : Repr ReStepRes where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec.RegexSpec
