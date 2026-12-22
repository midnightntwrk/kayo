module
public import Spec.EvalBaseDecls
public import Spec.AstCanon
public import Spec.HelpersCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_canon_CfgAction (x : CfgAction) : String :=
  match x with
  | .Ctor a0 a1 a2 => "ctor(CfgAction::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .UnitCtor a0 a1 => "ctor(CfgAction::UnitCtor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Pass a0 => "ctor(CfgAction::Pass(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .OptNone => "ctor(CfgAction::OptNone" ++ String.intercalate ", " [] ++ ")"
  | .OptSome => "ctor(CfgAction::OptSome" ++ String.intercalate ", " [] ++ ")"
  | .ListNil => "ctor(CfgAction::ListNil" ++ String.intercalate ", " [] ++ ")"
  | .ListSingle => "ctor(CfgAction::ListSingle" ++ String.intercalate ", " [] ++ ")"
  | .ListSnoc => "ctor(CfgAction::ListSnoc" ++ String.intercalate ", " [] ++ ")"
  | .ListSnocSep => "ctor(CfgAction::ListSnocSep" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon CfgAction := ⟨__kayo_canon_CfgAction⟩
instance : Repr CfgAction where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CfgSym (x : CfgSym) : String :=
  match x with
  | .Lit a0 => "ctor(CfgSym::Lit(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Tok a0 => "ctor(CfgSym::Tok(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Nt a0 => "ctor(CfgSym::Nt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon CfgSym := ⟨__kayo_canon_CfgSym⟩
instance : Repr CfgSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CfgRule (x : CfgRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(CfgRule{" ++ String.intercalate ", " [("action: " ++ (KayoCanon.kCanon a2)), ("assoc: " ++ (KayoCanon.kCanon a4)), ("lhs: " ++ (KayoCanon.kCanon a0)), ("prec: " ++ (KayoCanon.kCanon a3)), ("rhs: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CfgRule := ⟨__kayo_canon_CfgRule⟩
instance : Repr CfgRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ObjTokSpec (x : ObjTokSpec) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(ObjTokSpec{" ++ String.intercalate ", " [("is_skip: " ++ (KayoCanon.kCanon a4)), ("name: " ++ (KayoCanon.kCanon a0)), ("pat: " ++ (KayoCanon.kCanon a2)), ("scope: " ++ (KayoCanon.kCanon a3)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjTokSpec := ⟨__kayo_canon_ObjTokSpec⟩
instance : Repr ObjTokSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ObjGrammar (x : ObjGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(ObjGrammar{" ++ String.intercalate ", " [("highlight_lits: " ++ (KayoCanon.kCanon a5)), ("lit_list: " ++ (KayoCanon.kCanon a6)), ("lits: " ++ (KayoCanon.kCanon a4)), ("rules: " ++ (KayoCanon.kCanon a2)), ("start_nt: " ++ (KayoCanon.kCanon a0)), ("tok_prec: " ++ (KayoCanon.kCanon a3)), ("toks: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjGrammar := ⟨__kayo_canon_ObjGrammar⟩
instance : Repr ObjGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_LrAction (x : LrAction) : String :=
  match x with
  | .Shift a0 => "ctor(LrAction::Shift(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Reduce a0 => "ctor(LrAction::Reduce(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Accept => "ctor(LrAction::Accept" ++ String.intercalate ", " [] ++ ")"
  | .Conflict => "ctor(LrAction::Conflict" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon LrAction := ⟨__kayo_canon_LrAction⟩
instance : Repr LrAction where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_LrTable (x : LrTable) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(LrTable{" ++ String.intercalate ", " [("action: " ++ (KayoCanon.kCanon a1)), ("goto: " ++ (KayoCanon.kCanon a2)), ("rules: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon LrTable := ⟨__kayo_canon_LrTable⟩
instance : Repr LrTable where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_Re (x : Re) : String :=
  match x with
  | .Empty => "ctor(Re::Empty" ++ String.intercalate ", " [] ++ ")"
  | .Eps => "ctor(Re::Eps" ++ String.intercalate ", " [] ++ ")"
  | .Byte a0 => "ctor(Re::Byte(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Class a0 a1 => "ctor(Re::Class(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Utf8Mb => "ctor(Re::Utf8Mb" ++ String.intercalate ", " [] ++ ")"
  | .Utf8MbExcept a0 => "ctor(Re::Utf8MbExcept(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Utf8Ws a0 => "ctor(Re::Utf8Ws(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Utf8Tail a0 a1 a2 => "ctor(Re::Utf8Tail(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Utf8TailExcept a0 a1 a2 a3 => "ctor(Re::Utf8TailExcept(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2), (KayoCanon.kCanon a3)] ++ "))"
  | .StartAnchor => "ctor(Re::StartAnchor" ++ String.intercalate ", " [] ++ ")"
  | .EndAnchor => "ctor(Re::EndAnchor" ++ String.intercalate ", " [] ++ ")"
  | .WordBoundary a0 => "ctor(Re::WordBoundary(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Seq a0 a1 => "ctor(Re::Seq(" ++ String.intercalate ", " [(__kayo_canon_Re a0), (__kayo_canon_Re a1)] ++ "))"
  | .Alt a0 a1 => "ctor(Re::Alt(" ++ String.intercalate ", " [(__kayo_canon_Re a0), (__kayo_canon_Re a1)] ++ "))"
  | .Star a0 => "ctor(Re::Star(" ++ String.intercalate ", " [(__kayo_canon_Re a0)] ++ "))"
  | .Plus a0 => "ctor(Re::Plus(" ++ String.intercalate ", " [(__kayo_canon_Re a0)] ++ "))"
termination_by structural x
end
instance : KayoCanon Re := ⟨__kayo_canon_Re⟩
instance : Repr Re where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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

end KayoSpec
