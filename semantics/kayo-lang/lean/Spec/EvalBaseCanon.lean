module
public import Spec.EvalBaseDecls
public import Spec.AstCanon
public import Spec.HelpersCanon
public import RegexSpec.AstCanon
public import RegexSpec.RegexCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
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
  | .SelfNt a0 => "ctor(CfgSym::SelfNt(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .NtCall a0 a1 => "ctor(CfgSym::NtCall(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
instance : KayoCanon CfgSym := ⟨__kayo_canon_CfgSym⟩
instance : Repr CfgSym where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CfgRule (x : CfgRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CfgRule{" ++ String.intercalate ", " [("action: " ++ (KayoCanon.kCanon a2)), ("assoc: " ++ (KayoCanon.kCanon a4)), ("binds: " ++ (KayoCanon.kCanon a5)), ("guard: " ++ (KayoCanon.kCanon a6)), ("lhs: " ++ (KayoCanon.kCanon a0)), ("prec: " ++ (KayoCanon.kCanon a3)), ("rhs: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon CfgRule := ⟨__kayo_canon_CfgRule⟩
instance : Repr CfgRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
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
def __kayo_canon_ObjTokSpec (x : ObjTokSpec) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(ObjTokSpec{" ++ String.intercalate ", " [("compiled_re: " ++ (KayoCanon.kCanon a3)), ("is_skip: " ++ (KayoCanon.kCanon a5)), ("name: " ++ (KayoCanon.kCanon a0)), ("pat: " ++ (KayoCanon.kCanon a2)), ("scope: " ++ (KayoCanon.kCanon a4)), ("ty: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjTokSpec := ⟨__kayo_canon_ObjTokSpec⟩
instance : Repr ObjTokSpec where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ObjGrammar (x : ObjGrammar) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => "struct(ObjGrammar{" ++ String.intercalate ", " [("base_rules_by_nt: " ++ (KayoCanon.kCanon a3)), ("helper_nts: " ++ (KayoCanon.kCanon a5)), ("highlight_lits: " ++ (KayoCanon.kCanon a9)), ("lit_list: " ++ (KayoCanon.kCanon a10)), ("lits: " ++ (KayoCanon.kCanon a8)), ("lr: " ++ (KayoCanon.kCanon a11)), ("lr_rules_by_nt: " ++ (KayoCanon.kCanon a4)), ("nt_params: " ++ (KayoCanon.kCanon a6)), ("rules: " ++ (KayoCanon.kCanon a2)), ("start_nt: " ++ (KayoCanon.kCanon a0)), ("tok_prec: " ++ (KayoCanon.kCanon a7)), ("toks: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ObjGrammar := ⟨__kayo_canon_ObjGrammar⟩
instance : Repr ObjGrammar where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
