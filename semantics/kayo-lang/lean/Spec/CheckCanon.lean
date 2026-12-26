module
public import Spec.CheckDecls
public import Spec.AstCanon
public import Spec.ElaborateCanon
public import Spec.EvalBaseCanon
public import Spec.HelpersCanon
public import RegexSpec.AstCanon
public import RegexSpec.RegexCanon
public import Spec.TyformsCanon
public import Spec.UsefulnessCanon
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_canon_Place (x : Place) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(Place{" ++ String.intercalate ", " [("has_emits: " ++ (KayoCanon.kCanon a2)), ("hooks: " ++ (KayoCanon.kCanon a3)), ("in_rule: " ++ (KayoCanon.kCanon a1)), ("in_world1: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Place := ⟨__kayo_canon_Place⟩
instance : Repr Place where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CheckEnv (x : CheckEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => "struct(CheckEnv{" ++ String.intercalate ", " [("active_type_params: " ++ (KayoCanon.kCanon a4)), ("bound_vars: " ++ (KayoCanon.kCanon a12)), ("declared_machines: " ++ (KayoCanon.kCanon a21)), ("enums: " ++ (KayoCanon.kCanon a10)), ("fn_generics: " ++ (KayoCanon.kCanon a8)), ("generics: " ++ (KayoCanon.kCanon a7)), ("hooks: " ++ (KayoCanon.kCanon a19)), ("machine_decls: " ++ (KayoCanon.kCanon a23)), ("machine_items: " ++ (KayoCanon.kCanon a22)), ("nat_bounds: " ++ (KayoCanon.kCanon a5)), ("pending: " ++ (KayoCanon.kCanon a0)), ("place: " ++ (KayoCanon.kCanon a1)), ("private_items: " ++ (KayoCanon.kCanon a2)), ("queries: " ++ (KayoCanon.kCanon a20)), ("seen_tapes_groups: " ++ (KayoCanon.kCanon a14)), ("seen_tokens_groups: " ++ (KayoCanon.kCanon a16)), ("struct_fields: " ++ (KayoCanon.kCanon a9)), ("tapes_groups: " ++ (KayoCanon.kCanon a13)), ("tokens_group_decls: " ++ (KayoCanon.kCanon a18)), ("tokens_group_names: " ++ (KayoCanon.kCanon a17)), ("tokens_groups: " ++ (KayoCanon.kCanon a15)), ("type_params: " ++ (KayoCanon.kCanon a3)), ("typing: " ++ (KayoCanon.kCanon a6)), ("variants: " ++ (KayoCanon.kCanon a11))] ++ "})"
instance : KayoCanon CheckEnv := ⟨__kayo_canon_CheckEnv⟩
instance : Repr CheckEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KChecked (x : KChecked) : String :=
  match x with
  | .mk a0 a1 => "struct(KChecked{" ++ String.intercalate ", " [("env: " ++ (KayoCanon.kCanon a1)), ("prog: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KChecked := ⟨__kayo_canon_KChecked⟩
instance : Repr KChecked where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ModuleCalls (x : ModuleCalls) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(ModuleCalls{" ++ String.intercalate ", " [("calls: " ++ (KayoCanon.kCanon a2)), ("env: " ++ (KayoCanon.kCanon a0)), ("imports: " ++ (KayoCanon.kCanon a3)), ("items: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon ModuleCalls := ⟨__kayo_canon_ModuleCalls⟩
instance : Repr ModuleCalls where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NamedConst (x : NamedConst) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(NamedConst{" ++ String.intercalate ", " [("foreign: " ++ (KayoCanon.kCanon a2)), ("private: " ++ (KayoCanon.kCanon a1)), ("value: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon NamedConst := ⟨__kayo_canon_NamedConst⟩
instance : Repr NamedConst where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NatForm_m5check (x : NatForm_m5check) : String :=
  match x with
  | .mk a0 a1 => "struct(NatForm_m5check{" ++ String.intercalate ", " [("constant: " ++ (KayoCanon.kCanon a0)), ("terms: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon NatForm_m5check := ⟨__kayo_canon_NatForm_m5check⟩
instance : Repr NatForm_m5check where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_NatScope (x : NatScope) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(NatScope{" ++ String.intercalate ", " [("consts: " ++ (KayoCanon.kCanon a0)), ("fns: " ++ (KayoCanon.kCanon a3)), ("leaky: " ++ (KayoCanon.kCanon a5)), ("machine_states: " ++ (KayoCanon.kCanon a2)), ("private_ref: " ++ (KayoCanon.kCanon a4)), ("types: " ++ (KayoCanon.kCanon a1))] ++ "})"
instance : KayoCanon NatScope := ⟨__kayo_canon_NatScope⟩
instance : Repr NatScope where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_V2Decls (x : V2Decls) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 => "struct(V2Decls{" ++ String.intercalate ", " [("abis: " ++ (KayoCanon.kCanon a0)), ("effects: " ++ (KayoCanon.kCanon a1)), ("fns: " ++ (KayoCanon.kCanon a7)), ("groups: " ++ (KayoCanon.kCanon a8)), ("kinds: " ++ (KayoCanon.kCanon a3)), ("machines: " ++ (KayoCanon.kCanon a2)), ("rel_flags: " ++ (KayoCanon.kCanon a6)), ("relations: " ++ (KayoCanon.kCanon a5)), ("variants: " ++ (KayoCanon.kCanon a4))] ++ "})"
instance : KayoCanon V2Decls := ⟨__kayo_canon_V2Decls⟩
instance : Repr V2Decls where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
