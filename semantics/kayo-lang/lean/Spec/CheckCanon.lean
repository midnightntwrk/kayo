module
public import Spec.CheckDecls
public import Spec.AstCanon
public import Spec.ElaborateCanon
public import Spec.EvalBaseCanon
public import Spec.HelpersCanon
public import RegexSpec.AstCanon
public import RegexSpec.RegexCanon
public import Spec.TyformsCanon
public import Spec.VerifyCanon

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_canon_CheckedRule (x : CheckedRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(CheckedRule{" ++ String.intercalate ", " [("from_state: " ++ (KayoCanon.kCanon a1)), ("has_params: " ++ (KayoCanon.kCanon a0)), ("is_guarded: " ++ (KayoCanon.kCanon a3)), ("param_tys: " ++ (KayoCanon.kCanon a5)), ("ret_ty: " ++ (KayoCanon.kCanon a4)), ("to_states: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon CheckedRule := ⟨__kayo_canon_CheckedRule⟩
instance : Repr CheckedRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CheckedMachine (x : CheckedMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(CheckedMachine{" ++ String.intercalate ", " [("has_emits: " ++ (KayoCanon.kCanon a5)), ("hooks: " ++ (KayoCanon.kCanon a6)), ("rule_decls: " ++ (KayoCanon.kCanon a4)), ("rules: " ++ (KayoCanon.kCanon a3)), ("sts: " ++ (KayoCanon.kCanon a1)), ("terminals: " ++ (KayoCanon.kCanon a2)), ("tps: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CheckedMachine := ⟨__kayo_canon_CheckedMachine⟩
instance : Repr CheckedMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_CheckEnv (x : CheckEnv) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 => "struct(CheckEnv{" ++ String.intercalate ", " [("active_type_params: " ++ (KayoCanon.kCanon a5)), ("any_nat: " ++ (KayoCanon.kCanon a2)), ("bound_vars: " ++ (KayoCanon.kCanon a16)), ("declared_machines: " ++ (KayoCanon.kCanon a29)), ("effect_ops: " ++ (KayoCanon.kCanon a24)), ("enclosing_fn: " ++ (KayoCanon.kCanon a35)), ("enums: " ++ (KayoCanon.kCanon a13)), ("expected_ty: " ++ (KayoCanon.kCanon a38)), ("fn_args: " ++ (KayoCanon.kCanon a27)), ("fn_calls: " ++ (KayoCanon.kCanon a34)), ("fn_generics: " ++ (KayoCanon.kCanon a9)), ("fns_ret: " ++ (KayoCanon.kCanon a26)), ("generic_fns: " ++ (KayoCanon.kCanon a28)), ("generics: " ++ (KayoCanon.kCanon a8)), ("hooks: " ++ (KayoCanon.kCanon a23)), ("infers_nats: " ++ (KayoCanon.kCanon a36)), ("local_types: " ++ (KayoCanon.kCanon a15)), ("machine_decls: " ++ (KayoCanon.kCanon a31)), ("machine_emits: " ++ (KayoCanon.kCanon a32)), ("machine_items: " ++ (KayoCanon.kCanon a30)), ("machines: " ++ (KayoCanon.kCanon a33)), ("nat_bounds: " ++ (KayoCanon.kCanon a6)), ("open_depth: " ++ (KayoCanon.kCanon a37)), ("pending: " ++ (KayoCanon.kCanon a0)), ("private_items: " ++ (KayoCanon.kCanon a3)), ("queries: " ++ (KayoCanon.kCanon a25)), ("recovering: " ++ (KayoCanon.kCanon a1)), ("resource_floor: " ++ (KayoCanon.kCanon a10)), ("seen_tapes_groups: " ++ (KayoCanon.kCanon a18)), ("seen_tokens_groups: " ++ (KayoCanon.kCanon a20)), ("struct_fields: " ++ (KayoCanon.kCanon a12)), ("struct_kinds: " ++ (KayoCanon.kCanon a11)), ("tapes_groups: " ++ (KayoCanon.kCanon a17)), ("tokens_group_decls: " ++ (KayoCanon.kCanon a22)), ("tokens_group_names: " ++ (KayoCanon.kCanon a21)), ("tokens_groups: " ++ (KayoCanon.kCanon a19)), ("type_params: " ++ (KayoCanon.kCanon a4)), ("typing: " ++ (KayoCanon.kCanon a7)), ("variants: " ++ (KayoCanon.kCanon a14))] ++ "})"
instance : KayoCanon CheckEnv := ⟨__kayo_canon_CheckEnv⟩
instance : Repr CheckEnv where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GrammarCheckCtx (x : GrammarCheckCtx) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(GrammarCheckCtx{" ++ String.intercalate ", " [("nt_params: " ++ (KayoCanon.kCanon a2)), ("nt_types: " ++ (KayoCanon.kCanon a1)), ("tok_types: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GrammarCheckCtx := ⟨__kayo_canon_GrammarCheckCtx⟩
instance : Repr GrammarCheckCtx where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_KChecked (x : KChecked) : String :=
  match x with
  | .mk a0 a1 => "struct(KChecked{" ++ String.intercalate ", " [("env: " ++ (KayoCanon.kCanon a1)), ("prog: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon KChecked := ⟨__kayo_canon_KChecked⟩
instance : Repr KChecked where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
mutual
def __kayo_canon_MPat (x : MPat) : String :=
  match x with
  | .Wild => "ctor(MPat::Wild" ++ String.intercalate ", " [] ++ ")"
  | .Ctor a0 a1 => "ctor(MPat::Ctor(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested0 a1) ++ "])" )] ++ "))"
  | .Rec a0 a1 => "ctor(MPat::Rec(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), ("list([" ++ String.intercalate ", " (__kayo_canon_MPat_nested1 a1) ++ "])" )] ++ "))"
termination_by structural x
def __kayo_canon_MPat_nested0 (x : (List MPat)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat a) :: __kayo_canon_MPat_nested0 xs
termination_by structural x
def __kayo_canon_MPat_nested1 (x : (List (String × MPat))) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_MPat_nested2 a) :: __kayo_canon_MPat_nested1 xs
termination_by structural x
def __kayo_canon_MPat_nested2 (x : (String × MPat)) : String :=
  match x with
  | (a,c) => "tuple(" ++ (KayoCanon.kCanon a) ++ ", " ++ (__kayo_canon_MPat c) ++ ")"
termination_by structural x
end
instance : KayoCanon MPat := ⟨__kayo_canon_MPat⟩
instance : Repr MPat where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_ModuleCalls (x : ModuleCalls) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 => "struct(ModuleCalls{" ++ String.intercalate ", " [("calls: " ++ (KayoCanon.kCanon a3)), ("env: " ++ (KayoCanon.kCanon a0)), ("fns: " ++ (KayoCanon.kCanon a1)), ("imports: " ++ (KayoCanon.kCanon a4)), ("machines: " ++ (KayoCanon.kCanon a2))] ++ "})"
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
mutual
def __kayo_canon_SubValShape (x : SubValShape) : String :=
  match x with
  | .Plain => "ctor(SubValShape::Plain" ++ String.intercalate ", " [] ++ ")"
  | .Absent => "ctor(SubValShape::Absent" ++ String.intercalate ", " [] ++ ")"
  | .Run => "ctor(SubValShape::Run" ++ String.intercalate ", " [] ++ ")"
  | .Sub a0 a1 => "ctor(SubValShape::Sub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .OptSub a0 a1 => "ctor(SubValShape::OptSub(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .Tuple a0 => "ctor(SubValShape::Tuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_SubValShape_nested0 a0) ++ "])" )] ++ "))"
  | .OptTuple a0 => "ctor(SubValShape::OptTuple(" ++ String.intercalate ", " [("list([" ++ String.intercalate ", " (__kayo_canon_SubValShape_nested0 a0) ++ "])" )] ++ "))"
  | .MapOf a0 => "ctor(SubValShape::MapOf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .PoolOf a0 => "ctor(SubValShape::PoolOf(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
termination_by structural x
def __kayo_canon_SubValShape_nested0 (x : (List SubValShape)) : List String :=
  match x with
  | [] => []
  | a :: xs => (__kayo_canon_SubValShape a) :: __kayo_canon_SubValShape_nested0 xs
termination_by structural x
end
instance : KayoCanon SubValShape := ⟨__kayo_canon_SubValShape⟩
instance : Repr SubValShape where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_V2Decls (x : V2Decls) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(V2Decls{" ++ String.intercalate ", " [("abis: " ++ (KayoCanon.kCanon a0)), ("fns: " ++ (KayoCanon.kCanon a6)), ("groups: " ++ (KayoCanon.kCanon a7)), ("kinds: " ++ (KayoCanon.kCanon a2)), ("machines: " ++ (KayoCanon.kCanon a1)), ("rel_flags: " ++ (KayoCanon.kCanon a5)), ("relations: " ++ (KayoCanon.kCanon a4)), ("variants: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon V2Decls := ⟨__kayo_canon_V2Decls⟩
instance : Repr V2Decls where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
