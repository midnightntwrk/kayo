module
public import Spec.EvalDecls
public import Spec.AstCanon
public import Spec.CheckCanon
public import Spec.ElaborateCanon
public import Spec.EvalBaseCanon
public import Spec.HelpersCanon
public import RegexSpec.AstCanon
public import RegexSpec.RegexCanon
public import Spec.LimitsCanon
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
def __kayo_canon_EvalFlow (x : EvalFlow) : String :=
  match x with
  | .Ok a0 => "ctor(EvalFlow::Ok(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .PropNone => "ctor(EvalFlow::PropNone" ++ String.intercalate ", " [] ++ ")"
  | .PropErr a0 => "ctor(EvalFlow::PropErr(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .SelfTail a0 => "ctor(EvalFlow::SelfTail(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Refused a0 => "ctor(EvalFlow::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Incomplete a0 => "ctor(EvalFlow::Incomplete(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon EvalFlow := ⟨__kayo_canon_EvalFlow⟩
instance : Repr EvalFlow where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_FnMeasure (x : FnMeasure) : String :=
  match x with
  | .mk a0 a1 a2 => "struct(FnMeasure{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("value: " ++ (KayoCanon.kCanon a2))] ++ "})"
instance : KayoCanon FnMeasure := ⟨__kayo_canon_FnMeasure⟩
instance : Repr FnMeasure where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_HookEntry (x : HookEntry) : String :=
  match x with
  | .mk a0 a1 a2 a3 => "struct(HookEntry{" ++ String.intercalate ", " [("args: " ++ (KayoCanon.kCanon a2)), ("hook_ns: " ++ (KayoCanon.kCanon a0)), ("op_name: " ++ (KayoCanon.kCanon a1)), ("res: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon HookEntry := ⟨__kayo_canon_HookEntry⟩
instance : Repr HookEntry where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SealedFn (x : SealedFn) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 => "struct(SealedFn{" ++ String.intercalate ", " [("body: " ++ (KayoCanon.kCanon a6)), ("decreases: " ++ (KayoCanon.kCanon a5)), ("generics: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a2)), ("req: " ++ (KayoCanon.kCanon a4)), ("ret_ty: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon SealedFn := ⟨__kayo_canon_SealedFn⟩
instance : Repr SealedFn where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SealedRule (x : SealedRule) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(SealedRule{" ++ String.intercalate ", " [("diffs: " ++ (KayoCanon.kCanon a5)), ("guarded: " ++ (KayoCanon.kCanon a7)), ("has_params: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("params: " ++ (KayoCanon.kCanon a2)), ("ret_ty: " ++ (KayoCanon.kCanon a3)), ("trans: " ++ (KayoCanon.kCanon a4)), ("wh: " ++ (KayoCanon.kCanon a6))] ++ "})"
instance : KayoCanon SealedRule := ⟨__kayo_canon_SealedRule⟩
instance : Repr SealedRule where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SealedMachine (x : SealedMachine) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 => "struct(SealedMachine{" ++ String.intercalate ", " [("generics: " ++ (KayoCanon.kCanon a1)), ("name: " ++ (KayoCanon.kCanon a0)), ("rls: " ++ (KayoCanon.kCanon a7)), ("ro_tps: " ++ (KayoCanon.kCanon a4)), ("state_owner: " ++ (KayoCanon.kCanon a2)), ("sts: " ++ (KayoCanon.kCanon a5)), ("terminals: " ++ (KayoCanon.kCanon a6)), ("tps: " ++ (KayoCanon.kCanon a3))] ++ "})"
instance : KayoCanon SealedMachine := ⟨__kayo_canon_SealedMachine⟩
instance : Repr SealedMachine where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_SealedMapping (x : SealedMapping) : String :=
  match x with
  | .mk a0 a1 => "struct(SealedMapping{" ++ String.intercalate ", " [("arms: " ++ (KayoCanon.kCanon a1)), ("src_w: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon SealedMapping := ⟨__kayo_canon_SealedMapping⟩
instance : Repr SealedMapping where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_EvalWorld (x : EvalWorld) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => "struct(EvalWorld{" ++ String.intercalate ", " [("caller_measure: " ++ (KayoCanon.kCanon a13)), ("const_steps: " ++ (KayoCanon.kCanon a18)), ("consts: " ++ (KayoCanon.kCanon a0)), ("depth: " ++ (KayoCanon.kCanon a17)), ("enums: " ++ (KayoCanon.kCanon a11)), ("fns: " ++ (KayoCanon.kCanon a1)), ("generic_args: " ++ (KayoCanon.kCanon a14)), ("grammars: " ++ (KayoCanon.kCanon a5)), ("hook_binds: " ++ (KayoCanon.kCanon a12)), ("hooks: " ++ (KayoCanon.kCanon a10)), ("in_rule_mode: " ++ (KayoCanon.kCanon a15)), ("laws: " ++ (KayoCanon.kCanon a3)), ("limits: " ++ (KayoCanon.kCanon a16)), ("machines: " ++ (KayoCanon.kCanon a6)), ("mappings: " ++ (KayoCanon.kCanon a4)), ("ord: " ++ (KayoCanon.kCanon a19)), ("queries: " ++ (KayoCanon.kCanon a2)), ("struct_fields: " ++ (KayoCanon.kCanon a7)), ("tapes_groups: " ++ (KayoCanon.kCanon a8)), ("tokens_groups: " ++ (KayoCanon.kCanon a9))] ++ "})"
instance : KayoCanon EvalWorld := ⟨__kayo_canon_EvalWorld⟩
instance : Repr EvalWorld where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_GuardMemo (x : GuardMemo) : String :=
  match x with
  | .mk a0 a1 a2 a3 a4 a5 => "struct(GuardMemo{" ++ String.intercalate ", " [("depth_memo: " ++ (KayoCanon.kCanon a1)), ("ever_hit_depth: " ++ (KayoCanon.kCanon a4)), ("hit_cycle: " ++ (KayoCanon.kCanon a2)), ("hit_depth: " ++ (KayoCanon.kCanon a3)), ("max_depth: " ++ (KayoCanon.kCanon a5)), ("memo: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon GuardMemo := ⟨__kayo_canon_GuardMemo⟩
instance : Repr GuardMemo where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_RuleFireResult (x : RuleFireResult) : String :=
  match x with
  | .Fired a0 a1 => "ctor(RuleFireResult::Fired(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1)] ++ "))"
  | .NotEnabled => "ctor(RuleFireResult::NotEnabled" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(RuleFireResult::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Incomplete a0 => "ctor(RuleFireResult::Incomplete(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon RuleFireResult := ⟨__kayo_canon_RuleFireResult⟩
instance : Repr RuleFireResult where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_canon_WhereOutcome (x : WhereOutcome) : String :=
  match x with
  | .Matched a0 a1 a2 => "ctor(WhereOutcome::Matched(" ++ String.intercalate ", " [(KayoCanon.kCanon a0), (KayoCanon.kCanon a1), (KayoCanon.kCanon a2)] ++ "))"
  | .Rollback => "ctor(WhereOutcome::Rollback" ++ String.intercalate ", " [] ++ ")"
  | .Refused a0 => "ctor(WhereOutcome::Refused(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Incomplete a0 => "ctor(WhereOutcome::Incomplete(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
instance : KayoCanon WhereOutcome := ⟨__kayo_canon_WhereOutcome⟩
instance : Repr WhereOutcome where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)

end KayoSpec
