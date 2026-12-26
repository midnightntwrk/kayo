module
public import Spec.Types
public import Spec.Ast
public import Spec.Theory
public import Spec.Signature
public import Spec.Values
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_flat_conds (cs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc c => (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_flatten_and c)); pure (acc ++ __k_b_2))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_member_term (me : KorePattern) (c : KorePattern) : (Option KorePattern) :=
  (match c with | (KorePattern.In _ _ x y) => (if (x == me) then (Option.some y) else Option.none) | _ => Option.none)
def __kayo_fn_told_other (th : Theory) (told : KorePattern) (asked : KorePattern) : Outcome (Option Bool) :=
  ((if (told == asked) then (pure (Option.some true)) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_same_value th told asked)); (match __k_scrut_0 with | (Option.some false) => (let __k_scrut_1 := (told, asked); (match __k_scrut_1 with | ((KorePattern.Dv _ _), (KorePattern.Dv _ _)) => (pure (Option.some false)) | _ => (pure Option.none))) | other => (pure other)))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
def __kayo_fn_assumed_sides (th : Theory) (x : KorePattern) (y : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_fl_0 ← (pure (th).assumed); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc p => (let __k_scrut_2 := (acc, p); (match __k_scrut_2 with | ((Option.some _), _) => (pure acc) | (_, (KorePattern.Equals _ _ u v)) => (do let __k_if_3 ← (if (u == x) then pure true else (pure (v == x))); if __k_if_3 then (do let __k_arg_4 ← (if (u == x) then (pure v) else (pure u)); KayoBody.lift (__kayo_fn_told_other th __k_arg_4 y)) else (do let __k_if_5 ← (if (u == y) then pure true else (pure (v == y))); if __k_if_5 then (do let __k_arg_6 ← (if (u == y) then (pure v) else (pure u)); KayoBody.lift (__kayo_fn_told_other th __k_arg_6 x)) else (pure Option.none))) | (_, _) => (pure acc)))) __k_fi_1) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] def __kayo_fn_placed (s : KoreSort) (p : KorePattern) : Outcome KorePattern :=
  ((KayoBody.lift (__kayo_fn_subst_sort_pat [PLACE] [s] p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_assumed_whole (th : Theory) (q : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_fl_0 ← (pure (th).assumed); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc p => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_annotated p)); (match __k_scrut_2 with | Option.none => (pure Option.none) | (Option.some s) => (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_placed s q)); (let here := __k_lv_3; (if (p == here) then (pure (Option.some true)) else (if (p == (KorePattern.Not s here)) then (pure (Option.some false)) else (pure Option.none))))))))) __k_fi_1) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] def __kayo_fn_assumed_truth (th : Theory) (q : KorePattern) : Outcome (Option Bool) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_assumed_whole th q)); (match __k_scrut_0 with | (Option.some b) => (pure (Option.some b)) | Option.none => (match q with | (KorePattern.Equals _ _ x y) => (KayoBody.lift (__kayo_fn_assumed_sides th x y)) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] def __kayo_fn_names_one (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_0)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_one_value th p)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_right_chainIn where
  | call_right_chain (s : KoreSort) (xs : (List KorePattern))
inductive kayo_right_chainOut where
  | ret_right_chain : KorePattern → kayo_right_chainOut
abbrev __kayo_req_right_chain {ε : Type} (s : KoreSort) (xs : (List KorePattern)) : KayoBody kayo_right_chainIn kayo_right_chainOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_right_chain s xs)) fun
    | .ret_right_chain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_right_chain (s : KoreSort) (xs : (List KorePattern)) : KayoBody kayo_right_chainIn kayo_right_chainOut Empty KorePattern :=
  (match xs with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | (x :: rest) => (do let __k_ca_1 ← (do let __k_el_0 ← ((__kayo_req_right_chain s rest)); pure [x, __k_el_0]); pure (KorePattern.And s __k_ca_1)))
def kayo_right_chain_body : kayo_right_chainIn → KayoBody kayo_right_chainIn kayo_right_chainOut Empty kayo_right_chainOut
  | .call_right_chain s xs => do let v ← __kayo_body_right_chain s xs; pure (.ret_right_chain v)
def kayo_right_chain_step (r : kayo_right_chainIn → Outcome kayo_right_chainOut) (s : kayo_right_chainIn) := (kayo_right_chain_body s).run r
theorem kayo_right_chain_fuel_mono : FuelMono (runFuel kayo_right_chain_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_right_chain_body)
def __kayo_fn_right_chain_fuel (fuel : Nat) (s : KoreSort) (xs : (List KorePattern)) : Outcome KorePattern := do
  match ← runFuel kayo_right_chain_step fuel (.call_right_chain s xs) with
  | .ret_right_chain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_right_chain := @__kayo_fn_right_chain_fuel
def __kayo_fn_right_chain (s : KoreSort) (xs : (List KorePattern)) : Outcome KorePattern := __kayo_fn_right_chain_fuel defaultFuel s xs
end
@[expose] def __kayo_fn_assuming (th : Theory) (ps : (List KorePattern)) : Theory :=
  Id.run ((pure ({ th with assumed := ps } : Theory)) : Id Theory)
@[expose] def __kayo_fn_spelled_m8premises (th : Theory) (p : KorePattern) : Outcome KorePattern :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_canon th p)); KayoBody.lift (__kayo_fn_respell_floats th __k_arg_0)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] def __kayo_fn_point_term (me : KorePattern) (c : KorePattern) : (Option KorePattern) :=
  (match c with | (KorePattern.Equals _ _ x y) => (if (x == me) then (Option.some y) else (if (y == me) then (Option.some x) else Option.none)) | _ => Option.none)
@[expose] def __kayo_fn_whole_member (me : KorePattern) (cs : (List KorePattern)) (t : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc c => (if acc then (if ((__kayo_fn_member_term me c) == (Option.some t)) then pure true else (pure ((__kayo_fn_point_term me c) == (Option.some t)))) else pure false)) __k_fi_1) : Id Bool)

end KayoSpec
