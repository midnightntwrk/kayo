module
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
  ((do let __k_fl_0 ← (pure (th).assumed); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc p => (match acc with | (Option.some _) => (pure acc) | Option.none => (let __k_scrut_2 := (__kayo_fn_annotated p); (match __k_scrut_2 with | Option.none => (pure Option.none) | (Option.some s) => (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_placed s q)); (let here := __k_lv_3; (if (p == here) then (pure (Option.some true)) else (if (p == (KorePattern.Not s here)) then (pure (Option.some false)) else (pure Option.none))))))))) __k_fi_1) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] section
inductive kayo_assumed_truthIn where
  | call_assumed_truth (th : Theory) (q : KorePattern)
inductive kayo_assumed_truthOut where
  | ret_assumed_truth : (Option Bool) → kayo_assumed_truthOut
abbrev __kayo_req_assumed_truth {ε : Type} (th : Theory) (q : KorePattern) : KayoBody kayo_assumed_truthIn kayo_assumed_truthOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_assumed_truth th q)) fun
    | .ret_assumed_truth v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_assumed_truth (th : Theory) (q : KorePattern) : KayoBody kayo_assumed_truthIn kayo_assumed_truthOut Empty (Option Bool) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_assumed_whole th q)); (match __k_scrut_0 with | (Option.some b) => (pure (Option.some b)) | Option.none => (match q with | (KorePattern.Equals _ _ x y) => (KayoBody.lift (__kayo_fn_assumed_sides th x y)) | (KorePattern.And _ _) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_flatten_and q)); (let cs := __k_lv_1; (if (cs == ([] : List KorePattern)) then (pure Option.none) else (do let __k_fl_2 ← (pure cs); let __k_fi_3 ← (pure (Option.some true)); __k_fl_2.foldlM (fun acc c => (do let __k_scrut_5 ← (do let __k_t2_4 ← ((__kayo_req_assumed_truth th c)); pure (acc, __k_t2_4)); (match __k_scrut_5 with | ((Option.some false), _) => (pure (Option.some false)) | (_, (Option.some false)) => (pure (Option.some false)) | ((Option.some true), (Option.some true)) => (pure (Option.some true)) | _ => (pure Option.none)))) __k_fi_3)))) | _ => (pure Option.none))))
def kayo_assumed_truth_body : kayo_assumed_truthIn → KayoBody kayo_assumed_truthIn kayo_assumed_truthOut Empty kayo_assumed_truthOut
  | .call_assumed_truth th q => do let v ← __kayo_body_assumed_truth th q; pure (.ret_assumed_truth v)
def kayo_assumed_truth_step (r : kayo_assumed_truthIn → Outcome kayo_assumed_truthOut) (s : kayo_assumed_truthIn) := (kayo_assumed_truth_body s).run r
theorem kayo_assumed_truth_fuel_mono : FuelMono (runFuel kayo_assumed_truth_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_assumed_truth_body)
def __kayo_fn_assumed_truth_fuel (fuel : Nat) (th : Theory) (q : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_assumed_truth_step fuel (.call_assumed_truth th q) with
  | .ret_assumed_truth v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_assumed_truth := @__kayo_fn_assumed_truth_fuel
def __kayo_fn_assumed_truth (th : Theory) (q : KorePattern) : Outcome (Option Bool) := __kayo_fn_assumed_truth_fuel defaultFuel th q
end
@[expose] section
inductive kayo_names_oneIn where
  | call_names_one (th : Theory) (p : KorePattern)
inductive kayo_names_oneOut where
  | ret_names_one : Bool → kayo_names_oneOut
abbrev __kayo_req_names_one {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_names_oneIn kayo_names_oneOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_names_one th p)) fun
    | .ret_names_one v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_names_one (th : Theory) (p : KorePattern) : KayoBody kayo_names_oneIn kayo_names_oneOut Empty Bool :=
  (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_0)); if __k_sc_1 then (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_one_value th p)); if __k_sc_2 then pure true else (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_3 then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_4 then pure true else (pure (__kayo_fn_is_coll_ctor (KayoMap.getOr (th).hooks f "")))); if __k_sc_5 then pure true else (if (!(KayoSet.contains (th).funcs f)) then (pure ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value"))) else pure false)); if __k_sc_6 then (do let __k_fl_7 ← (pure ps); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun acc x => (if acc then ((__kayo_req_names_one th x)) else pure false)) __k_fi_8) else pure false) | _ => (pure false))) else pure false)
def kayo_names_one_body : kayo_names_oneIn → KayoBody kayo_names_oneIn kayo_names_oneOut Empty kayo_names_oneOut
  | .call_names_one th p => do let v ← __kayo_body_names_one th p; pure (.ret_names_one v)
def kayo_names_one_step (r : kayo_names_oneIn → Outcome kayo_names_oneOut) (s : kayo_names_oneIn) := (kayo_names_one_body s).run r
theorem kayo_names_one_fuel_mono : FuelMono (runFuel kayo_names_one_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_names_one_body)
def __kayo_fn_names_one_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_names_one_step fuel (.call_names_one th p) with
  | .ret_names_one v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_names_one := @__kayo_fn_names_one_fuel
def __kayo_fn_names_one (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_names_one_fuel defaultFuel th p
end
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
