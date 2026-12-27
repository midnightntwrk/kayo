module
public import Spec.MatchingCmp
public import Spec.MatchingCanon
public import Spec.Egraph
public import Spec.BuiltinsRangemap
public import Spec.BuiltinsToken

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_cc_close (pol : SemPolicy) (eg : EGraph) : Outcome EGraph :=
  ((KayoBody.lift (__kayo_fn_eg_saturate pol eg)) : KayoBody Unit Unit Empty EGraph).run (fun _ => .timeout)
def __kayo_fn_cc_find (eg : EGraph) (id : Int) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_eg_find eg id)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_cc_union (eg : EGraph) (a : Int) (b : Int) : Outcome EGraph :=
  ((KayoBody.lift (__kayo_fn_eg_add_eq eg a b)) : KayoBody Unit Unit Empty EGraph).run (fun _ => .timeout)
def __kayo_fn_direct_univ_eq_side (l : KorePattern) (r : KorePattern) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars r)); pure (!__k_nb_0)); if __k_sc_1 then (pure (r == b)) else pure false); if __k_sc_2 then (match l with | (KorePattern.App (KoreApp.App f fs [(KorePattern.ElemVar _)])) => (match a with | (KorePattern.App (KoreApp.App g gs [arg])) => (do let __k_sc_3 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_3 then (pure (arg == b)) else pure false) | _ => (pure false)) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_ground_eq_pairsIn where
  | call_ground_eq_pairs (th : Theory) (unwrapped : Bool) (p : KorePattern) (acc : (List (KorePattern × KorePattern)))
inductive kayo_ground_eq_pairsOut where
  | ret_ground_eq_pairs : (List (KorePattern × KorePattern)) → kayo_ground_eq_pairsOut
abbrev __kayo_req_ground_eq_pairs {ε : Type} (th : Theory) (unwrapped : Bool) (p : KorePattern) (acc : (List (KorePattern × KorePattern))) : KayoBody kayo_ground_eq_pairsIn kayo_ground_eq_pairsOut ε (List (KorePattern × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_ground_eq_pairs th unwrapped p acc)) fun
    | .ret_ground_eq_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ground_eq_pairs (th : Theory) (unwrapped : Bool) (p : KorePattern) (acc : (List (KorePattern × KorePattern))) : KayoBody kayo_ground_eq_pairsIn kayo_ground_eq_pairsOut Empty (List (KorePattern × KorePattern)) :=
  (match p with | (KorePattern.Equals _ _ l r) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars l)); pure (!__k_nb_0)); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_has_vars r)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (if (!unwrapped) then pure true else (match l with | (KorePattern.App (KoreApp.App f _ _)) => (pure (!(KayoSet.contains (th).funcs f))) | _ => (pure true))) else pure false); if __k_if_4 then (pure (acc ++ [(l, r)])) else (pure acc)) | (KorePattern.Implies _ (KorePattern.Top _) body) => ((__kayo_req_ground_eq_pairs th true body acc)) | (KorePattern.And _ xs) => (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure acc); __k_fl_5.foldlM (fun a x => ((__kayo_req_ground_eq_pairs th unwrapped x a))) __k_fi_6) | _ => (pure acc))
def kayo_ground_eq_pairs_body : kayo_ground_eq_pairsIn → KayoBody kayo_ground_eq_pairsIn kayo_ground_eq_pairsOut Empty kayo_ground_eq_pairsOut
  | .call_ground_eq_pairs th unwrapped p acc => do let v ← __kayo_body_ground_eq_pairs th unwrapped p acc; pure (.ret_ground_eq_pairs v)
def kayo_ground_eq_pairs_step (r : kayo_ground_eq_pairsIn → Outcome kayo_ground_eq_pairsOut) (s : kayo_ground_eq_pairsIn) := (kayo_ground_eq_pairs_body s).run r
theorem kayo_ground_eq_pairs_fuel_mono : FuelMono (runFuel kayo_ground_eq_pairs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ground_eq_pairs_body)
def __kayo_fn_ground_eq_pairs_fuel (fuel : Nat) (th : Theory) (unwrapped : Bool) (p : KorePattern) (acc : (List (KorePattern × KorePattern))) : Outcome (List (KorePattern × KorePattern)) := do
  match ← runFuel kayo_ground_eq_pairs_step fuel (.call_ground_eq_pairs th unwrapped p acc) with
  | .ret_ground_eq_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ground_eq_pairs := @__kayo_fn_ground_eq_pairs_fuel
def __kayo_fn_ground_eq_pairs (th : Theory) (unwrapped : Bool) (p : KorePattern) (acc : (List (KorePattern × KorePattern))) : Outcome (List (KorePattern × KorePattern)) := __kayo_fn_ground_eq_pairs_fuel defaultFuel th unwrapped p acc
end
@[expose] def __kayo_fn_ground_cc_equal (th : Theory) (p : KorePattern) (t : KorePattern) : Outcome Bool :=
  ((do let __k_lv_2 ← (let __k_scrut_0 := (p, t); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f _ _)), (KorePattern.App (KoreApp.App g _ _))) => (do let __k_sc_1 ← (if (f != g) then (pure (KayoSet.contains (th).ctors f)) else pure false); if __k_sc_1 then (pure (KayoSet.contains (th).ctors g)) else pure false) | _ => (pure false))); (let both_ctors := __k_lv_2; (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_has_vars p)); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_has_vars t))); if __k_sc_4 then pure true else (pure both_ctors)); if __k_if_5 then (pure false) else (do let __k_lv_13 ← (if (th).equated_on then (do let __k_fl_6 ← (pure (th).sentences); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ l r) attrs) => (do let __k_sc_9 ← (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_8)); if __k_sc_9 then (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (KayoBody.lift (__kayo_fn_direct_univ_eq_side l r p t)); if __k_sc_10 then pure true else (KayoBody.lift (__kayo_fn_direct_univ_eq_side l r t p))); if __k_sc_11 then pure true else (KayoBody.lift (__kayo_fn_direct_univ_eq_side r l p t))); if __k_sc_12 then pure true else (KayoBody.lift (__kayo_fn_direct_univ_eq_side r l t p))) else pure false) | _ => (pure false)))) __k_fi_7) else pure false); (let univ := __k_lv_13; (if univ then (pure true) else (do let __k_lv_20 ← (do let __k_fl_14 ← (pure (th).sentences); let __k_fi_15 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_14.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_19 ← (do let __k_sc_18 ← (do let __k_sc_17 ← (do let __k_nb_16 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_16)); if __k_sc_17 then (pure (!(__kayo_fn_has_attr attrs "priority"))) else pure false); if __k_sc_18 then (pure (!(__kayo_fn_has_attr attrs "owise"))) else pure false); if __k_if_19 then (KayoBody.lift (__kayo_fn_ground_eq_pairs th false body acc)) else (pure acc)) | _ => (pure acc))) __k_fi_15); (let pairs := __k_lv_20; (if (pairs == ([] : List (KorePattern × KorePattern))) then (pure false) else (let pol := (__kayo_fn_eg_policy_cc th); (do let __k_lv_22 ← (KayoBody.lift (__kayo_fn_eg_intern pol (__kayo_fn_eg_empty ) p)); (let __k_p1_42 := (__k_lv_22).1; let __k_p2_43 := (__k_lv_22).2; (let eg0 := __k_p1_42; (let id_p := __k_p2_43; (do let __k_lv_23 ← (KayoBody.lift (__kayo_fn_eg_intern pol eg0 t)); (let __k_p1_40 := (__k_lv_23).1; let __k_p2_41 := (__k_lv_23).2; (let eg1 := __k_p1_40; (let id_t := __k_p2_41; (do let __k_lv_36 ← (do let __k_fl_24 ← (pure pairs); let __k_fi_25 ← (pure eg1); __k_fl_24.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_27 ← (pure __fold_elem); (let __k_p1_34 := (__k_lv_27).1; let __k_p2_35 := (__k_lv_27).2; (let l := __k_p1_34; (let r := __k_p2_35; (do let __k_lv_28 ← (KayoBody.lift (__kayo_fn_eg_intern pol acc l)); (let __k_p1_32 := (__k_lv_28).1; let __k_p2_33 := (__k_lv_28).2; (let a1 := __k_p1_32; (let id_l := __k_p2_33; (do let __k_lv_29 ← (KayoBody.lift (__kayo_fn_eg_intern pol a1 r)); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let a2 := __k_p1_30; (let id_r := __k_p2_31; (KayoBody.lift (__kayo_fn_cc_union a2 id_l id_r)))))))))))))))) __k_fi_25); (let eg2 := __k_lv_36; (do let __k_lv_37 ← (KayoBody.lift (__kayo_fn_cc_close pol eg2)); (let closed := __k_lv_37; (do let __k_arg_38 ← (KayoBody.lift (__kayo_fn_cc_find closed id_p)); let __k_arg_39 ← (KayoBody.lift (__kayo_fn_cc_find closed id_t)); KayoBody.lift (__kayo_fn_eg_are_equal closed __k_arg_38 __k_arg_39)))))))))))))))))))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_subst_envIn where
  | call_subst_env (env : Env) (p : KorePattern)
inductive kayo_subst_envOut where
  | ret_subst_env : KorePattern → kayo_subst_envOut
abbrev __kayo_req_subst_env {ε : Type} (env : Env) (p : KorePattern) : KayoBody kayo_subst_envIn kayo_subst_envOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_subst_env env p)) fun
    | .ret_subst_env v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_subst_env (env : Env) (p : KorePattern) : KayoBody kayo_subst_envIn kayo_subst_envOut Empty KorePattern :=
  (KayoBody.lift (__kayo_fn_replace_vars (env).terms p))
def kayo_subst_env_body : kayo_subst_envIn → KayoBody kayo_subst_envIn kayo_subst_envOut Empty kayo_subst_envOut
  | .call_subst_env env p => do let v ← __kayo_body_subst_env env p; pure (.ret_subst_env v)
def kayo_subst_env_step (r : kayo_subst_envIn → Outcome kayo_subst_envOut) (s : kayo_subst_envIn) := (kayo_subst_env_body s).run r
theorem kayo_subst_env_fuel_mono : FuelMono (runFuel kayo_subst_env_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_subst_env_body)
def __kayo_fn_subst_env_fuel (fuel : Nat) (env : Env) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_subst_env_step fuel (.call_subst_env env p) with
  | .ret_subst_env v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_subst_env := @__kayo_fn_subst_env_fuel
def __kayo_fn_subst_env (env : Env) (p : KorePattern) : Outcome KorePattern := __kayo_fn_subst_env_fuel defaultFuel env p
end
@[expose] def __kayo_fn_empty_env : Env :=
  Id.run ((pure ({ terms := (KayoMap.empty : KayoMap String KorePattern), sorts := (KayoMap.empty : KayoMap String KoreSort), loose := ([] : List String), doubt := false } : Env)) : Id Env)
def __kayo_fn_coll_head (th : Theory) (f : String) : (Option Coll) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).coll_syms f); (match __k_scrut_0 with | (Option.some c) => (match c with | (Coll.Coll _ u _ k) => (do let __k_if_1 ← (if (f == u) then pure true else (pure (f == k))); if __k_if_1 then (pure (Option.some c)) else (pure Option.none))) | Option.none => (pure Option.none))) : Id (Option Coll))
def __kayo_fn_doubted (env : Env) : Matches :=
  Id.run ((pure (Matches.Envs [({ env with doubt := true } : Env)])) : Id Matches)
@[expose] section
inductive kayo_has_collsIn where
  | call_has_colls (th : Theory) (p : KorePattern)
inductive kayo_has_collsOut where
  | ret_has_colls : Bool → kayo_has_collsOut
abbrev __kayo_req_has_colls {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_has_collsIn kayo_has_collsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_colls th p)) fun
    | .ret_has_colls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_colls (th : Theory) (p : KorePattern) : KayoBody kayo_has_collsIn kayo_has_collsOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoMap.contains (th).coll_syms f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_colls th x)))) __k_fi_1)) | _ => (pure false))
def kayo_has_colls_body : kayo_has_collsIn → KayoBody kayo_has_collsIn kayo_has_collsOut Empty kayo_has_collsOut
  | .call_has_colls th p => do let v ← __kayo_body_has_colls th p; pure (.ret_has_colls v)
def kayo_has_colls_step (r : kayo_has_collsIn → Outcome kayo_has_collsOut) (s : kayo_has_collsIn) := (kayo_has_colls_body s).run r
theorem kayo_has_colls_fuel_mono : FuelMono (runFuel kayo_has_colls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_colls_body)
def __kayo_fn_has_colls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_colls_step fuel (.call_has_colls th p) with
  | .ret_has_colls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_colls := @__kayo_fn_has_colls_fuel
def __kayo_fn_has_colls (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_has_colls_fuel defaultFuel th p
end
@[expose] section
inductive kayo_has_uncountedIn where
  | call_has_uncounted (th : Theory) (p : KorePattern)
inductive kayo_has_uncountedOut where
  | ret_has_uncounted : Bool → kayo_has_uncountedOut
abbrev __kayo_req_has_uncounted {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_has_uncountedIn kayo_has_uncountedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_uncounted th p)) fun
    | .ret_has_uncounted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_uncounted (th : Theory) (p : KorePattern) : KayoBody kayo_has_uncountedIn kayo_has_uncountedOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).uncounted_terms f) then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_uncounted th x)))) __k_fi_4)) | _ => (pure false))
def kayo_has_uncounted_body : kayo_has_uncountedIn → KayoBody kayo_has_uncountedIn kayo_has_uncountedOut Empty kayo_has_uncountedOut
  | .call_has_uncounted th p => do let v ← __kayo_body_has_uncounted th p; pure (.ret_has_uncounted v)
def kayo_has_uncounted_step (r : kayo_has_uncountedIn → Outcome kayo_has_uncountedOut) (s : kayo_has_uncountedIn) := (kayo_has_uncounted_body s).run r
theorem kayo_has_uncounted_fuel_mono : FuelMono (runFuel kayo_has_uncounted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_uncounted_body)
def __kayo_fn_has_uncounted_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_uncounted_step fuel (.call_has_uncounted th p) with
  | .ret_has_uncounted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_uncounted := @__kayo_fn_has_uncounted_fuel
def __kayo_fn_has_uncounted (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_has_uncounted_fuel defaultFuel th p
end
def __kayo_fn_both_differ {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (a : (Option T)) (b : (Option T)) : Bool :=
  (match (a, b) with | ((Option.some x), (Option.some y)) => (x != y) | _ => false)
def __kayo_fn_hooks_part (th : Theory) (p : KorePattern) (t : KorePattern) : Outcome Bool :=
  ((do let __k_sc_3 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_0)); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_has_vars t)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (do let __k_sc_6 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_list_count th p)); let __k_arg_5 ← (KayoBody.lift (__kayo_fn_list_count th t)); pure (__kayo_fn_both_differ __k_arg_4 __k_arg_5)); if __k_sc_6 then pure true else (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_buffer_text th p)); let __k_arg_8 ← (KayoBody.lift (__kayo_fn_buffer_text th t)); pure (__kayo_fn_both_differ __k_arg_7 __k_arg_8))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_join_matches (a : Matches) (b : Matches) : Matches :=
  (match (a, b) with | ((Matches.Envs xs), (Matches.Envs ys)) => (Matches.Envs (xs ++ ys)) | ((Matches.Unsure ), _) => (Matches.Unsure ) | (_, (Matches.Unsure )) => (Matches.Unsure ) | _ => (Matches.Maybe ))
def __kayo_fn_firm_match (m : Matches) : Bool :=
  Id.run ((match m with | (Matches.Envs es) => (if (es != ([] : List Env)) then (do let __k_nb_2 ← (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (pure (e).doubt))) __k_fi_1); pure (!__k_nb_2)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_none_matched : Matches :=
  (Matches.Envs [])
def __kayo_fn_hook_like (th : Theory) (t : KorePattern) : Bool :=
  Id.run ((match t with | (KorePattern.App (KoreApp.App g _ _)) => (if (KayoSet.contains (th).funcs g) then pure true else (pure (KayoMap.contains (th).hooks g))) | _ => (pure true)) : Id Bool)
def __kayo_fn_is_elem_pat (c : Coll) (p : KorePattern) : Bool :=
  (match (c, p) with | ((Coll.Coll _ _ e _), (KorePattern.App (KoreApp.App f _ _))) => (f == e) | _ => false)
@[expose] def __kayo_fn_is_elem_var (p : KorePattern) : Bool :=
  (match p with | (KorePattern.ElemVar _) => true | _ => false)
def __kayo_fn_bind (env : Env) (key : String) (t : KorePattern) : (Option Env) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (env).terms key); (match __k_scrut_0 with | (Option.some old) => (if (old == t) then (pure (Option.some env)) else (pure Option.none)) | Option.none => (pure (Option.some ({ env with terms := (KayoMap.insert (env).terms key t) } : Env))))) : Id (Option Env))
def __kayo_fn_bind_frame (env : Env) (frame : KorePattern) (t : KorePattern) : Outcome (Option Env) :=
  ((match frame with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__kayo_fn_bind env __k_arg_0 t)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Env)).run (fun _ => .timeout)
@[expose] section
inductive kayo_splitsIn where
  | call_splits (xs : (List KorePattern))
inductive kayo_splitsOut where
  | ret_splits : (List ((List KorePattern) × (List KorePattern))) → kayo_splitsOut
abbrev __kayo_req_splits {ε : Type} (xs : (List KorePattern)) : KayoBody kayo_splitsIn kayo_splitsOut ε (List ((List KorePattern) × (List KorePattern))) :=
  KayoBody.bind (KayoBody.request (.call_splits xs)) fun
    | .ret_splits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_splits (xs : (List KorePattern)) : KayoBody kayo_splitsIn kayo_splitsOut Empty (List ((List KorePattern) × (List KorePattern))) :=
  (match xs with | [] => (pure [(([] : List KorePattern), ([] : List KorePattern))]) | (x :: rest) => (do let __k_fl_0 ← ((__kayo_req_splits rest)); let __k_fi_1 ← (pure ([] : List ((List KorePattern) × (List KorePattern)))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let a := __k_p1_4; (let b := __k_p2_5; (pure ((acc ++ [(([x] ++ a), b)]) ++ [(a, ([x] ++ b))])))))))) __k_fi_1))
def kayo_splits_body : kayo_splitsIn → KayoBody kayo_splitsIn kayo_splitsOut Empty kayo_splitsOut
  | .call_splits xs => do let v ← __kayo_body_splits xs; pure (.ret_splits v)
def kayo_splits_step (r : kayo_splitsIn → Outcome kayo_splitsOut) (s : kayo_splitsIn) := (kayo_splits_body s).run r
theorem kayo_splits_fuel_mono : FuelMono (runFuel kayo_splits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_splits_body)
def __kayo_fn_splits_fuel (fuel : Nat) (xs : (List KorePattern)) : Outcome (List ((List KorePattern) × (List KorePattern))) := do
  match ← runFuel kayo_splits_step fuel (.call_splits xs) with
  | .ret_splits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_splits := @__kayo_fn_splits_fuel
def __kayo_fn_splits (xs : (List KorePattern)) : Outcome (List ((List KorePattern) × (List KorePattern))) := __kayo_fn_splits_fuel defaultFuel xs
end
@[expose] section
inductive kayo_assign_framesIn where
  | call_assign_frames (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern))
inductive kayo_assign_framesOut where
  | ret_assign_frames : Matches → kayo_assign_framesOut
abbrev __kayo_req_assign_frames {ε : Type} (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_assign_framesIn kayo_assign_framesOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_assign_frames th env c frames vis)) fun
    | .ret_assign_frames v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_assign_frames (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_assign_framesIn kayo_assign_framesOut Empty Matches :=
  (match frames with | [] => (if ((UInt64.ofNat (vis).length) == (0 : UInt64)) then (pure (Matches.Envs [env])) else (pure (__kayo_fn_none_matched ))) | [f] => (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_write_coll c vis)); KayoBody.lift (__kayo_fn_bind_frame env f __k_arg_0)); (match __k_scrut_1 with | (Option.some e) => (pure (Matches.Envs [e])) | Option.none => (pure (__kayo_fn_none_matched )))) | (f :: fr) => (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_splits vis)); let __k_fi_3 ← (pure (__kayo_fn_none_matched )); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_5).1; let __k_p2_10 := (__k_lv_5).2; (let mine := __k_p1_9; (let others := __k_p2_10; (do let __k_scrut_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_write_coll c mine)); KayoBody.lift (__kayo_fn_bind_frame env f __k_arg_6)); (match __k_scrut_7 with | (Option.some e) => (do let __k_arg_8 ← ((__kayo_req_assign_frames th e c fr others)); pure (__kayo_fn_join_matches acc __k_arg_8)) | Option.none => (pure acc))))))))) __k_fi_3))
def kayo_assign_frames_body : kayo_assign_framesIn → KayoBody kayo_assign_framesIn kayo_assign_framesOut Empty kayo_assign_framesOut
  | .call_assign_frames th env c frames vis => do let v ← __kayo_body_assign_frames th env c frames vis; pure (.ret_assign_frames v)
def kayo_assign_frames_step (r : kayo_assign_framesIn → Outcome kayo_assign_framesOut) (s : kayo_assign_framesIn) := (kayo_assign_frames_body s).run r
theorem kayo_assign_frames_fuel_mono : FuelMono (runFuel kayo_assign_frames_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_assign_frames_body)
def __kayo_fn_assign_frames_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_assign_frames_step fuel (.call_assign_frames th env c frames vis) with
  | .ret_assign_frames v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_assign_frames := @__kayo_fn_assign_frames_fuel
def __kayo_fn_assign_frames (th : Theory) (env : Env) (c : Coll) (frames : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := __kayo_fn_assign_frames_fuel defaultFuel th env c frames vis
end
def __kayo_fn_without_at (xs : (List KorePattern)) (i : UInt64) : KayoRes (List KorePattern) :=
  (do let __k_b_1 ← (do let __k_n_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (kayoListDrop xs __k_n_0)); pure ((kayoListTake xs i) ++ __k_b_1))
def __kayo_fn_frames_in (xs : (List KorePattern)) : Int :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun acc x => (if (__kayo_fn_is_elem_var x) then (pure ((acc : Int) + (1 : Int))) else (pure acc))) __k_fi_1) : Id Int)
def __kayo_checked_frames_in (xs : (List KorePattern)) : KayoRes Int :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun acc x => (if (__kayo_fn_is_elem_var x) then (KayoLift.kLift (KayoInt.kAdd acc (1 : Int))) else (pure acc))) __k_fi_1)
@[expose] section
inductive kayo_pat_itemsIn where
  | call_pat_items (c : Coll) (p : KorePattern)
inductive kayo_pat_itemsOut where
  | ret_pat_items : (List KorePattern) → kayo_pat_itemsOut
abbrev __kayo_req_pat_items {ε : Type} (c : Coll) (p : KorePattern) : KayoBody kayo_pat_itemsIn kayo_pat_itemsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_pat_items c p)) fun
    | .ret_pat_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_items (c : Coll) (p : KorePattern) : KayoBody kayo_pat_itemsIn kayo_pat_itemsOut Empty (List KorePattern) :=
  (let __k_scrut_0 := (c, p); (match __k_scrut_0 with | ((Coll.Coll _ u _ k), (KorePattern.App (KoreApp.App f _ args))) => (do let __k_if_1 ← (if (f == u) then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_1 then (pure ([] : List KorePattern)) else (if (f == k) then (match args with | (x :: [y]) => (do let __k_a_2 ← ((__kayo_req_pat_items c x)); let __k_b_3 ← ((__kayo_req_pat_items c y)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure [p])) else (pure [p]))) | _ => (pure [p])))
def kayo_pat_items_body : kayo_pat_itemsIn → KayoBody kayo_pat_itemsIn kayo_pat_itemsOut Empty kayo_pat_itemsOut
  | .call_pat_items c p => do let v ← __kayo_body_pat_items c p; pure (.ret_pat_items v)
def kayo_pat_items_step (r : kayo_pat_itemsIn → Outcome kayo_pat_itemsOut) (s : kayo_pat_itemsIn) := (kayo_pat_items_body s).run r
theorem kayo_pat_items_fuel_mono : FuelMono (runFuel kayo_pat_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_items_body)
def __kayo_fn_pat_items_fuel (fuel : Nat) (c : Coll) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_pat_items_step fuel (.call_pat_items c p) with
  | .ret_pat_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_items := @__kayo_fn_pat_items_fuel
def __kayo_fn_pat_items (c : Coll) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_pat_items_fuel defaultFuel c p
end
@[expose] def __kayo_fn_is_subsort (edges : (List (KoreSort × KoreSort))) (lo : KoreSort) (hi : KoreSort) : Outcome Bool :=
  ((if (lo != hi) then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sort_reach edges false lo)); pure (__kayo_fn_has_kore_sort __k_arg_0 hi)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_match_injection (edges : (List (KoreSort × KoreSort))) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) (ts : (List KoreSort)) (qs : (List KorePattern)) : Outcome (Option (KorePattern × KorePattern)) :=
  ((let __k_scrut_0 := (ss, (ts, (ps, qs))); (match __k_scrut_0 with | ((a :: [c]), ((b :: [d]), ([x], [y]))) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == "inj") then (pure (c == d)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_is_subsort edges a c)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_is_subsort edges b a)) else pure false); if __k_if_3 then (pure (Option.some (x, (KorePattern.App (KoreApp.App "inj" [b, a] [y]))))) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option (KorePattern × KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_match_sortIn where
  | call_match_sort (env : Env) (p : KoreSort) (t : KoreSort)
inductive kayo_match_sortOut where
  | ret_match_sort : (Option Env) → kayo_match_sortOut
abbrev __kayo_req_match_sort {ε : Type} (env : Env) (p : KoreSort) (t : KoreSort) : KayoBody kayo_match_sortIn kayo_match_sortOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_match_sort env p t)) fun
    | .ret_match_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_match_sort (env : Env) (p : KoreSort) (t : KoreSort) : KayoBody kayo_match_sortIn kayo_match_sortOut Empty (Option Env) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_bind_sort (env).sorts p t)); (match __k_scrut_0 with | (Option.some sorts) => (pure (Option.some ({ env with sorts := sorts } : Env))) | Option.none => (pure Option.none)))
def kayo_match_sort_body : kayo_match_sortIn → KayoBody kayo_match_sortIn kayo_match_sortOut Empty kayo_match_sortOut
  | .call_match_sort env p t => do let v ← __kayo_body_match_sort env p t; pure (.ret_match_sort v)
def kayo_match_sort_step (r : kayo_match_sortIn → Outcome kayo_match_sortOut) (s : kayo_match_sortIn) := (kayo_match_sort_body s).run r
theorem kayo_match_sort_fuel_mono : FuelMono (runFuel kayo_match_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_match_sort_body)
def __kayo_fn_match_sort_fuel (fuel : Nat) (env : Env) (p : KoreSort) (t : KoreSort) : Outcome (Option Env) := do
  match ← runFuel kayo_match_sort_step fuel (.call_match_sort env p t) with
  | .ret_match_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_sort := @__kayo_fn_match_sort_fuel
def __kayo_fn_match_sort (env : Env) (p : KoreSort) (t : KoreSort) : Outcome (Option Env) := __kayo_fn_match_sort_fuel defaultFuel env p t
end
def __kayo_fn_match_literal (th : Theory) (env : Env) (s : KoreSort) (v : String) (t : KorePattern) : Outcome Matches :=
  ((match t with | (KorePattern.Dv u w) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_sort env s u)); (match __k_scrut_0 with | Option.none => (pure (__kayo_fn_none_matched )) | (Option.some e) => (if (v == w) then (pure (Matches.Envs [e])) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_same_value th (KorePattern.Dv u v) t)); (match __k_scrut_1 with | (Option.some true) => (pure (Matches.Envs [e])) | (Option.some false) => (pure (__kayo_fn_none_matched )) | Option.none => (do let __k_lv_3 ← (let __k_scrut_2 := (__kayo_fn_dv_domain th u); (match __k_scrut_2 with | (Option.some d) => (if (d == "INT.Int") then pure true else (pure (d == "BOOL.Bool"))) | Option.none => (pure false))); (let decided := __k_lv_3; (do let __k_lv_4 ← (match u with | (KoreSort.App n []) => (pure (KayoMap.contains (th).sort_hooks n)) | _ => (pure true)); (let hooked := __k_lv_4; (if decided then (pure Matches.Unsure) else (if hooked then (pure (__kayo_fn_none_matched )) else (pure (__kayo_fn_doubted env))))))))))))) | _ => (pure (__kayo_fn_doubted env))) : KayoBody Unit Unit Empty Matches).run (fun _ => .timeout)
def __kayo_fn_unless_open (th : Theory) (env : Env) (m : String) : Matches :=
  Id.run ((do let __k_if_5 ← (if (__kayo_fn_uncovered_unstated th) then pure true else (if ((KayoMap.get (th).readings "overload-uncovered-arguments") == (Option.some "meet-closed-family")) then (if (KayoSet.contains ((th).ovl).«open» m) then pure true else (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains ((th).ovl).closed m) then (pure (KayoSet.contains ((th).ovl).clean m)) else pure false); if __k_sc_0 then (pure (KayoSet.contains ((th).ovl).lawful m)) else pure false); if __k_sc_1 then (do let __k_nb_4 ← (do let __k_fl_2 ← (pure (th).sentences); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (KayoSet.contains ((th).ovl).members n) then (pure (__kayo_fn_has_attr attrs "unit")) else pure false) | _ => (pure false)))) __k_fi_3); pure (!__k_nb_4)) else pure false)) else pure false)); if __k_if_5 then (pure (__kayo_fn_doubted env)) else (pure Matches.Unsure)) : Id Matches)
def __kayo_fn_family_verdict (th : Theory) (env : Env) (m : String) : Matches :=
  (if (__kayo_fn_family_apart th m) then (__kayo_fn_none_matched ) else (__kayo_fn_unless_open th env m))
@[expose] section
inductive kayo_hooked_callIn where
  | call_hooked_call (th : Theory) (p : KorePattern)
inductive kayo_hooked_callOut where
  | ret_hooked_call : Bool → kayo_hooked_callOut
abbrev __kayo_req_hooked_call {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_hooked_callIn kayo_hooked_callOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_hooked_call th p)) fun
    | .ret_hooked_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_hooked_call (th : Theory) (p : KorePattern) : KayoBody kayo_hooked_callIn kayo_hooked_callOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (let h := (KayoMap.getOr (th).hooks f ""); (do let __k_sc_3 ← (if (h != "") then (do let __k_sc_2 ← (do let __k_sc_1 ← (if (!(__kayo_fn_is_coll_ctor h)) then (pure (h != "SET.choice")) else pure false); if __k_sc_1 then (pure (h != "MAP.choice")) else pure false); if __k_sc_2 then pure true else (pure (kayoStrStartsWith h "RANGEMAP."))) else pure false); if __k_sc_3 then pure true else (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_hooked_call th x)))) __k_fi_5))) | _ => (pure false))
def kayo_hooked_call_body : kayo_hooked_callIn → KayoBody kayo_hooked_callIn kayo_hooked_callOut Empty kayo_hooked_callOut
  | .call_hooked_call th p => do let v ← __kayo_body_hooked_call th p; pure (.ret_hooked_call v)
def kayo_hooked_call_step (r : kayo_hooked_callIn → Outcome kayo_hooked_callOut) (s : kayo_hooked_callIn) := (kayo_hooked_call_body s).run r
theorem kayo_hooked_call_fuel_mono : FuelMono (runFuel kayo_hooked_call_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hooked_call_body)
def __kayo_fn_hooked_call_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_hooked_call_step fuel (.call_hooked_call th p) with
  | .ret_hooked_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_hooked_call := @__kayo_fn_hooked_call_fuel
def __kayo_fn_hooked_call (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_hooked_call_fuel defaultFuel th p
end
def __kayo_fn_beside_member (th : Theory) (env : Env) (m : String) (d : String) (ds : (List KoreSort)) (other : KorePattern) : Outcome Matches :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_hooked_call th other)); if __k_if_0 then (pure (__kayo_fn_doubted env)) else (do let __k_if_3 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_linked_cast th d ds)); if __k_sc_1 then pure true else (do let __k_sc_2 ← (if (KayoSet.contains (th).ctors d) then (pure (!(KayoSet.contains (th).equated d))) else pure false); if __k_sc_2 then (pure (!(KayoSet.contains ((th).ovl).named d))) else pure false)); if __k_if_3 then (pure (__kayo_fn_family_verdict th env m)) else (if (KayoSet.contains (th).funcs d) then (pure (__kayo_fn_doubted env)) else (pure Matches.Unsure)))) : KayoBody Unit Unit Empty Matches).run (fun _ => .timeout)
@[expose] section
inductive kayo_args_uncoveredIn where
  | call_args_uncovered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern))
inductive kayo_args_uncoveredOut where
  | ret_args_uncovered : Bool → kayo_args_uncoveredOut
abbrev __kayo_req_args_uncovered {ε : Type} (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_args_uncoveredIn kayo_args_uncoveredOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_args_uncovered th ps qs ts)) fun
    | .ret_args_uncovered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_args_uncovered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_args_uncoveredIn kayo_args_uncoveredOut Empty Bool :=
  (let __k_scrut_0 := (ps, (qs, ts)); (match __k_scrut_0 with | ((p :: pr), ((q :: qr), (t :: tr))) => (do let __k_sc_1 ← (if (p != q) then (KayoBody.lift (__kayo_fn_apart th (KorePattern.App (KoreApp.App "inj" [p, q] [(KorePattern.ElemVar (KoreElemVar.ElemVar "OvlY" p))])) t)) else pure false); if __k_sc_1 then pure true else ((__kayo_req_args_uncovered th pr qr tr))) | _ => (pure false)))
def kayo_args_uncovered_body : kayo_args_uncoveredIn → KayoBody kayo_args_uncoveredIn kayo_args_uncoveredOut Empty kayo_args_uncoveredOut
  | .call_args_uncovered th ps qs ts => do let v ← __kayo_body_args_uncovered th ps qs ts; pure (.ret_args_uncovered v)
def kayo_args_uncovered_step (r : kayo_args_uncoveredIn → Outcome kayo_args_uncoveredOut) (s : kayo_args_uncoveredIn) := (kayo_args_uncovered_body s).run r
theorem kayo_args_uncovered_fuel_mono : FuelMono (runFuel kayo_args_uncovered_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_args_uncovered_body)
def __kayo_fn_args_uncovered_fuel (fuel : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_args_uncovered_step fuel (.call_args_uncovered th ps qs ts) with
  | .ret_args_uncovered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_args_uncovered := @__kayo_fn_args_uncovered_fuel
def __kayo_fn_args_uncovered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome Bool := __kayo_fn_args_uncovered_fuel defaultFuel th ps qs ts
end
@[expose] section
inductive kayo_loweredIn where
  | call_lowered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern))
inductive kayo_loweredOut where
  | ret_lowered : (Option (List KorePattern)) → kayo_loweredOut
abbrev __kayo_req_lowered {ε : Type} (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_loweredIn kayo_loweredOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_lowered th ps qs ts)) fun
    | .ret_lowered v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lowered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_loweredIn kayo_loweredOut Empty (Option (List KorePattern)) :=
  (let __k_scrut_0 := (ps, (qs, ts)); (match __k_scrut_0 with | ([], ([], [])) => (pure (Option.some ([] : List KorePattern))) | ((p :: pr), ((q :: qr), (t :: tr))) => (do let __k_lv_2 ← (if (p == q) then (pure (Option.some t)) else (match t with | (KorePattern.App (KoreApp.App "inj" (a :: [b]) [x])) => (if (b != q) then (pure Option.none) else (if (a == p) then (pure (Option.some x)) else (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_is_subsort (th).subsorts a p)); if __k_if_1 then (pure (Option.some (__kayo_fn_cast_up a p x))) else (pure Option.none)))) | _ => (pure Option.none))); (let here := __k_lv_2; (do let __k_scrut_4 ← (do let __k_t2_3 ← ((__kayo_req_lowered th pr qr tr)); pure (here, __k_t2_3)); (match __k_scrut_4 with | ((Option.some x), (Option.some rest)) => (pure (Option.some ([x] ++ rest))) | _ => (pure Option.none))))) | _ => (pure Option.none)))
def kayo_lowered_body : kayo_loweredIn → KayoBody kayo_loweredIn kayo_loweredOut Empty kayo_loweredOut
  | .call_lowered th ps qs ts => do let v ← __kayo_body_lowered th ps qs ts; pure (.ret_lowered v)
def kayo_lowered_step (r : kayo_loweredIn → Outcome kayo_loweredOut) (s : kayo_loweredIn) := (kayo_lowered_body s).run r
theorem kayo_lowered_fuel_mono : FuelMono (runFuel kayo_lowered_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lowered_body)
def __kayo_fn_lowered_fuel (fuel : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_lowered_step fuel (.call_lowered th ps qs ts) with
  | .ret_lowered v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lowered := @__kayo_fn_lowered_fuel
def __kayo_fn_lowered (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome (Option (List KorePattern)) := __kayo_fn_lowered_fuel defaultFuel th ps qs ts
end
@[expose] section
inductive kayo_other_castIn where
  | call_other_cast (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern))
inductive kayo_other_castOut where
  | ret_other_cast : Bool → kayo_other_castOut
abbrev __kayo_req_other_cast {ε : Type} (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_other_castIn kayo_other_castOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_other_cast th ps qs ts)) fun
    | .ret_other_cast v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_other_cast (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : KayoBody kayo_other_castIn kayo_other_castOut Empty Bool :=
  (let __k_scrut_0 := (ps, (qs, ts)); (match __k_scrut_0 with | ((p :: pr), ((q :: qr), (t :: tr))) => (do let __k_sc_5 ← (if (p != q) then (match t with | (KorePattern.App (KoreApp.App j (a :: [b]) _)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (j != "inj") then (pure (a == p)) else pure false); if __k_sc_1 then (pure (b == q)) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure (th).sentences); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == j) then (pure (__kayo_fn_has_attr attrs "sortInjection")) else pure false) | _ => (pure false)))) __k_fi_4) else pure false) | _ => (pure false)) else pure false); if __k_sc_5 then pure true else ((__kayo_req_other_cast th pr qr tr))) | _ => (pure false)))
def kayo_other_cast_body : kayo_other_castIn → KayoBody kayo_other_castIn kayo_other_castOut Empty kayo_other_castOut
  | .call_other_cast th ps qs ts => do let v ← __kayo_body_other_cast th ps qs ts; pure (.ret_other_cast v)
def kayo_other_cast_step (r : kayo_other_castIn → Outcome kayo_other_castOut) (s : kayo_other_castIn) := (kayo_other_cast_body s).run r
theorem kayo_other_cast_fuel_mono : FuelMono (runFuel kayo_other_cast_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_other_cast_body)
def __kayo_fn_other_cast_fuel (fuel : Nat) (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_other_cast_step fuel (.call_other_cast th ps qs ts) with
  | .ret_other_cast v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_other_cast := @__kayo_fn_other_cast_fuel
def __kayo_fn_other_cast (th : Theory) (ps : (List KoreSort)) (qs : (List KoreSort)) (ts : (List KorePattern)) : Outcome Bool := __kayo_fn_other_cast_fuel defaultFuel th ps qs ts
end
def __kayo_fn_raise_by_axiom (th : Theory) (q : String) (g : String) (ts : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_lv_12 ← (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc s => (match acc with | (Option.some _) => (pure acc) | Option.none => (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App q1 [] xs)) (KorePattern.App (KoreApp.App g1 [] _))) attrs) => (do let __k_if_11 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (if (q1 == q) then (pure (g1 == g)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then (do let __k_fl_5 ← (pure (__kayo_fn_attr_pairs attrs)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_8 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let a := __k_p1_9; (let c := __k_p2_10; (if b then pure true else (if (a == q) then (pure (c == g)) else pure false)))))))) __k_fi_6) else pure false); if __k_if_11 then (pure (Option.some xs)) else (pure Option.none)) | _ => (pure Option.none)))) __k_fi_1); (let found := __k_lv_12; (let gs := (__kayo_fn_sorts_of (th).syms g); (let qs := (__kayo_fn_sorts_of (th).syms q); (match found with | (Option.some xs) => (do let __k_lv_29 ← (do let __k_fl_15 ← (pure xs); let __k_fi_16 ← (pure (([] : List KorePattern), (gs, (qs, ts)))); __k_fl_15.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_17 ← (pure __fold_acc); (let __k_p1_23 := (__k_lv_17).1; let __k_p2_24 := (__k_lv_17).2; (let acc := __k_p1_23; (let __k_p1_25 := (__k_p2_24).1; let __k_p2_26 := (__k_p2_24).2; (let ps := __k_p1_25; (let __k_p1_27 := (__k_p2_26).1; let __k_p2_28 := (__k_p2_26).2; (let qrs := __k_p1_27; (let trs := __k_p2_28; (let x := __fold_elem; (let __k_scrut_19 := (ps, (qrs, trs)); (match __k_scrut_19 with | ((p :: pr), ((qs0 :: qr), (t :: tr))) => (do let __k_lv_22 ← (if (p == qs0) then (pure t) else (match x with | (KorePattern.App (KoreApp.App j (a :: [b]) _)) => (do let __k_if_21 ← (do let __k_sc_20 ← (if (j != "inj") then (pure (a == p)) else pure false); if __k_sc_20 then (pure (b == qs0)) else pure false); if __k_if_21 then (pure (KorePattern.App (KoreApp.App j [p, qs0] [t]))) else (pure (__kayo_fn_cast_up p qs0 t))) | _ => (pure (__kayo_fn_cast_up p qs0 t)))); (let arg := __k_lv_22; (pure ((acc ++ [arg]), (pr, (qr, tr)))))) | _ => (pure (acc, (([] : List KoreSort), (([] : List KoreSort), ([] : List KorePattern))))))))))))))))) __k_fi_16); (let __k_p1_30 := (__k_lv_29).1; let __k_p2_31 := (__k_lv_29).2; (let out := __k_p1_30; (let __k_p1_32 := (__k_p2_31).1; let __k_p2_33 := (__k_p2_31).2; (let __k_p1_34 := (__k_p2_33).1; let __k_p2_35 := (__k_p2_33).2; (pure out)))))) | Option.none => (KayoBody.lift (__kayo_fn_raised gs qs ts))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_unit_overload_cands (th : Theory) (f : String) (t : KorePattern) : Outcome (List (List KorePattern)) :=
  ((let fs := (__kayo_fn_sorts_of (th).syms f); (do let __k_fl_1 ← (pure ((th).units).entries); let __k_fi_2 ← (pure ([] : List (List KorePattern))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_4).1; let __k_p2_21 := (__k_lv_4).2; (let q := __k_p1_20; (let e := __k_p2_21; (if (__kayo_fn_linked (th).ovl q f) then (let ep := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (let qs := (__kayo_fn_sorts_of (th).syms q); (do let __k_lv_8 ← (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_lowered th fs qs [t, ep])); (match __k_scrut_7 with | (Option.some xs) => (pure (acc ++ [xs])) | Option.none => (pure acc))); (let a1 := __k_lv_8; (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_lowered th fs qs [ep, t])); (match __k_scrut_9 with | (Option.some xs) => (pure (a1 ++ [xs])) | Option.none => (pure a1))))))) else (if (__kayo_fn_linked (th).ovl f q) then (let ep := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (let qs := (__kayo_fn_sorts_of (th).syms q); (do let __k_lv_14 ← (do let __k_scrut_13 ← (do let __k_t2_12 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); pure (qs, __k_t2_12)); (match __k_scrut_13 with | ((s1 :: [s2]), (Option.some st)) => (if (s1 == st) then (pure (s2 == st)) else pure false) | _ => (pure false))); (let same_sort := __k_lv_14; (do let __k_if_16 ← (do let __k_sc_15 ← (KayoBody.lift (__kayo_fn_one_value th ep)); if __k_sc_15 then (pure same_sort) else pure false); if __k_if_16 then (do let __k_l_18 ← (do let __k_e_17 ← (KayoBody.lift (__kayo_fn_raise_by_axiom th f q [t, ep])); pure (acc ++ [__k_e_17])); let __k_e_19 ← (KayoBody.lift (__kayo_fn_raise_by_axiom th f q [ep, t])); pure (__k_l_18 ++ [__k_e_19])) else (pure acc)))))) else (pure acc))))))))) __k_fi_2)) : KayoBody Unit Unit Empty (List (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_match_sortsIn where
  | call_match_sorts (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort))
inductive kayo_match_sortsOut where
  | ret_match_sorts : (Option Env) → kayo_match_sortsOut
abbrev __kayo_req_match_sorts {ε : Type} (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) : KayoBody kayo_match_sortsIn kayo_match_sortsOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_match_sorts env ps ts)) fun
    | .ret_match_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_match_sorts (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) : KayoBody kayo_match_sortsIn kayo_match_sortsOut Empty (Option Env) :=
  (do let __k_lv_7 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ((Option.some env), ts)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let acc := __k_p1_5; (let rest := __k_p2_6; (let p := __fold_elem; (match acc with | Option.none => (pure (Option.none, ([] : List KoreSort))) | (Option.some e) => (match rest with | (t :: more) => (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_match_sort e p t)); pure (__k_t1_4, more)) | [] => (pure (Option.none, ([] : List KoreSort))))))))))) __k_fi_1); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let out := __k_p1_8; (pure out))))
def kayo_match_sorts_body : kayo_match_sortsIn → KayoBody kayo_match_sortsIn kayo_match_sortsOut Empty kayo_match_sortsOut
  | .call_match_sorts env ps ts => do let v ← __kayo_body_match_sorts env ps ts; pure (.ret_match_sorts v)
def kayo_match_sorts_step (r : kayo_match_sortsIn → Outcome kayo_match_sortsOut) (s : kayo_match_sortsIn) := (kayo_match_sorts_body s).run r
theorem kayo_match_sorts_fuel_mono : FuelMono (runFuel kayo_match_sorts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_match_sorts_body)
def __kayo_fn_match_sorts_fuel (fuel : Nat) (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) : Outcome (Option Env) := do
  match ← runFuel kayo_match_sorts_step fuel (.call_match_sorts env ps ts) with
  | .ret_match_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_sorts := @__kayo_fn_match_sorts_fuel
def __kayo_fn_match_sorts (env : Env) (ps : (List KoreSort)) (ts : (List KoreSort)) : Outcome (Option Env) := __kayo_fn_match_sorts_fuel defaultFuel env ps ts
end
def __kayo_fn_marked_apart (th : Theory) (p : KorePattern) (t : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (p, t); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f fs ps)), (KorePattern.App (KoreApp.App g gs qs))) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure (__kayo_fn_element_marked th f)) else pure false); if __k_sc_2 then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length))) else pure false); if __k_sc_3 then (do let __k_lv_13 ← (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure (false, qs)); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_6 ← (pure __fold_acc); (let __k_p1_11 := (__k_lv_6).1; let __k_p2_12 := (__k_lv_6).2; (let acc := __k_p1_11; (let rest := __k_p2_12; (let x := __fold_elem; (match rest with | (y :: more) => (do let __k_t1_10 ← (do let __k_sc_9 ← (if acc then pure true else (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_same_value th x y)); pure (__k_cmp_8 == (Option.some false)))); if __k_sc_9 then pure true else (KayoBody.lift (__kayo_fn_apart th x y))); pure (__k_t1_10, more)) | [] => (pure (acc, ([] : List KorePattern)))))))))) __k_fi_5); (let __k_p1_14 := (__k_lv_13).1; let __k_p2_15 := (__k_lv_13).2; (let hit := __k_p1_14; (pure hit)))) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_met_range (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_range_equal th p t)); (match __k_scrut_0 with | (Option.some true) => (pure (Matches.Envs [env])) | (Option.some false) => (pure (__kayo_fn_none_matched )) | Option.none => (do let __k_if_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_apart th p t)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_marked_apart th p t))); if __k_if_2 then (pure (__kayo_fn_none_matched )) else (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_choice_unread th p t)); if __k_if_3 then (pure Matches.Unsure) else (pure (__kayo_fn_doubted env)))))) : KayoBody Unit Unit Empty Matches).run (fun _ => .timeout)
def __kayo_fn_under_head (th : Theory) (f : String) (fs : (List KoreSort)) (env : Env) (m : Matches) : Outcome Matches :=
  ((match m with | (Matches.Envs es) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_one_way_head th f fs)); if __k_if_0 then (pure m) else (if (es == ([] : List Env)) then (pure (__kayo_fn_doubted env)) else (do let __k_ca_13 ← (do let __k_fl_1 ← (pure es); kayoFilterMapGather (β := Env) __k_fl_1 (fun __fold_el_1 => (let e := __fold_el_1; (do let __k_item_12 ← (do let __k_sf_11 ← (do let __k_fl_4 ← (pure ((e).terms).entries); let __k_fi_5 ← (pure (e).loose); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_7).1; let __k_p2_10 := (__k_lv_7).2; (let k := __k_p1_9; (do let __k_if_8 ← (if (KayoMap.contains (env).terms k) then pure true else (pure (__kayo_fn_has acc k))); if __k_if_8 then (pure acc) else (pure (acc ++ [k])))))))) __k_fi_5); pure ({ e with loose := __k_sf_11 } : Env)); pure (Option.some __k_item_12))))); pure (Matches.Envs __k_ca_13)))) | _ => (pure m)) : KayoBody Unit Unit Empty Matches).run (fun _ => .timeout)
def __kayo_fn_surjective_cast (th : Theory) (env : Env) (lo : KoreSort) (hi : KoreSort) (n : String) (s : KoreSort) (t : KorePattern) : Outcome (Option Matches) :=
  ((do let __k_if_12 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_one_value th t)); if __k_sc_0 then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); pure (__k_cmp_1 == (Option.some hi))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_linked_cast th "inj" [lo, hi])) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure (((th).ovl).inverse).entries); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_7).1; let __k_p2_11 := (__k_lv_7).2; (let v := __k_p2_11; (if acc then pure true else (do let __k_sc_9 ← (do let __k_sc_8 ← (if ((v).lower == lo) then (pure ((v).upper == hi)) else pure false); if __k_sc_8 then (pure (v).generated) else pure false); if __k_sc_9 then (pure ((v).factor != (0 : Int))) else pure false))))))) __k_fi_5) else pure false); if __k_if_12 then (let __k_scrut_13 := (KayoMap.get (th).readings "overloading-constructor-in-left-side"); (match __k_scrut_13 with | (Option.some "terms-only") => (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_var_key n s)); (let k := __k_lv_14; (let __k_scrut_15 := (KayoMap.get (env).terms k); (match __k_scrut_15 with | (Option.some _) => (pure (Option.some (__kayo_fn_doubted env))) | Option.none => (pure (Option.some (Matches.Envs [({ env with terms := (KayoMap.insert (env).terms k t), loose := ((env).loose ++ [k]) } : Env)]))))))) | _ => (pure (Option.some Matches.Unsure)))) else (pure Option.none)) : KayoBody Unit Unit Empty (Option Matches)).run (fun _ => .timeout)
@[expose] section
inductive kayo_cyclic_cast_matchIn where
  | call_cyclic_cast_match (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern)
  | call_each_then (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern))
  | call_lawful_miss (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches)
  | call_match_args_all (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern))
  | call_match_bag (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern))
  | call_match_coll (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern)
  | call_match_in (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern)
  | call_match_last (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern)
  | call_match_members (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern))
  | call_match_overload (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern))
  | call_match_preimage (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern)
  | call_match_repeated (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern)
  | call_match_seq (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern))
  | call_match_unit_member (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern)
  | call_repeated_arg_clash (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches)
  | call_seq_frame (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int)
  | call_seq_splits (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int)
  | call_unmet (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern)
inductive kayo_cyclic_cast_matchOut where
  | ret_cyclic_cast_match : (Option Matches) → kayo_cyclic_cast_matchOut
  | ret_each_then : Matches → kayo_cyclic_cast_matchOut
  | ret_lawful_miss : Matches → kayo_cyclic_cast_matchOut
  | ret_match_args_all : Matches → kayo_cyclic_cast_matchOut
  | ret_match_bag : Matches → kayo_cyclic_cast_matchOut
  | ret_match_coll : Matches → kayo_cyclic_cast_matchOut
  | ret_match_in : Matches → kayo_cyclic_cast_matchOut
  | ret_match_last : Matches → kayo_cyclic_cast_matchOut
  | ret_match_members : Matches → kayo_cyclic_cast_matchOut
  | ret_match_overload : Matches → kayo_cyclic_cast_matchOut
  | ret_match_preimage : Matches → kayo_cyclic_cast_matchOut
  | ret_match_repeated : Matches → kayo_cyclic_cast_matchOut
  | ret_match_seq : Matches → kayo_cyclic_cast_matchOut
  | ret_match_unit_member : (Option Matches) → kayo_cyclic_cast_matchOut
  | ret_repeated_arg_clash : Matches → kayo_cyclic_cast_matchOut
  | ret_seq_frame : Matches → kayo_cyclic_cast_matchOut
  | ret_seq_splits : Matches → kayo_cyclic_cast_matchOut
  | ret_unmet : Matches → kayo_cyclic_cast_matchOut
abbrev __kayo_req_cyclic_cast_match {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε (Option Matches) :=
  KayoBody.bind (KayoBody.request (.call_cyclic_cast_match th env p t)) fun
    | .ret_cyclic_cast_match v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_each_then {ε : Type} (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_each_then es th ps qs)) fun
    | .ret_each_then v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lawful_miss {ε : Type} (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_lawful_miss th env f ps qs m)) fun
    | .ret_lawful_miss v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_args_all {ε : Type} (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_args_all th env ps qs)) fun
    | .ret_match_args_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_bag {ε : Type} (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_bag th env c elems frames vis)) fun
    | .ret_match_bag v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_coll {ε : Type} (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_coll th env c p t)) fun
    | .ret_match_coll v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_in {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_in th env p t)) fun
    | .ret_match_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_last {ε : Type} (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_last th es p q)) fun
    | .ret_match_last v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_members {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_members th env p f g qs)) fun
    | .ret_match_members v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_overload {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_overload th env p t f fs ps g gs qs)) fun
    | .ret_match_overload v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_preimage {ε : Type} (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_preimage th env f ps t)) fun
    | .ret_match_preimage v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_repeated {ε : Type} (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_repeated th env c pis v t)) fun
    | .ret_match_repeated v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_seq {ε : Type} (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_seq th env c pis vis)) fun
    | .ret_match_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_match_unit_member {ε : Type} (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε (Option Matches) :=
  KayoBody.bind (KayoBody.request (.call_match_unit_member th env f ps t)) fun
    | .ret_match_unit_member v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_repeated_arg_clash {ε : Type} (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_repeated_arg_clash th ps qs m)) fun
    | .ret_repeated_arg_clash v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_seq_frame {ε : Type} (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_seq_frame th env c frame rest vis k)) fun
    | .ret_seq_frame v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_seq_splits {ε : Type} (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_seq_splits th env c frame rest vis k most)) fun
    | .ret_seq_splits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unmet {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_unmet th env p t)) fun
    | .ret_unmet v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cyclic_cast_match (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty (Option Matches) :=
  (match p with | (KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [sub])) => (do let __k_if_3 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th "inj" [lo, hi])); if __k_sc_0 then (KayoBody.lift (__kayo_fn_in_sort_cycle th [lo, hi])) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); pure (__k_cmp_2 == (Option.some hi))) else pure false); if __k_if_3 then (do let __k_arg_4 ← ((__kayo_req_match_in th env sub (KorePattern.App (KoreApp.App "inj" [hi, lo] [t])))); pure (Option.some __k_arg_4)) else (pure Option.none)) | _ => (pure Option.none))
def __kayo_body_each_then (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure (__kayo_fn_none_matched )); __k_fl_0.foldlM (fun acc e => (match acc with | (Matches.Unsure ) => (pure acc) | _ => (do let __k_arg_2 ← ((__kayo_req_match_args_all th e ps qs)); pure (__kayo_fn_join_matches acc __k_arg_2)))) __k_fi_1)
def __kayo_body_lawful_miss (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_if_1 ← (do let __k_sc_0 ← (if (!((th).ovl).on) then pure true else (pure (!(KayoSet.contains ((th).ovl).lawful f)))); if __k_sc_0 then pure true else (pure (__kayo_fn_firm_match m))); if __k_if_1 then (pure m) else (match qs with | (a :: [b]) => (if (KayoSet.contains ((th).ovl).commuting f) then (do let __k_lv_2 ← ((__kayo_req_match_args_all th env ps [b, a])); (let other := __k_lv_2; (if (__kayo_fn_firm_match other) then (pure other) else (pure (__kayo_fn_doubted env))))) else (do let __k_if_9 ← (do let __k_fl_3 ← (pure (th).sentences); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (s1 :: [s2]) _ attrs) => (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (n == f) then (pure (s1 == s2)) else pure false); if __k_sc_5 then (pure (__kayo_fn_has_attr attrs "comm")) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_has_attr attrs "assoc"))) else pure false); if __k_sc_7 then (pure (!(__kayo_fn_has_attr attrs "idem"))) else pure false); if __k_sc_8 then (pure (!(__kayo_fn_has_attr attrs "unit"))) else pure false) | _ => (pure false)))) __k_fi_4); if __k_if_9 then (pure (__kayo_fn_doubted env)) else (pure Matches.Unsure))) | _ => (pure Matches.Unsure)))
def __kayo_body_match_args_all (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ([], []) => (pure (Matches.Envs [env])) | ((p :: pr), (q :: qr)) => (do let __k_scrut_1 ← ((__kayo_req_match_in th env p q)); (match __k_scrut_1 with | (Matches.Envs es) => (do let __k_scrut_2 ← ((__kayo_req_each_then es th pr qr)); (match __k_scrut_2 with | (Matches.Envs []) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure es); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc e => (if acc then pure true else (pure ((e).loose != (env).loose)))) __k_fi_4); if __k_if_5 then (do let __k_scrut_6 ← ((__kayo_req_match_args_all th env pr qr)); (match __k_scrut_6 with | (Matches.Envs rest) => ((__kayo_req_match_last th rest p q)) | stuck => (pure stuck))) else (pure (__kayo_fn_none_matched ))) | found => (pure found))) | stuck => (do let __k_scrut_7 ← ((__kayo_req_match_args_all th env pr qr)); (match __k_scrut_7 with | (Matches.Envs []) => (pure (__kayo_fn_none_matched )) | _ => (pure stuck))))) | _ => (pure (__kayo_fn_none_matched ))))
def __kayo_body_match_bag (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (match elems with | [] => (KayoBody.lift (__kayo_fn_assign_frames th env c frames vis)) | (pe :: er) => (do let __k_lv_16 ← (do let __k_fl_0 ← (pure vis); let __k_fi_1 ← (pure ((__kayo_fn_none_matched ), (0 : UInt64))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_14 := (__k_lv_2).1; let __k_p2_15 := (__k_lv_2).2; (let acc := __k_p1_14; (let i := __k_p2_15; (let v := __fold_elem; (match acc with | (Matches.Unsure ) => (do let __k_t2_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (acc, __k_t2_4)) | _ => (do let __k_scrut_5 ← ((__kayo_req_match_in th env pe v)); (match __k_scrut_5 with | (Matches.Unsure ) => (do let __k_t2_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (Matches.Unsure, __k_t2_6)) | (Matches.Maybe ) => (do let __k_t2_7 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (Matches.Maybe, __k_t2_7)) | (Matches.Envs es) => (do let __k_t1_12 ← (do let __k_fl_8 ← (pure es); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a e => (match a with | (Matches.Unsure ) => (pure a) | _ => (do let __k_arg_11 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_without_at vis i)); (__kayo_req_match_bag th e c er frames __k_arg_10)); pure (__kayo_fn_join_matches a __k_arg_11)))) __k_fi_9); let __k_t2_13 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (__k_t1_12, __k_t2_13))))))))))) __k_fi_1); (let __k_p1_17 := (__k_lv_16).1; let __k_p2_18 := (__k_lv_16).2; (let out := __k_p1_17; (pure out)))))
def __kayo_body_match_coll (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_pat_items c p)); (let pis := __k_lv_0; (do let __k_if_4 ← (do let __k_nb_3 ← (do let __k_fl_1 ← (pure pis); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then (if (__kayo_fn_is_elem_pat c x) then pure true else (pure (__kayo_fn_is_elem_var x))) else pure false)) __k_fi_2); pure (!__k_nb_3)); if __k_if_4 then (pure Matches.Unsure) else (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_coll_items c t)); (match __k_scrut_5 with | (Option.some vis) => (match c with | (Coll.Coll fam _ _ _) => (if (fam == "LIST") then ((__kayo_req_match_seq th env c pis vis)) else (do let __k_arg_9 ← (do let __k_fl_6 ← (pure pis); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_1 => (let x := __fold_el_1; (pure (if (__kayo_fn_is_elem_pat c x) then Option.some __fold_el_1 else Option.none))))); let __k_arg_13 ← (do let __k_fl_10 ← (pure pis); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_3 => (let x := __fold_el_3; (pure (if (__kayo_fn_is_elem_var x) then Option.some __fold_el_3 else Option.none))))); (__kayo_req_match_bag th env c __k_arg_9 __k_arg_13 vis)))) | Option.none => (match t with | (KorePattern.App (KoreApp.App _ [] (_ :: [v]))) => ((__kayo_req_match_repeated th env c pis v t)) | _ => (if (__kayo_fn_hook_like th t) then (pure Matches.Unsure) else (pure (__kayo_fn_doubted env)))))))))
def __kayo_body_match_in (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (let __k_scrut_0 := (__kayo_fn_coll_head th f); (match __k_scrut_0 with | (Option.some c) => ((__kayo_req_match_coll th env c p t)) | Option.none => (match t with | (KorePattern.App (KoreApp.App g ts qs)) => (do let __k_if_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (!(__kayo_fn_pins_float_args th f qs))) else pure false); if __k_sc_1 then (pure (p != t)) else pure false); if __k_if_2 then (pure Matches.Unsure) else (do let __k_if_4 ← (do let __k_sc_3 ← (if (f == g) then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length))) else pure false); if __k_sc_3 then (pure ((UInt64.ofNat (ss).length) == (UInt64.ofNat (ts).length))) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_match_sorts env ss ts)); (match __k_scrut_5 with | (Option.some e) => (do let __k_if_7 ← (if (p == t) then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure (Matches.Envs [e])) else (do let __k_arg_10 ← (do let __k_arg_9 ← (do let __k_arg_8 ← ((__kayo_req_match_args_all th e ps qs)); (__kayo_req_repeated_arg_clash th ps qs __k_arg_8)); KayoBody.lift (__kayo_fn_under_head th f ts e __k_arg_9)); (__kayo_req_lawful_miss th env f ps qs __k_arg_10))) | Option.none => (do let __k_scrut_12 ← (do let __k_arg_11 ← (if ((th).cast == (Option.some "inj")) then (pure (th).subsorts) else (pure ([] : List (KoreSort × KoreSort)))); KayoBody.lift (__kayo_fn_match_injection __k_arg_11 f ss ps ts qs)); (match __k_scrut_12 with | (Option.some (x, y)) => ((__kayo_req_match_in th env x y)) | Option.none => ((__kayo_req_unmet th env p t)))))) else (do let __k_if_13 ← (if (__kayo_fn_touches (th).ovl f) then pure true else (pure (__kayo_fn_touches (th).ovl g))); if __k_if_13 then ((__kayo_req_match_overload th env p t f ss ps g ts qs)) else ((__kayo_req_unmet th env p t))))) | _ => (pure (__kayo_fn_doubted env))))) | (KorePattern.And _ xs) => (do let __k_fl_14 ← (pure xs); let __k_fi_15 ← (pure (Matches.Envs [env])); __k_fl_14.foldlM (fun acc x => (match acc with | (Matches.Envs es) => (do let __k_fl_16 ← (pure es); let __k_fi_17 ← (pure (__kayo_fn_none_matched )); __k_fl_16.foldlM (fun out e => (match out with | (Matches.Unsure ) => (pure out) | _ => (do let __k_arg_18 ← ((__kayo_req_match_in th e x t)); pure (__kayo_fn_join_matches out __k_arg_18)))) __k_fi_17) | _ => (do let __k_scrut_19 ← ((__kayo_req_match_in th env x t)); (match __k_scrut_19 with | (Matches.Envs []) => (pure (__kayo_fn_none_matched )) | _ => (pure acc))))) __k_fi_15) | (KorePattern.Dv s v) => (do let __k_if_20 ← (if (th).float_on then (pure (__kayo_fn_float_sort th s)) else pure false); if __k_if_20 then (do let __k_scrut_22 ← (do let __k_t1_21 ← (KayoBody.lift (__kayo_fn_float_literal_meets th v t)); pure (__k_t1_21, t)); (match __k_scrut_22 with | ((Option.some true), (KorePattern.Dv u _)) => (do let __k_scrut_23 ← (KayoBody.lift (__kayo_fn_match_sort env s u)); (match __k_scrut_23 with | (Option.some e) => (pure (Matches.Envs [e])) | Option.none => (pure (__kayo_fn_none_matched )))) | ((Option.some true), (KorePattern.App _)) => (pure (Matches.Envs [env])) | (Option.none, (KorePattern.App _)) => (if (__kayo_fn_written_out_floats th) then (pure Matches.Unsure) else (pure (__kayo_fn_doubted env))) | (Option.none, _) => (pure Matches.Unsure) | _ => (pure (__kayo_fn_none_matched )))) else (KayoBody.lift (__kayo_fn_match_literal th env s v t))) | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_scrut_25 ← (do let __k_k_24 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.get (env).terms __k_k_24)); (match __k_scrut_25 with | (Option.some old) => (do let __k_if_27 ← (do let __k_sc_26 ← (KayoBody.lift (__kayo_fn_has_uncounted th old)); if __k_sc_26 then pure true else (KayoBody.lift (__kayo_fn_has_uncounted th t))); if __k_if_27 then (do let __k_scrut_28 ← (KayoBody.lift (__kayo_fn_same_value th old t)); (match __k_scrut_28 with | (Option.some false) => (pure (__kayo_fn_none_matched )) | _ => (pure (__kayo_fn_doubted env)))) else (if (old == t) then (pure (Matches.Envs [env])) else (do let __k_if_29 ← (KayoBody.lift (__kayo_fn_ranged th old t)); if __k_if_29 then (KayoBody.lift (__kayo_fn_met_range th env old t)) else (do let __k_scrut_30 ← (KayoBody.lift (__kayo_fn_same_value th old t)); (match __k_scrut_30 with | (Option.some true) => (pure (Matches.Envs [env])) | (Option.some false) => (pure (__kayo_fn_none_matched )) | Option.none => (do let __k_if_32 ← (do let __k_sc_31 ← (KayoBody.lift (__kayo_fn_hooks_part th old t)); if __k_sc_31 then pure true else (KayoBody.lift (__kayo_fn_has_colls th old))); if __k_if_32 then (pure (__kayo_fn_none_matched )) else (pure (__kayo_fn_doubted env)))))))) | Option.none => (do let __k_ca_36 ← (do let __k_el_35 ← (do let __k_sf_34 ← (do let __k_k_33 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (env).terms __k_k_33 t)); pure ({ env with terms := __k_sf_34 } : Env)); pure [__k_el_35]); pure (Matches.Envs __k_ca_36)))) | (KorePattern.Top _) => (pure (Matches.Envs [env])) | (KorePattern.Bottom _) => (pure (__kayo_fn_none_matched )) | (KorePattern.StrLit _) => (if (p == t) then (pure (Matches.Envs [env])) else (pure (__kayo_fn_none_matched ))) | _ => (pure Matches.Unsure))
def __kayo_body_match_last (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure (__kayo_fn_none_matched )); __k_fl_0.foldlM (fun acc e => (match acc with | (Matches.Unsure ) => (pure acc) | _ => (do let __k_arg_3 ← (do let __k_scrut_2 ← ((__kayo_req_match_in th e p q)); (match __k_scrut_2 with | (Matches.Envs []) => (pure (__kayo_fn_doubted e)) | m => (pure m))); pure (__kayo_fn_join_matches acc __k_arg_3)))) __k_fi_1)
def __kayo_body_match_members (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_if_0 ← (if (!(__kayo_fn_covered_equal th)) then pure true else (if (__kayo_fn_linked (th).ovl f g) then (pure (__kayo_fn_linked (th).ovl g f)) else pure false)); if __k_if_0 then (pure Matches.Unsure) else (if (__kayo_fn_linked (th).ovl f g) then (do let __k_arg_3 ← (do let __k_ca_2 ← (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_raise_by_axiom th f g qs)); pure (KoreApp.App f ([] : List KoreSort) __k_ca_1)); pure (KorePattern.App __k_ca_2)); (__kayo_req_match_in th env p __k_arg_3)) else (if (__kayo_fn_linked (th).ovl g f) then (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_lowered th (__kayo_fn_sorts_of (th).syms f) (__kayo_fn_sorts_of (th).syms g) qs)); (match __k_scrut_4 with | (Option.some xs) => ((__kayo_req_match_in th env p (KorePattern.App (KoreApp.App f ([] : List KoreSort) xs)))) | Option.none => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_other_cast th (__kayo_fn_sorts_of (th).syms f) (__kayo_fn_sorts_of (th).syms g) qs)); if __k_if_5 then (pure (__kayo_fn_doubted env)) else (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_args_uncovered th (__kayo_fn_sorts_of (th).syms f) (__kayo_fn_sorts_of (th).syms g) qs)); if __k_if_6 then (do let __k_if_9 ← (do let __k_s_7 ← (KayoBody.lift (__kayo_fn_written_injective (th).sentences)); let __k_e_8 ← (KayoBody.lift (__kayo_fn_head_key g ([] : List KoreSort))); pure (KayoSet.contains __k_s_7 __k_e_8)); if __k_if_9 then (pure (__kayo_fn_none_matched )) else (pure (__kayo_fn_family_verdict th env f))) else (pure Matches.Unsure))))) else (let __k_scrut_10 := (__kayo_fn_common_parent (th).ovl f g); (match __k_scrut_10 with | (Option.some q) => (do let __k_scrut_14 ← (do let __k_arg_13 ← (do let __k_ca_12 ← (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_raise_by_axiom th q g qs)); pure (KoreApp.App q ([] : List KoreSort) __k_ca_11)); pure (KorePattern.App __k_ca_12)); (__kayo_req_match_in th env p __k_arg_13)); (match __k_scrut_14 with | (Matches.Unsure ) => (pure (__kayo_fn_unless_open th env f)) | m => (pure m))) | Option.none => (pure Matches.Unsure))))))
def __kayo_body_match_overload (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_if_4 ← (do let __k_e_3 ← (do let __k_a_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoConcat.kConcat __k_a_0 "|")); let __k_b_2 ← (KayoBody.lift (__kayo_fn_head_key g gs)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)); pure (KayoSet.contains (th).apart __k_e_3)); if __k_if_4 then (pure (__kayo_fn_none_matched )) else (do let __k_if_5 ← (if (KayoSet.contains ((th).ovl).members f) then (pure (KayoSet.contains ((th).ovl).members g)) else pure false); if __k_if_5 then ((__kayo_req_match_members th env p f g qs)) else (if (KayoSet.contains ((th).ovl).fn_heads f) then ((__kayo_req_match_preimage th env f ps t)) else (if (KayoSet.contains ((th).ovl).fn_heads g) then (pure (__kayo_fn_doubted env)) else (if (KayoSet.contains ((th).ovl).members f) then (do let __k_scrut_6 ← ((__kayo_req_match_unit_member th env f ps t)); (match __k_scrut_6 with | (Option.some m) => (pure m) | Option.none => (KayoBody.lift (__kayo_fn_beside_member th env f g gs t)))) else (do let __k_scrut_7 ← ((__kayo_req_cyclic_cast_match th env p t)); (match __k_scrut_7 with | (Option.some m) => (pure m) | Option.none => (KayoBody.lift (__kayo_fn_beside_member th env g f fs p)))))))))
def __kayo_body_match_preimage (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (let __k_scrut_0 := ((KayoMap.get ((th).ovl).inverse f), (ps, t)); (match __k_scrut_0 with | ((Option.some v), ([x], (KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [(KorePattern.App _)])))) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if ((v).factor == (1 : Int)) then (pure (lo == (v).lower)) else pure false); if __k_sc_1 then (pure (hi == (v).upper)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_one_way_head th f ([] : List KoreSort))) else pure false); if __k_if_3 then ((__kayo_req_match_in th env x t)) else (pure (__kayo_fn_doubted env))) | ((Option.some v), ([x], (KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [(KorePattern.Dv s raw)])))) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if ((v).factor == (0 : Int)) then pure true else (pure (lo != (v).lower))); if __k_sc_4 then pure true else (pure (hi != (v).upper))); if __k_sc_5 then pure true else (pure (s != lo))); if __k_if_6 then (pure (__kayo_fn_doubted env)) else (do let __k_scrut_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_7)); (match __k_scrut_8 with | (Option.some n) => (do let __k_if_10 ← (do let __k_cmp_9 ← (KayoLift.kLift (KayoInt.kRem n (v).factor)); pure (__k_cmp_9 == (0 : Int))); if __k_if_10 then (do let __k_if_11 ← (KayoBody.lift (__kayo_fn_one_way_head th f ([] : List KoreSort))); if __k_if_11 then (do let __k_arg_19 ← (do let __k_ca_18 ← (do let __k_ca_17 ← (do let __k_el_16 ← (do let __k_ca_15 ← (do let __k_a_14 ← (do let __k_b_13 ← (do let __k_iv_12 ← (KayoLift.kLift (__kayo_checked_int_tdiv n (v).factor)); pure (toString (__k_iv_12 : Int))); pure (KayoConcat.kConcat "\"" __k_b_13)); pure (KayoConcat.kConcat __k_a_14 "\"")); pure (KorePattern.Dv s __k_ca_15)); pure [__k_el_16]); pure (KoreApp.App "inj" [lo, hi] __k_ca_17)); pure (KorePattern.App __k_ca_18)); (__kayo_req_match_in th env x __k_arg_19)) else (pure (__kayo_fn_doubted env))) else (do let __k_if_20 ← (if (v).generated then (KayoBody.lift (__kayo_fn_linked_cast th "inj" [lo, hi])) else pure false); if __k_if_20 then (let __k_scrut_21 := (KayoMap.get (th).readings "overloading-constructor-in-left-side"); (match __k_scrut_21 with | (Option.some r) => (if (r == "terms-only") then (pure (__kayo_fn_none_matched )) else (pure (__kayo_fn_doubted env))) | Option.none => (pure Matches.Unsure))) else (pure (__kayo_fn_doubted env)))) | Option.none => (pure Matches.Unsure)))) | _ => (pure (__kayo_fn_doubted env))))
def __kayo_body_match_repeated (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_frames_in pis)); (let frames := __k_lv_0; (do let __k_lv_1 ← (match t with | (KorePattern.App (KoreApp.App g _ _)) => (pure ((KayoMap.get (th).hooks g) == (Option.some "LIST.make"))) | _ => (pure false)); (let is_make := __k_lv_1; (do let __k_scrut_3 ← (do let __k_t1_2 ← (if is_make then (KayoBody.lift (__kayo_fn_list_count th t)) else (pure Option.none)); pure (__k_t1_2, c)); (match __k_scrut_3 with | ((Option.some n), (Coll.Coll "LIST" _ e _)) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kSub (Int.ofNat (UInt64.ofNat (pis).length).toNat) frames)); pure (decide (n < __k_cmp_4))); if __k_sc_5 then pure true else (if (frames == (0 : Int)) then (pure (n != (Int.ofNat (UInt64.ofNat (pis).length).toNat))) else pure false)); if __k_if_6 then (pure (__kayo_fn_none_matched )) else (if (decide (frames > (1 : Int))) then (pure Matches.Unsure) else (do let __k_fl_7 ← (pure pis); let __k_fi_8 ← (pure (Matches.Envs [env])); __k_fl_7.foldlM (fun acc x => (let __k_scrut_9 := (acc, x); (match __k_scrut_9 with | ((Matches.Envs es), (KorePattern.ElemVar (KoreElemVar.ElemVar k s))) => (do let __k_ca_18 ← (do let __k_fl_10 ← (pure es); kayoFilterMapGather (β := Env) __k_fl_10 (fun __fold_el_1 => (let b := __fold_el_1; (do let __k_item_17 ← (do let __k_sf_14 ← (do let __k_k_13 ← (KayoBody.lift (__kayo_fn_var_key k s)); pure (KayoMap.insert (b).terms __k_k_13 t)); let __k_sf_16 ← (do let __k_e_15 ← (KayoBody.lift (__kayo_fn_var_key k s)); pure ((b).loose ++ [__k_e_15])); pure ({ b with terms := __k_sf_14, loose := __k_sf_16 } : Env)); pure (Option.some __k_item_17))))); pure (Matches.Envs __k_ca_18)) | ((Matches.Envs es), _) => (do let __k_fl_19 ← (pure es); let __k_fi_20 ← (pure (__kayo_fn_none_matched )); __k_fl_19.foldlM (fun out b => (do let __k_arg_21 ← ((__kayo_req_match_in th b x (KorePattern.App (KoreApp.App e ([] : List KoreSort) [v])))); pure (__kayo_fn_join_matches out __k_arg_21))) __k_fi_20) | _ => (pure acc)))) __k_fi_8))) | _ => (if (__kayo_fn_hook_like th t) then (pure Matches.Unsure) else (pure (__kayo_fn_doubted env)))))))))
def __kayo_body_match_seq (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (match pis with | [] => (if ((UInt64.ofNat (vis).length) == (0 : UInt64)) then (pure (Matches.Envs [env])) else (pure (__kayo_fn_none_matched ))) | (pi :: rest) => (if (__kayo_fn_is_elem_var pi) then (let n := (Int.ofNat (UInt64.ofNat (vis).length).toNat); (do let __k_lv_2 ← (do let __k_b_1 ← (KayoLift.kLift (__kayo_checked_frames_in rest)); KayoLift.kLift (KayoInt.kSub (Int.ofNat (UInt64.ofNat (rest).length).toNat) __k_b_1)); (let fixed := __k_lv_2; (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_frames_in rest)); pure (__k_cmp_3 == (0 : Int))); if __k_if_4 then (do let __k_if_6 ← (do let __k_cmp_5 ← (KayoLift.kLift (KayoInt.kSub n fixed)); pure (decide (__k_cmp_5 < (0 : Int)))); if __k_if_6 then (pure (__kayo_fn_none_matched )) else (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kSub n fixed)); (__kayo_req_seq_frame th env c pi rest vis __k_arg_7))) else (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kSub n fixed)); (__kayo_req_seq_splits th env c pi rest vis (0 : Int) __k_arg_8)))))) else (match vis with | [] => (pure (__kayo_fn_none_matched )) | (v :: vr) => (do let __k_scrut_9 ← ((__kayo_req_match_in th env pi v)); (match __k_scrut_9 with | (Matches.Envs es) => (do let __k_fl_10 ← (pure es); let __k_fi_11 ← (pure (__kayo_fn_none_matched )); __k_fl_10.foldlM (fun acc e => (match acc with | (Matches.Unsure ) => (pure acc) | _ => (do let __k_arg_12 ← ((__kayo_req_match_seq th e c rest vr)); pure (__kayo_fn_join_matches acc __k_arg_12)))) __k_fi_11) | stuck => (do let __k_scrut_13 ← ((__kayo_req_match_seq th env c rest vr)); (match __k_scrut_13 with | (Matches.Envs []) => (pure (__kayo_fn_none_matched )) | _ => (pure stuck))))))))
def __kayo_body_match_unit_member (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty (Option Matches) :=
  (do let __k_if_2 ← (do let __k_sc_0 ← (if (!(__kayo_fn_covered_equal th)) then pure true else (pure ((UInt64.ofNat (ps).length) != (2 : UInt64)))); if __k_sc_0 then pure true else (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_one_value th t)); pure (!__k_nb_1))); if __k_if_2 then (pure Option.none) else (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_unit_overload_cands th f t)); (let cands := __k_lv_3; (if (cands == ([] : List (List KorePattern))) then (pure Option.none) else (do let __k_lv_7 ← (do let __k_fl_4 ← (pure cands); let __k_fi_5 ← (pure (__kayo_fn_none_matched )); __k_fl_4.foldlM (fun acc xs => (do let __k_arg_6 ← ((__kayo_req_match_args_all th env ps xs)); pure (__kayo_fn_join_matches acc __k_arg_6))) __k_fi_5); (let m := __k_lv_7; (if (__kayo_fn_firm_match m) then (pure (Option.some m)) else (pure Option.none))))))))
def __kayo_body_repeated_arg_clash (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (match m with | (Matches.Envs es) => (do let __k_if_3 ← (do let __k_nb_2 ← (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (pure (e).doubt))) __k_fi_1); pure (!__k_nb_2)); if __k_if_3 then (pure m) else (do let __k_lv_10 ← (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure (([] : List (KorePattern × KorePattern)), qs)); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_6 ← (pure __fold_acc); (let __k_p1_8 := (__k_lv_6).1; let __k_p2_9 := (__k_lv_6).2; (let acc := __k_p1_8; (let rem := __k_p2_9; (let p := __fold_elem; (match rem with | (q :: qr) => (pure ((acc ++ [(p, q)]), qr)) | [] => (pure (acc, ([] : List KorePattern)))))))))) __k_fi_5); (let pairs := __k_lv_10; (do let __k_lv_11 ← (pure pairs); (let __k_p1_33 := (__k_lv_11).1; let __k_p2_34 := (__k_lv_11).2; (let xs := __k_p1_33; (do let __k_fl_12 ← (pure xs); let __k_fi_13 ← (pure m); __k_fl_12.foldlM (fun __fold_acc_1 __fold_elem_1 => (let acc := __fold_acc_1; (do let __k_lv_15 ← (pure __fold_elem_1); (let __k_p1_31 := (__k_lv_15).1; let __k_p2_32 := (__k_lv_15).2; (let pi := __k_p1_31; (let qi := __k_p2_32; (match acc with | (Matches.Envs []) => (pure acc) | (Matches.Unsure ) => (pure acc) | _ => (do let __k_if_17 ← (do let __k_nb_16 ← (KayoBody.lift (__kayo_fn_one_value th qi)); pure (!__k_nb_16)); if __k_if_17 then (pure acc) else (do let __k_fl_18 ← (pure xs); let __k_fi_19 ← (pure acc); __k_fl_18.foldlM (fun __fold_acc __fold_elem => (let a := __fold_acc; (do let __k_lv_21 ← (pure __fold_elem); (let __k_p1_29 := (__k_lv_21).1; let __k_p2_30 := (__k_lv_21).2; (let pj := __k_p1_29; (let qj := __k_p2_30; (match a with | (Matches.Envs []) => (pure a) | (Matches.Unsure ) => (pure a) | _ => (do let __k_if_24 ← (do let __k_sc_22 ← (if (qi == qj) then (pure (pi != pj)) else pure false); if __k_sc_22 then (do let __k_nb_23 ← (KayoBody.lift (__kayo_fn_has_vars pj)); pure (!__k_nb_23)) else pure false); if __k_if_24 then (do let __k_scrut_25 ← ((__kayo_req_match_in th (__kayo_fn_empty_env ) pi pj)); (match __k_scrut_25 with | (Matches.Envs []) => (pure (__kayo_fn_none_matched )) | (Matches.Unsure ) => (pure Matches.Unsure) | (Matches.Envs es2) => (do let __k_if_28 ← (if ((KayoMap.get (th).readings "overloading-constructor-in-left-side") == (Option.some "rest")) then (do let __k_fl_26 ← (pure es2); let __k_fi_27 ← (pure false); __k_fl_26.foldlM (fun b e => (if b then pure true else (pure (e).doubt))) __k_fi_27) else pure false); if __k_if_28 then (pure Matches.Unsure) else (pure a)) | _ => (pure a))) else (pure a))))))))) __k_fi_19))))))))) __k_fi_13))))))) | _ => (pure m))
def __kayo_body_seq_frame (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_write_coll c (kayoListTake vis (UInt64.ofInt k)))); KayoBody.lift (__kayo_fn_bind_frame env frame __k_arg_0)); (match __k_scrut_1 with | (Option.some e) => ((__kayo_req_match_seq th e c rest (kayoListDrop vis (UInt64.ofInt k)))) | Option.none => (pure (__kayo_fn_none_matched ))))
def __kayo_body_seq_splits (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (if (decide (k > most)) then (pure (__kayo_fn_none_matched )) else (do let __k_scrut_0 ← ((__kayo_req_seq_frame th env c frame rest vis k)); (match __k_scrut_0 with | (Matches.Unsure ) => (pure Matches.Unsure) | here => (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int))); (__kayo_req_seq_splits th env c frame rest vis __k_arg_1 most)); pure (__kayo_fn_join_matches here __k_arg_2)))))
def __kayo_body_unmet (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty Matches :=
  (do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_apart th p t)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_hooks_part th p t))); if __k_if_1 then (pure (__kayo_fn_none_matched )) else (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_ground_cc_equal th p t)); if __k_if_2 then (pure (Matches.Envs [env])) else (do let __k_if_5 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_ranged th p t)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (KayoBody.lift (__kayo_fn_met_range th env p t)) else (do let __k_scrut_6 ← ((__kayo_req_cyclic_cast_match th env p t)); (match __k_scrut_6 with | (Option.some m) => (pure m) | Option.none => (match p with | (KorePattern.App (KoreApp.App "inj" (lo :: [hi]) [(KorePattern.ElemVar (KoreElemVar.ElemVar n s))])) => (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_surjective_cast th env lo hi n s t)); (match __k_scrut_7 with | (Option.some m) => (pure m) | Option.none => (pure (__kayo_fn_doubted env)))) | _ => (pure (__kayo_fn_doubted env))))))))
def kayo_cyclic_cast_match_body : kayo_cyclic_cast_matchIn → KayoBody kayo_cyclic_cast_matchIn kayo_cyclic_cast_matchOut Empty kayo_cyclic_cast_matchOut
  | .call_cyclic_cast_match th env p t => do let v ← __kayo_body_cyclic_cast_match th env p t; pure (.ret_cyclic_cast_match v)
  | .call_each_then es th ps qs => do let v ← __kayo_body_each_then es th ps qs; pure (.ret_each_then v)
  | .call_lawful_miss th env f ps qs m => do let v ← __kayo_body_lawful_miss th env f ps qs m; pure (.ret_lawful_miss v)
  | .call_match_args_all th env ps qs => do let v ← __kayo_body_match_args_all th env ps qs; pure (.ret_match_args_all v)
  | .call_match_bag th env c elems frames vis => do let v ← __kayo_body_match_bag th env c elems frames vis; pure (.ret_match_bag v)
  | .call_match_coll th env c p t => do let v ← __kayo_body_match_coll th env c p t; pure (.ret_match_coll v)
  | .call_match_in th env p t => do let v ← __kayo_body_match_in th env p t; pure (.ret_match_in v)
  | .call_match_last th es p q => do let v ← __kayo_body_match_last th es p q; pure (.ret_match_last v)
  | .call_match_members th env p f g qs => do let v ← __kayo_body_match_members th env p f g qs; pure (.ret_match_members v)
  | .call_match_overload th env p t f fs ps g gs qs => do let v ← __kayo_body_match_overload th env p t f fs ps g gs qs; pure (.ret_match_overload v)
  | .call_match_preimage th env f ps t => do let v ← __kayo_body_match_preimage th env f ps t; pure (.ret_match_preimage v)
  | .call_match_repeated th env c pis v t => do let v ← __kayo_body_match_repeated th env c pis v t; pure (.ret_match_repeated v)
  | .call_match_seq th env c pis vis => do let v ← __kayo_body_match_seq th env c pis vis; pure (.ret_match_seq v)
  | .call_match_unit_member th env f ps t => do let v ← __kayo_body_match_unit_member th env f ps t; pure (.ret_match_unit_member v)
  | .call_repeated_arg_clash th ps qs m => do let v ← __kayo_body_repeated_arg_clash th ps qs m; pure (.ret_repeated_arg_clash v)
  | .call_seq_frame th env c frame rest vis k => do let v ← __kayo_body_seq_frame th env c frame rest vis k; pure (.ret_seq_frame v)
  | .call_seq_splits th env c frame rest vis k most => do let v ← __kayo_body_seq_splits th env c frame rest vis k most; pure (.ret_seq_splits v)
  | .call_unmet th env p t => do let v ← __kayo_body_unmet th env p t; pure (.ret_unmet v)
def kayo_cyclic_cast_match_step (r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (s : kayo_cyclic_cast_matchIn) := (kayo_cyclic_cast_match_body s).run r
theorem kayo_cyclic_cast_match_fuel_mono : FuelMono (runFuel kayo_cyclic_cast_match_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cyclic_cast_match_body)
theorem kayo_cyclic_cast_match_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    kayo_cyclic_cast_match_step __r (.call_cyclic_cast_match th env p t) =
      KayoProg.run (do let v ← __kayo_body_cyclic_cast_match th env p t; pure (.ret_cyclic_cast_match v)) __r := rfl
abbrev kayo_each_thenIn := kayo_cyclic_cast_matchIn
abbrev kayo_each_thenOut := kayo_cyclic_cast_matchOut
abbrev kayo_each_then_step := kayo_cyclic_cast_match_step
theorem kayo_each_then_fuel_mono : FuelMono (runFuel kayo_each_then_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_each_then_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_each_then_step __r (.call_each_then es th ps qs) =
      KayoProg.run (do let v ← __kayo_body_each_then es th ps qs; pure (.ret_each_then v)) __r := rfl
abbrev kayo_lawful_missIn := kayo_cyclic_cast_matchIn
abbrev kayo_lawful_missOut := kayo_cyclic_cast_matchOut
abbrev kayo_lawful_miss_step := kayo_cyclic_cast_match_step
theorem kayo_lawful_miss_fuel_mono : FuelMono (runFuel kayo_lawful_miss_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_lawful_miss_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    kayo_lawful_miss_step __r (.call_lawful_miss th env f ps qs m) =
      KayoProg.run (do let v ← __kayo_body_lawful_miss th env f ps qs m; pure (.ret_lawful_miss v)) __r := rfl
abbrev kayo_match_args_allIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_args_allOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_args_all_step := kayo_cyclic_cast_match_step
theorem kayo_match_args_all_fuel_mono : FuelMono (runFuel kayo_match_args_all_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_args_all_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_match_args_all_step __r (.call_match_args_all th env ps qs) =
      KayoProg.run (do let v ← __kayo_body_match_args_all th env ps qs; pure (.ret_match_args_all v)) __r := rfl
abbrev kayo_match_bagIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_bagOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_bag_step := kayo_cyclic_cast_match_step
theorem kayo_match_bag_fuel_mono : FuelMono (runFuel kayo_match_bag_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_bag_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    kayo_match_bag_step __r (.call_match_bag th env c elems frames vis) =
      KayoProg.run (do let v ← __kayo_body_match_bag th env c elems frames vis; pure (.ret_match_bag v)) __r := rfl
abbrev kayo_match_collIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_collOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_coll_step := kayo_cyclic_cast_match_step
theorem kayo_match_coll_fuel_mono : FuelMono (runFuel kayo_match_coll_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_coll_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    kayo_match_coll_step __r (.call_match_coll th env c p t) =
      KayoProg.run (do let v ← __kayo_body_match_coll th env c p t; pure (.ret_match_coll v)) __r := rfl
abbrev kayo_match_inIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_inOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_in_step := kayo_cyclic_cast_match_step
theorem kayo_match_in_fuel_mono : FuelMono (runFuel kayo_match_in_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_in_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    kayo_match_in_step __r (.call_match_in th env p t) =
      KayoProg.run (do let v ← __kayo_body_match_in th env p t; pure (.ret_match_in v)) __r := rfl
abbrev kayo_match_lastIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_lastOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_last_step := kayo_cyclic_cast_match_step
theorem kayo_match_last_fuel_mono : FuelMono (runFuel kayo_match_last_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_last_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    kayo_match_last_step __r (.call_match_last th es p q) =
      KayoProg.run (do let v ← __kayo_body_match_last th es p q; pure (.ret_match_last v)) __r := rfl
abbrev kayo_match_membersIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_membersOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_members_step := kayo_cyclic_cast_match_step
theorem kayo_match_members_fuel_mono : FuelMono (runFuel kayo_match_members_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_members_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    kayo_match_members_step __r (.call_match_members th env p f g qs) =
      KayoProg.run (do let v ← __kayo_body_match_members th env p f g qs; pure (.ret_match_members v)) __r := rfl
abbrev kayo_match_overloadIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_overloadOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_overload_step := kayo_cyclic_cast_match_step
theorem kayo_match_overload_fuel_mono : FuelMono (runFuel kayo_match_overload_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_overload_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern)) :
    kayo_match_overload_step __r (.call_match_overload th env p t f fs ps g gs qs) =
      KayoProg.run (do let v ← __kayo_body_match_overload th env p t f fs ps g gs qs; pure (.ret_match_overload v)) __r := rfl
abbrev kayo_match_preimageIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_preimageOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_preimage_step := kayo_cyclic_cast_match_step
theorem kayo_match_preimage_fuel_mono : FuelMono (runFuel kayo_match_preimage_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_preimage_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    kayo_match_preimage_step __r (.call_match_preimage th env f ps t) =
      KayoProg.run (do let v ← __kayo_body_match_preimage th env f ps t; pure (.ret_match_preimage v)) __r := rfl
abbrev kayo_match_repeatedIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_repeatedOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_repeated_step := kayo_cyclic_cast_match_step
theorem kayo_match_repeated_fuel_mono : FuelMono (runFuel kayo_match_repeated_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_repeated_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    kayo_match_repeated_step __r (.call_match_repeated th env c pis v t) =
      KayoProg.run (do let v ← __kayo_body_match_repeated th env c pis v t; pure (.ret_match_repeated v)) __r := rfl
abbrev kayo_match_seqIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_seqOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_seq_step := kayo_cyclic_cast_match_step
theorem kayo_match_seq_fuel_mono : FuelMono (runFuel kayo_match_seq_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_seq_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    kayo_match_seq_step __r (.call_match_seq th env c pis vis) =
      KayoProg.run (do let v ← __kayo_body_match_seq th env c pis vis; pure (.ret_match_seq v)) __r := rfl
abbrev kayo_match_unit_memberIn := kayo_cyclic_cast_matchIn
abbrev kayo_match_unit_memberOut := kayo_cyclic_cast_matchOut
abbrev kayo_match_unit_member_step := kayo_cyclic_cast_match_step
theorem kayo_match_unit_member_fuel_mono : FuelMono (runFuel kayo_match_unit_member_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_match_unit_member_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    kayo_match_unit_member_step __r (.call_match_unit_member th env f ps t) =
      KayoProg.run (do let v ← __kayo_body_match_unit_member th env f ps t; pure (.ret_match_unit_member v)) __r := rfl
abbrev kayo_repeated_arg_clashIn := kayo_cyclic_cast_matchIn
abbrev kayo_repeated_arg_clashOut := kayo_cyclic_cast_matchOut
abbrev kayo_repeated_arg_clash_step := kayo_cyclic_cast_match_step
theorem kayo_repeated_arg_clash_fuel_mono : FuelMono (runFuel kayo_repeated_arg_clash_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_repeated_arg_clash_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    kayo_repeated_arg_clash_step __r (.call_repeated_arg_clash th ps qs m) =
      KayoProg.run (do let v ← __kayo_body_repeated_arg_clash th ps qs m; pure (.ret_repeated_arg_clash v)) __r := rfl
abbrev kayo_seq_frameIn := kayo_cyclic_cast_matchIn
abbrev kayo_seq_frameOut := kayo_cyclic_cast_matchOut
abbrev kayo_seq_frame_step := kayo_cyclic_cast_match_step
theorem kayo_seq_frame_fuel_mono : FuelMono (runFuel kayo_seq_frame_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_seq_frame_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    kayo_seq_frame_step __r (.call_seq_frame th env c frame rest vis k) =
      KayoProg.run (do let v ← __kayo_body_seq_frame th env c frame rest vis k; pure (.ret_seq_frame v)) __r := rfl
abbrev kayo_seq_splitsIn := kayo_cyclic_cast_matchIn
abbrev kayo_seq_splitsOut := kayo_cyclic_cast_matchOut
abbrev kayo_seq_splits_step := kayo_cyclic_cast_match_step
theorem kayo_seq_splits_fuel_mono : FuelMono (runFuel kayo_seq_splits_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_seq_splits_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    kayo_seq_splits_step __r (.call_seq_splits th env c frame rest vis k most) =
      KayoProg.run (do let v ← __kayo_body_seq_splits th env c frame rest vis k most; pure (.ret_seq_splits v)) __r := rfl
abbrev kayo_unmetIn := kayo_cyclic_cast_matchIn
abbrev kayo_unmetOut := kayo_cyclic_cast_matchOut
abbrev kayo_unmet_step := kayo_cyclic_cast_match_step
theorem kayo_unmet_fuel_mono : FuelMono (runFuel kayo_unmet_step) := kayo_cyclic_cast_match_fuel_mono
theorem kayo_unmet_step_eq (__r : kayo_cyclic_cast_matchIn → Outcome kayo_cyclic_cast_matchOut) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    kayo_unmet_step __r (.call_unmet th env p t) =
      KayoProg.run (do let v ← __kayo_body_unmet th env p t; pure (.ret_unmet v)) __r := rfl
def __kayo_fn_cyclic_cast_match_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome (Option Matches) := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_cyclic_cast_match th env p t) with
  | .ret_cyclic_cast_match v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cyclic_cast_match := @__kayo_fn_cyclic_cast_match_fuel
def __kayo_fn_cyclic_cast_match (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome (Option Matches) := __kayo_fn_cyclic_cast_match_fuel defaultFuel th env p t
def __kayo_fn_each_then_fuel (fuel : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_each_then es th ps qs) with
  | .ret_each_then v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_each_then := @__kayo_fn_each_then_fuel
def __kayo_fn_each_then (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Matches := __kayo_fn_each_then_fuel defaultFuel es th ps qs
def __kayo_fn_lawful_miss_fuel (fuel : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_lawful_miss th env f ps qs m) with
  | .ret_lawful_miss v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lawful_miss := @__kayo_fn_lawful_miss_fuel
def __kayo_fn_lawful_miss (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : Outcome Matches := __kayo_fn_lawful_miss_fuel defaultFuel th env f ps qs m
def __kayo_fn_match_args_all_fuel (fuel : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_args_all th env ps qs) with
  | .ret_match_args_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_args_all := @__kayo_fn_match_args_all_fuel
def __kayo_fn_match_args_all (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Matches := __kayo_fn_match_args_all_fuel defaultFuel th env ps qs
def __kayo_fn_match_bag_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_bag th env c elems frames vis) with
  | .ret_match_bag v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_bag := @__kayo_fn_match_bag_fuel
def __kayo_fn_match_bag (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := __kayo_fn_match_bag_fuel defaultFuel th env c elems frames vis
def __kayo_fn_match_coll_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_coll th env c p t) with
  | .ret_match_coll v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_coll := @__kayo_fn_match_coll_fuel
def __kayo_fn_match_coll (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_match_coll_fuel defaultFuel th env c p t
def __kayo_fn_match_in_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_in th env p t) with
  | .ret_match_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_in := @__kayo_fn_match_in_fuel
def __kayo_fn_match_in (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_match_in_fuel defaultFuel th env p t
def __kayo_fn_match_last_fuel (fuel : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_last th es p q) with
  | .ret_match_last v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_last := @__kayo_fn_match_last_fuel
def __kayo_fn_match_last (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) : Outcome Matches := __kayo_fn_match_last_fuel defaultFuel th es p q
def __kayo_fn_match_members_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_members th env p f g qs) with
  | .ret_match_members v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_members := @__kayo_fn_match_members_fuel
def __kayo_fn_match_members (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) : Outcome Matches := __kayo_fn_match_members_fuel defaultFuel th env p f g qs
def __kayo_fn_match_overload_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_overload th env p t f fs ps g gs qs) with
  | .ret_match_overload v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_overload := @__kayo_fn_match_overload_fuel
def __kayo_fn_match_overload (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (f : String) (fs : (List KoreSort)) (ps : (List KorePattern)) (g : String) (gs : (List KoreSort)) (qs : (List KorePattern)) : Outcome Matches := __kayo_fn_match_overload_fuel defaultFuel th env p t f fs ps g gs qs
def __kayo_fn_match_preimage_fuel (fuel : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_preimage th env f ps t) with
  | .ret_match_preimage v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_preimage := @__kayo_fn_match_preimage_fuel
def __kayo_fn_match_preimage (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : Outcome Matches := __kayo_fn_match_preimage_fuel defaultFuel th env f ps t
def __kayo_fn_match_repeated_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_repeated th env c pis v t) with
  | .ret_match_repeated v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_repeated := @__kayo_fn_match_repeated_fuel
def __kayo_fn_match_repeated (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_match_repeated_fuel defaultFuel th env c pis v t
def __kayo_fn_match_seq_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_seq th env c pis vis) with
  | .ret_match_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_seq := @__kayo_fn_match_seq_fuel
def __kayo_fn_match_seq (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) : Outcome Matches := __kayo_fn_match_seq_fuel defaultFuel th env c pis vis
def __kayo_fn_match_unit_member_fuel (fuel : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : Outcome (Option Matches) := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_match_unit_member th env f ps t) with
  | .ret_match_unit_member v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_unit_member := @__kayo_fn_match_unit_member_fuel
def __kayo_fn_match_unit_member (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) : Outcome (Option Matches) := __kayo_fn_match_unit_member_fuel defaultFuel th env f ps t
def __kayo_fn_repeated_arg_clash_fuel (fuel : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_repeated_arg_clash th ps qs m) with
  | .ret_repeated_arg_clash v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_repeated_arg_clash := @__kayo_fn_repeated_arg_clash_fuel
def __kayo_fn_repeated_arg_clash (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) : Outcome Matches := __kayo_fn_repeated_arg_clash_fuel defaultFuel th ps qs m
def __kayo_fn_seq_frame_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_seq_frame th env c frame rest vis k) with
  | .ret_seq_frame v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_seq_frame := @__kayo_fn_seq_frame_fuel
def __kayo_fn_seq_frame (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) : Outcome Matches := __kayo_fn_seq_frame_fuel defaultFuel th env c frame rest vis k
def __kayo_fn_seq_splits_fuel (fuel : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_seq_splits th env c frame rest vis k most) with
  | .ret_seq_splits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_seq_splits := @__kayo_fn_seq_splits_fuel
def __kayo_fn_seq_splits (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) : Outcome Matches := __kayo_fn_seq_splits_fuel defaultFuel th env c frame rest vis k most
def __kayo_fn_unmet_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_cyclic_cast_match_step fuel (.call_unmet th env p t) with
  | .ret_unmet v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unmet := @__kayo_fn_unmet_fuel
def __kayo_fn_unmet (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_unmet_fuel defaultFuel th env p t
end
@[expose] def __kayo_fn_without_loose (env : Env) : Env :=
  Id.run ((do let __k_sf_2 ← (do let __k_fl_0 ← (pure (env).loose); let __k_fi_1 ← (pure (env).terms); __k_fl_0.foldlM (fun m k => (pure (KayoMap.remove m k))) __k_fi_1); pure ({ env with terms := __k_sf_2, loose := ([] : List String) } : Env)) : Id Env)
@[expose] section
inductive kayo_wide_argIn where
  | call_wide_arg (p : KorePattern)
inductive kayo_wide_argOut where
  | ret_wide_arg : Bool → kayo_wide_argOut
abbrev __kayo_req_wide_arg {ε : Type} (p : KorePattern) : KayoBody kayo_wide_argIn kayo_wide_argOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_wide_arg p)) fun
    | .ret_wide_arg v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_wide_arg (p : KorePattern) : KayoBody kayo_wide_argIn kayo_wide_argOut Empty Bool :=
  (match p with | (KorePattern.Top _) => (pure true) | (KorePattern.Or _ _) => (pure true) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_wide_arg x)))) __k_fi_1) | (KorePattern.And _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_wide_arg x)) else pure false)) __k_fi_3) | _ => (pure false))
def kayo_wide_arg_body : kayo_wide_argIn → KayoBody kayo_wide_argIn kayo_wide_argOut Empty kayo_wide_argOut
  | .call_wide_arg p => do let v ← __kayo_body_wide_arg p; pure (.ret_wide_arg v)
def kayo_wide_arg_step (r : kayo_wide_argIn → Outcome kayo_wide_argOut) (s : kayo_wide_argIn) := (kayo_wide_arg_body s).run r
theorem kayo_wide_arg_fuel_mono : FuelMono (runFuel kayo_wide_arg_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_wide_arg_body)
def __kayo_fn_wide_arg_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_wide_arg_step fuel (.call_wide_arg p) with
  | .ret_wide_arg v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_wide_arg := @__kayo_fn_wide_arg_fuel
def __kayo_fn_wide_arg (p : KorePattern) : Outcome Bool := __kayo_fn_wide_arg_fuel defaultFuel p
end
@[expose] section
inductive kayo_match_callIn where
  | call_match_call (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern)
inductive kayo_match_callOut where
  | ret_match_call : Matches → kayo_match_callOut
abbrev __kayo_req_match_call {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_match_callIn kayo_match_callOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_call th env p t)) fun
    | .ret_match_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_match_call (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_match_callIn kayo_match_callOut Empty Matches :=
  (let __k_scrut_0 := (p, t); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f ss ps)), (KorePattern.App (KoreApp.App g ts qs))) => (do let __k_if_3 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_wide_arg x)))) __k_fi_2); if __k_if_3 then (pure Matches.Unsure) else (do let __k_if_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (f == g) then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length))) else pure false); if __k_sc_4 then (pure ((UInt64.ofNat (ss).length) == (UInt64.ofNat (ts).length))) else pure false); if __k_sc_5 then (pure ((__kayo_fn_coll_head th f) == Option.none)) else pure false); if __k_sc_6 then (if (__kayo_fn_pins_float_args th f qs) then pure true else (pure (p == t))) else pure false); if __k_if_7 then (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_match_sorts env ss ts)); (match __k_scrut_8 with | (Option.some e) => (do let __k_if_10 ← (if (p == t) then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure (Matches.Envs [e])) else (KayoBody.lift (__kayo_fn_match_args_all th e ps qs))) | Option.none => (KayoBody.lift (__kayo_fn_match_in th env p t)))) else (KayoBody.lift (__kayo_fn_match_in th env p t)))) | _ => (KayoBody.lift (__kayo_fn_match_in th env p t))))
def kayo_match_call_body : kayo_match_callIn → KayoBody kayo_match_callIn kayo_match_callOut Empty kayo_match_callOut
  | .call_match_call th env p t => do let v ← __kayo_body_match_call th env p t; pure (.ret_match_call v)
def kayo_match_call_step (r : kayo_match_callIn → Outcome kayo_match_callOut) (s : kayo_match_callIn) := (kayo_match_call_body s).run r
theorem kayo_match_call_fuel_mono : FuelMono (runFuel kayo_match_call_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_match_call_body)
def __kayo_fn_match_call_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_match_call_step fuel (.call_match_call th env p t) with
  | .ret_match_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_call := @__kayo_fn_match_call_fuel
def __kayo_fn_match_call (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_match_call_fuel defaultFuel th env p t
end
@[expose] def __kayo_fn_unsure_ticket (th : Theory) : String :=
  Id.run ((do let __k_if_0 ← (if (((th).ovl).inverse != (KayoMap.empty : KayoMap String Inverse)) then (pure ((KayoMap.get (th).readings "overloading-constructor-in-left-side") == (Option.some "rest"))) else pure false); if __k_if_0 then (pure "reading:overloading-constructor-in-left-side") else (if ((th).ovl).on then (pure "overload-uncovered") else (if (th).float_on then (pure "float-match") else (if (th).range_on then (pure "range-match") else (pure "coll-match"))))) : Id String)
@[expose] section
inductive kayo_spansIn where
  | call_spans (p : KorePattern)
inductive kayo_spansOut where
  | ret_spans : Bool → kayo_spansOut
abbrev __kayo_req_spans {ε : Type} (p : KorePattern) : KayoBody kayo_spansIn kayo_spansOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_spans p)) fun
    | .ret_spans v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_spans (p : KorePattern) : KayoBody kayo_spansIn kayo_spansOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_wide_arg x)))) __k_fi_1) | _ => (pure false))
def kayo_spans_body : kayo_spansIn → KayoBody kayo_spansIn kayo_spansOut Empty kayo_spansOut
  | .call_spans p => do let v ← __kayo_body_spans p; pure (.ret_spans v)
def kayo_spans_step (r : kayo_spansIn → Outcome kayo_spansOut) (s : kayo_spansIn) := (kayo_spans_body s).run r
theorem kayo_spans_fuel_mono : FuelMono (runFuel kayo_spans_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_spans_body)
def __kayo_fn_spans_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_spans_step fuel (.call_spans p) with
  | .ret_spans v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_spans := @__kayo_fn_spans_fuel
def __kayo_fn_spans (p : KorePattern) : Outcome Bool := __kayo_fn_spans_fuel defaultFuel p
end
@[expose] def __kayo_fn_settled (m : Matches) : Matches :=
  Id.run ((match m with | (Matches.Envs es) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (pure (e).doubt))) __k_fi_1); if __k_if_2 then (pure Matches.Maybe) else (pure m)) | _ => (pure m)) : Id Matches)
@[expose] section
inductive kayo_match_allIn where
  | call_match_all (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern)
inductive kayo_match_allOut where
  | ret_match_all : Matches → kayo_match_allOut
abbrev __kayo_req_match_all {ε : Type} (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_match_allIn kayo_match_allOut ε Matches :=
  KayoBody.bind (KayoBody.request (.call_match_all th env p t)) fun
    | .ret_match_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_match_all (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_match_allIn kayo_match_allOut Empty Matches :=
  (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_match_in th env p t)); pure (__kayo_fn_settled __k_arg_0))
def kayo_match_all_body : kayo_match_allIn → KayoBody kayo_match_allIn kayo_match_allOut Empty kayo_match_allOut
  | .call_match_all th env p t => do let v ← __kayo_body_match_all th env p t; pure (.ret_match_all v)
def kayo_match_all_step (r : kayo_match_allIn → Outcome kayo_match_allOut) (s : kayo_match_allIn) := (kayo_match_all_body s).run r
theorem kayo_match_all_fuel_mono : FuelMono (runFuel kayo_match_all_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_match_all_body)
def __kayo_fn_match_all_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := do
  match ← runFuel kayo_match_all_step fuel (.call_match_all th env p t) with
  | .ret_match_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_match_all := @__kayo_fn_match_all_fuel
def __kayo_fn_match_all (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome Matches := __kayo_fn_match_all_fuel defaultFuel th env p t
end

end KayoSpec
