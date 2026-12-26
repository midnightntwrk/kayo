module
public import Spec.TheoryCmp
public import Spec.TheoryCanon
public import Spec.Validate
public import Spec.Overload

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_flatten_andIn where
  | call_flatten_and (p : KorePattern)
inductive kayo_flatten_andOut where
  | ret_flatten_and : (List KorePattern) → kayo_flatten_andOut
abbrev __kayo_req_flatten_and {ε : Type} (p : KorePattern) : KayoBody kayo_flatten_andIn kayo_flatten_andOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_flatten_and p)) fun
    | .ret_flatten_and v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_flatten_and (p : KorePattern) : KayoBody kayo_flatten_andIn kayo_flatten_andOut Empty (List KorePattern) :=
  (match p with | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_flatten_and x)); pure (acc ++ __k_b_2))) __k_fi_1) | (KorePattern.Top _) => (pure ([] : List KorePattern)) | _ => (pure [p]))
def kayo_flatten_and_body : kayo_flatten_andIn → KayoBody kayo_flatten_andIn kayo_flatten_andOut Empty kayo_flatten_andOut
  | .call_flatten_and p => do let v ← __kayo_body_flatten_and p; pure (.ret_flatten_and v)
def kayo_flatten_and_step (r : kayo_flatten_andIn → Outcome kayo_flatten_andOut) (s : kayo_flatten_andIn) := (kayo_flatten_and_body s).run r
theorem kayo_flatten_and_fuel_mono : FuelMono (runFuel kayo_flatten_and_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_flatten_and_body)
def __kayo_fn_flatten_and_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_flatten_and_step fuel (.call_flatten_and p) with
  | .ret_flatten_and v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_flatten_and := @__kayo_fn_flatten_and_fuel
def __kayo_fn_flatten_and (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_flatten_and_fuel defaultFuel p
end
@[expose] def __kayo_fn_reading (th : Theory) (key : String) : (Option String) :=
  Id.run ((pure (KayoMap.get (th).readings key)) : Id (Option String))
@[expose] def __kayo_fn_ctors_rigid (th : Theory) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_reading th "constructor-attribute-meaning"); (match __k_scrut_0 with | (Option.some v) => (if (v != "stated-laws-only") then pure true else (pure (!(th).ctor_equated))) | Option.none => (if (th).explicit then (pure (!(th).ctor_equated)) else pure false))) : Id Bool)
@[expose] section
inductive kayo_sort_keyIn where
  | call_sort_key (s : KoreSort)
inductive kayo_sort_keyOut where
  | ret_sort_key : String → kayo_sort_keyOut
abbrev __kayo_req_sort_key {ε : Type} (s : KoreSort) : KayoBody kayo_sort_keyIn kayo_sort_keyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_sort_key s)) fun
    | .ret_sort_key v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_key (s : KoreSort) : KayoBody kayo_sort_keyIn kayo_sort_keyOut Empty String :=
  (match s with | (KoreSort.Var n) => (pure n) | (KoreSort.App n xs) => (do let __k_a_4 ← (do let __k_b_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc x => (if (acc == "") then ((__kayo_req_sort_key x)) else (do let __k_b_2 ← ((__kayo_req_sort_key x)); pure (KayoConcat.kConcat (KayoConcat.kConcat acc ",") __k_b_2)))) __k_fi_1); pure (KayoConcat.kConcat (KayoConcat.kConcat n "{") __k_b_3)); pure (KayoConcat.kConcat __k_a_4 "}")))
def kayo_sort_key_body : kayo_sort_keyIn → KayoBody kayo_sort_keyIn kayo_sort_keyOut Empty kayo_sort_keyOut
  | .call_sort_key s => do let v ← __kayo_body_sort_key s; pure (.ret_sort_key v)
def kayo_sort_key_step (r : kayo_sort_keyIn → Outcome kayo_sort_keyOut) (s : kayo_sort_keyIn) := (kayo_sort_key_body s).run r
theorem kayo_sort_key_fuel_mono : FuelMono (runFuel kayo_sort_key_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_key_body)
def __kayo_fn_sort_key_fuel (fuel : Nat) (s : KoreSort) : Outcome String := do
  match ← runFuel kayo_sort_key_step fuel (.call_sort_key s) with
  | .ret_sort_key v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_key := @__kayo_fn_sort_key_fuel
def __kayo_fn_sort_key (s : KoreSort) : Outcome String := __kayo_fn_sort_key_fuel defaultFuel s
end
@[expose] def __kayo_fn_head_key (f : String) (ss : (List KoreSort)) : Outcome String :=
  ((if (f == "inj") then (do let __k_a_5 ← (do let __k_b_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc x => (do let __k_a_3 ← (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_sort_key x)); pure (KayoConcat.kConcat acc __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ","))) __k_fi_1); pure (KayoConcat.kConcat (KayoConcat.kConcat f "{") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 "}")) else (pure f)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_bind_sortIn where
  | call_bind_sort (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort)
  | call_bind_sorts (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort))
inductive kayo_bind_sortOut where
  | ret_bind_sort : (Option (KayoMap String KoreSort)) → kayo_bind_sortOut
  | ret_bind_sorts : (Option (KayoMap String KoreSort)) → kayo_bind_sortOut
abbrev __kayo_req_bind_sort {ε : Type} (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) : KayoBody kayo_bind_sortIn kayo_bind_sortOut ε (Option (KayoMap String KoreSort)) :=
  KayoBody.bind (KayoBody.request (.call_bind_sort m p t)) fun
    | .ret_bind_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_bind_sorts {ε : Type} (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) : KayoBody kayo_bind_sortIn kayo_bind_sortOut ε (Option (KayoMap String KoreSort)) :=
  KayoBody.bind (KayoBody.request (.call_bind_sorts m ps ts)) fun
    | .ret_bind_sorts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind_sort (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) : KayoBody kayo_bind_sortIn kayo_bind_sortOut Empty (Option (KayoMap String KoreSort)) :=
  (match p with | (KoreSort.Var n) => (let __k_scrut_0 := (KayoMap.get m n); (match __k_scrut_0 with | (Option.some old) => (if (old == t) then (pure (Option.some m)) else (pure Option.none)) | Option.none => (pure (Option.some (KayoMap.insert m n t))))) | (KoreSort.App n ps) => (match t with | (KoreSort.App k ts) => (if (n == k) then ((__kayo_req_bind_sorts m ps ts)) else (pure Option.none)) | (KoreSort.Var _) => (pure Option.none)))
def __kayo_body_bind_sorts (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) : KayoBody kayo_bind_sortIn kayo_bind_sortOut Empty (Option (KayoMap String KoreSort)) :=
  (let __k_scrut_0 := (ps, ts); (match __k_scrut_0 with | ([], []) => (pure (Option.some m)) | ((p :: pr), (t :: tr)) => (do let __k_scrut_1 ← ((__kayo_req_bind_sort m p t)); (match __k_scrut_1 with | (Option.some next) => ((__kayo_req_bind_sorts next pr tr)) | Option.none => (pure Option.none))) | _ => (pure Option.none)))
def kayo_bind_sort_body : kayo_bind_sortIn → KayoBody kayo_bind_sortIn kayo_bind_sortOut Empty kayo_bind_sortOut
  | .call_bind_sort m p t => do let v ← __kayo_body_bind_sort m p t; pure (.ret_bind_sort v)
  | .call_bind_sorts m ps ts => do let v ← __kayo_body_bind_sorts m ps ts; pure (.ret_bind_sorts v)
def kayo_bind_sort_step (r : kayo_bind_sortIn → Outcome kayo_bind_sortOut) (s : kayo_bind_sortIn) := (kayo_bind_sort_body s).run r
theorem kayo_bind_sort_fuel_mono : FuelMono (runFuel kayo_bind_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_sort_body)
theorem kayo_bind_sort_step_eq (__r : kayo_bind_sortIn → Outcome kayo_bind_sortOut) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    kayo_bind_sort_step __r (.call_bind_sort m p t) =
      KayoProg.run (do let v ← __kayo_body_bind_sort m p t; pure (.ret_bind_sort v)) __r := rfl
abbrev kayo_bind_sortsIn := kayo_bind_sortIn
abbrev kayo_bind_sortsOut := kayo_bind_sortOut
abbrev kayo_bind_sorts_step := kayo_bind_sort_step
theorem kayo_bind_sorts_fuel_mono : FuelMono (runFuel kayo_bind_sorts_step) := kayo_bind_sort_fuel_mono
theorem kayo_bind_sorts_step_eq (__r : kayo_bind_sortIn → Outcome kayo_bind_sortOut) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    kayo_bind_sorts_step __r (.call_bind_sorts m ps ts) =
      KayoProg.run (do let v ← __kayo_body_bind_sorts m ps ts; pure (.ret_bind_sorts v)) __r := rfl
def __kayo_fn_bind_sort_fuel (fuel : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) : Outcome (Option (KayoMap String KoreSort)) := do
  match ← runFuel kayo_bind_sort_step fuel (.call_bind_sort m p t) with
  | .ret_bind_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_sort := @__kayo_fn_bind_sort_fuel
def __kayo_fn_bind_sort (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) : Outcome (Option (KayoMap String KoreSort)) := __kayo_fn_bind_sort_fuel defaultFuel m p t
def __kayo_fn_bind_sorts_fuel (fuel : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) : Outcome (Option (KayoMap String KoreSort)) := do
  match ← runFuel kayo_bind_sort_step fuel (.call_bind_sorts m ps ts) with
  | .ret_bind_sorts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_sorts := @__kayo_fn_bind_sorts_fuel
def __kayo_fn_bind_sorts (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) : Outcome (Option (KayoMap String KoreSort)) := __kayo_fn_bind_sorts_fuel defaultFuel m ps ts
end
@[expose] section
inductive kayo_open_sortIn where
  | call_open_sort (s : KoreSort)
inductive kayo_open_sortOut where
  | ret_open_sort : Bool → kayo_open_sortOut
abbrev __kayo_req_open_sort {ε : Type} (s : KoreSort) : KayoBody kayo_open_sortIn kayo_open_sortOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_open_sort s)) fun
    | .ret_open_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_sort (s : KoreSort) : KayoBody kayo_open_sortIn kayo_open_sortOut Empty Bool :=
  (match s with | (KoreSort.Var _) => (pure true) | (KoreSort.App _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_open_sort x)))) __k_fi_1))
def kayo_open_sort_body : kayo_open_sortIn → KayoBody kayo_open_sortIn kayo_open_sortOut Empty kayo_open_sortOut
  | .call_open_sort s => do let v ← __kayo_body_open_sort s; pure (.ret_open_sort v)
def kayo_open_sort_step (r : kayo_open_sortIn → Outcome kayo_open_sortOut) (s : kayo_open_sortIn) := (kayo_open_sort_body s).run r
theorem kayo_open_sort_fuel_mono : FuelMono (runFuel kayo_open_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_sort_body)
def __kayo_fn_open_sort_fuel (fuel : Nat) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_open_sort_step fuel (.call_open_sort s) with
  | .ret_open_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_sort := @__kayo_fn_open_sort_fuel
def __kayo_fn_open_sort (s : KoreSort) : Outcome Bool := __kayo_fn_open_sort_fuel defaultFuel s
end
@[expose] def __kayo_fn_edge_image (p : KoreSort) (q : KoreSort) (s : KoreSort) : Outcome (Option KoreSort) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_bind_sort (KayoMap.empty : KayoMap String KoreSort) p s)); (match __k_scrut_0 with | (Option.some m) => (let pairs := (m).entries; (do let __k_lv_14 ← (do let __k_arg_7 ← (do let __k_fl_2 ← (pure pairs); kayoFilterMapGather (β := String) __k_fl_2 (fun __fold_el_1 => (do let __k_lv_4 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let k := __k_p1_5; (pure (Option.some k))))))); let __k_arg_13 ← (do let __k_fl_8 ← (pure pairs); kayoFilterMapGather (β := KoreSort) __k_fl_8 (fun __fold_el_3 => (do let __k_lv_10 ← (pure __fold_el_3); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let v := __k_p2_12; (pure (Option.some v))))))); KayoBody.lift (__kayo_fn_subst_sort __k_arg_7 __k_arg_13 q)); (let image := __k_lv_14; (do let __k_if_15 ← (KayoBody.lift (__kayo_fn_open_sort image)); if __k_if_15 then (pure Option.none) else (pure (Option.some image)))))) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
@[expose] def __kayo_fn_one_value_app (p : KorePattern) : (Option (String × (List KoreSort))) :=
  Id.run ((match p with | (KorePattern.Exists _ (KoreElemVar.ElemVar v s) (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar w t)) (KorePattern.App (KoreApp.App f fs xs)))) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (v == w) then (pure (s == t)) else pure false); if __k_sc_0 then (pure (__kayo_fn_distinct_vars (xs ++ [(KorePattern.ElemVar (KoreElemVar.ElemVar v s))]))) else pure false); if __k_if_1 then (pure (Option.some (f, fs))) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option (String × (List KoreSort))))
@[expose] def __kayo_fn_one_value_names (ss : (List KoreSentence)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom _ p attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (let __k_scrut_4 := (__kayo_fn_one_value_app p); (match __k_scrut_4 with | (Option.some (f, _)) => (pure (Option.some f)) | Option.none => (pure Option.none)))) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_direct_children (p : KorePattern) : (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => ps | (KorePattern.Not _ x) => [x] | (KorePattern.And _ xs) => xs | (KorePattern.Or _ xs) => xs | (KorePattern.Implies _ x y) => [x, y] | (KorePattern.Iff _ x y) => [x, y] | (KorePattern.Exists _ _ x) => [x] | (KorePattern.Forall _ _ x) => [x] | (KorePattern.Mu _ x) => [x] | (KorePattern.Nu _ x) => [x] | (KorePattern.Ceil _ _ x) => [x] | (KorePattern.Floor _ _ x) => [x] | (KorePattern.Equals _ _ x y) => [x, y] | (KorePattern.In _ _ x y) => [x, y] | (KorePattern.Next _ x) => [x] | (KorePattern.Rewrites _ x y) => [x, y] | _ => [])
def __kayo_fn_add_elem (acc : (List KoreElemVar)) (bound : KoreElemVar) (v : KoreElemVar) : (List KoreElemVar) :=
  Id.run ((do let __k_if_2 ← (if (v == bound) then pure true else (do let __k_fl_0 ← (pure acc); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_1)); if __k_if_2 then (pure acc) else (pure (acc ++ [v]))) : Id (List KoreElemVar))
@[expose] def __kayo_fn_unique_pats (xs : (List KorePattern)) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_if_4 ← (do let __k_fl_2 ← (pure acc); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun b y => (if b then pure true else (pure (y == x)))) __k_fi_3); if __k_if_4 then (pure acc) else (pure (acc ++ [x])))) __k_fi_1) : Id (List KorePattern))
@[expose] section
inductive kayo_has_varsIn where
  | call_has_vars (p : KorePattern)
inductive kayo_has_varsOut where
  | ret_has_vars : Bool → kayo_has_varsOut
abbrev __kayo_req_has_vars {ε : Type} (p : KorePattern) : KayoBody kayo_has_varsIn kayo_has_varsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_vars p)) fun
    | .ret_has_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_vars (p : KorePattern) : KayoBody kayo_has_varsIn kayo_has_varsOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.SetVar _) => (pure true) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_vars x)))) __k_fi_1) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_vars x)))) __k_fi_3))
def kayo_has_vars_body : kayo_has_varsIn → KayoBody kayo_has_varsIn kayo_has_varsOut Empty kayo_has_varsOut
  | .call_has_vars p => do let v ← __kayo_body_has_vars p; pure (.ret_has_vars v)
def kayo_has_vars_step (r : kayo_has_varsIn → Outcome kayo_has_varsOut) (s : kayo_has_varsIn) := (kayo_has_vars_body s).run r
theorem kayo_has_vars_fuel_mono : FuelMono (runFuel kayo_has_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_vars_body)
def __kayo_fn_has_vars_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_vars_step fuel (.call_has_vars p) with
  | .ret_has_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_vars := @__kayo_fn_has_vars_fuel
def __kayo_fn_has_vars (p : KorePattern) : Outcome Bool := __kayo_fn_has_vars_fuel defaultFuel p
end
@[expose] def __kayo_fn_prio_value (p : Prio) : Int :=
  (match p with | (Prio.Known n) => n | (Prio.Unknown _) => (((0 : Int) : Int) - (1 : Int)))
@[expose] def __kayo_checked_prio_value (p : Prio) : KayoRes Int :=
  (match p with | (Prio.Known n) => (pure n) | (Prio.Unknown _) => (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))))
@[expose] def __kayo_fn_eqn_prio (e : Eqn) : Prio :=
  (match e with | (Eqn.Eqn p _ _ _ _) => p)
@[expose] section
inductive kayo_pat_nodesIn where
  | call_pat_nodes (p : KorePattern)
inductive kayo_pat_nodesOut where
  | ret_pat_nodes : Int → kayo_pat_nodesOut
abbrev __kayo_req_pat_nodes {ε : Type} (p : KorePattern) : KayoBody kayo_pat_nodesIn kayo_pat_nodesOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pat_nodes p)) fun
    | .ret_pat_nodes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_nodes (p : KorePattern) : KayoBody kayo_pat_nodesIn kayo_pat_nodesOut Empty Int :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (1 : Int)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_pat_nodes x)); KayoLift.kLift (KayoInt.kAdd acc __k_b_2))) __k_fi_1) | _ => (pure (1 : Int)))
def kayo_pat_nodes_body : kayo_pat_nodesIn → KayoBody kayo_pat_nodesIn kayo_pat_nodesOut Empty kayo_pat_nodesOut
  | .call_pat_nodes p => do let v ← __kayo_body_pat_nodes p; pure (.ret_pat_nodes v)
def kayo_pat_nodes_step (r : kayo_pat_nodesIn → Outcome kayo_pat_nodesOut) (s : kayo_pat_nodesIn) := (kayo_pat_nodes_body s).run r
theorem kayo_pat_nodes_fuel_mono : FuelMono (runFuel kayo_pat_nodes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_nodes_body)
def __kayo_fn_pat_nodes_fuel (fuel : Nat) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_pat_nodes_step fuel (.call_pat_nodes p) with
  | .ret_pat_nodes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_nodes := @__kayo_fn_pat_nodes_fuel
def __kayo_fn_pat_nodes (p : KorePattern) : Outcome Int := __kayo_fn_pat_nodes_fuel defaultFuel p
end
@[expose] def __kayo_fn_is_bottom (p : KorePattern) : Bool :=
  (match p with | (KorePattern.Bottom _) => true | _ => false)
@[expose] section
inductive kayo_subst_sort_patIn where
  | call_subst_sort_pat (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern)
inductive kayo_subst_sort_patOut where
  | ret_subst_sort_pat : KorePattern → kayo_subst_sort_patOut
abbrev __kayo_req_subst_sort_pat {ε : Type} (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) : KayoBody kayo_subst_sort_patIn kayo_subst_sort_patOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_subst_sort_pat ps xs p)) fun
    | .ret_subst_sort_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_subst_sort_pat (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) : KayoBody kayo_subst_sort_patIn kayo_subst_sort_patOut Empty KorePattern :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_ca_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (KoreElemVar.ElemVar n __k_ca_0)); pure (KorePattern.ElemVar __k_ca_1)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (KoreSetVar.SetVar n __k_ca_2)); pure (KorePattern.SetVar __k_ca_3)) | (KorePattern.App (KoreApp.App f ss args)) => (do let __k_ca_14 ← (do let __k_ca_8 ← (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure ([] : List KoreSort)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let s := __fold_el_1; (do let __k_e_7 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); let __k_ca_13 ← (do let __k_fl_9 ← (pure args); let __k_fi_10 ← (pure ([] : List KorePattern)); __k_fl_9.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_12 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (__fold_acc_2 ++ [__k_e_12])))) __k_fi_10); pure (KoreApp.App f __k_ca_8 __k_ca_13)); pure (KorePattern.App __k_ca_14)) | (KorePattern.Top s) => (do let __k_ca_15 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (KorePattern.Top __k_ca_15)) | (KorePattern.Bottom s) => (do let __k_ca_16 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (KorePattern.Bottom __k_ca_16)) | (KorePattern.Not s x) => (do let __k_ca_17 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_18 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Not __k_ca_17 __k_ca_18)) | (KorePattern.And s ys) => (do let __k_ca_19 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_24 ← (do let __k_fl_20 ← (pure ys); let __k_fi_21 ← (pure ([] : List KorePattern)); __k_fl_20.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_23 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (__fold_acc_4 ++ [__k_e_23])))) __k_fi_21); pure (KorePattern.And __k_ca_19 __k_ca_24)) | (KorePattern.Or s ys) => (do let __k_ca_25 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_30 ← (do let __k_fl_26 ← (pure ys); let __k_fi_27 ← (pure ([] : List KorePattern)); __k_fl_26.foldlM (fun __fold_acc_6 __fold_el_7 => (let x := __fold_el_7; (do let __k_e_29 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (__fold_acc_6 ++ [__k_e_29])))) __k_fi_27); pure (KorePattern.Or __k_ca_25 __k_ca_30)) | (KorePattern.Implies s x y) => (do let __k_ca_31 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_32 ← ((__kayo_req_subst_sort_pat ps xs x)); let __k_ca_33 ← ((__kayo_req_subst_sort_pat ps xs y)); pure (KorePattern.Implies __k_ca_31 __k_ca_32 __k_ca_33)) | (KorePattern.Iff s x y) => (do let __k_ca_34 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_35 ← ((__kayo_req_subst_sort_pat ps xs x)); let __k_ca_36 ← ((__kayo_req_subst_sort_pat ps xs y)); pure (KorePattern.Iff __k_ca_34 __k_ca_35 __k_ca_36)) | (KorePattern.Exists s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_37 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_39 ← (do let __k_ca_38 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs t)); pure (KoreElemVar.ElemVar n __k_ca_38)); let __k_ca_40 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Exists __k_ca_37 __k_ca_39 __k_ca_40)) | (KorePattern.Forall s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_41 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_43 ← (do let __k_ca_42 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs t)); pure (KoreElemVar.ElemVar n __k_ca_42)); let __k_ca_44 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Forall __k_ca_41 __k_ca_43 __k_ca_44)) | (KorePattern.Mu (KoreSetVar.SetVar n t) x) => (do let __k_ca_46 ← (do let __k_ca_45 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs t)); pure (KoreSetVar.SetVar n __k_ca_45)); let __k_ca_47 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Mu __k_ca_46 __k_ca_47)) | (KorePattern.Nu (KoreSetVar.SetVar n t) x) => (do let __k_ca_49 ← (do let __k_ca_48 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs t)); pure (KoreSetVar.SetVar n __k_ca_48)); let __k_ca_50 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Nu __k_ca_49 __k_ca_50)) | (KorePattern.Ceil a r x) => (do let __k_ca_51 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs a)); let __k_ca_52 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs r)); let __k_ca_53 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Ceil __k_ca_51 __k_ca_52 __k_ca_53)) | (KorePattern.Floor a r x) => (do let __k_ca_54 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs a)); let __k_ca_55 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs r)); let __k_ca_56 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Floor __k_ca_54 __k_ca_55 __k_ca_56)) | (KorePattern.Equals a r x y) => (do let __k_ca_57 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs a)); let __k_ca_58 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs r)); let __k_ca_59 ← ((__kayo_req_subst_sort_pat ps xs x)); let __k_ca_60 ← ((__kayo_req_subst_sort_pat ps xs y)); pure (KorePattern.Equals __k_ca_57 __k_ca_58 __k_ca_59 __k_ca_60)) | (KorePattern.In a r x y) => (do let __k_ca_61 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs a)); let __k_ca_62 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs r)); let __k_ca_63 ← ((__kayo_req_subst_sort_pat ps xs x)); let __k_ca_64 ← ((__kayo_req_subst_sort_pat ps xs y)); pure (KorePattern.In __k_ca_61 __k_ca_62 __k_ca_63 __k_ca_64)) | (KorePattern.Next s x) => (do let __k_ca_65 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_66 ← ((__kayo_req_subst_sort_pat ps xs x)); pure (KorePattern.Next __k_ca_65 __k_ca_66)) | (KorePattern.Rewrites s x y) => (do let __k_ca_67 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); let __k_ca_68 ← ((__kayo_req_subst_sort_pat ps xs x)); let __k_ca_69 ← ((__kayo_req_subst_sort_pat ps xs y)); pure (KorePattern.Rewrites __k_ca_67 __k_ca_68 __k_ca_69)) | (KorePattern.Dv s t) => (do let __k_ca_70 ← (KayoBody.lift (__kayo_fn_subst_sort ps xs s)); pure (KorePattern.Dv __k_ca_70 t)) | _ => (pure p))
def kayo_subst_sort_pat_body : kayo_subst_sort_patIn → KayoBody kayo_subst_sort_patIn kayo_subst_sort_patOut Empty kayo_subst_sort_patOut
  | .call_subst_sort_pat ps xs p => do let v ← __kayo_body_subst_sort_pat ps xs p; pure (.ret_subst_sort_pat v)
def kayo_subst_sort_pat_step (r : kayo_subst_sort_patIn → Outcome kayo_subst_sort_patOut) (s : kayo_subst_sort_patIn) := (kayo_subst_sort_pat_body s).run r
theorem kayo_subst_sort_pat_fuel_mono : FuelMono (runFuel kayo_subst_sort_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_subst_sort_pat_body)
def __kayo_fn_subst_sort_pat_fuel (fuel : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_subst_sort_pat_step fuel (.call_subst_sort_pat ps xs p) with
  | .ret_subst_sort_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_subst_sort_pat := @__kayo_fn_subst_sort_pat_fuel
def __kayo_fn_subst_sort_pat (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_subst_sort_pat_fuel defaultFuel ps xs p
end
@[expose] def __kayo_fn_var_key (n : String) (s : KoreSort) : Outcome String :=
  ((do let __k_b_0 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_0)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_free_inIn where
  | call_free_in (key : String) (p : KorePattern)
inductive kayo_free_inOut where
  | ret_free_in : Bool → kayo_free_inOut
abbrev __kayo_req_free_in {ε : Type} (key : String) (p : KorePattern) : KayoBody kayo_free_inIn kayo_free_inOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_free_in key p)) fun
    | .ret_free_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_free_in (key : String) (p : KorePattern) : KayoBody kayo_free_inIn kayo_free_inOut Empty Bool :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_0 == key)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_1 == key)) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_2 != key)); if __k_sc_3 then ((__kayo_req_free_in key x)) else pure false) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_sc_5 ← (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_4 != key)); if __k_sc_5 then ((__kayo_req_free_in key x)) else pure false) | _ => (do let __k_fl_6 ← (pure (__kayo_fn_direct_children p)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_free_in key x)))) __k_fi_7))
def kayo_free_in_body : kayo_free_inIn → KayoBody kayo_free_inIn kayo_free_inOut Empty kayo_free_inOut
  | .call_free_in key p => do let v ← __kayo_body_free_in key p; pure (.ret_free_in v)
def kayo_free_in_step (r : kayo_free_inIn → Outcome kayo_free_inOut) (s : kayo_free_inIn) := (kayo_free_in_body s).run r
theorem kayo_free_in_fuel_mono : FuelMono (runFuel kayo_free_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_free_in_body)
def __kayo_fn_free_in_fuel (fuel : Nat) (key : String) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_free_in_step fuel (.call_free_in key p) with
  | .ret_free_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_free_in := @__kayo_fn_free_in_fuel
def __kayo_fn_free_in (key : String) (p : KorePattern) : Outcome Bool := __kayo_fn_free_in_fuel defaultFuel key p
end
@[expose] section
inductive kayo_fresh_nameIn where
  | call_fresh_name (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern)
inductive kayo_fresh_nameOut where
  | ret_fresh_name : String → kayo_fresh_nameOut
abbrev __kayo_req_fresh_name {ε : Type} (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : KayoBody kayo_fresh_nameIn kayo_fresh_nameOut ε String :=
  KayoBody.bind (KayoBody.request (.call_fresh_name env n t x)) fun
    | .ret_fresh_name v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fresh_name (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : KayoBody kayo_fresh_nameIn kayo_fresh_nameOut Empty String :=
  (let m := (KayoConcat.kConcat n "'"); (do let __k_if_10 ← (do let __k_sc_8 ← (do let __k_fl_1 ← (pure (env).entries); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let v := __k_p2_7; (if acc then pure true else (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_var_key m t)); KayoBody.lift (__kayo_fn_free_in __k_arg_5 v)))))))) __k_fi_2); if __k_sc_8 then pure true else (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_var_key m t)); KayoBody.lift (__kayo_fn_free_in __k_arg_9 x))); if __k_if_10 then ((__kayo_req_fresh_name env m t x)) else (pure m)))
def kayo_fresh_name_body : kayo_fresh_nameIn → KayoBody kayo_fresh_nameIn kayo_fresh_nameOut Empty kayo_fresh_nameOut
  | .call_fresh_name env n t x => do let v ← __kayo_body_fresh_name env n t x; pure (.ret_fresh_name v)
def kayo_fresh_name_step (r : kayo_fresh_nameIn → Outcome kayo_fresh_nameOut) (s : kayo_fresh_nameIn) := (kayo_fresh_name_body s).run r
theorem kayo_fresh_name_fuel_mono : FuelMono (runFuel kayo_fresh_name_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fresh_name_body)
def __kayo_fn_fresh_name_fuel (fuel : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : Outcome String := do
  match ← runFuel kayo_fresh_name_step fuel (.call_fresh_name env n t x) with
  | .ret_fresh_name v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fresh_name := @__kayo_fn_fresh_name_fuel
def __kayo_fn_fresh_name (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : Outcome String := __kayo_fn_fresh_name_fuel defaultFuel env n t x
end
@[expose] section
inductive kayo_binder_bodyIn where
  | call_binder_body (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern)
  | call_replace_vars (env : (KayoMap String KorePattern)) (p : KorePattern)
inductive kayo_binder_bodyOut where
  | ret_binder_body : (String × KorePattern) → kayo_binder_bodyOut
  | ret_replace_vars : KorePattern → kayo_binder_bodyOut
abbrev __kayo_req_binder_body {ε : Type} (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : KayoBody kayo_binder_bodyIn kayo_binder_bodyOut ε (String × KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_binder_body env n t x)) fun
    | .ret_binder_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_replace_vars {ε : Type} (env : (KayoMap String KorePattern)) (p : KorePattern) : KayoBody kayo_binder_bodyIn kayo_binder_bodyOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_replace_vars env p)) fun
    | .ret_replace_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_binder_body (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : KayoBody kayo_binder_bodyIn kayo_binder_bodyOut Empty (String × KorePattern) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_var_key n t)); (let key := __k_lv_0; (let rest := (KayoMap.remove env key); (do let __k_if_9 ← (do let __k_fl_2 ← (pure (rest).entries); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_5).1; let __k_p2_8 := (__k_lv_5).2; (let k := __k_p1_7; (let v := __k_p2_8; (if acc then pure true else (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_free_in k x)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_free_in key v)) else pure false)))))))) __k_fi_3); if __k_if_9 then (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_fresh_name rest n t x)); (let m := __k_lv_10; (do let __k_t2_11 ← ((__kayo_req_replace_vars (KayoMap.insert rest key (KorePattern.ElemVar (KoreElemVar.ElemVar m t))) x)); pure (m, __k_t2_11)))) else (do let __k_t2_12 ← ((__kayo_req_replace_vars rest x)); pure (n, __k_t2_12))))))
def __kayo_body_replace_vars (env : (KayoMap String KorePattern)) (p : KorePattern) : KayoBody kayo_binder_bodyIn kayo_binder_bodyOut Empty KorePattern :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.getOr env __k_k_0 p)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_k_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.getOr env __k_k_1 p)) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_7 ← (do let __k_ca_6 ← (do let __k_fl_2 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_2 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_5 ← ((__kayo_req_replace_vars env x)); pure (Option.some __k_item_5))))); pure (KoreApp.App f ss __k_ca_6)); pure (KorePattern.App __k_ca_7)) | (KorePattern.Not s x) => (do let __k_ca_8 ← ((__kayo_req_replace_vars env x)); pure (KorePattern.Not s __k_ca_8)) | (KorePattern.And s xs) => (do let __k_ca_13 ← (do let __k_fl_9 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_9 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_12 ← ((__kayo_req_replace_vars env x)); pure (Option.some __k_item_12))))); pure (KorePattern.And s __k_ca_13)) | (KorePattern.Or s xs) => (do let __k_ca_18 ← (do let __k_fl_14 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_14 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_17 ← ((__kayo_req_replace_vars env x)); pure (Option.some __k_item_17))))); pure (KorePattern.Or s __k_ca_18)) | (KorePattern.Implies s x y) => (do let __k_ca_19 ← ((__kayo_req_replace_vars env x)); let __k_ca_20 ← ((__kayo_req_replace_vars env y)); pure (KorePattern.Implies s __k_ca_19 __k_ca_20)) | (KorePattern.Iff s x y) => (do let __k_ca_21 ← ((__kayo_req_replace_vars env x)); let __k_ca_22 ← ((__kayo_req_replace_vars env y)); pure (KorePattern.Iff s __k_ca_21 __k_ca_22)) | (KorePattern.Ceil a r x) => (do let __k_ca_23 ← ((__kayo_req_replace_vars env x)); pure (KorePattern.Ceil a r __k_ca_23)) | (KorePattern.Floor a r x) => (do let __k_ca_24 ← ((__kayo_req_replace_vars env x)); pure (KorePattern.Floor a r __k_ca_24)) | (KorePattern.Equals a r x y) => (do let __k_ca_25 ← ((__kayo_req_replace_vars env x)); let __k_ca_26 ← ((__kayo_req_replace_vars env y)); pure (KorePattern.Equals a r __k_ca_25 __k_ca_26)) | (KorePattern.In a r x y) => (do let __k_ca_27 ← ((__kayo_req_replace_vars env x)); let __k_ca_28 ← ((__kayo_req_replace_vars env y)); pure (KorePattern.In a r __k_ca_27 __k_ca_28)) | (KorePattern.Next s x) => (do let __k_ca_29 ← ((__kayo_req_replace_vars env x)); pure (KorePattern.Next s __k_ca_29)) | (KorePattern.Rewrites s x y) => (do let __k_ca_30 ← ((__kayo_req_replace_vars env x)); let __k_ca_31 ← ((__kayo_req_replace_vars env y)); pure (KorePattern.Rewrites s __k_ca_30 __k_ca_31)) | (KorePattern.Exists s (KoreElemVar.ElemVar n t) x) => (do let __k_lv_32 ← ((__kayo_req_binder_body env n t x)); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let m := __k_p1_33; (let body := __k_p2_34; (pure (KorePattern.Exists s (KoreElemVar.ElemVar m t) body)))))) | (KorePattern.Forall s (KoreElemVar.ElemVar n t) x) => (do let __k_lv_35 ← ((__kayo_req_binder_body env n t x)); (let __k_p1_36 := (__k_lv_35).1; let __k_p2_37 := (__k_lv_35).2; (let m := __k_p1_36; (let body := __k_p2_37; (pure (KorePattern.Forall s (KoreElemVar.ElemVar m t) body)))))) | _ => (pure p))
def kayo_binder_body_body : kayo_binder_bodyIn → KayoBody kayo_binder_bodyIn kayo_binder_bodyOut Empty kayo_binder_bodyOut
  | .call_binder_body env n t x => do let v ← __kayo_body_binder_body env n t x; pure (.ret_binder_body v)
  | .call_replace_vars env p => do let v ← __kayo_body_replace_vars env p; pure (.ret_replace_vars v)
def kayo_binder_body_step (r : kayo_binder_bodyIn → Outcome kayo_binder_bodyOut) (s : kayo_binder_bodyIn) := (kayo_binder_body_body s).run r
theorem kayo_binder_body_fuel_mono : FuelMono (runFuel kayo_binder_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_binder_body_body)
theorem kayo_binder_body_step_eq (__r : kayo_binder_bodyIn → Outcome kayo_binder_bodyOut) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) :
    kayo_binder_body_step __r (.call_binder_body env n t x) =
      KayoProg.run (do let v ← __kayo_body_binder_body env n t x; pure (.ret_binder_body v)) __r := rfl
abbrev kayo_replace_varsIn := kayo_binder_bodyIn
abbrev kayo_replace_varsOut := kayo_binder_bodyOut
abbrev kayo_replace_vars_step := kayo_binder_body_step
theorem kayo_replace_vars_fuel_mono : FuelMono (runFuel kayo_replace_vars_step) := kayo_binder_body_fuel_mono
theorem kayo_replace_vars_step_eq (__r : kayo_binder_bodyIn → Outcome kayo_binder_bodyOut) (env : (KayoMap String KorePattern)) (p : KorePattern) :
    kayo_replace_vars_step __r (.call_replace_vars env p) =
      KayoProg.run (do let v ← __kayo_body_replace_vars env p; pure (.ret_replace_vars v)) __r := rfl
def __kayo_fn_binder_body_fuel (fuel : Nat) (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : Outcome (String × KorePattern) := do
  match ← runFuel kayo_binder_body_step fuel (.call_binder_body env n t x) with
  | .ret_binder_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_binder_body := @__kayo_fn_binder_body_fuel
def __kayo_fn_binder_body (env : (KayoMap String KorePattern)) (n : String) (t : KoreSort) (x : KorePattern) : Outcome (String × KorePattern) := __kayo_fn_binder_body_fuel defaultFuel env n t x
def __kayo_fn_replace_vars_fuel (fuel : Nat) (env : (KayoMap String KorePattern)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_binder_body_step fuel (.call_replace_vars env p) with
  | .ret_replace_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_replace_vars := @__kayo_fn_replace_vars_fuel
def __kayo_fn_replace_vars (env : (KayoMap String KorePattern)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_replace_vars_fuel defaultFuel env p
end
def __kayo_fn_met_pairs (xs : (List KorePattern)) (ys : (List KorePattern)) (zs : (List KorePattern)) : Bool :=
  Id.run ((do let __k_lv_11 ← (do let __k_fl_0 ← (pure zs); let __k_fi_1 ← (pure (true, (xs, ys))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let good := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let ls := __k_p1_9; (let rs := __k_p2_10; (let z := __fold_elem; (let __k_scrut_4 := (ls, rs); (match __k_scrut_4 with | ((x :: lr), (y :: rr)) => (do let __k_t1_6 ← (if good then (match z with | (KorePattern.And _ (a :: [b])) => (do let __k_sc_5 ← (if (a == x) then (pure (b == y)) else pure false); if __k_sc_5 then pure true else (if (a == y) then (pure (b == x)) else pure false)) | _ => (pure false)) else pure false); pure (__k_t1_6, (lr, rr))) | _ => (pure (false, (([] : List KorePattern), ([] : List KorePattern)))))))))))))) __k_fi_1); (let __k_p1_13 := (__k_lv_11).1; let __k_p2_14 := (__k_lv_11).2; (let ok := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let spare_xs := __k_p1_15; (let spare_ys := __k_p2_16; (do let __k_sc_12 ← (if ok then (pure (spare_xs == ([] : List KorePattern))) else pure false); if __k_sc_12 then (pure (spare_ys == ([] : List KorePattern))) else pure false))))))) : Id Bool)
@[expose] def __kayo_fn_injective_app (p : KorePattern) : (Option (String × (List KoreSort))) :=
  Id.run ((match p with | (KorePattern.Implies _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f fs xs)) :: [(KorePattern.App (KoreApp.App g gs ys))])) (KorePattern.App (KoreApp.App h hs zs))) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (f == g) then (pure (g == h)) else pure false); if __k_sc_0 then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure (gs == hs)) else pure false); if __k_sc_2 then (pure (__kayo_fn_distinct_vars (xs ++ ys))) else pure false); if __k_sc_3 then (pure (__kayo_fn_met_pairs xs ys zs)) else pure false); if __k_if_4 then (pure (Option.some (f, fs))) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option (String × (List KoreSort))))
@[expose] def __kayo_fn_written_injective (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom [] p attrs) => (let __k_scrut_2 := (__kayo_fn_injective_app p); (match __k_scrut_2 with | (Option.some (f, fs)) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure acc) else (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.insert acc __k_e_4))) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_is_predicateIn where
  | call_is_predicate (p : KorePattern)
inductive kayo_is_predicateOut where
  | ret_is_predicate : Bool → kayo_is_predicateOut
abbrev __kayo_req_is_predicate {ε : Type} (p : KorePattern) : KayoBody kayo_is_predicateIn kayo_is_predicateOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_is_predicate p)) fun
    | .ret_is_predicate v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_is_predicate (p : KorePattern) : KayoBody kayo_is_predicateIn kayo_is_predicateOut Empty Bool :=
  (match p with | (KorePattern.Top _) => (pure true) | (KorePattern.Bottom _) => (pure true) | (KorePattern.Equals _ _ _ _) => (pure true) | (KorePattern.Ceil _ _ _) => (pure true) | (KorePattern.Floor _ _ _) => (pure true) | (KorePattern.In _ _ _ _) => (pure true) | (KorePattern.Not _ x) => ((__kayo_req_is_predicate x)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_is_predicate x)) else pure false)) __k_fi_1) | (KorePattern.Or _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_is_predicate x)) else pure false)) __k_fi_3) | (KorePattern.Implies _ x y) => (do let __k_sc_4 ← ((__kayo_req_is_predicate x)); if __k_sc_4 then ((__kayo_req_is_predicate y)) else pure false) | (KorePattern.Exists _ _ x) => ((__kayo_req_is_predicate x)) | (KorePattern.Forall _ _ x) => ((__kayo_req_is_predicate x)) | _ => (pure false))
def kayo_is_predicate_body : kayo_is_predicateIn → KayoBody kayo_is_predicateIn kayo_is_predicateOut Empty kayo_is_predicateOut
  | .call_is_predicate p => do let v ← __kayo_body_is_predicate p; pure (.ret_is_predicate v)
def kayo_is_predicate_step (r : kayo_is_predicateIn → Outcome kayo_is_predicateOut) (s : kayo_is_predicateIn) := (kayo_is_predicate_body s).run r
theorem kayo_is_predicate_fuel_mono : FuelMono (runFuel kayo_is_predicate_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_is_predicate_body)
def __kayo_fn_is_predicate_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_is_predicate_step fuel (.call_is_predicate p) with
  | .ret_is_predicate v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_is_predicate := @__kayo_fn_is_predicate_fuel
def __kayo_fn_is_predicate (p : KorePattern) : Outcome Bool := __kayo_fn_is_predicate_fuel defaultFuel p
end
@[expose] def __kayo_fn_instance_valued (ss : (List KoreSentence)) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((if (fs == ([] : List KoreSort)) then pure true else (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_2)); if __k_sc_3 then (let __k_scrut_4 := (__kayo_fn_one_value_app body); (match __k_scrut_4 with | (Option.some (g, gs)) => (if (g == f) then (if (gs == fs) then pure true else (do let __k_fl_5 ← (pure gs); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun b x => (if b then pure true else (KayoBody.lift (__kayo_fn_open_sort x)))) __k_fi_6)) else pure false) | Option.none => (pure false))) else pure false) | _ => (pure false)))) __k_fi_1)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_unit_value (units : (KayoMap String String)) (f : String) (ps : (List KorePattern)) : (Option KorePattern) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get units f); (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some e) => (let one := (KorePattern.App (KoreApp.App e ([] : List KoreSort) ([] : List KorePattern))); (match ps with | (x :: [y]) => (if (y == one) then (pure (Option.some x)) else (if (x == one) then (pure (Option.some y)) else (pure Option.none))) | _ => (pure Option.none))))) : Id (Option KorePattern))
@[expose] section
inductive kayo_heads_sideIn where
  | call_heads_side (f : String) (p : KorePattern)
inductive kayo_heads_sideOut where
  | ret_heads_side : Bool → kayo_heads_sideOut
abbrev __kayo_req_heads_side {ε : Type} (f : String) (p : KorePattern) : KayoBody kayo_heads_sideIn kayo_heads_sideOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_heads_side f p)) fun
    | .ret_heads_side v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_heads_side (f : String) (p : KorePattern) : KayoBody kayo_heads_sideIn kayo_heads_sideOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App g _ _)) => (pure (f == g)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_heads_side f x)))) __k_fi_1) | _ => (pure false))
def kayo_heads_side_body : kayo_heads_sideIn → KayoBody kayo_heads_sideIn kayo_heads_sideOut Empty kayo_heads_sideOut
  | .call_heads_side f p => do let v ← __kayo_body_heads_side f p; pure (.ret_heads_side v)
def kayo_heads_side_step (r : kayo_heads_sideIn → Outcome kayo_heads_sideOut) (s : kayo_heads_sideIn) := (kayo_heads_side_body s).run r
theorem kayo_heads_side_fuel_mono : FuelMono (runFuel kayo_heads_side_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_heads_side_body)
def __kayo_fn_heads_side_fuel (fuel : Nat) (f : String) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_heads_side_step fuel (.call_heads_side f p) with
  | .ret_heads_side v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_heads_side := @__kayo_fn_heads_side_fuel
def __kayo_fn_heads_side (f : String) (p : KorePattern) : Outcome Bool := __kayo_fn_heads_side_fuel defaultFuel f p
end
def __kayo_fn_anywhere_equated (ss : (List KoreSentence)) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ body attrs) => (if (__kayo_fn_has_attr attrs "anywhere") then (match body with | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_heads_side f l)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_heads_side f r))) | (KorePattern.Equals _ _ l r) => (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_heads_side f l)); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_heads_side f r))) | _ => (pure false)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_decl_law_form (attrs : (List KoreApp)) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_has_attr attrs "assoc") then pure true else (pure (__kayo_fn_has_attr attrs "comm"))); if __k_sc_0 then pure true else (pure (__kayo_fn_has_attr attrs "idem"))); if __k_sc_1 then pure true else (pure (__kayo_fn_has_attr attrs "unit"))); if __k_sc_2 then pure true else (pure (__kayo_fn_has_attr attrs "overload"))) : Id Bool)
def __kayo_fn_marked_function (attrs : (List KoreApp)) (meaning : (Option String)) (inner : (Option String)) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_bare attrs "injective") then (pure (__kayo_fn_has_attr attrs "function")) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_decl_law_form attrs))) else pure false); if __k_sc_1 then (if (__kayo_fn_has_attr attrs "anywhere") then (if (meaning == (Option.some "injectivity-axiom")) then pure true else (pure (meaning == (Option.some "injectivity-unless-equated")))) else (if (inner == (Option.some "injective-word")) then pure true else (pure (inner == (Option.some "injectivity-unless-equated"))))) else pure false) : Id Bool)
def __kayo_fn_term_symbol (attrs : (List KoreApp)) : Bool :=
  Id.run ((do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (!(__kayo_fn_has_attr attrs "function")) then (pure (!(__kayo_fn_has_attr attrs "sortInjection"))) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_has_attr attrs "anywhere"))) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_bare attrs "macro"))) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_bare attrs "macro-rec"))) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "alias'Kywd'"))) else pure false); if __k_sc_4 then (pure (!(__kayo_fn_has_attr attrs "alias-rec"))) else pure false) : Id Bool)
def __kayo_fn_constructor_term (r : KoreSort) (attrs : (List KoreApp)) : Bool :=
  Id.run ((if (r != (KoreSort.App "SortK" ([] : List KoreSort))) then (pure (__kayo_fn_term_symbol attrs)) else pure false) : Id Bool)
def __kayo_fn_marked_injective (r : KoreSort) (attrs : (List KoreApp)) (meaning : (Option String)) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_bare attrs "injective") then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_0 then (if (meaning == (Option.some "injectivity-axiom")) then pure true else (do let __k_sc_1 ← (if (meaning == (Option.some "injectivity-unless-equated")) then (pure (__kayo_fn_constructor_term r attrs)) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_decl_law_form attrs))) else pure false)) else pure false) : Id Bool)
@[expose] def __kayo_fn_injective_table (ss : (List KoreSentence)) (resolved : (KayoMap String String)) : Outcome (KayoSet String) :=
  ((let meaning := (KayoMap.get resolved "injective-attribute-meaning"); (let inner := (KayoMap.get resolved "injective-function-symbol-meaning"); (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_2.foldlM (fun acc s => (match s with | (KoreSentence.Axiom [] p attrs) => (let __k_scrut_4 := (__kayo_fn_injective_app p); (match __k_scrut_4 with | (Option.some (f, fs)) => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_5 then (pure acc) else (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.insert acc __k_e_6))) | Option.none => (pure acc))) | (KoreSentence.SymbolDecl (KoreHead.Head n []) _ r attrs) => (do let __k_if_8 ← (if (__kayo_fn_marked_injective r attrs meaning) then pure true else (if (__kayo_fn_marked_function attrs meaning inner) then (do let __k_nb_7 ← (if (meaning == (Option.some "injectivity-unless-equated")) then (KayoBody.lift (__kayo_fn_anywhere_equated ss n)) else pure false); pure (!__k_nb_7)) else pure false)); if __k_if_8 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_3))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_rule_prio (r : Rule) : Prio :=
  (match r with | (Rule.Rule p _ _ _ _ _) => p)
@[expose] section
inductive kayo_set_namesIn where
  | call_set_names (p : KorePattern) (acc : (List KoreSetVar))
inductive kayo_set_namesOut where
  | ret_set_names : (List KoreSetVar) → kayo_set_namesOut
abbrev __kayo_req_set_names {ε : Type} (p : KorePattern) (acc : (List KoreSetVar)) : KayoBody kayo_set_namesIn kayo_set_namesOut ε (List KoreSetVar) :=
  KayoBody.bind (KayoBody.request (.call_set_names p acc)) fun
    | .ret_set_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_set_names (p : KorePattern) (acc : (List KoreSetVar)) : KayoBody kayo_set_namesIn kayo_set_namesOut Empty (List KoreSetVar) :=
  (match p with | (KorePattern.SetVar v) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure acc); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_1); if __k_if_2 then (pure acc) else (pure (acc ++ [v]))) | (KorePattern.Mu _ _) => (pure acc) | (KorePattern.Nu _ _) => (pure acc) | _ => (do let __k_fl_3 ← (pure (__kayo_fn_direct_children p)); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun a x => ((__kayo_req_set_names x a))) __k_fi_4))
def kayo_set_names_body : kayo_set_namesIn → KayoBody kayo_set_namesIn kayo_set_namesOut Empty kayo_set_namesOut
  | .call_set_names p acc => do let v ← __kayo_body_set_names p acc; pure (.ret_set_names v)
def kayo_set_names_step (r : kayo_set_namesIn → Outcome kayo_set_namesOut) (s : kayo_set_namesIn) := (kayo_set_names_body s).run r
theorem kayo_set_names_fuel_mono : FuelMono (runFuel kayo_set_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_set_names_body)
def __kayo_fn_set_names_fuel (fuel : Nat) (p : KorePattern) (acc : (List KoreSetVar)) : Outcome (List KoreSetVar) := do
  match ← runFuel kayo_set_names_step fuel (.call_set_names p acc) with
  | .ret_set_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_set_names := @__kayo_fn_set_names_fuel
def __kayo_fn_set_names (p : KorePattern) (acc : (List KoreSetVar)) : Outcome (List KoreSetVar) := __kayo_fn_set_names_fuel defaultFuel p acc
end
@[expose] def __kayo_fn_apart_heads (p : KorePattern) : (Option (String × ((List KoreSort) × (String × (List KoreSort))))) :=
  (match p with | (KorePattern.Not _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f fs xs)) :: [(KorePattern.App (KoreApp.App g gs ys))]))) => (if (__kayo_fn_distinct_vars (xs ++ ys)) then (Option.some (f, (fs, (g, gs)))) else Option.none) | _ => Option.none)
@[expose] def __kayo_fn_priority_open (family_owise : String) (attrs : (List KoreApp)) : Outcome String :=
  ((let ps := (__kayo_fn_marks attrs); (do let __k_lv_4 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc p => (if acc then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_mark_digits p)); pure (__k_cmp_3 != Option.none)) else pure false)) __k_fi_2); (let numerals := __k_lv_4; (if (!numerals) then (pure T409) else (if (decide ((UInt64.ofNat (ps).length) >= (2 : UInt64))) then (pure T410) else (pure family_owise)))))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_priority_of (resolved : (KayoMap String String)) (owise_key : String) (owise_id : String) (attrs : (List KoreApp)) : Outcome Prio :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_resolve_priority (KayoMap.get resolved "priority-not-a-numeral") (KayoMap.get resolved "rule-with-two-priorities") (KayoMap.get resolved owise_key) attrs)); (match __k_scrut_0 with | (Option.some n) => (pure (Prio.Known n)) | Option.none => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_priority_open owise_id attrs)); pure (Prio.Unknown __k_ca_1)))) : KayoBody Unit Unit Empty Prio).run (fun _ => .timeout)
@[expose] section
inductive kayo_occursIn where
  | call_occurs (t : KorePattern) (p : KorePattern)
inductive kayo_occursOut where
  | ret_occurs : Bool → kayo_occursOut
abbrev __kayo_req_occurs {ε : Type} (t : KorePattern) (p : KorePattern) : KayoBody kayo_occursIn kayo_occursOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_occurs t p)) fun
    | .ret_occurs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_occurs (t : KorePattern) (p : KorePattern) : KayoBody kayo_occursIn kayo_occursOut Empty Bool :=
  (if (p == t) then pure true else (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_occurs t x)))) __k_fi_1))
def kayo_occurs_body : kayo_occursIn → KayoBody kayo_occursIn kayo_occursOut Empty kayo_occursOut
  | .call_occurs t p => do let v ← __kayo_body_occurs t p; pure (.ret_occurs v)
def kayo_occurs_step (r : kayo_occursIn → Outcome kayo_occursOut) (s : kayo_occursIn) := (kayo_occurs_body s).run r
theorem kayo_occurs_fuel_mono : FuelMono (runFuel kayo_occurs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_occurs_body)
def __kayo_fn_occurs_fuel (fuel : Nat) (t : KorePattern) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_occurs_step fuel (.call_occurs t p) with
  | .ret_occurs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_occurs := @__kayo_fn_occurs_fuel
def __kayo_fn_occurs (t : KorePattern) (p : KorePattern) : Outcome Bool := __kayo_fn_occurs_fuel defaultFuel t p
end
def __kayo_fn_alias_table (ss : (List KoreSentence)) : (KayoMap String AliasDef) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String AliasDef)); __k_fl_0.foldlM (fun m s => (match s with | (KoreSentence.AliasDecl (KoreHead.Head n vs) _ _ (KoreApp.App _ _ formals) body _) => (pure (KayoMap.insert m n (AliasDef.Alias vs formals body))) | _ => (pure m))) __k_fi_1) : Id (KayoMap String AliasDef))
def __kayo_fn_alias_ready (done : (KayoMap String AliasDef)) (raw : (KayoMap String AliasDef)) (body : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_references body)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc n => (if acc then (if (!(KayoMap.contains raw n)) then pure true else (pure (KayoMap.contains done n))) else pure false)) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_bind_formals (formals : (List KorePattern)) (args : (List KorePattern)) : Outcome (KayoMap String KorePattern) :=
  ((do let __k_lv_10 ← (do let __k_fl_0 ← (pure formals); let __k_fi_1 ← (pure ((KayoMap.empty : KayoMap String KorePattern), args)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_8 := (__k_lv_2).1; let __k_p2_9 := (__k_lv_2).2; (let env := __k_p1_8; (let rest := __k_p2_9; (let f := __fold_elem; (match rest with | (a :: more) => (match f with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_t1_5 ← (do let __k_k_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert env __k_k_4 a)); pure (__k_t1_5, more)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_t1_7 ← (do let __k_k_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert env __k_k_6 a)); pure (__k_t1_7, more)) | _ => (pure (env, more))) | [] => (pure (env, ([] : List KorePattern)))))))))) __k_fi_1); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let env := __k_p1_11; (pure env)))) : KayoBody Unit Unit Empty (KayoMap String KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_expand_onceIn where
  | call_expand_once (aliases : (KayoMap String AliasDef)) (p : KorePattern)
inductive kayo_expand_onceOut where
  | ret_expand_once : KorePattern → kayo_expand_onceOut
abbrev __kayo_req_expand_once {ε : Type} (aliases : (KayoMap String AliasDef)) (p : KorePattern) : KayoBody kayo_expand_onceIn kayo_expand_onceOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_expand_once aliases p)) fun
    | .ret_expand_once v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expand_once (aliases : (KayoMap String AliasDef)) (p : KorePattern) : KayoBody kayo_expand_onceIn kayo_expand_onceOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_expand_once aliases x)); pure (Option.some __k_item_3))))); (let args := __k_lv_4; (let __k_scrut_5 := (KayoMap.get aliases f); (match __k_scrut_5 with | (Option.some (AliasDef.Alias vs formals body)) => (do let __k_arg_11 ← (do let __k_arg_10 ← (do let __k_fl_6 ← (pure formals); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_9 ← (KayoBody.lift (__kayo_fn_subst_sort_pat vs ss x)); pure (Option.some __k_item_9))))); KayoBody.lift (__kayo_fn_bind_formals __k_arg_10 args)); let __k_arg_12 ← (KayoBody.lift (__kayo_fn_subst_sort_pat vs ss body)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_11 __k_arg_12)) | Option.none => (pure (KorePattern.App (KoreApp.App f ss args))))))) | (KorePattern.Not s x) => (do let __k_ca_13 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Not s __k_ca_13)) | (KorePattern.And s xs) => (do let __k_ca_18 ← (do let __k_fl_14 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_14 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_17 ← ((__kayo_req_expand_once aliases x)); pure (Option.some __k_item_17))))); pure (KorePattern.And s __k_ca_18)) | (KorePattern.Or s xs) => (do let __k_ca_23 ← (do let __k_fl_19 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_19 (fun __fold_el_7 => (let x := __fold_el_7; (do let __k_item_22 ← ((__kayo_req_expand_once aliases x)); pure (Option.some __k_item_22))))); pure (KorePattern.Or s __k_ca_23)) | (KorePattern.Implies s x y) => (do let __k_ca_24 ← ((__kayo_req_expand_once aliases x)); let __k_ca_25 ← ((__kayo_req_expand_once aliases y)); pure (KorePattern.Implies s __k_ca_24 __k_ca_25)) | (KorePattern.Iff s x y) => (do let __k_ca_26 ← ((__kayo_req_expand_once aliases x)); let __k_ca_27 ← ((__kayo_req_expand_once aliases y)); pure (KorePattern.Iff s __k_ca_26 __k_ca_27)) | (KorePattern.Exists s v x) => (do let __k_ca_28 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Exists s v __k_ca_28)) | (KorePattern.Forall s v x) => (do let __k_ca_29 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Forall s v __k_ca_29)) | (KorePattern.Mu v x) => (do let __k_ca_30 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Mu v __k_ca_30)) | (KorePattern.Nu v x) => (do let __k_ca_31 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Nu v __k_ca_31)) | (KorePattern.Ceil a r x) => (do let __k_ca_32 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Ceil a r __k_ca_32)) | (KorePattern.Floor a r x) => (do let __k_ca_33 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Floor a r __k_ca_33)) | (KorePattern.Equals a r x y) => (do let __k_ca_34 ← ((__kayo_req_expand_once aliases x)); let __k_ca_35 ← ((__kayo_req_expand_once aliases y)); pure (KorePattern.Equals a r __k_ca_34 __k_ca_35)) | (KorePattern.In a r x y) => (do let __k_ca_36 ← ((__kayo_req_expand_once aliases x)); let __k_ca_37 ← ((__kayo_req_expand_once aliases y)); pure (KorePattern.In a r __k_ca_36 __k_ca_37)) | (KorePattern.Next s x) => (do let __k_ca_38 ← ((__kayo_req_expand_once aliases x)); pure (KorePattern.Next s __k_ca_38)) | (KorePattern.Rewrites s x y) => (do let __k_ca_39 ← ((__kayo_req_expand_once aliases x)); let __k_ca_40 ← ((__kayo_req_expand_once aliases y)); pure (KorePattern.Rewrites s __k_ca_39 __k_ca_40)) | _ => (pure p))
def kayo_expand_once_body : kayo_expand_onceIn → KayoBody kayo_expand_onceIn kayo_expand_onceOut Empty kayo_expand_onceOut
  | .call_expand_once aliases p => do let v ← __kayo_body_expand_once aliases p; pure (.ret_expand_once v)
def kayo_expand_once_step (r : kayo_expand_onceIn → Outcome kayo_expand_onceOut) (s : kayo_expand_onceIn) := (kayo_expand_once_body s).run r
theorem kayo_expand_once_fuel_mono : FuelMono (runFuel kayo_expand_once_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expand_once_body)
def __kayo_fn_expand_once_fuel (fuel : Nat) (aliases : (KayoMap String AliasDef)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_expand_once_step fuel (.call_expand_once aliases p) with
  | .ret_expand_once v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expand_once := @__kayo_fn_expand_once_fuel
def __kayo_fn_expand_once (aliases : (KayoMap String AliasDef)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_expand_once_fuel defaultFuel aliases p
end
def __kayo_fn_alias_round (raw : (KayoMap String AliasDef)) (done : (KayoMap String AliasDef)) : Outcome (KayoMap String AliasDef) :=
  ((do let __k_fl_0 ← (pure (raw).entries); let __k_fi_1 ← (pure done); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let d := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let n := __k_p1_7; (let «def» := __k_p2_8; (match «def» with | (AliasDef.Alias vs formals body) => (do let __k_if_4 ← (if (!(KayoMap.contains d n)) then (KayoBody.lift (__kayo_fn_alias_ready d raw body)) else pure false); if __k_if_4 then (do let __k_v_6 ← (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_expand_once d body)); pure (AliasDef.Alias vs formals __k_ca_5)); pure (KayoMap.insert d n __k_v_6)) else (pure d))))))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String AliasDef)).run (fun _ => .timeout)
@[expose] def __kayo_fn_closed_aliases (raw : (KayoMap String AliasDef)) : Outcome (KayoMap String AliasDef) :=
  ((let entries := (raw).entries; (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure (KayoMap.empty : KayoMap String AliasDef)); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let done := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (KayoBody.lift (__kayo_fn_alias_round raw done))))) __k_fi_2)) : KayoBody Unit Unit Empty (KayoMap String AliasDef)).run (fun _ => .timeout)
@[expose] section
inductive kayo_mentionsIn where
  | call_mentions (names : (KayoMap String AliasDef)) (p : KorePattern)
inductive kayo_mentionsOut where
  | ret_mentions : Bool → kayo_mentionsOut
abbrev __kayo_req_mentions {ε : Type} (names : (KayoMap String AliasDef)) (p : KorePattern) : KayoBody kayo_mentionsIn kayo_mentionsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_mentions names p)) fun
    | .ret_mentions v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_mentions (names : (KayoMap String AliasDef)) (p : KorePattern) : KayoBody kayo_mentionsIn kayo_mentionsOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoMap.contains names f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_mentions names x)))) __k_fi_1)) | (KorePattern.LeftAssoc _) => (pure false) | (KorePattern.RightAssoc _) => (pure false) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_mentions names x)))) __k_fi_3))
def kayo_mentions_body : kayo_mentionsIn → KayoBody kayo_mentionsIn kayo_mentionsOut Empty kayo_mentionsOut
  | .call_mentions names p => do let v ← __kayo_body_mentions names p; pure (.ret_mentions v)
def kayo_mentions_step (r : kayo_mentionsIn → Outcome kayo_mentionsOut) (s : kayo_mentionsIn) := (kayo_mentions_body s).run r
theorem kayo_mentions_fuel_mono : FuelMono (runFuel kayo_mentions_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_mentions_body)
def __kayo_fn_mentions_fuel (fuel : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_mentions_step fuel (.call_mentions names p) with
  | .ret_mentions v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_mentions := @__kayo_fn_mentions_fuel
def __kayo_fn_mentions (names : (KayoMap String AliasDef)) (p : KorePattern) : Outcome Bool := __kayo_fn_mentions_fuel defaultFuel names p
end
@[expose] def __kayo_fn_expand_aliases (raw : (KayoMap String AliasDef)) (closed : (KayoMap String AliasDef)) (p : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_mentions raw p)); pure (!__k_nb_0)); if __k_if_1 then (pure (Option.some p)) else (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_expand_once closed p)); (let q := __k_lv_2; (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_mentions raw q)); if __k_if_3 then (pure Option.none) else (pure (Option.some q)))))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_alias_closed (nmods : (List KoreModule)) (root : String) (p : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); pure (__kayo_fn_alias_table __k_arg_0)); (let aliases := __k_lv_1; (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_closed_aliases aliases)); KayoBody.lift (__kayo_fn_expand_aliases aliases __k_arg_2 p)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_all_apps (xs : (List KorePattern)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (match x with | (KorePattern.App _) => (pure true) | _ => (pure false)) else pure false)) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_alnum_fromIn where
  | call_alnum_from (s : String) (i : UInt64) (__prev : Option Int)
inductive kayo_alnum_fromOut where
  | ret_alnum_from : Bool → kayo_alnum_fromOut
abbrev __kayo_req_alnum_from {ε : Type} (s : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_alnum_fromIn kayo_alnum_fromOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_alnum_from s i __prev)) fun
    | .ret_alnum_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_alnum_from (s : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_alnum_fromIn kayo_alnum_fromOut Empty Bool :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | Option.none => (pure true) | (Option.some b) => (do let __k_if_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_sc_1 then pure true else (if (decide (b >= (65 : UInt8))) then (pure (decide (b <= (90 : UInt8)))) else pure false)); if __k_sc_2 then pure true else (if (decide (b >= (97 : UInt8))) then (pure (decide (b <= (122 : UInt8)))) else pure false)); if __k_if_3 then (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_alnum_from s __k_arg_4 (Option.some __dec))) else (pure false))))))
def kayo_alnum_from_body : kayo_alnum_fromIn → KayoBody kayo_alnum_fromIn kayo_alnum_fromOut Empty kayo_alnum_fromOut
  | .call_alnum_from s i __prev => do let v ← __kayo_body_alnum_from s i __prev; pure (.ret_alnum_from v)
def kayo_alnum_from_step (r : kayo_alnum_fromIn → Outcome kayo_alnum_fromOut) (s : kayo_alnum_fromIn) := (kayo_alnum_from_body s).run r
theorem kayo_alnum_from_fuel_mono : FuelMono (runFuel kayo_alnum_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_alnum_from_body)
def __kayo_worker_alnum_from (fuel : Nat) (s : String) (i : UInt64) (__prev : Option Int) : Outcome Bool := do
  match ← runFuel kayo_alnum_from_step fuel (.call_alnum_from s i __prev) with
  | .ret_alnum_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_alnum_from_fuel (fuel : Nat) (s : String) (i : UInt64) : Outcome Bool := __kayo_worker_alnum_from fuel s i Option.none
def __kayo_fn_alnum_from (s : String) (i : UInt64) : Outcome Bool := __kayo_fn_alnum_from_fuel defaultFuel s i
end
@[expose] section
inductive kayo_alpha_eqIn where
  | call_alpha_eq (x : KorePattern) (y : KorePattern)
  | call_alpha_eq_list (xs : (List KorePattern)) (ys : (List KorePattern))
inductive kayo_alpha_eqOut where
  | ret_alpha_eq : Bool → kayo_alpha_eqOut
  | ret_alpha_eq_list : Bool → kayo_alpha_eqOut
abbrev __kayo_req_alpha_eq {ε : Type} (x : KorePattern) (y : KorePattern) : KayoBody kayo_alpha_eqIn kayo_alpha_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_alpha_eq x y)) fun
    | .ret_alpha_eq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_alpha_eq_list {ε : Type} (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_alpha_eqIn kayo_alpha_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_alpha_eq_list xs ys)) fun
    | .ret_alpha_eq_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_alpha_eq (x : KorePattern) (y : KorePattern) : KayoBody kayo_alpha_eqIn kayo_alpha_eqOut Empty Bool :=
  (if (x == y) then (pure true) else (let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.Exists s (KoreElemVar.ElemVar n u) a), (KorePattern.Exists t (KoreElemVar.ElemVar m v) b)) => (do let __k_sc_1 ← (if (s == t) then (pure (u == v)) else pure false); if __k_sc_1 then (if (n == m) then ((__kayo_req_alpha_eq a b)) else (do let __k_sc_4 ← (do let __k_nb_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_var_key n u)); KayoBody.lift (__kayo_fn_free_in __k_arg_2 b)); pure (!__k_nb_3)); if __k_sc_4 then (do let __k_arg_7 ← (do let __k_arg_6 ← (do let __k_k_5 ← (KayoBody.lift (__kayo_fn_var_key m v)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_5 (KorePattern.ElemVar (KoreElemVar.ElemVar n u)))); KayoBody.lift (__kayo_fn_replace_vars __k_arg_6 b)); (__kayo_req_alpha_eq a __k_arg_7)) else pure false)) else pure false) | ((KorePattern.Forall s (KoreElemVar.ElemVar n u) a), (KorePattern.Forall t (KoreElemVar.ElemVar m v) b)) => (do let __k_sc_8 ← (if (s == t) then (pure (u == v)) else pure false); if __k_sc_8 then (if (n == m) then ((__kayo_req_alpha_eq a b)) else (do let __k_sc_11 ← (do let __k_nb_10 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_var_key n u)); KayoBody.lift (__kayo_fn_free_in __k_arg_9 b)); pure (!__k_nb_10)); if __k_sc_11 then (do let __k_arg_14 ← (do let __k_arg_13 ← (do let __k_k_12 ← (KayoBody.lift (__kayo_fn_var_key m v)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_12 (KorePattern.ElemVar (KoreElemVar.ElemVar n u)))); KayoBody.lift (__kayo_fn_replace_vars __k_arg_13 b)); (__kayo_req_alpha_eq a __k_arg_14)) else pure false)) else pure false) | ((KorePattern.Not s a), (KorePattern.Not t b)) => (if (s == t) then ((__kayo_req_alpha_eq a b)) else pure false) | ((KorePattern.And s xs), (KorePattern.And t ys)) => (if (s == t) then ((__kayo_req_alpha_eq_list xs ys)) else pure false) | ((KorePattern.Or s xs), (KorePattern.Or t ys)) => (if (s == t) then ((__kayo_req_alpha_eq_list xs ys)) else pure false) | ((KorePattern.Implies s a b), (KorePattern.Implies t c d)) => (do let __k_sc_15 ← (if (s == t) then ((__kayo_req_alpha_eq a c)) else pure false); if __k_sc_15 then ((__kayo_req_alpha_eq b d)) else pure false) | ((KorePattern.Iff s a b), (KorePattern.Iff t c d)) => (do let __k_sc_16 ← (if (s == t) then ((__kayo_req_alpha_eq a c)) else pure false); if __k_sc_16 then ((__kayo_req_alpha_eq b d)) else pure false) | ((KorePattern.Equals a r x1 y1), (KorePattern.Equals b q x2 y2)) => (do let __k_sc_18 ← (do let __k_sc_17 ← (if (a == b) then (pure (r == q)) else pure false); if __k_sc_17 then ((__kayo_req_alpha_eq x1 x2)) else pure false); if __k_sc_18 then ((__kayo_req_alpha_eq y1 y2)) else pure false) | ((KorePattern.In a r x1 y1), (KorePattern.In b q x2 y2)) => (do let __k_sc_20 ← (do let __k_sc_19 ← (if (a == b) then (pure (r == q)) else pure false); if __k_sc_19 then ((__kayo_req_alpha_eq x1 x2)) else pure false); if __k_sc_20 then ((__kayo_req_alpha_eq y1 y2)) else pure false) | ((KorePattern.Ceil a r x1), (KorePattern.Ceil b q x2)) => (do let __k_sc_21 ← (if (a == b) then (pure (r == q)) else pure false); if __k_sc_21 then ((__kayo_req_alpha_eq x1 x2)) else pure false) | ((KorePattern.Floor a r x1), (KorePattern.Floor b q x2)) => (do let __k_sc_22 ← (if (a == b) then (pure (r == q)) else pure false); if __k_sc_22 then ((__kayo_req_alpha_eq x1 x2)) else pure false) | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_sc_23 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_23 then ((__kayo_req_alpha_eq_list xs ys)) else pure false) | _ => (pure false))))
def __kayo_body_alpha_eq_list (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_alpha_eqIn kayo_alpha_eqOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure true) | ((x :: xr), (y :: yr)) => (do let __k_sc_1 ← ((__kayo_req_alpha_eq x y)); if __k_sc_1 then ((__kayo_req_alpha_eq_list xr yr)) else pure false) | _ => (pure false)))
def kayo_alpha_eq_body : kayo_alpha_eqIn → KayoBody kayo_alpha_eqIn kayo_alpha_eqOut Empty kayo_alpha_eqOut
  | .call_alpha_eq x y => do let v ← __kayo_body_alpha_eq x y; pure (.ret_alpha_eq v)
  | .call_alpha_eq_list xs ys => do let v ← __kayo_body_alpha_eq_list xs ys; pure (.ret_alpha_eq_list v)
def kayo_alpha_eq_step (r : kayo_alpha_eqIn → Outcome kayo_alpha_eqOut) (s : kayo_alpha_eqIn) := (kayo_alpha_eq_body s).run r
theorem kayo_alpha_eq_fuel_mono : FuelMono (runFuel kayo_alpha_eq_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_alpha_eq_body)
theorem kayo_alpha_eq_step_eq (__r : kayo_alpha_eqIn → Outcome kayo_alpha_eqOut) (x : KorePattern) (y : KorePattern) :
    kayo_alpha_eq_step __r (.call_alpha_eq x y) =
      KayoProg.run (do let v ← __kayo_body_alpha_eq x y; pure (.ret_alpha_eq v)) __r := rfl
abbrev kayo_alpha_eq_listIn := kayo_alpha_eqIn
abbrev kayo_alpha_eq_listOut := kayo_alpha_eqOut
abbrev kayo_alpha_eq_list_step := kayo_alpha_eq_step
theorem kayo_alpha_eq_list_fuel_mono : FuelMono (runFuel kayo_alpha_eq_list_step) := kayo_alpha_eq_fuel_mono
theorem kayo_alpha_eq_list_step_eq (__r : kayo_alpha_eqIn → Outcome kayo_alpha_eqOut) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_alpha_eq_list_step __r (.call_alpha_eq_list xs ys) =
      KayoProg.run (do let v ← __kayo_body_alpha_eq_list xs ys; pure (.ret_alpha_eq_list v)) __r := rfl
def __kayo_fn_alpha_eq_fuel (fuel : Nat) (x : KorePattern) (y : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_alpha_eq_step fuel (.call_alpha_eq x y) with
  | .ret_alpha_eq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_alpha_eq := @__kayo_fn_alpha_eq_fuel
def __kayo_fn_alpha_eq (x : KorePattern) (y : KorePattern) : Outcome Bool := __kayo_fn_alpha_eq_fuel defaultFuel x y
def __kayo_fn_alpha_eq_list_fuel (fuel : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_alpha_eq_step fuel (.call_alpha_eq_list xs ys) with
  | .ret_alpha_eq_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_alpha_eq_list := @__kayo_fn_alpha_eq_list_fuel
def __kayo_fn_alpha_eq_list (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_alpha_eq_list_fuel defaultFuel xs ys
end
def __kayo_fn_always_met (k : String) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.Top _) => (pure true) | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_0 == k)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_ctor_termIn where
  | call_ctor_term (funcs : (KayoSet String)) (p : KorePattern)
inductive kayo_ctor_termOut where
  | ret_ctor_term : Bool → kayo_ctor_termOut
abbrev __kayo_req_ctor_term {ε : Type} (funcs : (KayoSet String)) (p : KorePattern) : KayoBody kayo_ctor_termIn kayo_ctor_termOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ctor_term funcs p)) fun
    | .ret_ctor_term v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctor_term (funcs : (KayoSet String)) (p : KorePattern) : KayoBody kayo_ctor_termIn kayo_ctor_termOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f _ ps)) => (if (!(KayoSet.contains funcs f)) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_ctor_term funcs x)) else pure false)) __k_fi_1) else pure false) | _ => (pure false))
def kayo_ctor_term_body : kayo_ctor_termIn → KayoBody kayo_ctor_termIn kayo_ctor_termOut Empty kayo_ctor_termOut
  | .call_ctor_term funcs p => do let v ← __kayo_body_ctor_term funcs p; pure (.ret_ctor_term v)
def kayo_ctor_term_step (r : kayo_ctor_termIn → Outcome kayo_ctor_termOut) (s : kayo_ctor_termIn) := (kayo_ctor_term_body s).run r
theorem kayo_ctor_term_fuel_mono : FuelMono (runFuel kayo_ctor_term_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctor_term_body)
def __kayo_fn_ctor_term_fuel (fuel : Nat) (funcs : (KayoSet String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_ctor_term_step fuel (.call_ctor_term funcs p) with
  | .ret_ctor_term v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctor_term := @__kayo_fn_ctor_term_fuel
def __kayo_fn_ctor_term (funcs : (KayoSet String)) (p : KorePattern) : Outcome Bool := __kayo_fn_ctor_term_fuel defaultFuel funcs p
end
def __kayo_fn_point_var_term (funcs : (KayoSet String)) (v : KoreElemVar) (c : KorePattern) : Outcome (Option KorePattern) :=
  ((match c with | (KorePattern.Equals _ _ x y) => (do let __k_if_2 ← (do let __k_sc_0 ← (if (x == (KorePattern.ElemVar v)) then (KayoBody.lift (__kayo_fn_ctor_term funcs y)) else pure false); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars y)); pure (!__k_nb_1)) else pure false); if __k_if_2 then (pure (Option.some y)) else (do let __k_if_5 ← (do let __k_sc_3 ← (if (y == (KorePattern.ElemVar v)) then (KayoBody.lift (__kayo_fn_ctor_term funcs x)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars x)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure (Option.some x)) else (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_single_valuedIn where
  | call_single_valued (valued : (KayoSet String)) (p : KorePattern)
inductive kayo_single_valuedOut where
  | ret_single_valued : Bool → kayo_single_valuedOut
abbrev __kayo_req_single_valued {ε : Type} (valued : (KayoSet String)) (p : KorePattern) : KayoBody kayo_single_valuedIn kayo_single_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_single_valued valued p)) fun
    | .ret_single_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_single_valued (valued : (KayoSet String)) (p : KorePattern) : KayoBody kayo_single_valuedIn kayo_single_valuedOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (f != "inj") then (pure (KayoSet.contains valued f)) else pure false); if __k_sc_0 then (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_single_valued valued x)) else pure false)) __k_fi_2) else pure false) | _ => (pure false))
def kayo_single_valued_body : kayo_single_valuedIn → KayoBody kayo_single_valuedIn kayo_single_valuedOut Empty kayo_single_valuedOut
  | .call_single_valued valued p => do let v ← __kayo_body_single_valued valued p; pure (.ret_single_valued v)
def kayo_single_valued_step (r : kayo_single_valuedIn → Outcome kayo_single_valuedOut) (s : kayo_single_valuedIn) := (kayo_single_valued_body s).run r
theorem kayo_single_valued_fuel_mono : FuelMono (runFuel kayo_single_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_single_valued_body)
def __kayo_fn_single_valued_fuel (fuel : Nat) (valued : (KayoSet String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_single_valued_step fuel (.call_single_valued valued p) with
  | .ret_single_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_single_valued := @__kayo_fn_single_valued_fuel
def __kayo_fn_single_valued (valued : (KayoSet String)) (p : KorePattern) : Outcome Bool := __kayo_fn_single_valued_fuel defaultFuel valued p
end
def __kayo_fn_anywhere_in_point (rd : Reader) (lhs : KorePattern) (rhs : KorePattern) (req : KorePattern) (attrs : (List KoreApp)) : Outcome (Option KorePattern) :=
  ((if (!(__kayo_fn_has_attr attrs "anywhere")) then (pure Option.none) else (do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_flatten_and req)); pure (lhs, __k_t2_0)); (match __k_scrut_1 with | ((KorePattern.App (KoreApp.App _ _ [(KorePattern.ElemVar v)])), [(KorePattern.In a r x y)]) => (do let __k_if_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_single_valued (rd).valued x)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_single_valued (rd).valued y)) else pure false); if __k_if_3 then (let eq := (KorePattern.Equals a r x y); (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_point_var_term (rd).funcs v eq)); (match __k_scrut_5 with | (Option.some t) => (match v with | (KoreElemVar.ElemVar n s) => (do let __k_if_9 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (do let __k_k_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_6 t)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_7 lhs)); KayoBody.lift (__kayo_fn_occurs __k_arg_8 (rd).start)); if __k_if_9 then (pure (Option.some eq)) else (pure Option.none))) | Option.none => (pure Option.none)))) else (pure Option.none)) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_apart_const_head (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (s : KoreSort) (f : String) (fs : (List KoreSort)) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_head_key f fs)); (let k := __k_lv_0; (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SymbolDecl (KoreHead.Head g []) [] r _) => (do let __k_sc_3 ← (if (r == s) then (pure (KayoSet.contains ones g)) else pure false); if __k_sc_3 then (pure (KayoSet.contains split (KayoConcat.kConcat (KayoConcat.kConcat k "|") g))) else pure false) | _ => (pure false)))) __k_fi_2))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_apart_table (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom [] p attrs) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_2 then (pure acc) else (let __k_scrut_3 := (__kayo_fn_apart_heads p); (match __k_scrut_3 with | (Option.some (f, (fs, (g, gs)))) => (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_head_key f fs)); (let a := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_head_key g gs)); (let b := __k_lv_5; (if (a != b) then (pure (KayoSet.insert (KayoSet.insert acc (KayoConcat.kConcat (KayoConcat.kConcat a "|") b)) (KayoConcat.kConcat (KayoConcat.kConcat b "|") a))) else (pure acc)))))) | Option.none => (pure acc)))) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_floor_apart_inIn where
  | call_floor_apart_in (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (p : KorePattern)
inductive kayo_floor_apart_inOut where
  | ret_floor_apart_in : KorePattern → kayo_floor_apart_inOut
abbrev __kayo_req_floor_apart_in {ε : Type} (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (p : KorePattern) : KayoBody kayo_floor_apart_inIn kayo_floor_apart_inOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_floor_apart_in ss split ones p)) fun
    | .ret_floor_apart_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_floor_apart_in (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (p : KorePattern) : KayoBody kayo_floor_apart_inIn kayo_floor_apart_inOut Empty KorePattern :=
  (match p with | (KorePattern.Floor a r (KorePattern.App (KoreApp.App f fs []))) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_apart_const_head ss split ones a f fs)); if __k_if_0 then (pure (KorePattern.Bottom r)) else (pure p)) | (KorePattern.And s xs) => (do let __k_ca_5 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_floor_apart_in ss split ones x)); pure (Option.some __k_item_4))))); pure (KorePattern.And s __k_ca_5)) | (KorePattern.Rewrites s l r) => (do let __k_ca_6 ← ((__kayo_req_floor_apart_in ss split ones l)); pure (KorePattern.Rewrites s __k_ca_6 r)) | _ => (pure p))
def kayo_floor_apart_in_body : kayo_floor_apart_inIn → KayoBody kayo_floor_apart_inIn kayo_floor_apart_inOut Empty kayo_floor_apart_inOut
  | .call_floor_apart_in ss split ones p => do let v ← __kayo_body_floor_apart_in ss split ones p; pure (.ret_floor_apart_in v)
def kayo_floor_apart_in_step (r : kayo_floor_apart_inIn → Outcome kayo_floor_apart_inOut) (s : kayo_floor_apart_inIn) := (kayo_floor_apart_in_body s).run r
theorem kayo_floor_apart_in_fuel_mono : FuelMono (runFuel kayo_floor_apart_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_floor_apart_in_body)
def __kayo_fn_floor_apart_in_fuel (fuel : Nat) (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_floor_apart_in_step fuel (.call_floor_apart_in ss split ones p) with
  | .ret_floor_apart_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_floor_apart_in := @__kayo_fn_floor_apart_in_fuel
def __kayo_fn_floor_apart_in (ss : (List KoreSentence)) (split : (KayoSet String)) (ones : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_floor_apart_in_fuel defaultFuel ss split ones p
end
def __kayo_fn_apart_floors (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_apart_table ss)); (let split := __k_lv_0; (if (split == (KayoSet.empty : KayoSet String)) then (pure ss) else (do let __k_lv_3 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_one_value_names ss)); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_2); (let ones := __k_lv_3; (do let __k_fl_4 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_4 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_8 ← (match x with | (KoreSentence.Axiom ps (KorePattern.Rewrites s l r) attrs) => (do let __k_ca_7 ← (KayoBody.lift (__kayo_fn_floor_apart_in ss split ones (KorePattern.Rewrites s l r))); pure (KoreSentence.Axiom ps __k_ca_7 attrs)) | _ => (pure x)); pure (Option.some __k_item_8)))))))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
@[expose] section
inductive kayo_appliesIn where
  | call_applies (f : String) (ss : (List KoreSort)) (p : KorePattern)
inductive kayo_appliesOut where
  | ret_applies : Bool → kayo_appliesOut
abbrev __kayo_req_applies {ε : Type} (f : String) (ss : (List KoreSort)) (p : KorePattern) : KayoBody kayo_appliesIn kayo_appliesOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_applies f ss p)) fun
    | .ret_applies v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_applies (f : String) (ss : (List KoreSort)) (p : KorePattern) : KayoBody kayo_appliesIn kayo_appliesOut Empty Bool :=
  (do let __k_lv_2 ← (match p with | (KorePattern.App (KoreApp.App g ts _)) => (if (g == f) then (if (ts == ss) then pure true else (do let __k_fl_0 ← (pure (ss ++ ts)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (KayoBody.lift (__kayo_fn_open_sort s)))) __k_fi_1)) else pure false) | _ => (pure false)); (let here := __k_lv_2; (if here then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_direct_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_applies f ss x)))) __k_fi_4))))
def kayo_applies_body : kayo_appliesIn → KayoBody kayo_appliesIn kayo_appliesOut Empty kayo_appliesOut
  | .call_applies f ss p => do let v ← __kayo_body_applies f ss p; pure (.ret_applies v)
def kayo_applies_step (r : kayo_appliesIn → Outcome kayo_appliesOut) (s : kayo_appliesIn) := (kayo_applies_body s).run r
theorem kayo_applies_fuel_mono : FuelMono (runFuel kayo_applies_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_applies_body)
def __kayo_fn_applies_fuel (fuel : Nat) (f : String) (ss : (List KoreSort)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_applies_step fuel (.call_applies f ss p) with
  | .ret_applies v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_applies := @__kayo_fn_applies_fuel
def __kayo_fn_applies (f : String) (ss : (List KoreSort)) (p : KorePattern) : Outcome Bool := __kayo_fn_applies_fuel defaultFuel f ss p
end
def __kayo_fn_beside_overloads (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (hooks : (KayoMap String String)) (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (do let __k_keep_4 ← (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_overload_link syms funcs hooks body attrs)); pure (__k_cmp_3 == Link.Unlinked)) | _ => (pure true)); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_carries_injective (ss : (List KoreSentence)) (f : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == f) then (pure (__kayo_fn_has_attr attrs "injective")) else pure false) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == f) then (pure (__kayo_fn_has_attr attrs "injective")) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_overloaded (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ attrs) => (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => (match x with | (KoreApp.App n _ ((KorePattern.App (KoreApp.App f _ _)) :: [(KorePattern.App (KoreApp.App g _ _))])) => (if (n == "overload") then (pure (KayoSet.insert (KayoSet.insert a f) g)) else (pure a)) | _ => (pure a))) __k_fi_3) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_declared_result (ss : (List KoreSentence)) (f : String) : (Option KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) _ r _) => (if (n == f) then (pure (Option.some r)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (Option KoreSort))
def __kayo_fn_lower_sorts (edges : (List (KoreSort × KoreSort))) (s : KoreSort) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure edges); let __k_fi_1 ← (pure [s]); __k_fl_0.foldlM (fun __fold_acc_1 __fold_elem_1 => (let seen := __fold_acc_1; (do let __k_lv_3 ← (pure __fold_elem_1); (do let __k_fl_4 ← (pure edges); let __k_fi_5 ← (pure seen); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_15 := (__k_lv_7).1; let __k_p2_16 := (__k_lv_7).2; (let lo := __k_p1_15; (let hi := __k_p2_16; (do let __k_if_14 ← (do let __k_sc_10 ← (do let __k_fl_8 ← (pure acc); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun x y => (if x then pure true else (pure (y == hi)))) __k_fi_9); if __k_sc_10 then (do let __k_nb_13 ← (do let __k_fl_11 ← (pure acc); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun x y => (if x then pure true else (pure (y == lo)))) __k_fi_12); pure (!__k_nb_13)) else pure false); if __k_if_14 then (pure (acc ++ [lo])) else (pure acc)))))))) __k_fi_5)))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_subsort_edges (ss : (List KoreSentence)) : Outcome (List (KoreSort × KoreSort)) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List (KoreSort × KoreSort))); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ attrs) => (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => (match x with | (KoreApp.App n (lo :: [hi]) []) => (do let __k_if_5 ← (if (n == "subsort") then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure (a ++ [(lo, hi)])) else (pure a)) | _ => (pure a))) __k_fi_3) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List (KoreSort × KoreSort))).run (fun _ => .timeout)
def __kayo_fn_sorts_met (ss : (List KoreSentence)) (a : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_subsort_edges ss)); (let edges := __k_lv_0; (let ys := (__kayo_fn_lower_sorts edges b); (do let __k_fl_2 ← (pure (__kayo_fn_lower_sorts edges a)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else (do let __k_fl_4 ← (pure ys); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun z y => (if z then pure true else (pure (y == x)))) __k_fi_5))) __k_fi_3)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unit_constants (attrs : (List KoreApp)) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc a => (match a with | (KoreApp.App n ps xs) => (do let __k_if_2 ← (if (n == "unit") then (pure (ps == ([] : List KoreSort))) else pure false); if __k_if_2 then (match xs with | [] => (pure (acc ++ [(KorePattern.StrLit "")])) | _ => (pure (acc ++ xs))) else (pure acc)))) __k_fi_1) : Id (List KorePattern))
def __kayo_fn_stated_law (ss : (List KoreSentence)) (args : (List KoreSort)) (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (__kayo_fn_bare attrs "assoc") then pure true else (pure (__kayo_fn_bare attrs "comm"))); if __k_sc_0 then pure true else (pure (__kayo_fn_bare attrs "idem"))); if __k_sc_1 then pure true else (if (__kayo_fn_has_unit attrs) then (let __k_scrut_2 := (__kayo_fn_unit_constants attrs); (match __k_scrut_2 with | [(KorePattern.App (KoreApp.App e [] []))] => (let __k_scrut_3 := (__kayo_fn_declared_result ss e); (match __k_scrut_3 with | (Option.some u) => (do let __k_fl_4 ← (pure args); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc a => (if acc then pure true else (KayoBody.lift (__kayo_fn_sorts_met ss u a)))) __k_fi_5) | Option.none => (pure true))) | _ => (pure true))) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_cast_scope_table (ss : (List KoreSentence)) (resolved : (KayoMap String String)) : Outcome (KayoSet String) :=
  ((let policy := (KayoMap.get resolved "overload-uncovered-arguments"); (do let __k_lv_1 ← (if (policy == (Option.some "overload-equal")) then pure true else (pure (policy == (Option.some "meet-closed-family")))); (let covered := __k_lv_1; (do let __k_lv_9 ← (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure (__kayo_fn_overloaded ss)); __k_fl_2.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ _ attrs) => (do let __k_fl_4 ← (pure attrs); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => (match x with | (KoreApp.App n _ xs) => (if (n == "symbol-overload") then (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure a); __k_fl_6.foldlM (fun b y => (match y with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_if_8 ← (if covered then (pure (ps == ([] : List KorePattern))) else pure false); if __k_if_8 then (pure b) else (pure (KayoSet.insert b f))) | _ => (pure b))) __k_fi_7) else (pure a)))) __k_fi_5) | _ => (pure acc))) __k_fi_3); (let family := __k_lv_9; (do let __k_fl_10 ← (pure ss); let __k_fi_11 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_10.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) args r attrs) => (do let __k_if_18 ← (do let __k_sc_17 ← (do let __k_sc_12 ← (if (__kayo_fn_constructor_term r attrs) then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false); if __k_sc_12 then (do let __k_nb_16 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (if (__kayo_fn_has_attr attrs "assoc") then pure true else (pure (__kayo_fn_has_attr attrs "comm"))); if __k_sc_13 then pure true else (pure (__kayo_fn_has_attr attrs "idem"))); if __k_sc_14 then pure true else (pure (__kayo_fn_has_attr attrs "overload"))); if __k_sc_15 then pure true else (KayoBody.lift (__kayo_fn_stated_law ss args attrs))); pure (!__k_nb_16)) else pure false); if __k_sc_17 then (pure (!(KayoSet.contains family n))) else pure false); if __k_if_18 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_11)))))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_cast_symbol (ss : (List KoreSentence)) : (Option String) :=
  Id.run ((do let __k_scrut_3 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_bare attrs "sortInjection") then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))); (match __k_scrut_3 with | [n] => (pure (Option.some n)) | _ => (pure Option.none))) : Id (Option String))
def __kayo_fn_marked_total (attrs : (List KoreApp)) : Bool :=
  Id.run ((if (__kayo_fn_bare attrs "functional") then pure true else (pure (__kayo_fn_bare attrs "total"))) : Id Bool)
def __kayo_fn_claimed_table (hooks : (KayoMap String String)) (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_marked_total attrs) then (pure (Option.some n)) else (pure Option.none)) | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_3 ← (if (KayoMap.contains hooks n) then (pure (__kayo_fn_marked_total attrs)) else pure false); if __k_if_3 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))); (let marked := __k_lv_4; (do let __k_lv_8 ← (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_one_value_names ss)); kayoFilterMapGather (β := String) __k_fl_5 (fun __fold_el_4 => (let f := __fold_el_4; (pure (if (KayoMap.contains hooks f) then Option.some __fold_el_4 else Option.none))))); (let stated := __k_lv_8; (do let __k_fl_9 ← (pure (marked ++ stated)); let __k_fi_10 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_9.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_10))))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_coll_sym_table (colls : (KayoMap String Coll)) : (KayoMap String Coll) :=
  Id.run ((do let __k_fl_0 ← (pure (colls).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Coll)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let c := __k_p2_5; (match c with | (Coll.Coll _ u e k) => (pure (KayoMap.insert (KayoMap.insert (KayoMap.insert m u c) e c) k c)))))))) __k_fi_1) : Id (KayoMap String Coll))
@[expose] def __kayo_fn_coll_family (h : String) : (Option String) :=
  (if (h == "LIST.List") then (Option.some "LIST") else (if (h == "SET.Set") then (Option.some "SET") else (if (h == "MAP.Map") then (Option.some "MAP") else (if (h == "RANGEMAP.RangeMap") then (Option.some "RANGEMAP") else Option.none))))
def __kayo_fn_element_key (fam : String) : String :=
  Id.run ((if (fam == "RANGEMAP") then (pure "RANGEMAP.elementRng") else (pure (KayoConcat.kConcat fam ".element"))) : Id String)
def __kayo_fn_hooked_at (syms : (KayoMap String SymInfo)) (hooks : (KayoMap String String)) (sort : String) (key : String) : (Option String) :=
  Id.run ((do let __k_fl_0 ← (pure (hooks).entries); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let n := __k_p1_5; (let h := __k_p2_6; (match acc with | (Option.some _) => (pure acc) | Option.none => (if (h == key) then (let __k_scrut_4 := (KayoMap.get syms n); (match __k_scrut_4 with | (Option.some (SymInfo.Sym [] _ (KoreSort.App r []))) => (if (r == sort) then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))) else (pure Option.none))))))))) __k_fi_1) : Id (Option String))
def __kayo_fn_named_at (syms : (KayoMap String SymInfo)) (hooks : (KayoMap String String)) (sort : String) (key : String) (attrs : (List KoreApp)) (attr : String) : (Option String) :=
  Id.run ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc a => (match a with | (KoreApp.App n [] [(KorePattern.App (KoreApp.App g [] []))]) => (do let __k_if_2 ← (if (n == attr) then (pure ((KayoMap.get hooks g) == (Option.some key))) else pure false); if __k_if_2 then (pure (Option.some g)) else (pure acc)) | _ => (pure acc))) __k_fi_1); (let named := __k_lv_3; (match named with | (Option.some g) => (pure (Option.some g)) | Option.none => (pure (__kayo_fn_hooked_at syms hooks sort key))))) : Id (Option String))
def __kayo_fn_coll_table (syms : (KayoMap String SymInfo)) (hooks : (KayoMap String String)) (ss : (List KoreSentence)) : KayoRes (KayoMap String Coll) :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String Coll)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSortDecl n [] attrs) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some h) => (let __k_scrut_3 := (__kayo_fn_coll_family h); (match __k_scrut_3 with | (Option.some fam) => (let __k_scrut_4 := ((__kayo_fn_named_at syms hooks n (KayoConcat.kConcat fam ".unit") attrs "unit"), ((__kayo_fn_named_at syms hooks n (__kayo_fn_element_key fam) attrs "element"), (__kayo_fn_named_at syms hooks n (KayoConcat.kConcat fam ".concat") attrs "concat"))); (match __k_scrut_4 with | ((Option.some u), ((Option.some e), (Option.some c))) => (pure (KayoMap.insert acc n (Coll.Coll fam u e c))) | _ => (pure acc))) | Option.none => (pure acc))) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_comm_functions (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (a :: [b]) _ attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (a == b) then (pure (__kayo_fn_has_attr attrs "function")) else pure false); if __k_sc_2 then (pure (__kayo_fn_bare attrs "comm")) else pure false); if __k_if_3 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_constructor_names (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_2 ← (if (__kayo_fn_bare attrs "constructor") then pure true else (pure (__kayo_fn_has_attr attrs "sortInjection"))); if __k_if_2 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_counts_open (resolved : (KayoMap String String)) : Bool :=
  Id.run ((if ((KayoMap.get resolved "functional-attribute-meaning") == (Option.some "stated-laws-only")) then (pure ((KayoMap.get resolved "constructor-term-value-count") == (Option.some "at-least-one"))) else pure false) : Id Bool)
def __kayo_fn_built_with_args (ss : (List KoreSentence)) (r : KoreSort) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl _ (_ :: _) t attrs) => (do let __k_sc_2 ← (if (t == r) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false) | (KoreSentence.HookedSymbolDecl _ (_ :: _) t attrs) => (do let __k_sc_4 ← (do let __k_sc_3 ← (if (t == r) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_4 then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_ctor_head (ctors : (KayoSet String)) (p : KorePattern) : (Option String) :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f _ _)) => (do let __k_if_0 ← (if (KayoSet.contains ctors f) then (pure (f != "inj")) else pure false); if __k_if_0 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_ctor_pair (ctors : (KayoSet String)) (body : KorePattern) : Bool :=
  Id.run ((match body with | (KorePattern.Equals _ _ l r) => (if ((__kayo_fn_ctor_head ctors l) != Option.none) then (pure ((__kayo_fn_ctor_head ctors r) != Option.none)) else pure false) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => (if ((__kayo_fn_ctor_head ctors l) != Option.none) then (pure ((__kayo_fn_ctor_head ctors r) != Option.none)) else pure false) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_stated_bodyIn where
  | call_stated_body (p : KorePattern)
inductive kayo_stated_bodyOut where
  | ret_stated_body : KorePattern → kayo_stated_bodyOut
abbrev __kayo_req_stated_body {ε : Type} (p : KorePattern) : KayoBody kayo_stated_bodyIn kayo_stated_bodyOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_stated_body p)) fun
    | .ret_stated_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stated_body (p : KorePattern) : KayoBody kayo_stated_bodyIn kayo_stated_bodyOut Empty KorePattern :=
  (match p with | (KorePattern.Forall _ _ x) => ((__kayo_req_stated_body x)) | _ => (pure p))
def kayo_stated_body_body : kayo_stated_bodyIn → KayoBody kayo_stated_bodyIn kayo_stated_bodyOut Empty kayo_stated_bodyOut
  | .call_stated_body p => do let v ← __kayo_body_stated_body p; pure (.ret_stated_body v)
def kayo_stated_body_step (r : kayo_stated_bodyIn → Outcome kayo_stated_bodyOut) (s : kayo_stated_bodyIn) := (kayo_stated_body_body s).run r
theorem kayo_stated_body_fuel_mono : FuelMono (runFuel kayo_stated_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stated_body_body)
def __kayo_fn_stated_body_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_stated_body_step fuel (.call_stated_body p) with
  | .ret_stated_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stated_body := @__kayo_fn_stated_body_fuel
def __kayo_fn_stated_body (p : KorePattern) : Outcome KorePattern := __kayo_fn_stated_body_fuel defaultFuel p
end
def __kayo_fn_equated_carrier (body : KorePattern) : Outcome (Option KoreSort) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_stated_body body)); (match __k_scrut_0 with | (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar x s)) (KorePattern.ElemVar (KoreElemVar.ElemVar y t))) => (do let __k_if_1 ← (if (x != y) then (pure (s == t)) else pure false); if __k_if_1 then (pure (Option.some s)) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_says_nothing (body : KorePattern) : Bool :=
  (match body with | (KorePattern.Equals _ _ l r) => (l == r) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => (l == r) | _ => false)
def __kayo_fn_ctor_equated_in (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_2 ← (if (__kayo_fn_bare attrs "constructor") then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_if_2 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1); (let ctors := __k_lv_3; (do let __k_fl_4 ← (pure ss); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_6)); if __k_sc_7 then (pure (!(__kayo_fn_says_nothing body))) else pure false); if __k_sc_8 then (if (__kayo_fn_ctor_pair ctors body) then pure true else (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_equated_carrier body)); (match __k_scrut_9 with | (Option.some r) => (pure (__kayo_fn_built_with_args ss r)) | Option.none => (pure false)))) else pure false) | _ => (pure false)))) __k_fi_5))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_law_ctors (ss : (List KoreSentence)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) args r attrs) => (do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (__kayo_fn_bare attrs "constructor") then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false); if __k_sc_4 then (pure (args == [r, r])) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_stated_law ss args attrs)) else pure false); if __k_if_6 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_unit_shapes (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (a :: [b]) r attrs) => (do let __k_if_10 ← (do let __k_sc_3 ← (if (__kayo_fn_has_unit attrs) then (do let __k_nb_2 ← (if (a == r) then (pure (b == r)) else pure false); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure attrs); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun hit x => (if hit then pure true else (match x with | (KoreApp.App "unit" [] [(KorePattern.App (KoreApp.App e [] []))]) => (let __k_scrut_6 := (__kayo_fn_declared_result ss e); (match __k_scrut_6 with | (Option.some u) => (do let __k_sc_8 ← (do let __k_sc_7 ← (KayoBody.lift (__kayo_fn_sorts_met ss u b)); if __k_sc_7 then (KayoBody.lift (__kayo_fn_sorts_met ss a r)) else pure false); if __k_sc_8 then pure true else (do let __k_sc_9 ← (KayoBody.lift (__kayo_fn_sorts_met ss u a)); if __k_sc_9 then (KayoBody.lift (__kayo_fn_sorts_met ss b r)) else pure false)) | Option.none => (pure false))) | _ => (pure false)))) __k_fi_5) else pure false); if __k_if_10 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_ctor_table (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_unit_shapes ss)); (let shapes := __k_lv_0; (let family := (__kayo_fn_overloaded ss); (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_law_ctors ss)); (let laws := __k_lv_2; (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_3.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (!(KayoSet.contains shapes n)) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_5 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_has_attr attrs "sortInjection"))) else pure false); if __k_sc_7 then (pure (!(__kayo_fn_has_attr attrs "anywhere"))) else pure false); if __k_sc_8 then (pure (!(KayoSet.contains family n))) else pure false); if __k_sc_9 then (pure (!(__kayo_fn_has laws n))) else pure false); if __k_if_10 then (pure (KayoSet.insert acc n)) else (pure acc)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (if (!(__kayo_fn_has_attr attrs "hook")) then (pure (!(KayoSet.contains shapes n))) else pure false); if __k_sc_11 then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_12 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_13 then (pure (!(KayoSet.contains family n))) else pure false); if __k_sc_14 then (pure (!(__kayo_fn_has laws n))) else pure false); if __k_if_15 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_4)))))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_frames_only (xs : (List KorePattern)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (match x with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false)) else pure false)) __k_fi_1) : Id Bool)
def __kayo_fn_tally (xs : (List KorePattern)) (x : KorePattern) : Int :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun n y => (if (y == x) then (pure ((n : Int) + (1 : Int))) else (pure n))) __k_fi_1) : Id Int)
def __kayo_checked_tally (xs : (List KorePattern)) (x : KorePattern) : KayoRes Int :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (0 : Int)); __k_fl_0.foldlM (fun n y => (if (y == x) then (KayoLift.kLift (KayoInt.kAdd n (1 : Int))) else (pure n))) __k_fi_1)
def __kayo_fn_idem_law (ls : (List KorePattern)) (rs : (List KorePattern)) : Bool :=
  Id.run ((match rs with | [x] => (if (decide ((Int.ofNat (UInt64.ofNat (ls).length).toNat) >= (2 : Int))) then (pure ((__kayo_fn_tally ls x) == (Int.ofNat (UInt64.ofNat (ls).length).toNat))) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_checked_idem_law (ls : (List KorePattern)) (rs : (List KorePattern)) : KayoRes Bool :=
  (match rs with | [x] => (if (decide ((Int.ofNat (UInt64.ofNat (ls).length).toNat) >= (2 : Int))) then (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_tally ls x)); pure (__k_cmp_0 == (Int.ofNat (UInt64.ofNat (ls).length).toNat))) else pure false) | _ => (pure false))
@[expose] section
inductive kayo_law_leavesIn where
  | call_law_leaves (u : String) (k : String) (p : KorePattern)
inductive kayo_law_leavesOut where
  | ret_law_leaves : (List KorePattern) → kayo_law_leavesOut
abbrev __kayo_req_law_leaves {ε : Type} (u : String) (k : String) (p : KorePattern) : KayoBody kayo_law_leavesIn kayo_law_leavesOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_law_leaves u k p)) fun
    | .ret_law_leaves v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_law_leaves (u : String) (k : String) (p : KorePattern) : KayoBody kayo_law_leavesIn kayo_law_leavesOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f _ (a :: [b]))) => (if (f == k) then (do let __k_a_0 ← ((__kayo_req_law_leaves u k a)); let __k_b_1 ← ((__kayo_req_law_leaves u k b)); pure (__k_a_0 ++ __k_b_1)) else (pure [p])) | (KorePattern.App (KoreApp.App f _ [])) => (if (f == u) then (pure ([] : List KorePattern)) else (pure [p])) | _ => (pure [p]))
def kayo_law_leaves_body : kayo_law_leavesIn → KayoBody kayo_law_leavesIn kayo_law_leavesOut Empty kayo_law_leavesOut
  | .call_law_leaves u k p => do let v ← __kayo_body_law_leaves u k p; pure (.ret_law_leaves v)
def kayo_law_leaves_step (r : kayo_law_leavesIn → Outcome kayo_law_leavesOut) (s : kayo_law_leavesIn) := (kayo_law_leaves_body s).run r
theorem kayo_law_leaves_fuel_mono : FuelMono (runFuel kayo_law_leaves_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_law_leaves_body)
def __kayo_fn_law_leaves_fuel (fuel : Nat) (u : String) (k : String) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_law_leaves_step fuel (.call_law_leaves u k p) with
  | .ret_law_leaves v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_law_leaves := @__kayo_fn_law_leaves_fuel
def __kayo_fn_law_leaves (u : String) (k : String) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_law_leaves_fuel defaultFuel u k p
end
def __kayo_fn_same_bag (xs : (List KorePattern)) (ys : (List KorePattern)) : Bool :=
  Id.run ((if ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length)) then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (pure ((__kayo_fn_tally xs x) == (__kayo_fn_tally ys x))) else pure false)) __k_fi_1) else pure false) : Id Bool)
def __kayo_checked_same_bag (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoRes Bool :=
  (if ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length)) then (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_tally xs x)); let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_tally ys x)); pure (__k_cmp_2 == __k_cmp_3)) else pure false)) __k_fi_1) else pure false)
@[expose] section
inductive kayo_coll_lawIn where
  | call_coll_law (fam : String) (u : String) (k : String) (e : Eqn)
inductive kayo_coll_lawOut where
  | ret_coll_law : Bool → kayo_coll_lawOut
abbrev __kayo_req_coll_law {ε : Type} (fam : String) (u : String) (k : String) (e : Eqn) : KayoBody kayo_coll_lawIn kayo_coll_lawOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_coll_law fam u k e)) fun
    | .ret_coll_law v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coll_law (fam : String) (u : String) (k : String) (e : Eqn) : KayoBody kayo_coll_lawIn kayo_coll_lawOut Empty Bool :=
  (match e with | (Eqn.Eqn _ l [] r []) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_law_leaves u k l)); (let ls := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_law_leaves u k r)); (let rs := __k_lv_1; (do let __k_sc_2 ← (if (__kayo_fn_frames_only ls) then (pure (__kayo_fn_frames_only rs)) else pure false); if __k_sc_2 then (if (fam == "LIST") then (pure (ls == rs)) else (do let __k_sc_3 ← (KayoLift.kLift (__kayo_checked_same_bag ls rs)); if __k_sc_3 then pure true else (KayoLift.kLift (__kayo_checked_idem_law ls rs)))) else pure false))))) | _ => (pure false))
def kayo_coll_law_body : kayo_coll_lawIn → KayoBody kayo_coll_lawIn kayo_coll_lawOut Empty kayo_coll_lawOut
  | .call_coll_law fam u k e => do let v ← __kayo_body_coll_law fam u k e; pure (.ret_coll_law v)
def kayo_coll_law_step (r : kayo_coll_lawIn → Outcome kayo_coll_lawOut) (s : kayo_coll_lawIn) := (kayo_coll_law_body s).run r
theorem kayo_coll_law_fuel_mono : FuelMono (runFuel kayo_coll_law_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coll_law_body)
def __kayo_fn_coll_law_fuel (fuel : Nat) (fam : String) (u : String) (k : String) (e : Eqn) : Outcome Bool := do
  match ← runFuel kayo_coll_law_step fuel (.call_coll_law fam u k e) with
  | .ret_coll_law v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coll_law := @__kayo_fn_coll_law_fuel
def __kayo_fn_coll_law (fam : String) (u : String) (k : String) (e : Eqn) : Outcome Bool := __kayo_fn_coll_law_fuel defaultFuel fam u k e
end
def __kayo_fn_drop_laws (cs : (KayoMap String Coll)) (eqns : (KayoMap String (List Eqn))) : Outcome (KayoMap String (List Eqn)) :=
  ((do let __k_fl_0 ← (pure (eqns).entries); let __k_fi_1 ← (pure eqns); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let m := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_3).1; let __k_p2_12 := (__k_lv_3).2; (let f := __k_p1_11; (let es := __k_p2_12; (let __k_scrut_4 := (KayoMap.get cs f); (match __k_scrut_4 with | (Option.some (Coll.Coll fam u _ k)) => (if (f == k) then (do let __k_v_10 ← (do let __k_fl_5 ← (pure es); kayoFilterMapGather (β := Eqn) __k_fl_5 (fun __fold_el_1 => (let e := __fold_el_1; (do let __k_keep_9 ← (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_coll_law fam u k e)); pure (!__k_nb_8)); pure (if __k_keep_9 then Option.some __fold_el_1 else Option.none))))); pure (KayoMap.insert m f __k_v_10)) else (pure m)) | Option.none => (pure m))))))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String (List Eqn))).run (fun _ => .timeout)
def __kayo_fn_equated_law (equated : (KayoSet String)) (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (KayoSet.contains equated n) then (pure (__kayo_fn_decl_law_form attrs)) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_result_sort_of (syms : (KayoMap String SymInfo)) (f : String) : KayoRes (Option KoreSort) :=
  (let __k_scrut_0 := (KayoMap.get syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym _ _ r)) => (pure (Option.some r)) | Option.none => (pure Option.none)))
def __kayo_fn_junk_sorts (syms : (KayoMap String SymInfo)) (ss : (List KoreSentence)) : Outcome (List KoreSort) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ (KorePattern.Or t _) attrs) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_2 then (pure acc) else (pure (acc ++ [t]))) | (KoreSentence.Axiom _ (KorePattern.App (KoreApp.App f _ _)) attrs) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_result_sort_of syms f)); (match __k_scrut_3 with | (Option.some t) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_4 then (pure acc) else (pure (acc ++ [t]))) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreSort)).run (fun _ => .timeout)
def __kayo_fn_same_head_sides (funcs : (KayoSet String)) (body : KorePattern) : (Option String) :=
  Id.run ((do let __k_lv_0 ← (match body with | (KorePattern.Equals _ _ l r) => (pure (Option.some (l, r))) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => (pure (Option.some (l, r))) | _ => (pure Option.none)); (let sides := __k_lv_0; (match sides with | (Option.some ((KorePattern.App (KoreApp.App f _ _)), (KorePattern.App (KoreApp.App g _ _)))) => (do let __k_if_1 ← (if (f == g) then (pure (!(KayoSet.contains funcs f))) else pure false); if __k_if_1 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)))) : Id (Option String))
def __kayo_fn_equated_written_conflict (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (ctors : (KayoSet String)) (equated : (KayoSet String)) (ss : (List KoreSentence)) (sort_hooks : (KayoMap String String)) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_written_injective ss)); (let inj := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_junk_sorts syms ss)); (let junk := __k_lv_1; (do let __k_lv_6 ← (do let __k_fl_2 ← (pure ss); let __k_fi_3 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_2.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_4 then (pure acc) else (let __k_scrut_5 := (__kayo_fn_same_head_sides funcs body); (match __k_scrut_5 with | (Option.some f) => (pure (KayoSet.insert acc f)) | Option.none => (pure acc)))) | _ => (pure acc))) __k_fi_3); (let self_equated := __k_lv_6; (do let __k_fl_7 ← (pure (syms).entries); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_18 := (__k_lv_10).1; let __k_p2_19 := (__k_lv_10).2; (let f := __k_p1_18; (if acc then pure true else (if (KayoSet.contains equated f) then (do let __k_sc_11 ← (if (KayoSet.contains inj f) then (pure (KayoSet.contains self_equated f)) else pure false); if __k_sc_11 then pure true else (do let __k_scrut_12 ← (KayoLift.kLift (__kayo_fn_result_sort_of syms f)); (match __k_scrut_12 with | (Option.some (KoreSort.App r [])) => (do let __k_sc_13 ← (if (KayoMap.contains sort_hooks r) then (pure (KayoSet.contains ctors f)) else pure false); if __k_sc_13 then pure true else (do let __k_fl_14 ← (pure junk); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun b t => (if b then pure true else (pure (t == (KoreSort.App r ([] : List KoreSort)))))) __k_fi_15)) | (Option.some r) => (do let __k_fl_16 ← (pure junk); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun b t => (if b then pure true else (pure (t == r)))) __k_fi_17) | Option.none => (pure false)))) else pure false))))))) __k_fi_8))))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_equated_conflict (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (ctors : (KayoSet String)) (equated : (KayoSet String)) (ss : (List KoreSentence)) (sort_hooks : (KayoMap String String)) : Outcome Bool :=
  ((if (__kayo_fn_equated_law equated ss) then pure true else (KayoBody.lift (__kayo_fn_equated_written_conflict syms funcs ctors equated ss sort_hooks))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_equated_ctor_table (funcs : (KayoSet String)) (eqns : (KayoMap String (List Eqn))) (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (__kayo_fn_bare attrs "constructor") then (pure (!(KayoSet.contains funcs n))) else pure false); if __k_sc_2 then (pure (KayoMap.contains eqns n)) else pure false); if __k_if_3 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_calling_side (funcs : (KayoSet String)) (body : KorePattern) : Outcome Bool :=
  ((match body with | (KorePattern.Equals _ _ _ r) => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_ctor_term funcs r)); pure (!__k_nb_0)) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ _ r)) => (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_ctor_term funcs r)); pure (!__k_nb_1)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_equated_sides (funcs : (KayoSet String)) (body : KorePattern) : Outcome (List String) :=
  ((match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f fs ls)) r) => (if (KayoSet.contains funcs f) then (pure ([] : List String)) else (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_references (KorePattern.App (KoreApp.App f fs ls)))); let __k_b_1 ← (KayoBody.lift (__kayo_fn_references r)); pure (__k_a_0 ++ __k_b_1))) | (KorePattern.Implies _ req (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f fs ls)) r)) => (if (KayoSet.contains funcs f) then (pure ([] : List String)) else (do let __k_a_4 ← (do let __k_a_2 ← (KayoBody.lift (__kayo_fn_references (KorePattern.App (KoreApp.App f fs ls)))); let __k_b_3 ← (KayoBody.lift (__kayo_fn_references r)); pure (__k_a_2 ++ __k_b_3)); let __k_b_5 ← (KayoBody.lift (__kayo_fn_references req)); pure (__k_a_4 ++ __k_b_5))) | _ => (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_top_name (p : KorePattern) : (List String) :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => [f] | _ => [])
def __kayo_fn_equality_head (body : KorePattern) : (List String) :=
  (match body with | (KorePattern.Equals _ _ l r) => ((__kayo_fn_top_name l) ++ (__kayo_fn_top_name r)) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => ((__kayo_fn_top_name l) ++ (__kayo_fn_top_name r)) | _ => [])
def __kayo_fn_ranked_head (ss : (List KoreSentence)) (body : KorePattern) : KayoRes Bool :=
  (let __k_scrut_0 := (__kayo_fn_equality_head body); (match __k_scrut_0 with | (f :: _) => (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ p attrs) => (do let __k_sc_3 ← (if (__kayo_fn_has_attr attrs "priority") then pure true else (pure (__kayo_fn_has_attr attrs "owise"))); if __k_sc_3 then (pure (__kayo_fn_has (__kayo_fn_equality_head p) f)) else pure false) | _ => (pure false)))) __k_fi_2) | [] => (pure false)))
def __kayo_fn_overload_attr (attrs : (List KoreApp)) : Bool :=
  Id.run ((if (__kayo_fn_has_attr attrs "overload") then pure true else (pure (__kayo_fn_has_attr attrs "symbol-overload"))) : Id Bool)
def __kayo_fn_plain_side (p : KorePattern) : KorePattern :=
  (match p with | (KorePattern.And _ (x :: [(KorePattern.Top _)])) => x | (KorePattern.And _ ((KorePattern.Top _) :: [x])) => x | _ => p)
def __kayo_fn_reversed_equality (funcs : (KayoSet String)) (l : KorePattern) (r : KorePattern) : Bool :=
  Id.run ((match r with | (KorePattern.App (KoreApp.App g _ _)) => (if (KayoSet.contains funcs g) then (match l with | (KorePattern.App (KoreApp.App f _ _)) => (pure (!(KayoSet.contains funcs f))) | (KorePattern.Dv _ _) => (pure true) | _ => (pure false)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_turned (funcs : (KayoSet String)) (body : KorePattern) (attrs : (List KoreApp)) : KorePattern :=
  Id.run ((match body with | (KorePattern.Equals a t l r) => (do let __k_if_0 ← (if (__kayo_fn_reversed_equality funcs (__kayo_fn_plain_side l) r) then (pure (!(__kayo_fn_overload_attr attrs))) else pure false); if __k_if_0 then (pure (KorePattern.Equals a t r (__kayo_fn_plain_side l))) else (pure body)) | (KorePattern.Implies s req (KorePattern.Equals a t l r)) => (do let __k_if_1 ← (if (__kayo_fn_reversed_equality funcs (__kayo_fn_plain_side l) r) then (pure (!(__kayo_fn_overload_attr attrs))) else pure false); if __k_if_1 then (pure (KorePattern.Implies s req (KorePattern.Equals a t r (__kayo_fn_plain_side l)))) else (pure body)) | _ => (pure body)) : Id KorePattern)
def __kayo_fn_equated_names (funcs : (KayoSet String)) (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_sc_2 then pure true else (pure (__kayo_fn_says_nothing body))); if __k_if_3 then (pure acc) else (do let __k_fl_4 ← (do let __k_arg_8 ← (do let __k_if_7 ← (do let __k_sc_6 ← (KayoLift.kLift (__kayo_fn_ranked_head ss (__kayo_fn_turned funcs body attrs))); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_calling_side funcs (__kayo_fn_turned funcs body attrs)))); if __k_if_7 then (pure body) else (pure (__kayo_fn_turned funcs body attrs))); KayoBody.lift (__kayo_fn_equated_sides funcs __k_arg_8)); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a n => (pure (KayoSet.insert a n))) __k_fi_5)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_off_sig_elem_hook (syms : (KayoMap String SymInfo)) (hooks : (KayoMap String String)) (f : String) : Bool :=
  Id.run ((let __k_scrut_0 := (KayoMap.get hooks f); (match __k_scrut_0 with | (Option.some h) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (h == "LIST.element") then pure true else (pure (h == "SET.element"))); if __k_sc_1 then pure true else (pure (h == "MAP.element"))); if __k_sc_2 then (let __k_scrut_3 := (KayoMap.get syms f); (match __k_scrut_3 with | (Option.some (SymInfo.Sym [] args _)) => (do let __k_fl_4 ← (pure args); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc s => (if acc then pure true else (pure (s != (KoreSort.App "SortKItem" ([] : List KoreSort)))))) __k_fi_5) | _ => (pure false))) else pure false) | Option.none => (pure false))) : Id Bool)
def __kayo_fn_hook_facts (syms : (KayoMap String SymInfo)) (hooks : (KayoMap String String)) (eqns : (KayoMap String (List Eqn))) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure (eqns).entries); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let f := __k_p1_10; (let es := __k_p2_11; (do let __k_if_4 ← (if (KayoMap.contains hooks f) then (pure (!(__kayo_fn_off_sig_elem_hook syms hooks f))) else pure false); if __k_if_4 then (do let __k_b_9 ← (do let __k_fl_5 ← (pure es); kayoFilterMapGather (β := KorePattern) __k_fl_5 (fun __fold_el_1 => (let e := __fold_el_1; (match e with | (Eqn.Eqn _ lhs [] _ []) => (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_has_vars lhs)); if __k_if_8 then (pure Option.none) else (pure (Option.some lhs))) | _ => (pure Option.none))))); pure (acc ++ __k_b_9)) else (pure acc)))))))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_sole_hook (attrs : (List KoreApp)) : KayoRes (Option String) :=
  (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); pure (__kayo_fn_erase_dup_strs __k_arg_0)); (match __k_scrut_1 with | [key] => (pure (Option.some key)) | _ => (pure Option.none)))
def __kayo_fn_hook_table (ss : (List KoreSentence)) : KayoRes (KayoMap String String) :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some h) => (pure (KayoMap.insert acc n h)) | Option.none => (pure (KayoMap.insert acc n "")))) | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_sole_hook attrs)); (match __k_scrut_3 with | (Option.some h) => (pure (KayoMap.insert acc n h)) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_unit_table (ss : (List KoreSentence)) : (KayoMap String String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (a :: [b]) r attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (a == r) then (pure (b == r)) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false); if __k_if_3 then (let __k_scrut_4 := (__kayo_fn_unit_constants attrs); (match __k_scrut_4 with | [(KorePattern.App (KoreApp.App e [] []))] => (if ((__kayo_fn_declared_result ss e) == (Option.some r)) then (pure (KayoMap.insert acc n e)) else (pure acc)) | _ => (pure acc))) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoMap String String))
def __kayo_fn_law_head_table (ss : (List KoreSentence)) (idem : Bool) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) args r attrs) => (do let __k_if_6 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (!(__kayo_fn_has_attr attrs "function")) then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false); if __k_sc_2 then (pure (args == [r, r])) else pure false); if __k_sc_3 then (if (__kayo_fn_bare attrs "idem") then pure true else (do let __k_sc_4 ← (if (!idem) then (KayoBody.lift (__kayo_fn_stated_law ss args attrs)) else pure false); if __k_sc_4 then (do let __k_sc_5 ← (if (__kayo_fn_bare attrs "assoc") then pure true else (pure (__kayo_fn_bare attrs "comm"))); if __k_sc_5 then pure true else (pure (!(KayoMap.contains (__kayo_fn_unit_table ss) n)))) else pure false)) else pure false); if __k_if_6 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_low_unit_table (ss : (List KoreSentence)) : Outcome (KayoMap String String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (a :: [b]) r attrs) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (if (a == r) then (pure (b == r)) else pure false); pure (!__k_nb_2)); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "hook"))) else pure false); if __k_if_4 then (let __k_scrut_5 := (__kayo_fn_unit_constants attrs); (match __k_scrut_5 with | [(KorePattern.App (KoreApp.App e [] []))] => (let __k_scrut_6 := (__kayo_fn_declared_result ss e); (match __k_scrut_6 with | (Option.some u) => (do let __k_if_8 ← (do let __k_sc_7 ← (if (u == a) then (pure (u == b)) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_sorts_met ss a r)) else pure false); if __k_if_8 then (pure (KayoMap.insert acc n e)) else (pure acc)) | Option.none => (pure acc))) | _ => (pure acc))) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String String)).run (fun _ => .timeout)
def __kayo_fn_marked_names (syms : (KayoMap String SymInfo)) (marked : (KayoSet String)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure (syms).entries); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let n := __k_p1_3; (if (KayoSet.contains marked n) then (pure (Option.some n)) else (pure Option.none))))))) : Id (List String))
@[expose] def __kayo_fn_covering (ss : (List KoreSentence)) : Outcome (List (KoreSort × (String × (List KoreSort)))) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (KoreSort × (String × (List KoreSort)))) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.Axiom _ (KorePattern.Or s ((KorePattern.App (KoreApp.App f fs [])) :: [(KorePattern.Bottom _)])) attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (pure (Option.some (s, (f, fs))))) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (List (KoreSort × (String × (List KoreSort))))).run (fun _ => .timeout)
def __kayo_fn_made_terms (ss : (List KoreSentence)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.SymbolDecl (KoreHead.Head f _) _ _ attrs) => (do let __k_if_3 ← (if (__kayo_fn_bare attrs "constructor") then (pure (__kayo_fn_term_symbol attrs)) else pure false); if __k_if_3 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none))))) : Id (List String))
@[expose] def __kayo_fn_never_one (ss : (List KoreSentence)) (counted : Bool) : Outcome (List String) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (pure (Option.some body))) | _ => (pure Option.none))))); (let bodies := __k_lv_4; (do let __k_lv_14 ← (do let __k_fl_5 ← (pure bodies); kayoFilterMapGather (β := String) __k_fl_5 (fun __fold_el_4 => (let b := __fold_el_4; (match b with | (KorePattern.Not _ (KorePattern.Equals _ _ (KorePattern.ElemVar v) (KorePattern.App (KoreApp.App f fs xs)))) => (do let __k_if_9 ← (do let __k_sc_8 ← (if counted then pure true else (pure (xs == ([] : List KorePattern)))); if __k_sc_8 then (pure (__kayo_fn_distinct_vars (xs ++ [(KorePattern.ElemVar v)]))) else pure false); if __k_if_9 then (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (Option.some __k_arg_10)) else (pure Option.none)) | (KorePattern.Not _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f fs xs)) (KorePattern.ElemVar v))) => (do let __k_if_12 ← (do let __k_sc_11 ← (if counted then pure true else (pure (xs == ([] : List KorePattern)))); if __k_sc_11 then (pure (__kayo_fn_distinct_vars (xs ++ [(KorePattern.ElemVar v)]))) else pure false); if __k_if_12 then (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (Option.some __k_arg_13)) else (pure Option.none)) | _ => (pure Option.none))))); (let stated := __k_lv_14; (do let __k_lv_15 ← (if counted then (pure ([] : List String)) else (pure (__kayo_fn_made_terms ss))); (let made := __k_lv_15; (do let __k_fl_16 ← (KayoBody.lift (__kayo_fn_covering ss)); let __k_fi_17 ← (pure stated); __k_fl_16.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_19 ← (pure __fold_elem); (let __k_p1_27 := (__k_lv_19).1; let __k_p2_28 := (__k_lv_19).2; (let s := __k_p1_27; (let __k_p1_29 := (__k_p2_28).1; let __k_p2_30 := (__k_p2_28).2; (let f := __k_p1_29; (let fs := __k_p2_30; (do let __k_if_25 ← (do let __k_fl_20 ← (pure bodies); let __k_fi_21 ← (pure false); __k_fl_20.foldlM (fun hit b => (if hit then pure true else (match b with | (KorePattern.Not t (KorePattern.And _ ((KorePattern.App (KoreApp.App g _ [])) :: [(KorePattern.App (KoreApp.App h _ []))]))) => (do let __k_sc_24 ← (do let __k_sc_23 ← (do let __k_sc_22 ← (if (t == s) then (pure (g != h)) else pure false); if __k_sc_22 then (pure (g != f)) else pure false); if __k_sc_23 then (pure (h != f)) else pure false); if __k_sc_24 then (if counted then pure true else (if (__kayo_fn_has made g) then (pure (__kayo_fn_has made h)) else pure false)) else pure false) | _ => (pure false)))) __k_fi_21); if __k_if_25 then (do let __k_e_26 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (acc ++ [__k_e_26])) else (pure acc)))))))))) __k_fi_17))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_open_literals_inIn where
  | call_open_literals_in (p : KorePattern) (acc : (KayoSet String))
inductive kayo_open_literals_inOut where
  | ret_open_literals_in : (KayoSet String) → kayo_open_literals_inOut
abbrev __kayo_req_open_literals_in {ε : Type} (p : KorePattern) (acc : (KayoSet String)) : KayoBody kayo_open_literals_inIn kayo_open_literals_inOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_open_literals_in p acc)) fun
    | .ret_open_literals_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_literals_in (p : KorePattern) (acc : (KayoSet String)) : KayoBody kayo_open_literals_inIn kayo_open_literals_inOut Empty (KayoSet String) :=
  (match p with | (KorePattern.Dv (KoreSort.Var _) raw) => (pure (KayoSet.insert acc raw)) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure acc); __k_fl_0.foldlM (fun a x => ((__kayo_req_open_literals_in x a))) __k_fi_1))
def kayo_open_literals_in_body : kayo_open_literals_inIn → KayoBody kayo_open_literals_inIn kayo_open_literals_inOut Empty kayo_open_literals_inOut
  | .call_open_literals_in p acc => do let v ← __kayo_body_open_literals_in p acc; pure (.ret_open_literals_in v)
def kayo_open_literals_in_step (r : kayo_open_literals_inIn → Outcome kayo_open_literals_inOut) (s : kayo_open_literals_inIn) := (kayo_open_literals_in_body s).run r
theorem kayo_open_literals_in_fuel_mono : FuelMono (runFuel kayo_open_literals_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_literals_in_body)
def __kayo_fn_open_literals_in_fuel (fuel : Nat) (p : KorePattern) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_open_literals_in_step fuel (.call_open_literals_in p acc) with
  | .ret_open_literals_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_literals_in := @__kayo_fn_open_literals_in_fuel
def __kayo_fn_open_literals_in (p : KorePattern) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_open_literals_in_fuel defaultFuel p acc
end
def __kayo_fn_open_literal_table (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom (_ :: _) (KorePattern.Rewrites _ _ r) _) => (KayoBody.lift (__kayo_fn_open_literals_in r acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_plain_term_table (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) _ r attrs) => (if (__kayo_fn_constructor_term r attrs) then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_range_decl (s : KoreSentence) : Bool :=
  Id.run ((match s with | (KoreSentence.SortDecl _ _ _) => (pure true) | (KoreSentence.HookedSortDecl _ _ _) => (pure true) | (KoreSentence.SymbolDecl _ _ r attrs) => (if (__kayo_fn_has_attr attrs "sortInjection") then pure true else (pure (r == (KoreSort.App "SortRange" ([] : List KoreSort))))) | (KoreSentence.HookedSymbolDecl _ _ r attrs) => (if (__kayo_fn_has_attr attrs "sortInjection") then pure true else (pure (r == (KoreSort.App "SortRange" ([] : List KoreSort))))) | (KoreSentence.Axiom _ (KorePattern.Exists _ _ (KorePattern.Equals _ _ (KorePattern.ElemVar _) (KorePattern.App (KoreApp.App f _ _)))) _) => (pure (f == "inj")) | _ => (pure false)) : Id Bool)
def __kayo_fn_range_decl_table (ss : (List KoreSentence)) : KayoRes (List KoreSentence) :=
  (do let __k_if_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.HookedSortDecl _ _ attrs) => (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); pure (__kayo_fn_has __k_arg_2 "RANGEMAP.RangeMap")) | (KoreSentence.SortDecl _ _ attrs) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_hook_strings attrs)); pure (__kayo_fn_has __k_arg_3 "RANGEMAP.RangeMap")) | _ => (pure false)))) __k_fi_1); if __k_if_4 then (do let __k_fl_5 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_5 (fun __fold_el_1 => (let s := __fold_el_1; (pure (if (__kayo_fn_range_decl s) then Option.some __fold_el_1 else Option.none))))) else (pure ([] : List KoreSentence)))
def __kayo_fn_marks_agree (n : String) (k : String) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (k != "") then (KayoBody.lift (__kayo_fn_alnum_from k (0 : UInt64))) else pure false); if __k_sc_0 then (pure (n == (KayoConcat.kConcat "Lbl" k))) else pure false); if __k_sc_1 then pure true else (if (k == "RangeMap:Range") then (pure (n == "LblRangeMap'Coln'Range")) else pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_kywd_parts (n : String) (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure attrs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App m [] [(KorePattern.StrLit t)]) => (if (m == "symbol'Kywd'") then (do let __k_nb_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body t)); KayoBody.lift (__kayo_fn_marks_agree n __k_arg_2)); pure (!__k_nb_3)) else pure false) | (KoreApp.App m _ _) => (pure (m == "symbol'Kywd'"))))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_marks_part (ss : (List KoreSentence)) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (KayoBody.lift (__kayo_fn_kywd_parts n attrs)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (KayoBody.lift (__kayo_fn_kywd_parts n attrs)) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_settled_readings (ss : (List KoreSentence)) (resolved : (KayoMap String String)) : Outcome (KayoMap String String) :=
  ((do let __k_if_0 ← (if (KayoMap.contains resolved "hook-constant-recognition") then pure true else (KayoBody.lift (__kayo_fn_marks_part ss))); if __k_if_0 then (pure resolved) else (pure (KayoMap.insert resolved "hook-constant-recognition" "by-id"))) : KayoBody Unit Unit Empty (KayoMap String String)).run (fun _ => .timeout)
def __kayo_fn_sort_hook_table (ss : (List KoreSentence)) : KayoRes (KayoMap String String) :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.HookedSortDecl n [] attrs) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_2 with | (Option.some h) => (pure (KayoMap.insert acc n h)) | Option.none => (pure acc))) | (KoreSentence.SortDecl n [] attrs) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); (match __k_scrut_3 with | (Option.some h) => (pure (KayoMap.insert acc n h)) | Option.none => (pure acc))) | _ => (pure acc))) __k_fi_1)
def __kayo_fn_read_total (attrs : (List KoreApp)) (resolved : (KayoMap String String)) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_has_attr attrs "functional") then (pure ((KayoMap.get resolved "functional-attribute-meaning") != (Option.some "stated-laws-only"))) else pure false); if __k_sc_0 then pure true else (if (__kayo_fn_has_attr attrs "total") then (if (__kayo_fn_has_attr attrs "function") then pure true else (pure ((KayoMap.get resolved "total-attribute-meaning") != (Option.some "states-nothing")))) else pure false)) : Id Bool)
def __kayo_fn_total_table (ss : (List KoreSentence)) (resolved : (KayoMap String String)) : Outcome (KayoSet String) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_read_total attrs resolved) then (pure (Option.some n)) else (pure Option.none)) | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_read_total attrs resolved) then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))); (let marked := __k_lv_3; (do let __k_fl_4 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_one_value_names ss)); pure (marked ++ __k_b_6)); let __k_fi_5 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_4.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_5))) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
def __kayo_fn_count_reaches (r : KoreSort) (attrs : (List KoreApp)) : Bool :=
  Id.run ((if (__kayo_fn_term_symbol attrs) then (if (r != (KoreSort.App "SortK" ([] : List KoreSort))) then pure true else (pure (__kayo_fn_bare attrs "constructor"))) else pure false) : Id Bool)
def __kayo_fn_uncounted_table (ss : (List KoreSentence)) (flat : (List KoreSentence)) : Outcome (KayoMap String Int) :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_one_value_names flat)); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_1); (let counted := __k_lv_2; (do let __k_fl_3 ← (pure ss); let __k_fi_4 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_3.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ r attrs) => (do let __k_if_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (__kayo_fn_has_attr attrs "function") then pure true else (pure (__kayo_fn_has_attr attrs "hook"))); if __k_sc_5 then pure true else (pure (__kayo_fn_has_attr attrs "sortInjection"))); if __k_sc_6 then pure true else (pure (KayoSet.contains counted n))); if __k_if_7 then (pure acc) else (do let __k_v_12 ← (do let __k_a_10 ← (do let __k_a_8 ← (if (__kayo_fn_count_reaches r attrs) then (pure BY_COUNT) else (pure (0 : Int))); let __k_b_9 ← (if (__kayo_fn_bare attrs "functional") then (pure BY_FUNCTIONAL) else (pure (0 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_8 __k_b_9)); let __k_b_11 ← (if (__kayo_fn_bare attrs "injective") then (pure BY_INJECTIVE) else (pure (0 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_10 __k_b_11)); pure (KayoMap.insert acc n __k_v_12))) | _ => (pure acc))) __k_fi_4))) : KayoBody Unit Unit Empty (KayoMap String Int)).run (fun _ => .timeout)
def __kayo_fn_uncounted_term_table (ss : (List KoreSentence)) : (KayoSet String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ r attrs) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (!(__kayo_fn_has_attr attrs "function")) then (pure (!(__kayo_fn_has_attr attrs "constructor"))) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_constructor_term r attrs))) else pure false); if __k_if_3 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : Id (KayoSet String))
def __kayo_fn_equated_term (ss : (List KoreSentence)) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ l r) _) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_heads_side f l)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_heads_side f r))) | (KoreSentence.Axiom _ (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) _) => (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_heads_side f l)); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_heads_side f r))) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_overload_named (ss : (List KoreSentence)) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ _ attrs) => (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun hit x => (if hit then pure true else (match x with | (KoreApp.App "symbol-overload" _ ps) => (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b p => (if b then pure true else (KayoBody.lift (__kayo_fn_heads_side f p)))) __k_fi_5) | _ => (pure false)))) __k_fi_3) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_free_constructors (ss : (List KoreSentence)) (r : KoreSort) : Outcome (List String) :=
  ((let members := (__kayo_fn_overloaded ss); (do let __k_fl_1 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_1 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n ps) _ q attrs) => (do let __k_if_13 ← (do let __k_sc_11 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (q == r) then pure true else (let __k_scrut_4 := (ps, q); (match __k_scrut_4 with | ([p], (KoreSort.Var v)) => (pure (p == v)) | _ => (pure false)))); if __k_sc_5 then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_6 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_7 then (pure (!(__kayo_fn_decl_law_form attrs))) else pure false); if __k_sc_8 then (pure (!(KayoSet.contains members n))) else pure false); if __k_sc_9 then (do let __k_nb_10 ← (KayoBody.lift (__kayo_fn_overload_named ss n)); pure (!__k_nb_10)) else pure false); if __k_sc_11 then (do let __k_nb_12 ← (KayoBody.lift (__kayo_fn_equated_term ss n)); pure (!__k_nb_12)) else pure false); if __k_if_13 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_attribute_apart (ss : (List KoreSentence)) (r : KoreSort) (e : String) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_free_constructors ss r)); (let made := __k_lv_0; (if (__kayo_fn_has made e) then (do let __k_fl_1 ← (pure made); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc n => (if acc then pure true else (pure (n != e)))) __k_fi_2) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unit_apart (units : (KayoMap String String)) (ss : (List KoreSentence)) (body : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_injective_app body); (match __k_scrut_0 with | (Option.some (f, _)) => (let __k_scrut_1 := (KayoMap.get units f); (match __k_scrut_1 with | (Option.some e) => (let __k_scrut_2 := (__kayo_fn_declared_result ss e); (match __k_scrut_2 with | (Option.some r) => (KayoBody.lift (__kayo_fn_attribute_apart ss r e)) | Option.none => (pure false))) | Option.none => (pure false))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unit_call (units : (KayoMap String String)) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f [] xs)) => (if (KayoMap.contains units f) then (pure (__kayo_fn_distinct_vars xs)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_valued_call (one : (KayoSet String)) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure (KayoSet.contains one f)) | _ => (pure false)) : Id Bool)
def __kayo_fn_unit_clash (units : (KayoMap String String)) (flat : (List KoreSentence)) : Outcome (List String) :=
  ((if (units == (KayoMap.empty : KayoMap String String)) then (pure ([] : List String)) else (do let __k_lv_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_one_value_names flat)); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_1); (let one := __k_lv_2; (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_apart_table flat)); (let split := __k_lv_3; (do let __k_fl_4 ← (pure flat); let __k_fi_5 ← (pure ([] : List String)); __k_fl_4.foldlM (fun acc s => (match s with | (KoreSentence.Axiom ps body attrs) => (do let __k_lv_13 ← (do let __k_sc_7 ← (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_6)); if __k_sc_7 then (match body with | (KorePattern.Not _ (KorePattern.And _ (a :: [b]))) => (do let __k_sc_8 ← (if (__kayo_fn_unit_call units a) then (pure (__kayo_fn_valued_call one b)) else pure false); if __k_sc_8 then pure true else (if (__kayo_fn_unit_call units b) then (pure (__kayo_fn_valued_call one a)) else pure false)) | _ => (let __k_scrut_9 := (__kayo_fn_injective_app body); (match __k_scrut_9 with | (Option.some (f, _)) => (let __k_scrut_10 := (KayoMap.get units f); (match __k_scrut_10 with | (Option.some e) => (if (KayoSet.contains one e) then (do let __k_fl_11 ← (KayoBody.lift (__kayo_fn_one_value_names flat)); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun hits n => (if hits then pure true else (pure (KayoSet.contains split (KayoConcat.kConcat (KayoConcat.kConcat n "|") e))))) __k_fi_12) else pure false) | Option.none => (pure false))) | Option.none => (pure false)))) else pure false); (let hit := __k_lv_13; (do let __k_if_18 ← (do let __k_sc_17 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (if (!hit) then (pure (acc == ([] : List String))) else pure false); if __k_sc_14 then (pure (ps != ([] : List String))) else pure false); if __k_sc_15 then (do let __k_nb_16 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_16)) else pure false); if __k_sc_17 then (KayoBody.lift (__kayo_fn_unit_apart units flat body)) else pure false); if __k_if_18 then (pure ["kk:t833-erratum-parametric-variant"]) else (if hit then (do let __k_if_19 ← (if (ps == ([] : List String)) then (pure (decide ((UInt64.ofNat (acc).length) < (3 : UInt64)))) else pure false); if __k_if_19 then (pure ["kk:t100-ctor-unit", "kk:t836-written-facts-no-denotation"]) else (pure ["kk:t100-ctor-unit", "kk:t833-erratum-parametric-variant", "kk:t836-written-facts-no-denotation"])) else (pure acc))))) | _ => (pure acc))) __k_fi_5)))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_marks_meaning (ss : (List KoreSentence)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl _ _ _ attrs) => (if (__kayo_fn_has_attr attrs "constructor") then pure true else (pure (__kayo_fn_has_attr attrs "injective"))) | (KoreSentence.HookedSymbolDecl _ _ _ _) => (pure true) | (KoreSentence.SortDecl _ _ attrs) => (pure (__kayo_fn_has_attr attrs "hook")) | (KoreSentence.HookedSortDecl _ _ _) => (pure true) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_unread_end (ss : (List KoreSentence)) (first : String) (more : (List String)) : KayoRes KoreEnd :=
  (let shared := (KayoConcat.kConcat "reading:" FREE_SET); (do let __k_scrut_5 ← (do let __k_fl_1 ← (pure ([first] ++ more)); kayoFilterMapGather (β := String) __k_fl_1 (fun __fold_el_1 => (let t := __fold_el_1; (do let __k_keep_4 ← (if (t != T411) then (pure (t != shared)) else pure false); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none))))); (match __k_scrut_5 with | (t :: _) => (pure (KoreEnd.Unsupported t)) | [] => (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_fl_6 ← (pure more); let __k_fi_7 ← (pure (first == shared)); __k_fl_6.foldlM (fun acc t => (if acc then pure true else (pure (t == shared)))) __k_fi_7); if __k_sc_8 then (pure (__kayo_fn_marks_meaning ss)) else pure false); if __k_if_9 then (pure (KoreEnd.Unsupported shared)) else (pure (KoreEnd.Open [T411]))))))
def __kayo_fn_weighed_stop (stop : (Option KoreEnd)) : Bool :=
  (match stop with | (Option.some (KoreEnd.Unsupported t)) => (t == EQUATED_CTOR) | _ => false)
def __kayo_fn_assemble (syms : (KayoMap String SymInfo)) (funcs : (KayoSet String)) (ss : (List KoreSentence)) (flat : (List KoreSentence)) (aside : (List KorePattern)) (rules : (List Rule)) (eqns : (KayoMap String (List Eqn))) (bottom : Bool) (unread : (List String)) (mode : KoreMode) (resolved : (KayoMap String String)) (words : Words) (unit_read : Bool) : Outcome Built :=
  ((if bottom then (pure (Built.Stop (KoreEnd.NoModel [T840]))) else (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_total_table flat resolved)); (let total := __k_lv_0; (do let __k_lv_2 ← (match unread with | (t :: more) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_unread_end ss t more)); pure (Option.some __k_arg_1)) | [] => (pure Option.none)); (let stop := __k_lv_2; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_hook_table ss)); (let hooks := __k_lv_3; (do let __k_lv_4 ← (KayoLift.kLift (__kayo_fn_coll_table syms hooks ss)); (let colls := __k_lv_4; (do let __k_lv_5 ← (KayoLift.kLift (__kayo_fn_sort_hook_table ss)); (let sort_hooks := __k_lv_5; (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_build_view ss)); (let view := __k_lv_6; (do let __k_lv_7 ← (KayoLift.kLift (__kayo_fn_range_decl_table ss)); (let ranges := __k_lv_7; (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_beside_overloads syms funcs hooks flat)); (let plain := __k_lv_8; (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_equated_names funcs plain)); (let written := __k_lv_9; (do let __k_lv_12 ← (do let __k_fl_10 ← (KayoBody.lift (__kayo_fn_law_ctors ss)); let __k_fi_11 ← (pure written); __k_fl_10.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_11); (let equated := __k_lv_12; (do let __k_lv_14 ← (match stop with | (Option.some _) => (pure stop) | Option.none => (do let __k_if_13 ← (if (written != (KayoSet.empty : KayoSet String)) then (KayoBody.lift (__kayo_fn_equated_conflict syms funcs (__kayo_fn_constructor_names ss) written plain sort_hooks)) else pure false); if __k_if_13 then (pure (Option.some (KoreEnd.Unsupported "equated-constructor"))) else (pure Option.none))); (let stop2 := __k_lv_14; (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_apart_table flat)); (let apart := __k_lv_15; (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_injective_table flat resolved)); (let injective := __k_lv_16; (do let __k_ca_107 ← (do let __k_sf_21 ← (do let __k_fl_17 ← (do let __k_arg_19 ← (KayoBody.lift (__kayo_fn_injective_table ss (KayoMap.insert (KayoMap.empty : KayoMap String String) "injective-attribute-meaning" "injectivity-unless-equated"))); pure (__kayo_fn_marked_names syms __k_arg_19)); kayoFilterMapGather (β := String) __k_fl_17 (fun __fold_el_1 => (let n := __fold_el_1; (pure (if (__kayo_fn_carries_injective ss n) then Option.some __fold_el_1 else Option.none))))); let __k_sf_23 ← (do let __k_arg_22 ← (KayoBody.lift (__kayo_fn_injective_table ss (KayoMap.insert (KayoMap.empty : KayoMap String String) "injective-function-symbol-meaning" "injectivity-unless-equated"))); pure (__kayo_fn_marked_names syms __k_arg_22)); let __k_sf_24 ← (KayoBody.lift (__kayo_fn_cast_scope_table ss resolved)); let __k_sf_25 ← (KayoBody.lift (__kayo_fn_law_head_table ss false)); let __k_sf_28 ← (do let __k_fl_26 ← (KayoBody.lift (__kayo_fn_never_one ss (!(__kayo_fn_counts_open resolved)))); let __k_fi_27 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_26.foldlM (fun acc k => (pure (KayoSet.insert acc k))) __k_fi_27); let __k_sf_29 ← (KayoBody.lift (__kayo_fn_uncounted_table ss flat)); let __k_sf_41 ← (do let __k_sc_31 ← (do let __k_cmp_30 ← (KayoBody.lift (__kayo_fn_low_unit_table ss)); pure (__k_cmp_30 != (KayoMap.empty : KayoMap String String))); if __k_sc_31 then pure true else (do let __k_fl_32 ← (pure (syms).entries); let __k_fi_33 ← (pure false); __k_fl_32.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_35 ← (pure __fold_elem); (let __k_p1_39 := (__k_lv_35).1; let __k_p2_40 := (__k_lv_35).2; (let n := __k_p1_39; (if acc then pure true else (do let __k_sc_37 ← (do let __k_s_36 ← (KayoBody.lift (__kayo_fn_unit_shapes ss)); pure (KayoSet.contains __k_s_36 n)); if __k_sc_37 then (do let __k_s_38 ← (KayoBody.lift (__kayo_fn_written_injective flat)); pure (KayoSet.contains __k_s_38 n)) else pure false))))))) __k_fi_33)); let __k_sf_42 ← (KayoBody.lift (__kayo_fn_low_unit_table ss)); let __k_sf_43 ← (KayoBody.lift (__kayo_fn_unit_clash (__kayo_fn_unit_table ss) flat)); let __k_sf_49 ← (do let __k_fl_44 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_44 (fun __fold_el_3 => (let s := __fold_el_3; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) _ _ attrs) => (do let __k_if_48 ← (if (__kayo_fn_bare attrs "constructor") then (if (KayoMap.contains (__kayo_fn_unit_table ss) n) then pure true else (do let __k_m_47 ← (KayoBody.lift (__kayo_fn_low_unit_table ss)); pure (KayoMap.contains __k_m_47 n))) else pure false); if __k_if_48 then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))); let __k_sf_51 ← (if (written != (KayoSet.empty : KayoSet String)) then pure true else (do let __k_cmp_50 ← (KayoBody.lift (__kayo_fn_law_head_table ss false)); pure (__k_cmp_50 != (KayoSet.empty : KayoSet String)))); let __k_sf_52 ← (KayoBody.lift (__kayo_fn_law_head_table ss true)); let __k_sf_53 ← (KayoBody.lift (__kayo_fn_ctor_table ss)); let __k_sf_54 ← (KayoBody.lift (__kayo_fn_subsort_edges ss)); let __k_sf_55 ← (KayoBody.lift (__kayo_fn_drop_laws (__kayo_fn_coll_sym_table colls) eqns)); let __k_sf_56 ← (KayoBody.lift (__kayo_fn_settled_readings ss resolved)); let __k_sf_57 ← (match mode with | (KoreMode.Explicit ) => (pure true) | (KoreMode.Default ) => (pure false)); let __k_sf_58 ← (KayoBody.lift (__kayo_fn_claimed_table hooks flat)); let __k_sf_59 ← (KayoBody.lift (__kayo_fn_hook_facts syms hooks eqns)); let __k_sf_60 ← (KayoBody.lift (__kayo_fn_open_literal_table ss)); let __k_sf_76 ← (do let __k_sc_67 ← (do let __k_fl_61 ← (pure (sort_hooks).entries); let __k_fi_62 ← (pure false); __k_fl_61.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_64 ← (pure __fold_elem); (let __k_p1_65 := (__k_lv_64).1; let __k_p2_66 := (__k_lv_64).2; (let h := __k_p2_66; (if acc then pure true else (pure (h == "FLOAT.Float")))))))) __k_fi_62); if __k_sc_67 then pure true else (do let __k_fl_68 ← (pure (hooks).entries); let __k_fi_69 ← (pure false); __k_fl_68.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_71 ← (pure __fold_elem); (let __k_p1_74 := (__k_lv_71).1; let __k_p2_75 := (__k_lv_71).2; (let h := __k_p2_75; (do let __k_sc_73 ← (do let __k_sc_72 ← (if acc then pure true else (pure (kayoStrStartsWith h "FLOAT."))); if __k_sc_72 then pure true else (pure (h == "STRING.string2float"))); if __k_sc_73 then pure true else (pure (h == "STRING.floatFormat")))))))) __k_fi_69)); let __k_sf_78 ← (do let __k_sc_77 ← (if (view).json then pure true else (pure (view).world)); if __k_sc_77 then pure true else (pure (view).subst)); let __k_sf_85 ← (if (ranges != ([] : List KoreSentence)) then pure true else (do let __k_fl_79 ← (pure (hooks).entries); let __k_fi_80 ← (pure false); __k_fl_79.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_82 ← (pure __fold_elem); (let __k_p1_83 := (__k_lv_82).1; let __k_p2_84 := (__k_lv_82).2; (let h := __k_p2_84; (if acc then pure true else (pure (kayoStrStartsWith h "RANGEMAP.")))))))) __k_fi_80)); let __k_sf_92 ← (do let __k_fl_86 ← (pure (hooks).entries); let __k_fi_87 ← (pure false); __k_fl_86.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_89 ← (pure __fold_elem); (let __k_p1_90 := (__k_lv_89).1; let __k_p2_91 := (__k_lv_89).2; (let h := __k_p2_91; (if acc then pure true else (pure (h == "LIST.make")))))))) __k_fi_87); let __k_sf_101 ← (do let __k_fl_93 ← (pure (sort_hooks).entries); let __k_fi_94 ← (pure false); __k_fl_93.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_96 ← (pure __fold_elem); (let __k_p1_99 := (__k_lv_96).1; let __k_p2_100 := (__k_lv_96).2; (let n := __k_p1_99; (let h := __k_p2_100; (if acc then pure true else (do let __k_sc_98 ← (do let __k_sc_97 ← (if (h == "LIST.List") then pure true else (pure (h == "SET.Set"))); if __k_sc_97 then pure true else (pure (h == "MAP.Map"))); if __k_sc_98 then (pure ((KayoMap.get colls n) == Option.none)) else pure false)))))))) __k_fi_94); let __k_sf_102 ← (KayoBody.lift (__kayo_fn_ctor_equated_in plain)); let __k_sf_103 ← (if (equated != (KayoSet.empty : KayoSet String)) then (pure (__kayo_fn_plain_term_table ss)) else (pure (KayoSet.empty : KayoSet String))); let __k_sf_106 ← (if (__kayo_fn_weighed_stop stop2) then (do let __k_fl_104 ← (pure unread); let __k_fi_105 ← (pure true); __k_fl_104.foldlM (fun acc t => (if acc then (pure (t == EQUATED_CTOR)) else pure false)) __k_fi_105) else pure false); pure ({ syms := syms, funcs := funcs, hooks := hooks, sort_hooks := sort_hooks, colls := colls, coll_syms := (__kayo_fn_coll_sym_table colls), apart := apart, injective := injective, inj_marks := __k_sf_21, fn_marks := __k_sf_23, cast_scope := __k_sf_24, law_heads := __k_sf_25, manifold := __k_sf_28, comm_heads := (__kayo_fn_comm_functions ss), uncounted_terms := (__kayo_fn_uncounted_term_table ss), uncounted := __k_sf_29, shape_clash := __k_sf_41, units := (__kayo_fn_unit_table ss), low_units := __k_sf_42, unit_void := __k_sf_43, unit_read := unit_read, unit_ctors := __k_sf_49, law_bound := __k_sf_51, idems := __k_sf_52, ctors := __k_sf_53, total := total, subsorts := __k_sf_54, rules := rules, eqns := __k_sf_55, readings := __k_sf_56, explicit := __k_sf_57, claimed := __k_sf_58, facts := __k_sf_59, sentences := flat, aside := aside, words := words, jw := view, range_decls := ranges, open_literals := __k_sf_60, float_on := __k_sf_76, jw_on := __k_sf_78, range_on := __k_sf_85, make_on := __k_sf_92, partial_on := __k_sf_101, equated := equated, equated_on := (equated != (KayoSet.empty : KayoSet String)), equated_ctors := (__kayo_fn_equated_ctor_table funcs eqns ss), ctor_equated := __k_sf_102, plain_terms := __k_sf_103, cast := (__kayo_fn_cast_symbol ss), ovl := (__kayo_fn_no_overloads ), stop := stop2, anywhere := (__kayo_fn_no_anywhere ), assumed := ([] : List KorePattern), residuals := ([] : List KorePattern), loose := false, weighed := __k_sf_106 } : Theory)); pure (Built.Ready __k_ca_107 ss))))))))))))))))))))))))))))) : KayoBody Unit Unit Empty Built).run (fun _ => .timeout)
def __kayo_fn_bare_const_point (rd : Reader) (p : KorePattern) (attrs : (List KoreApp)) : Outcome KorePattern :=
  ((let one_ctor := ((KayoMap.get (rd).resolved "constructor-term-value-count") == (Option.some "one-value")); (do let __k_if_1 ← (if (!one_ctor) then pure true else (pure (__kayo_fn_has_attr attrs "anywhere"))); if __k_if_1 then (pure p) else (match p with | (KorePattern.Implies _ req (KorePattern.Equals a r (KorePattern.App (KoreApp.App f fs [(KorePattern.ElemVar (KoreElemVar.ElemVar n s))])) rhs)) => (if (!(KayoSet.contains (rd).funcs f)) then (let lhs := (KorePattern.App (KoreApp.App f fs [(KorePattern.ElemVar (KoreElemVar.ElemVar n s))])); (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_flatten_and req)); (match __k_scrut_3 with | [c] => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_point_var_term (rd).funcs (KoreElemVar.ElemVar n s) c)); (match __k_scrut_4 with | (Option.some (KorePattern.App (KoreApp.App tn [] []))) => (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_var_key n s)); (let key := __k_lv_5; (do let __k_if_9 ← (do let __k_sc_7 ← (if (KayoSet.contains (rd).bare_consts tn) then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_single_valued (rd).valued (KorePattern.App (KoreApp.App tn ([] : List KoreSort) ([] : List KorePattern))))); pure (!__k_nb_6)) else pure false); if __k_sc_7 then (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_free_in key rhs)); pure (!__k_nb_8)) else pure false); if __k_if_9 then (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_replace_vars (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) key (KorePattern.App (KoreApp.App tn ([] : List KoreSort) ([] : List KorePattern)))) lhs)); (let inst := __k_lv_10; (do let __k_if_11 ← (KayoBody.lift (__kayo_fn_occurs inst (rd).start)); if __k_if_11 then (pure (KorePattern.Equals a r inst rhs)) else (pure p)))) else (pure p)))) | _ => (pure p))) | _ => (pure p)))) else (pure p)) | _ => (pure p)))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_free_elemsIn where
  | call_free_elems (p : KorePattern) (acc : (List KoreElemVar))
inductive kayo_free_elemsOut where
  | ret_free_elems : (List KoreElemVar) → kayo_free_elemsOut
abbrev __kayo_req_free_elems {ε : Type} (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_free_elemsIn kayo_free_elemsOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_free_elems p acc)) fun
    | .ret_free_elems v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_free_elems (p : KorePattern) (acc : (List KoreElemVar)) : KayoBody kayo_free_elemsIn kayo_free_elemsOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar v) => (do let __k_if_2 ← (do let __k_fl_0 ← (pure acc); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_1); if __k_if_2 then (pure acc) else (pure (acc ++ [v]))) | (KorePattern.Exists _ v x) => (do let __k_fl_3 ← ((__kayo_req_free_elems x ([] : List KoreElemVar))); let __k_fi_4 ← (pure acc); __k_fl_3.foldlM (fun a w => (pure (__kayo_fn_add_elem a v w))) __k_fi_4) | (KorePattern.Forall _ v x) => (do let __k_fl_5 ← ((__kayo_req_free_elems x ([] : List KoreElemVar))); let __k_fi_6 ← (pure acc); __k_fl_5.foldlM (fun a w => (pure (__kayo_fn_add_elem a v w))) __k_fi_6) | _ => (do let __k_fl_7 ← (pure (__kayo_fn_direct_children p)); let __k_fi_8 ← (pure acc); __k_fl_7.foldlM (fun a x => ((__kayo_req_free_elems x a))) __k_fi_8))
def kayo_free_elems_body : kayo_free_elemsIn → KayoBody kayo_free_elemsIn kayo_free_elemsOut Empty kayo_free_elemsOut
  | .call_free_elems p acc => do let v ← __kayo_body_free_elems p acc; pure (.ret_free_elems v)
def kayo_free_elems_step (r : kayo_free_elemsIn → Outcome kayo_free_elemsOut) (s : kayo_free_elemsIn) := (kayo_free_elems_body s).run r
theorem kayo_free_elems_fuel_mono : FuelMono (runFuel kayo_free_elems_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_free_elems_body)
def __kayo_fn_free_elems_fuel (fuel : Nat) (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_free_elems_step fuel (.call_free_elems p acc) with
  | .ret_free_elems v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_free_elems := @__kayo_fn_free_elems_fuel
def __kayo_fn_free_elems (p : KorePattern) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := __kayo_fn_free_elems_fuel defaultFuel p acc
end
def __kayo_fn_has_elem (vs : (List KoreElemVar)) (v : KoreElemVar) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc w => (if acc then pure true else (pure (w == v)))) __k_fi_1) : Id Bool)
def __kayo_fn_joined_m6theory (s : KoreSort) (xs : (List KorePattern)) : KayoRes KorePattern :=
  (match xs with | [] => (pure (KorePattern.Top s)) | (x :: rest) => (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc y => (pure (KorePattern.And s [acc, y]))) __k_fi_1))
def __kayo_fn_closed_premises (lhs : KorePattern) (others : (List KorePattern)) (conds : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_free_elems lhs ([] : List KoreElemVar))); (let «given» := __k_lv_0; (do let __k_lv_3 ← (do let __k_fl_1 ← (pure others); let __k_fi_2 ← (pure ([] : List KoreElemVar)); __k_fl_1.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_free_elems x acc))) __k_fi_2); (let used := __k_lv_3; (do let __k_lv_9 ← (do let __k_fl_4 ← (do let __k_fl_6 ← (pure conds); let __k_fi_7 ← (pure ([] : List KoreElemVar)); __k_fl_6.foldlM (fun acc c => (KayoBody.lift (__kayo_fn_free_elems c acc))) __k_fi_7); kayoFilterMapGather (β := KoreElemVar) __k_fl_4 (fun __fold_el_1 => (let v := __fold_el_1; (pure (if (!(__kayo_fn_has_elem «given» v)) then Option.some __fold_el_1 else Option.none))))); (let loose := __k_lv_9; (do let __k_if_12 ← (if (loose == ([] : List KoreElemVar)) then pure true else (do let __k_fl_10 ← (pure loose); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc v => (if acc then pure true else (pure (__kayo_fn_has_elem used v)))) __k_fi_11)); if __k_if_12 then (pure conds) else (do let __k_lv_22 ← (do let __k_fl_13 ← (pure conds); let __k_fi_14 ← (pure (([] : List KorePattern), ([] : List KorePattern))); __k_fl_13.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_15 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_15).1; let __k_p2_21 := (__k_lv_15).2; (let i := __k_p1_20; (let o := __k_p2_21; (let c := __fold_elem; (do let __k_if_19 ← (do let __k_fl_17 ← (KayoBody.lift (__kayo_fn_free_elems c ([] : List KoreElemVar))); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc v => (if acc then pure true else (pure (__kayo_fn_has_elem loose v)))) __k_fi_18); if __k_if_19 then (pure ((i ++ [c]), o)) else (pure (i, (o ++ [c])))))))))) __k_fi_14); (let __k_p1_27 := (__k_lv_22).1; let __k_p2_28 := (__k_lv_22).2; (let inner := __k_p1_27; (let outer := __k_p2_28; (let r := (KoreSort.Var "R"); (do let __k_e_26 ← (do let __k_fl_24 ← (pure loose); let __k_fi_25 ← (KayoLift.kLift (__kayo_fn_joined_m6theory r inner)); __k_fl_24.foldlM (fun body v => (pure (KorePattern.Exists r v body))) __k_fi_25); pure (outer ++ [__k_e_26])))))))))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_lhs_key (vars : (List String)) (p : KorePattern) : Outcome (Option String) :=
  ((match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__kayo_fn_has vars __k_arg_0)); if __k_if_1 then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (Option.some __k_arg_2)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
def __kayo_fn_premise_binding (vars : (List String)) (c : KorePattern) : Outcome (Option (String × KorePattern)) :=
  ((match c with | (KorePattern.In _ _ a b) => (do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_lhs_key vars a)); let __k_t2_1 ← (KayoBody.lift (__kayo_fn_lhs_key vars b)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some k), _) => (pure (Option.some (k, b))) | (_, (Option.some k)) => (pure (Option.some (k, a))) | _ => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (String × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_with_binding (m : (KayoMap String KorePattern)) (k : String) (p : KorePattern) : Outcome (KayoMap String KorePattern) :=
  ((let one := (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) k p); (do let __k_fl_1 ← (pure (m).entries); let __k_fi_2 ← (pure one); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let j := __k_p1_6; (let v := __k_p2_7; (do let __k_v_5 ← (KayoBody.lift (__kayo_fn_replace_vars one v)); pure (KayoMap.insert acc j __k_v_5)))))))) __k_fi_2)) : KayoBody Unit Unit Empty (KayoMap String KorePattern)).run (fun _ => .timeout)
def __kayo_fn_premise_parts (vars : (List String)) (cs : (List KorePattern)) : Outcome ((KayoMap String KorePattern) × (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure ((KayoMap.empty : KayoMap String KorePattern), ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_9 := (__k_lv_2).1; let __k_p2_10 := (__k_lv_2).2; (let m := __k_p1_9; (let kept := __k_p2_10; (let c := __fold_elem; (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_premise_binding vars c)); (match __k_scrut_4 with | Option.none => (pure (m, (kept ++ [c]))) | (Option.some (k, p)) => (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_replace_vars m p)); (let q := __k_lv_5; (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_always_met k q)); if __k_if_6 then (pure (m, kept)) else (do let __k_if_7 ← (if (KayoMap.contains m k) then pure true else (KayoBody.lift (__kayo_fn_free_in k q))); if __k_if_7 then (pure (m, (kept ++ [c]))) else (do let __k_t1_8 ← (KayoBody.lift (__kayo_fn_with_binding m k q)); pure (__k_t1_8, kept)))))))))))))) __k_fi_1) : KayoBody Unit Unit Empty ((KayoMap String KorePattern) × (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_prop_foldIn where
  | call_prop_fold (p : KorePattern)
inductive kayo_prop_foldOut where
  | ret_prop_fold : KorePattern → kayo_prop_foldOut
abbrev __kayo_req_prop_fold {ε : Type} (p : KorePattern) : KayoBody kayo_prop_foldIn kayo_prop_foldOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_prop_fold p)) fun
    | .ret_prop_fold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_prop_fold (p : KorePattern) : KayoBody kayo_prop_foldIn kayo_prop_foldOut Empty KorePattern :=
  (match p with | (KorePattern.Not s x) => (do let __k_scrut_0 ← ((__kayo_req_prop_fold x)); (match __k_scrut_0 with | (KorePattern.Bottom _) => (pure (KorePattern.Top s)) | (KorePattern.Top _) => (pure (KorePattern.Bottom s)) | y => (pure (KorePattern.Not s y)))) | (KorePattern.And s xs) => (do let __k_lv_5 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_prop_fold x)); pure (Option.some __k_item_4))))); (let ys := __k_lv_5; (do let __k_if_8 ← (do let __k_fl_6 ← (pure ys); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc y => (if acc then pure true else (pure (__kayo_fn_is_bottom y)))) __k_fi_7); if __k_if_8 then (pure (KorePattern.Bottom s)) else (pure (KorePattern.And s ys))))) | (KorePattern.Or s xs) => (do let __k_lv_13 ← (do let __k_fl_9 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_9 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_12 ← ((__kayo_req_prop_fold x)); pure (Option.some __k_item_12))))); (let ys := __k_lv_13; (do let __k_if_16 ← (do let __k_fl_14 ← (pure ys); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc y => (if acc then pure true else (pure (y == (KorePattern.Top s))))) __k_fi_15); if __k_if_16 then (pure (KorePattern.Top s)) else (pure (KorePattern.Or s ys))))) | (KorePattern.Implies s x y) => (do let __k_scrut_19 ← (do let __k_t1_17 ← ((__kayo_req_prop_fold x)); let __k_t2_18 ← ((__kayo_req_prop_fold y)); pure (__k_t1_17, __k_t2_18)); (match __k_scrut_19 with | ((KorePattern.Bottom _), _) => (pure (KorePattern.Top s)) | (_, (KorePattern.Top _)) => (pure (KorePattern.Top s)) | ((KorePattern.Top _), z) => (pure z) | (w, z) => (pure (KorePattern.Implies s w z)))) | (KorePattern.Exists s v x) => (do let __k_scrut_20 ← ((__kayo_req_prop_fold x)); (match __k_scrut_20 with | (KorePattern.Bottom _) => (pure (KorePattern.Bottom s)) | (KorePattern.Top _) => (pure (KorePattern.Top s)) | y => (pure (KorePattern.Exists s v y)))) | (KorePattern.Forall s v x) => (do let __k_scrut_21 ← ((__kayo_req_prop_fold x)); (match __k_scrut_21 with | (KorePattern.Bottom _) => (pure (KorePattern.Bottom s)) | (KorePattern.Top _) => (pure (KorePattern.Top s)) | y => (pure (KorePattern.Forall s v y)))) | _ => (pure p))
def kayo_prop_fold_body : kayo_prop_foldIn → KayoBody kayo_prop_foldIn kayo_prop_foldOut Empty kayo_prop_foldOut
  | .call_prop_fold p => do let v ← __kayo_body_prop_fold p; pure (.ret_prop_fold v)
def kayo_prop_fold_step (r : kayo_prop_foldIn → Outcome kayo_prop_foldOut) (s : kayo_prop_foldIn) := (kayo_prop_fold_body s).run r
theorem kayo_prop_fold_fuel_mono : FuelMono (runFuel kayo_prop_fold_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_prop_fold_body)
def __kayo_fn_prop_fold_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_prop_fold_step fuel (.call_prop_fold p) with
  | .ret_prop_fold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_prop_fold := @__kayo_fn_prop_fold_fuel
def __kayo_fn_prop_fold (p : KorePattern) : Outcome KorePattern := __kayo_fn_prop_fold_fuel defaultFuel p
end
def __kayo_fn_rhs_top (rhs : KorePattern) : KorePattern :=
  (match rhs with | (KorePattern.And s _) => (KorePattern.Top s) | (KorePattern.Not s _) => (KorePattern.Top s) | (KorePattern.Equals _ s _ _) => (KorePattern.Top s) | (KorePattern.Ceil _ s _) => (KorePattern.Top s) | (KorePattern.Floor _ s _) => (KorePattern.Top s) | (KorePattern.In _ s _ _) => (KorePattern.Top s) | (KorePattern.Or s _) => (KorePattern.Top s) | (KorePattern.Implies s _ _) => (KorePattern.Top s) | (KorePattern.Iff s _ _) => (KorePattern.Top s) | _ => rhs)
def __kayo_fn_split_side (p : KorePattern) : Outcome ((List KorePattern) × (List KorePattern)) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and p)); let __k_fi_1 ← (pure (([] : List KorePattern), ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let terms := __k_p1_5; (let conds := __k_p2_6; (let c := __fold_elem; (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_is_predicate c)); if __k_if_4 then (pure (terms, (conds ++ [c]))) else (pure ((terms ++ [c]), conds))))))))) __k_fi_1) : KayoBody Unit Unit Empty ((List KorePattern) × (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_var_namesIn where
  | call_var_names (p : KorePattern) (acc : (List String))
inductive kayo_var_namesOut where
  | ret_var_names : (List String) → kayo_var_namesOut
abbrev __kayo_req_var_names {ε : Type} (p : KorePattern) (acc : (List String)) : KayoBody kayo_var_namesIn kayo_var_namesOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_var_names p acc)) fun
    | .ret_var_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_var_names (p : KorePattern) (acc : (List String)) : KayoBody kayo_var_namesIn kayo_var_namesOut Empty (List String) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n t)) => (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (acc ++ [__k_e_0])) | _ => (do let __k_fl_1 ← (pure (__kayo_fn_direct_children p)); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a x => ((__kayo_req_var_names x a))) __k_fi_2))
def kayo_var_names_body : kayo_var_namesIn → KayoBody kayo_var_namesIn kayo_var_namesOut Empty kayo_var_namesOut
  | .call_var_names p acc => do let v ← __kayo_body_var_names p acc; pure (.ret_var_names v)
def kayo_var_names_step (r : kayo_var_namesIn → Outcome kayo_var_namesOut) (s : kayo_var_namesIn) := (kayo_var_names_body s).run r
theorem kayo_var_names_fuel_mono : FuelMono (runFuel kayo_var_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_var_names_body)
def __kayo_fn_var_names_fuel (fuel : Nat) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_var_names_step fuel (.call_var_names p acc) with
  | .ret_var_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_var_names := @__kayo_fn_var_names_fuel
def __kayo_fn_var_names (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_var_names_fuel defaultFuel p acc
end
def __kayo_fn_eqn_shape (th_funcs : (KayoSet String)) (resolved : (KayoMap String String)) (req : KorePattern) (lhs : KorePattern) (rhs : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((match lhs with | (KorePattern.App (KoreApp.App f ss args)) => (if (!(KayoSet.contains th_funcs f)) then (pure (Shape.Unread "equated-constructor")) else (do let __k_lv_5 ← (do let __k_arg_2 ← (do let __k_fl_0 ← (pure args); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc a => (KayoBody.lift (__kayo_fn_var_names a acc))) __k_fi_1); let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_prop_fold req)); KayoBody.lift (__kayo_fn_flatten_and __k_arg_3)); KayoBody.lift (__kayo_fn_premise_parts __k_arg_2 __k_arg_4)); (let __k_p1_37 := (__k_lv_5).1; let __k_p2_38 := (__k_lv_5).2; (let binds := __k_p1_37; (let kept := __k_p2_38; (do let __k_lv_12 ← (do let __k_ca_11 ← (do let __k_ca_10 ← (do let __k_fl_6 ← (pure args); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_1 => (let a := __fold_el_1; (do let __k_item_9 ← (KayoBody.lift (__kayo_fn_replace_vars binds a)); pure (Option.some __k_item_9))))); pure (KoreApp.App f ss __k_ca_10)); pure (KorePattern.App __k_ca_11)); (let head := __k_lv_12; (do let __k_lv_17 ← (do let __k_fl_13 ← (pure kept); kayoFilterMapGather (β := KorePattern) __k_fl_13 (fun __fold_el_3 => (let c := __fold_el_3; (do let __k_item_16 ← (KayoBody.lift (__kayo_fn_replace_vars binds c)); pure (Option.some __k_item_16))))); (let conds := __k_lv_17; (do let __k_lv_18 ← (KayoBody.lift (__kayo_fn_split_side rhs)); (let __k_p1_35 := (__k_lv_18).1; let __k_p2_36 := (__k_lv_18).2; (let rterms := __k_p1_35; (let rconds := __k_p2_36; (do let __k_lv_23 ← (do let __k_fl_19 ← (pure rconds); kayoFilterMapGather (β := KorePattern) __k_fl_19 (fun __fold_el_5 => (let c := __fold_el_5; (do let __k_item_22 ← (KayoBody.lift (__kayo_fn_replace_vars binds c)); pure (Option.some __k_item_22))))); (let posts := __k_lv_23; (do let __k_lv_24 ← (KayoBody.lift (__kayo_fn_priority_of resolved "equation-owise-beside-priority" T425 attrs)); (let prio := __k_lv_24; (match rterms with | [t] => (do let __k_lv_25 ← (KayoBody.lift (__kayo_fn_replace_vars binds t)); (let value := __k_lv_25; (do let __k_ca_27 ← (do let __k_ca_26 ← (KayoBody.lift (__kayo_fn_closed_premises head (posts ++ [value]) conds)); pure (Eqn.Eqn prio head __k_ca_26 value posts)); pure (Shape.EqnShape f __k_ca_27)))) | [] => (do let __k_scrut_30 ← (do let __k_fl_28 ← (pure rconds); let __k_fi_29 ← (pure Option.none); __k_fl_28.foldlM (fun acc c => (match c with | (KorePattern.Bottom _) => (pure (Option.some c)) | _ => (pure acc))) __k_fi_29); (match __k_scrut_30 with | (Option.some b) => (do let __k_ca_32 ← (do let __k_ca_31 ← (KayoBody.lift (__kayo_fn_closed_premises head ([] : List KorePattern) conds)); pure (Eqn.Eqn prio head __k_ca_31 b ([] : List KorePattern))); pure (Shape.EqnShape f __k_ca_32)) | Option.none => (do let __k_ca_34 ← (do let __k_ca_33 ← (KayoBody.lift (__kayo_fn_closed_premises head posts conds)); pure (Eqn.Eqn prio head __k_ca_33 (__kayo_fn_rhs_top rhs) posts)); pure (Shape.EqnShape f __k_ca_34)))) | _ => (pure (Shape.Unread "eq-rhs")))))))))))))))))))) | _ => (pure (Shape.Unread UNREAD_AXIOM))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_equation_body (funcs : (KayoSet String)) (resolved : (KayoMap String String)) (req : KorePattern) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((match body with | (KorePattern.Equals _ _ l r) => (KayoBody.lift (__kayo_fn_eqn_shape funcs resolved req l r attrs)) | (KorePattern.And _ xs) => (do let __k_lv_6 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and body)); let __k_fi_1 ← (pure (([] : List KorePattern), ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let e := __k_p1_4; (let o := __k_p2_5; (let x := __fold_elem; (match x with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _) => (if (KayoSet.contains funcs f) then (pure ((e ++ [x]), o)) else (pure (e, (o ++ [x])))) | _ => (pure (e, (o ++ [x])))))))))) __k_fi_1); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let eqs := __k_p1_7; (let rest := __k_p2_8; (match eqs with | [(KorePattern.Equals _ _ l r)] => (if ((UInt64.ofNat (rest).length) == (0 : UInt64)) then (KayoBody.lift (__kayo_fn_eqn_shape funcs resolved req l r attrs)) else (pure (Shape.Unread "ensures"))) | _ => (pure (Shape.Unread UNREAD_AXIOM))))))) | _ => (pure (Shape.Unread UNREAD_AXIOM))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_side_term (s : KoreSort) (terms : (List KorePattern)) : KorePattern :=
  (match terms with | [] => (KorePattern.Top s) | [t] => t | _ => (KorePattern.And s terms))
@[expose] section
inductive kayo_lift_guardsIn where
  | call_lift_guards (p : KorePattern)
inductive kayo_lift_guardsOut where
  | ret_lift_guards : (KorePattern × (List KorePattern)) → kayo_lift_guardsOut
abbrev __kayo_req_lift_guards {ε : Type} (p : KorePattern) : KayoBody kayo_lift_guardsIn kayo_lift_guardsOut ε (KorePattern × (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_lift_guards p)) fun
    | .ret_lift_guards v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_lift_guards (p : KorePattern) : KayoBody kayo_lift_guardsIn kayo_lift_guardsOut Empty (KorePattern × (List KorePattern)) :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_9 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (([] : List KorePattern), ([] : List KorePattern))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let done := __k_p1_7; (let gs := __k_p2_8; (let x := __fold_elem; (do let __k_lv_4 ← ((__kayo_req_lift_guards x)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let y := __k_p1_5; (let more := __k_p2_6; (pure ((done ++ [y]), (gs ++ more))))))))))))) __k_fi_1); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let args := __k_p1_10; (let guards := __k_p2_11; (pure ((KorePattern.App (KoreApp.App f ss args)), guards)))))) | (KorePattern.And s _) => (do let __k_lv_12 ← (KayoBody.lift (__kayo_fn_split_side p)); (let __k_p1_25 := (__k_lv_12).1; let __k_p2_26 := (__k_lv_12).2; (let terms := __k_p1_25; (let conds := __k_p2_26; (match terms with | [] => (pure (p, ([] : List KorePattern))) | _ => (do let __k_lv_22 ← (do let __k_fl_13 ← (pure terms); let __k_fi_14 ← (pure (([] : List KorePattern), conds)); __k_fl_13.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_15 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_15).1; let __k_p2_21 := (__k_lv_15).2; (let done := __k_p1_20; (let gs := __k_p2_21; (let x := __fold_elem; (do let __k_lv_17 ← ((__kayo_req_lift_guards x)); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let y := __k_p1_18; (let more := __k_p2_19; (pure ((done ++ [y]), (gs ++ more))))))))))))) __k_fi_14); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let kept := __k_p1_23; (let guards := __k_p2_24; (if (guards == ([] : List KorePattern)) then (pure (p, ([] : List KorePattern))) else (pure ((__kayo_fn_side_term s kept), guards)))))))))))) | _ => (pure (p, ([] : List KorePattern))))
def kayo_lift_guards_body : kayo_lift_guardsIn → KayoBody kayo_lift_guardsIn kayo_lift_guardsOut Empty kayo_lift_guardsOut
  | .call_lift_guards p => do let v ← __kayo_body_lift_guards p; pure (.ret_lift_guards v)
def kayo_lift_guards_step (r : kayo_lift_guardsIn → Outcome kayo_lift_guardsOut) (s : kayo_lift_guardsIn) := (kayo_lift_guards_body s).run r
theorem kayo_lift_guards_fuel_mono : FuelMono (runFuel kayo_lift_guards_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_lift_guards_body)
def __kayo_fn_lift_guards_fuel (fuel : Nat) (p : KorePattern) : Outcome (KorePattern × (List KorePattern)) := do
  match ← runFuel kayo_lift_guards_step fuel (.call_lift_guards p) with
  | .ret_lift_guards v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lift_guards := @__kayo_fn_lift_guards_fuel
def __kayo_fn_lift_guards (p : KorePattern) : Outcome (KorePattern × (List KorePattern)) := __kayo_fn_lift_guards_fuel defaultFuel p
end
@[expose] def __kayo_fn_is_true_dv (p : KorePattern) : Bool :=
  (match p with | (KorePattern.Dv _ t) => (t == "\"true\"") | _ => false)
@[expose] def __kayo_fn_ensures_form (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.Equals _ _ a b) => (do let __k_sc_1 ← (if (__kayo_fn_is_true_dv b) then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_is_predicate a)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then pure true else (if (__kayo_fn_is_true_dv a) then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_is_predicate b)); pure (!__k_nb_2)) else pure false)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_ensures_part (p : KorePattern) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_flatten_and p)); (match __k_scrut_0 with | [] => (pure false) | cs => (do let __k_fl_1 ← (pure cs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc c => (if acc then (KayoBody.lift (__kayo_fn_ensures_form c)) else pure false)) __k_fi_2))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_written_ensures (r : KorePattern) : Outcome Bool :=
  ((match r with | (KorePattern.And _ (x :: [y])) => (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_ensures_part y)); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_is_predicate x)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then pure true else (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_ensures_part x)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_is_predicate y)); pure (!__k_nb_4)) else pure false)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_rule_shape (resolved : (KayoMap String String)) (s : KoreSort) (written_l : KorePattern) (r : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_lift_guards written_l)); (let __k_p1_14 := (__k_lv_0).1; let __k_p2_15 := (__k_lv_0).2; (let l0 := __k_p1_14; (let guards := __k_p2_15; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_split_side l0)); (let __k_p1_12 := (__k_lv_1).1; let __k_p2_13 := (__k_lv_1).2; (let lterms := __k_p1_12; (let conds0 := __k_p2_13; (let lconds := (conds0 ++ guards); (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_split_side r)); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let rterms := __k_p1_10; (let rconds := __k_p2_11; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_priority_of resolved "rule-owise-beside-priority" T424 attrs)); (let prio := __k_lv_4; (match rterms with | [] => (do let __k_if_7 ← (do let __k_fl_5 ← (pure rconds); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc c => (if acc then pure true else (match c with | (KorePattern.Bottom _) => (pure true) | _ => (pure false)))) __k_fi_6); if __k_if_7 then (pure (Shape.RuleShape (Rule.Rule prio (__kayo_fn_side_term s lterms) lconds (KorePattern.Bottom s) ([] : List KorePattern) false))) else (pure (Shape.Unread "rhs-top"))) | _ => (do let __k_ca_9 ← (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_written_ensures r)); pure (Rule.Rule prio (__kayo_fn_side_term s lterms) lconds (__kayo_fn_side_term s rterms) rconds __k_ca_8)); pure (Shape.RuleShape __k_ca_9)))))))))))))))))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_body_shape (funcs : (KayoSet String)) (resolved : (KayoMap String String)) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((match body with | (KorePattern.Rewrites s l r) => (KayoBody.lift (__kayo_fn_rule_shape resolved s l r attrs)) | (KorePattern.Bottom _) => (pure Shape.Contradiction) | (KorePattern.Equals _ _ _ _) => (KayoBody.lift (__kayo_fn_equation_body funcs resolved (KorePattern.Top (KoreSort.Var "R")) body attrs)) | (KorePattern.Implies _ req rest) => (KayoBody.lift (__kayo_fn_equation_body funcs resolved req rest attrs)) | _ => (pure (Shape.Unread UNREAD_AXIOM))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_entailed_ceil (prem : KorePattern) (x : KorePattern) : Outcome Bool :=
  ((match x with | (KorePattern.Ceil _ _ a) => (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flatten_and prem)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (match c with | (KorePattern.In _ _ l r) => (if (l == a) then pure true else (pure (r == a))) | _ => (pure false)))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_generator_partIn where
  | call_generator_part (p : KorePattern)
inductive kayo_generator_partOut where
  | ret_generator_part : Bool → kayo_generator_partOut
abbrev __kayo_req_generator_part {ε : Type} (p : KorePattern) : KayoBody kayo_generator_partIn kayo_generator_partOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_generator_part p)) fun
    | .ret_generator_part v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_generator_part (p : KorePattern) : KayoBody kayo_generator_partIn kayo_generator_partOut Empty Bool :=
  (match p with | (KorePattern.App _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.Top _) => (pure true) | (KorePattern.Bottom _) => (pure true) | (KorePattern.Exists _ _ x) => ((__kayo_req_generator_part x)) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_generator_part x)) else pure false)) __k_fi_1) | (KorePattern.Or _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_generator_part x)) else pure false)) __k_fi_3) | _ => (pure false))
def kayo_generator_part_body : kayo_generator_partIn → KayoBody kayo_generator_partIn kayo_generator_partOut Empty kayo_generator_partOut
  | .call_generator_part p => do let v ← __kayo_body_generator_part p; pure (.ret_generator_part v)
def kayo_generator_part_step (r : kayo_generator_partIn → Outcome kayo_generator_partOut) (s : kayo_generator_partIn) := (kayo_generator_part_body s).run r
theorem kayo_generator_part_fuel_mono : FuelMono (runFuel kayo_generator_part_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_generator_part_body)
def __kayo_fn_generator_part_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_generator_part_step fuel (.call_generator_part p) with
  | .ret_generator_part v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_generator_part := @__kayo_fn_generator_part_fuel
def __kayo_fn_generator_part (p : KorePattern) : Outcome Bool := __kayo_fn_generator_part_fuel defaultFuel p
end
def __kayo_fn_injective_form (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.Implies _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f _ _)) :: [(KorePattern.App (KoreApp.App g _ _))])) (KorePattern.App (KoreApp.App h _ _))) => (if (f == g) then (pure (g == h)) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_mentions_any (names : (KayoSet String)) (p : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_references p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc n => (if acc then pure true else (pure (KayoSet.contains names n)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_elem_side (a : KorePattern) (b : KorePattern) : Bool :=
  (match (a, b) with | ((KorePattern.ElemVar _), _) => true | (_, (KorePattern.ElemVar _)) => true | _ => false)
@[expose] section
inductive kayo_size_claimIn where
  | call_size_claim (p : KorePattern)
inductive kayo_size_claimOut where
  | ret_size_claim : Bool → kayo_size_claimOut
abbrev __kayo_req_size_claim {ε : Type} (p : KorePattern) : KayoBody kayo_size_claimIn kayo_size_claimOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_size_claim p)) fun
    | .ret_size_claim v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_size_claim (p : KorePattern) : KayoBody kayo_size_claimIn kayo_size_claimOut Empty Bool :=
  (match p with | (KorePattern.Equals _ _ a b) => (pure (__kayo_fn_elem_side a b)) | (KorePattern.In _ _ a b) => (pure (__kayo_fn_elem_side a b)) | (KorePattern.Bottom _) => (pure true) | (KorePattern.Not _ x) => ((__kayo_req_size_claim x)) | (KorePattern.Or _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_size_claim x)) else pure false)) __k_fi_1) | (KorePattern.Exists _ _ x) => ((__kayo_req_size_claim x)) | (KorePattern.Forall _ _ x) => ((__kayo_req_size_claim x)) | _ => (pure false))
def kayo_size_claim_body : kayo_size_claimIn → KayoBody kayo_size_claimIn kayo_size_claimOut Empty kayo_size_claimOut
  | .call_size_claim p => do let v ← __kayo_body_size_claim p; pure (.ret_size_claim v)
def kayo_size_claim_step (r : kayo_size_claimIn → Outcome kayo_size_claimOut) (s : kayo_size_claimIn) := (kayo_size_claim_body s).run r
theorem kayo_size_claim_fuel_mono : FuelMono (runFuel kayo_size_claim_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_size_claim_body)
def __kayo_fn_size_claim_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_size_claim_step fuel (.call_size_claim p) with
  | .ret_size_claim v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_size_claim := @__kayo_fn_size_claim_fuel
def __kayo_fn_size_claim (p : KorePattern) : Outcome Bool := __kayo_fn_size_claim_fuel defaultFuel p
end
def __kayo_fn_known_denial (funcs : (KayoSet String)) (p : KorePattern) : Outcome (Option String) :=
  ((match p with | (KorePattern.Next _ _) => (pure (Option.some "no-step")) | (KorePattern.And _ _) => (do let __k_if_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_flatten_and p)); pure (__kayo_fn_all_apps __k_arg_0)); if __k_if_1 then (pure (Option.some "apart")) else (pure Option.none)) | (KorePattern.Equals _ _ _ _) => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_size_claim p)); if __k_if_2 then (pure (Option.some "cardinality")) else (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_mentions_any funcs p)); if __k_if_3 then (pure Option.none) else (pure (Option.some "unequal")))) | _ => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_size_claim p)); if __k_if_4 then (pure (Option.some "cardinality")) else (pure Option.none))) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_known_factIn where
  | call_known_fact (funcs : (KayoSet String)) (p : KorePattern)
inductive kayo_known_factOut where
  | ret_known_fact : (Option String) → kayo_known_factOut
abbrev __kayo_req_known_fact {ε : Type} (funcs : (KayoSet String)) (p : KorePattern) : KayoBody kayo_known_factIn kayo_known_factOut ε (Option String) :=
  KayoBody.bind (KayoBody.request (.call_known_fact funcs p)) fun
    | .ret_known_fact v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_known_fact (funcs : (KayoSet String)) (p : KorePattern) : KayoBody kayo_known_factIn kayo_known_factOut Empty (Option String) :=
  (if (__kayo_fn_injective_form p) then (pure (Option.some "injective")) else (do let __k_if_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_sc_0 then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_references p)); pure (__k_cmp_1 == ([] : List String))) else pure false); if __k_if_2 then (pure (Option.some "cardinality")) else (match p with | (KorePattern.Top _) => (pure (Option.some "top")) | (KorePattern.Not _ x) => (KayoBody.lift (__kayo_fn_known_denial funcs x)) | (KorePattern.Implies _ prem x) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_entailed_ceil prem x)); if __k_if_3 then (pure (Option.some "top")) else (match x with | (KorePattern.Top _) => (pure (Option.some "top")) | (KorePattern.Exists _ _ _) => ((__kayo_req_known_fact funcs x)) | (KorePattern.Or _ _) => ((__kayo_req_known_fact funcs x)) | (KorePattern.Not _ _) => ((__kayo_req_known_fact funcs x)) | _ => (pure Option.none))) | (KorePattern.Exists _ (KoreElemVar.ElemVar v s) (KorePattern.Equals _ _ a b)) => (let x := (KorePattern.ElemVar (KoreElemVar.ElemVar v s)); (do let __k_if_5 ← (if (a == x) then pure true else (pure (b == x))); if __k_if_5 then (pure (Option.some "one-value")) else (pure Option.none))) | _ => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_generator_part p)); if __k_if_6 then (pure (Option.some "no-junk")) else (do let __k_if_7 ← (KayoBody.lift (__kayo_fn_size_claim p)); if __k_if_7 then (pure (Option.some "cardinality")) else (pure Option.none))))))
def kayo_known_fact_body : kayo_known_factIn → KayoBody kayo_known_factIn kayo_known_factOut Empty kayo_known_factOut
  | .call_known_fact funcs p => do let v ← __kayo_body_known_fact funcs p; pure (.ret_known_fact v)
def kayo_known_fact_step (r : kayo_known_factIn → Outcome kayo_known_factOut) (s : kayo_known_factIn) := (kayo_known_fact_body s).run r
theorem kayo_known_fact_fuel_mono : FuelMono (runFuel kayo_known_fact_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_known_fact_body)
def __kayo_fn_known_fact_fuel (fuel : Nat) (funcs : (KayoSet String)) (p : KorePattern) : Outcome (Option String) := do
  match ← runFuel kayo_known_fact_step fuel (.call_known_fact funcs p) with
  | .ret_known_fact v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_known_fact := @__kayo_fn_known_fact_fuel
def __kayo_fn_known_fact (funcs : (KayoSet String)) (p : KorePattern) : Outcome (Option String) := __kayo_fn_known_fact_fuel defaultFuel funcs p
end
@[expose] def __kayo_fn_classify (funcs : (KayoSet String)) (resolved : (KayoMap String String)) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_body_shape funcs resolved body attrs)); (match __k_scrut_0 with | (Shape.Unread t) => (if (t == UNREAD_AXIOM) then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_known_fact funcs body)); (match __k_scrut_1 with | (Option.some k) => (pure (Shape.Known k)) | Option.none => (pure (Shape.Unread t)))) else (pure (Shape.Unread t))) | sh => (pure sh))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
@[expose] section
inductive kayo_has_top_bool_eqIn where
  | call_has_top_bool_eq (p : KorePattern)
inductive kayo_has_top_bool_eqOut where
  | ret_has_top_bool_eq : Bool → kayo_has_top_bool_eqOut
abbrev __kayo_req_has_top_bool_eq {ε : Type} (p : KorePattern) : KayoBody kayo_has_top_bool_eqIn kayo_has_top_bool_eqOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_top_bool_eq p)) fun
    | .ret_has_top_bool_eq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_top_bool_eq (p : KorePattern) : KayoBody kayo_has_top_bool_eqIn kayo_has_top_bool_eqOut Empty Bool :=
  (match p with | (KorePattern.Equals _ _ (KorePattern.Top _) (KorePattern.Dv _ _)) => (pure true) | (KorePattern.Equals _ _ (KorePattern.Dv _ _) (KorePattern.Top _)) => (pure true) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_top_bool_eq x)))) __k_fi_1))
def kayo_has_top_bool_eq_body : kayo_has_top_bool_eqIn → KayoBody kayo_has_top_bool_eqIn kayo_has_top_bool_eqOut Empty kayo_has_top_bool_eqOut
  | .call_has_top_bool_eq p => do let v ← __kayo_body_has_top_bool_eq p; pure (.ret_has_top_bool_eq v)
def kayo_has_top_bool_eq_step (r : kayo_has_top_bool_eqIn → Outcome kayo_has_top_bool_eqOut) (s : kayo_has_top_bool_eqIn) := (kayo_has_top_bool_eq_body s).run r
theorem kayo_has_top_bool_eq_fuel_mono : FuelMono (runFuel kayo_has_top_bool_eq_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_top_bool_eq_body)
def __kayo_fn_has_top_bool_eq_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_top_bool_eq_step fuel (.call_has_top_bool_eq p) with
  | .ret_has_top_bool_eq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_top_bool_eq := @__kayo_fn_has_top_bool_eq_fuel
def __kayo_fn_has_top_bool_eq (p : KorePattern) : Outcome Bool := __kayo_fn_has_top_bool_eq_fuel defaultFuel p
end
def __kayo_fn_is_app (p : KorePattern) : Bool :=
  (match p with | (KorePattern.App _) => true | _ => false)
def __kayo_fn_same_junct (x : KorePattern) (y : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (x, y); (match __k_scrut_0 with | ((KorePattern.And s xs), (KorePattern.And t ys)) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (s == t) then (pure ((__kayo_fn_unique_pats xs) == xs)) else pure false); if __k_sc_1 then (pure ((__kayo_fn_unique_pats ys) == ys)) else pure false); if __k_sc_2 then (pure ((UInt64.ofNat (xs).length) == (UInt64.ofNat (ys).length))) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc a => (if acc then (do let __k_fl_6 ← (pure ys); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun b c => (if b then pure true else (KayoBody.lift (__kayo_fn_alpha_eq a c)))) __k_fi_7) else pure false)) __k_fi_5) else pure false) | _ => (KayoBody.lift (__kayo_fn_alpha_eq x y)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unique_juncts (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_if_4 ← (do let __k_fl_2 ← (pure acc); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun b y => (if b then pure true else (KayoBody.lift (__kayo_fn_same_junct x y)))) __k_fi_3); if __k_if_4 then (pure acc) else (pure (acc ++ [x])))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_plainIn where
  | call_plain (p : KorePattern)
  | call_plain_all (ps : (List KorePattern))
inductive kayo_plainOut where
  | ret_plain : KorePattern → kayo_plainOut
  | ret_plain_all : (List KorePattern) → kayo_plainOut
abbrev __kayo_req_plain {ε : Type} (p : KorePattern) : KayoBody kayo_plainIn kayo_plainOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_plain p)) fun
    | .ret_plain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_plain_all {ε : Type} (ps : (List KorePattern)) : KayoBody kayo_plainIn kayo_plainOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_plain_all ps)) fun
    | .ret_plain_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_plain (p : KorePattern) : KayoBody kayo_plainIn kayo_plainOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_1 ← (do let __k_ca_0 ← ((__kayo_req_plain_all ps)); pure (KoreApp.App f ss __k_ca_0)); pure (KorePattern.App __k_ca_1)) | (KorePattern.Not s x) => (do let __k_scrut_2 ← ((__kayo_req_plain x)); (match __k_scrut_2 with | (KorePattern.Bottom _) => (pure (KorePattern.Top s)) | (KorePattern.Top _) => (pure (KorePattern.Bottom s)) | (KorePattern.Not _ y) => (pure y) | y => (pure (KorePattern.Not s y)))) | (KorePattern.And s xs) => (do let __k_lv_6 ← (do let __k_fl_3 ← ((__kayo_req_plain_all xs)); kayoFilterMapGather (β := KorePattern) __k_fl_3 (fun __fold_el_1 => (let y := __fold_el_1; (pure (if (y != (KorePattern.Top s)) then Option.some __fold_el_1 else Option.none))))); (let ys := __k_lv_6; (do let __k_if_9 ← (do let __k_fl_7 ← (pure ys); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc y => (if acc then pure true else (pure (y == (KorePattern.Bottom s))))) __k_fi_8); if __k_if_9 then (pure (KorePattern.Bottom s)) else (do let __k_lv_21 ← (do let __k_fl_10 ← (pure ys); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_3 => (let y := __fold_el_3; (do let __k_keep_20 ← (match y with | (KorePattern.Or _ zs) => (do let __k_nb_19 ← (do let __k_fl_13 ← (pure zs); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun hit z => (if hit then pure true else (do let __k_sc_16 ← (do let __k_nb_15 ← (KayoBody.lift (__kayo_fn_has_top_bool_eq z)); pure (!__k_nb_15)); if __k_sc_16 then (do let __k_fl_17 ← (pure ys); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun ok w => (if ok then pure true else (if (w != y) then (KayoBody.lift (__kayo_fn_alpha_eq z w)) else pure false))) __k_fi_18) else pure false))) __k_fi_14); pure (!__k_nb_19)) | _ => (pure true)); pure (if __k_keep_20 then Option.some __fold_el_3 else Option.none))))); (let kept := __k_lv_21; (match kept with | [] => (pure (KorePattern.Top s)) | [y] => (pure y) | _ => (pure (KorePattern.And s kept)))))))) | (KorePattern.Or s xs) => (do let __k_lv_26 ← (do let __k_arg_25 ← (do let __k_fl_22 ← ((__kayo_req_plain_all xs)); kayoFilterMapGather (β := KorePattern) __k_fl_22 (fun __fold_el_5 => (let y := __fold_el_5; (pure (if (y != (KorePattern.Bottom s)) then Option.some __fold_el_5 else Option.none))))); KayoBody.lift (__kayo_fn_unique_juncts __k_arg_25)); (let ys := __k_lv_26; (do let __k_if_29 ← (do let __k_fl_27 ← (pure ys); let __k_fi_28 ← (pure false); __k_fl_27.foldlM (fun acc y => (if acc then pure true else (pure (y == (KorePattern.Top s))))) __k_fi_28); if __k_if_29 then (pure (KorePattern.Top s)) else (match ys with | [] => (pure (KorePattern.Bottom s)) | [y] => (pure y) | _ => (pure (KorePattern.Or s ys)))))) | (KorePattern.Implies s x y) => (do let __k_scrut_32 ← (do let __k_t1_30 ← ((__kayo_req_plain x)); let __k_t2_31 ← ((__kayo_req_plain y)); pure (__k_t1_30, __k_t2_31)); (match __k_scrut_32 with | ((KorePattern.Bottom _), _) => (pure (KorePattern.Top s)) | (_, (KorePattern.Top _)) => (pure (KorePattern.Top s)) | ((KorePattern.Top _), z) => (pure z) | (w, z) => (pure (KorePattern.Implies s w z)))) | (KorePattern.Iff s x y) => (do let __k_scrut_35 ← (do let __k_t1_33 ← ((__kayo_req_plain x)); let __k_t2_34 ← ((__kayo_req_plain y)); pure (__k_t1_33, __k_t2_34)); (match __k_scrut_35 with | ((KorePattern.Top _), z) => (pure z) | (w, (KorePattern.Top _)) => (pure w) | (w, z) => (do let __k_if_36 ← (KayoBody.lift (__kayo_fn_alpha_eq w z)); if __k_if_36 then (pure (KorePattern.Top s)) else (pure (KorePattern.Iff s w z))))) | (KorePattern.Exists s (KoreElemVar.ElemVar n t) x) => (do let __k_lv_37 ← ((__kayo_req_plain x)); (let y := __k_lv_37; (do let __k_if_39 ← (do let __k_arg_38 ← (KayoBody.lift (__kayo_fn_var_key n t)); KayoBody.lift (__kayo_fn_free_in __k_arg_38 y)); if __k_if_39 then (pure (KorePattern.Exists s (KoreElemVar.ElemVar n t) y)) else (pure y)))) | (KorePattern.Forall s (KoreElemVar.ElemVar n t) x) => (do let __k_lv_40 ← ((__kayo_req_plain x)); (let y := __k_lv_40; (do let __k_if_42 ← (do let __k_arg_41 ← (KayoBody.lift (__kayo_fn_var_key n t)); KayoBody.lift (__kayo_fn_free_in __k_arg_41 y)); if __k_if_42 then (pure (KorePattern.Forall s (KoreElemVar.ElemVar n t) y)) else (pure y)))) | (KorePattern.Ceil a r x) => (do let __k_scrut_43 ← ((__kayo_req_plain x)); (match __k_scrut_43 with | (KorePattern.Top _) => (pure (KorePattern.Top r)) | (KorePattern.Bottom _) => (pure (KorePattern.Bottom r)) | (KorePattern.ElemVar _) => (pure (KorePattern.Top r)) | y => (pure (KorePattern.Ceil a r y)))) | (KorePattern.Floor a r x) => (do let __k_scrut_44 ← ((__kayo_req_plain x)); (match __k_scrut_44 with | (KorePattern.Top _) => (pure (KorePattern.Top r)) | (KorePattern.Bottom _) => (pure (KorePattern.Bottom r)) | y => (pure (KorePattern.Floor a r y)))) | (KorePattern.Equals a r x y) => (do let __k_if_47 ← (do let __k_sc_46 ← (do let __k_arg_45 ← ((__kayo_req_plain x)); pure (__kayo_fn_is_app __k_arg_45)); if __k_sc_46 then (pure (!(__kayo_fn_is_app x))) else pure false); if __k_if_47 then (do let __k_ca_48 ← ((__kayo_req_plain y)); pure (KorePattern.Equals a r x __k_ca_48)) else (do let __k_ca_49 ← ((__kayo_req_plain x)); let __k_ca_50 ← ((__kayo_req_plain y)); pure (KorePattern.Equals a r __k_ca_49 __k_ca_50))) | (KorePattern.In a r x y) => (do let __k_ca_51 ← ((__kayo_req_plain x)); let __k_ca_52 ← ((__kayo_req_plain y)); pure (KorePattern.In a r __k_ca_51 __k_ca_52)) | (KorePattern.Next s x) => (do let __k_ca_53 ← ((__kayo_req_plain x)); pure (KorePattern.Next s __k_ca_53)) | (KorePattern.Rewrites s l r) => (do let __k_ca_54 ← ((__kayo_req_plain l)); let __k_ca_56 ← (match r with | (KorePattern.And _ _) => ((__kayo_req_plain r)) | _ => (do let __k_scrut_55 ← ((__kayo_req_plain r)); (match __k_scrut_55 with | (KorePattern.And t ys) => (pure (KorePattern.And t [(KorePattern.Top t), (KorePattern.And t ys)])) | y => (pure y)))); pure (KorePattern.Rewrites s __k_ca_54 __k_ca_56)) | _ => (pure p))
def __kayo_body_plain_all (ps : (List KorePattern)) : KayoBody kayo_plainIn kayo_plainOut Empty (List KorePattern) :=
  (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_plain x)); pure (Option.some __k_item_3)))))
def kayo_plain_body : kayo_plainIn → KayoBody kayo_plainIn kayo_plainOut Empty kayo_plainOut
  | .call_plain p => do let v ← __kayo_body_plain p; pure (.ret_plain v)
  | .call_plain_all ps => do let v ← __kayo_body_plain_all ps; pure (.ret_plain_all v)
def kayo_plain_step (r : kayo_plainIn → Outcome kayo_plainOut) (s : kayo_plainIn) := (kayo_plain_body s).run r
theorem kayo_plain_fuel_mono : FuelMono (runFuel kayo_plain_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_plain_body)
theorem kayo_plain_step_eq (__r : kayo_plainIn → Outcome kayo_plainOut) (p : KorePattern) :
    kayo_plain_step __r (.call_plain p) =
      KayoProg.run (do let v ← __kayo_body_plain p; pure (.ret_plain v)) __r := rfl
abbrev kayo_plain_allIn := kayo_plainIn
abbrev kayo_plain_allOut := kayo_plainOut
abbrev kayo_plain_all_step := kayo_plain_step
theorem kayo_plain_all_fuel_mono : FuelMono (runFuel kayo_plain_all_step) := kayo_plain_fuel_mono
theorem kayo_plain_all_step_eq (__r : kayo_plainIn → Outcome kayo_plainOut) (ps : (List KorePattern)) :
    kayo_plain_all_step __r (.call_plain_all ps) =
      KayoProg.run (do let v ← __kayo_body_plain_all ps; pure (.ret_plain_all v)) __r := rfl
def __kayo_fn_plain_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_plain_step fuel (.call_plain p) with
  | .ret_plain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_plain := @__kayo_fn_plain_fuel
def __kayo_fn_plain (p : KorePattern) : Outcome KorePattern := __kayo_fn_plain_fuel defaultFuel p
def __kayo_fn_plain_all_fuel (fuel : Nat) (ps : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_plain_step fuel (.call_plain_all ps) with
  | .ret_plain_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_plain_all := @__kayo_fn_plain_all_fuel
def __kayo_fn_plain_all (ps : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_plain_all_fuel defaultFuel ps
end
@[expose] def __kayo_fn_subset (xs : (List String)) (ys : (List String)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (do let __k_fl_2 ← (pure ys); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun b y => (if b then pure true else (pure (y == x)))) __k_fi_3) else pure false)) __k_fi_1) : Id Bool)
def __kayo_fn_cast_names (ss : (List KoreSentence)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := String) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (__kayo_fn_has_attr attrs "sortInjection") then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none))))) : Id (List String))
def __kayo_fn_eq_hook_key (hooks : (KayoMap String String)) (f : String) : Bool :=
  Id.run ((let __k_scrut_0 := (KayoMap.get hooks f); (match __k_scrut_0 with | (Option.some k) => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (k == "INT.eq") then pure true else (pure (k == "BOOL.eq"))); if __k_sc_1 then pure true else (pure (k == "STRING.eq"))); if __k_sc_2 then pure true else (pure (k == "KEQUAL.eq"))) | Option.none => (pure false))) : Id Bool)
def __kayo_fn_forced_witness_bind (hooks : (KayoMap String String)) (v : KoreElemVar) (key : String) (c : KorePattern) : Outcome (Option KorePattern) :=
  ((let ev := (KorePattern.ElemVar v); (match c with | (KorePattern.Equals _ _ a b) => (do let __k_if_2 ← (if (a == ev) then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_free_in key b)); pure (!__k_nb_1)) else pure false); if __k_if_2 then (pure (Option.some b)) else (do let __k_if_4 ← (if (b == ev) then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_free_in key a)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (pure (Option.some a)) else (if (__kayo_fn_is_true_dv b) then (match a with | (KorePattern.App (KoreApp.App f _ (x :: [y]))) => (do let __k_if_7 ← (do let __k_sc_5 ← (if (__kayo_fn_eq_hook_key hooks f) then (pure (x == ev)) else pure false); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_free_in key y)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure (Option.some y)) else (do let __k_if_10 ← (do let __k_sc_8 ← (if (__kayo_fn_eq_hook_key hooks f) then (pure (y == ev)) else pure false); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_free_in key x)); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure (Option.some x)) else (pure Option.none))) | _ => (pure Option.none)) else (if (__kayo_fn_is_true_dv a) then (match b with | (KorePattern.App (KoreApp.App f _ (x :: [y]))) => (do let __k_if_13 ← (do let __k_sc_11 ← (if (__kayo_fn_eq_hook_key hooks f) then (pure (x == ev)) else pure false); if __k_sc_11 then (do let __k_nb_12 ← (KayoBody.lift (__kayo_fn_free_in key y)); pure (!__k_nb_12)) else pure false); if __k_if_13 then (pure (Option.some y)) else (do let __k_if_16 ← (do let __k_sc_14 ← (if (__kayo_fn_eq_hook_key hooks f) then (pure (y == ev)) else pure false); if __k_sc_14 then (do let __k_nb_15 ← (KayoBody.lift (__kayo_fn_free_in key x)); pure (!__k_nb_15)) else pure false); if __k_if_16 then (pure (Option.some x)) else (pure Option.none))) | _ => (pure Option.none)) else (pure Option.none))))) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_forced_exists_rhs (hooks : (KayoMap String String)) (r : KorePattern) : Outcome KorePattern :=
  ((match r with | (KorePattern.Exists s (KoreElemVar.ElemVar n t) body) => (let v := (KoreElemVar.ElemVar n t); (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_var_key n t)); (let key := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_flatten_and body)); (let parts := __k_lv_2; (do let __k_lv_6 ← (do let __k_fl_3 ← (pure parts); let __k_fi_4 ← (pure Option.none); __k_fl_3.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_forced_witness_bind hooks v key c)); (match __k_scrut_5 with | (Option.some e) => (pure (Option.some (c, e))) | Option.none => (pure Option.none))))) __k_fi_4); (let found := __k_lv_6; (match found with | (Option.some (eqc, e)) => (do let __k_lv_10 ← (do let __k_fl_7 ← (pure parts); kayoFilterMapGather (β := KorePattern) __k_fl_7 (fun __fold_el_1 => (let c := __fold_el_1; (pure (if (c != eqc) then Option.some __fold_el_1 else Option.none))))); (let rest := __k_lv_10; (let sub := (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) key e); (do let __k_arg_17 ← (do let __k_l_16 ← (do let __k_fl_12 ← (pure rest); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_3 => (let c := __fold_el_3; (do let __k_item_15 ← (KayoBody.lift (__kayo_fn_replace_vars sub c)); pure (Option.some __k_item_15))))); pure (__k_l_16 ++ [(KorePattern.Ceil t s e)])); KayoLift.kLift (__kayo_fn_joined_m6theory s __k_arg_17))))) | Option.none => (pure r))))))))) | _ => (pure r)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_insert_eqn (e : Eqn) (es : (List Eqn)) : (List Eqn) :=
  Id.run ((let n := (__kayo_fn_prio_value (__kayo_fn_eqn_prio e)); (do let __k_lv_10 ← (do let __k_fl_1 ← (pure es); let __k_fi_2 ← (pure (([] : List Eqn), (([] : List Eqn), false))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let b := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let a := __k_p1_8; (let done := __k_p2_9; (let x := __fold_elem; (do let __k_if_5 ← (if done then pure true else (pure (decide ((__kayo_fn_prio_value (__kayo_fn_eqn_prio x)) > n)))); if __k_if_5 then (pure (b, ((a ++ [x]), true))) else (pure ((b ++ [x]), (a, false)))))))))))) __k_fi_2); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let before := __k_p1_11; (let __k_p1_13 := (__k_p2_12).1; let __k_p2_14 := (__k_p2_12).2; (let after := __k_p1_13; (let placed := __k_p2_14; (if placed then (pure ((before ++ [e]) ++ after)) else (pure (before ++ [e])))))))))) : Id (List Eqn))
def __kayo_checked_insert_eqn (e : Eqn) (es : (List Eqn)) : KayoRes (List Eqn) :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_eqn_prio e))); (let n := __k_lv_0; (do let __k_lv_11 ← (do let __k_fl_1 ← (pure es); let __k_fi_2 ← (pure (([] : List Eqn), (([] : List Eqn), false))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let b := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let a := __k_p1_9; (let done := __k_p2_10; (let x := __fold_elem; (do let __k_if_6 ← (if done then pure true else (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_eqn_prio x))); pure (decide (__k_cmp_5 > n)))); if __k_if_6 then (pure (b, ((a ++ [x]), true))) else (pure ((b ++ [x]), (a, false)))))))))))) __k_fi_2); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let before := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let after := __k_p1_14; (let placed := __k_p2_15; (if placed then (pure ((before ++ [e]) ++ after)) else (pure (before ++ [e])))))))))))
def __kayo_fn_insert_rule (r : Rule) (rs : (List Rule)) : (List Rule) :=
  Id.run ((let n := (__kayo_fn_prio_value (__kayo_fn_rule_prio r)); (do let __k_lv_10 ← (do let __k_fl_1 ← (pure rs); let __k_fi_2 ← (pure (([] : List Rule), (([] : List Rule), false))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let b := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let a := __k_p1_8; (let done := __k_p2_9; (let x := __fold_elem; (do let __k_if_5 ← (if done then pure true else (pure (decide ((__kayo_fn_prio_value (__kayo_fn_rule_prio x)) > n)))); if __k_if_5 then (pure (b, ((a ++ [x]), true))) else (pure ((b ++ [x]), (a, false)))))))))))) __k_fi_2); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let before := __k_p1_11; (let __k_p1_13 := (__k_p2_12).1; let __k_p2_14 := (__k_p2_12).2; (let after := __k_p1_13; (let placed := __k_p2_14; (if placed then (pure ((before ++ [r]) ++ after)) else (pure (before ++ [r])))))))))) : Id (List Rule))
def __kayo_checked_insert_rule (r : Rule) (rs : (List Rule)) : KayoRes (List Rule) :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_rule_prio r))); (let n := __k_lv_0; (do let __k_lv_11 ← (do let __k_fl_1 ← (pure rs); let __k_fi_2 ← (pure (([] : List Rule), (([] : List Rule), false))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_3 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_3).1; let __k_p2_8 := (__k_lv_3).2; (let b := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let a := __k_p1_9; (let done := __k_p2_10; (let x := __fold_elem; (do let __k_if_6 ← (if done then pure true else (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_rule_prio x))); pure (decide (__k_cmp_5 > n)))); if __k_if_6 then (pure (b, ((a ++ [x]), true))) else (pure ((b ++ [x]), (a, false)))))))))))) __k_fi_2); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let before := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let after := __k_p1_14; (let placed := __k_p2_15; (if placed then (pure ((before ++ [r]) ++ after)) else (pure (before ++ [r])))))))))))
def __kayo_fn_instance_rules (resolved : (KayoMap String String)) (funcs : (KayoSet String)) (bodies : (List KorePattern)) (attrs : (List KoreApp)) (rules : (List Rule)) : Outcome (Option (List Rule)) :=
  ((do let __k_fl_0 ← (pure bodies); let __k_fi_1 ← (pure (Option.some rules)); __k_fl_0.foldlM (fun acc b => (match acc with | Option.none => (pure acc) | (Option.some done) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_classify funcs resolved b attrs)); (match __k_scrut_2 with | (Shape.RuleShape r) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_insert_rule r done)); pure (Option.some __k_arg_3)) | _ => (pure Option.none))))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List Rule))).run (fun _ => .timeout)
def __kayo_fn_faces_left (l : KorePattern) (r : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (l, r); (match __k_scrut_0 with | ((KorePattern.Dv _ _), (KorePattern.App _)) => (pure true) | ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), (KorePattern.App _)) => (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_free_in __k_arg_1 r)) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_oriented (p : KorePattern) (attrs : (List KoreApp)) : Outcome KorePattern :=
  ((if (__kayo_fn_overload_attr attrs) then (pure p) else (match p with | (KorePattern.Equals a t l r) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_faces_left l r)); if __k_if_0 then (pure (KorePattern.Equals a t r l)) else (pure p)) | (KorePattern.Implies s req (KorePattern.Equals a t l r)) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_faces_left l r)); if __k_if_1 then (pure (KorePattern.Implies s req (KorePattern.Equals a t r l))) else (pure p)) | _ => (pure p))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_has_set (vs : (List KoreSetVar)) (v : KoreSetVar) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc w => (if acc then pure true else (pure (w == v)))) __k_fi_1) : Id Bool)
def __kayo_fn_start_sort (rd : Reader) : Outcome (Option KoreSort) :=
  ((let __k_scrut_0 := (rd).start; (match __k_scrut_0 with | (KorePattern.Dv s _) => (pure (Option.some s)) | _ => (KayoBody.lift (__kayo_fn_result_in ((rd).sig).symbols (rd).start)))) : KayoBody Unit Unit Empty (Option KoreSort)).run (fun _ => .timeout)
def __kayo_fn_open_sets (rd : Reader) (p : KorePattern) : Outcome (Option Shape) :=
  ((match p with | (KorePattern.Rewrites s l r) => (do let __k_if_1 ← (if (KayoMap.contains (rd).resolved FREE_SET) then pure true else (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_set_names p ([] : List KoreSetVar))); pure (__k_cmp_0 == ([] : List KoreSetVar)))); if __k_if_1 then (pure Option.none) else (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_start_sort rd)); pure (__k_cmp_2 != (Option.some s))); if __k_if_3 then (pure (Option.some (Shape.Known "step-elsewhere"))) else (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_set_names r ([] : List KoreSetVar))); (let shared := __k_lv_4; (do let __k_arg_9 ← (do let __k_ca_8 ← (do let __k_if_7 ← (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_set_names l ([] : List KoreSetVar))); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc v => (if acc then pure true else (pure (__kayo_fn_has_set shared v)))) __k_fi_6); if __k_if_7 then (pure (KayoConcat.kConcat "reading:" FREE_SET)) else (pure T411)); pure (Shape.Unread __k_ca_8)); pure (Option.some __k_arg_9)))))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Shape)).run (fun _ => .timeout)
@[expose] section
inductive kayo_distinct_elemsIn where
  | call_distinct_elems (ps : (List KorePattern)) (seen : (List KorePattern))
inductive kayo_distinct_elemsOut where
  | ret_distinct_elems : Bool → kayo_distinct_elemsOut
abbrev __kayo_req_distinct_elems {ε : Type} (ps : (List KorePattern)) (seen : (List KorePattern)) : KayoBody kayo_distinct_elemsIn kayo_distinct_elemsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_distinct_elems ps seen)) fun
    | .ret_distinct_elems v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_distinct_elems (ps : (List KorePattern)) (seen : (List KorePattern)) : KayoBody kayo_distinct_elemsIn kayo_distinct_elemsOut Empty Bool :=
  (match ps with | [] => (pure true) | ((KorePattern.ElemVar v) :: rest) => (do let __k_sc_3 ← (do let __k_nb_2 ← (do let __k_fl_0 ← (pure seen); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == (KorePattern.ElemVar v))))) __k_fi_1); pure (!__k_nb_2)); if __k_sc_3 then ((__kayo_req_distinct_elems rest (seen ++ [(KorePattern.ElemVar v)]))) else pure false) | _ => (pure false))
def kayo_distinct_elems_body : kayo_distinct_elemsIn → KayoBody kayo_distinct_elemsIn kayo_distinct_elemsOut Empty kayo_distinct_elemsOut
  | .call_distinct_elems ps seen => do let v ← __kayo_body_distinct_elems ps seen; pure (.ret_distinct_elems v)
def kayo_distinct_elems_step (r : kayo_distinct_elemsIn → Outcome kayo_distinct_elemsOut) (s : kayo_distinct_elemsIn) := (kayo_distinct_elems_body s).run r
theorem kayo_distinct_elems_fuel_mono : FuelMono (runFuel kayo_distinct_elems_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_distinct_elems_body)
def __kayo_fn_distinct_elems_fuel (fuel : Nat) (ps : (List KorePattern)) (seen : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_distinct_elems_step fuel (.call_distinct_elems ps seen) with
  | .ret_distinct_elems v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_distinct_elems := @__kayo_fn_distinct_elems_fuel
def __kayo_fn_distinct_elems (ps : (List KorePattern)) (seen : (List KorePattern)) : Outcome Bool := __kayo_fn_distinct_elems_fuel defaultFuel ps seen
end
def __kayo_fn_empty_image (body : KorePattern) : Outcome (Option (String × (KoreSort × KorePattern))) :=
  ((match body with | (KorePattern.Not s x) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_flatten_and x)); (match __k_scrut_0 with | [(KorePattern.App (KoreApp.App f fs ps))] => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_distinct_elems ps ([] : List KorePattern))); if __k_if_1 then (pure (Option.some (f, (s, (KorePattern.App (KoreApp.App f fs ps)))))) else (pure Option.none)) | _ => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (String × (KoreSort × KorePattern)))).run (fun _ => .timeout)
@[expose] section
inductive kayo_same_spellingIn where
  | call_same_spelling (a : KorePattern) (b : KorePattern)
  | call_same_spellings (xs : (List KorePattern)) (ys : (List KorePattern))
inductive kayo_same_spellingOut where
  | ret_same_spelling : Bool → kayo_same_spellingOut
  | ret_same_spellings : Bool → kayo_same_spellingOut
abbrev __kayo_req_same_spelling {ε : Type} (a : KorePattern) (b : KorePattern) : KayoBody kayo_same_spellingIn kayo_same_spellingOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_same_spelling a b)) fun
    | .ret_same_spelling v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_same_spellings {ε : Type} (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_same_spellingIn kayo_same_spellingOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_same_spellings xs ys)) fun
    | .ret_same_spellings v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_same_spelling (a : KorePattern) (b : KorePattern) : KayoBody kayo_same_spellingIn kayo_same_spellingOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (if (s == t) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_lit_codes y)); pure (__k_cmp_1 == __k_cmp_2)) else pure false) | ((KorePattern.App (KoreApp.App f fs xs)), (KorePattern.App (KoreApp.App g gs ys))) => (do let __k_sc_3 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_3 then ((__kayo_req_same_spellings xs ys)) else pure false) | _ => (pure (a == b))))
def __kayo_body_same_spellings (xs : (List KorePattern)) (ys : (List KorePattern)) : KayoBody kayo_same_spellingIn kayo_same_spellingOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ([], []) => (pure true) | ((x :: xr), (y :: yr)) => (do let __k_sc_1 ← ((__kayo_req_same_spelling x y)); if __k_sc_1 then ((__kayo_req_same_spellings xr yr)) else pure false) | _ => (pure false)))
def kayo_same_spelling_body : kayo_same_spellingIn → KayoBody kayo_same_spellingIn kayo_same_spellingOut Empty kayo_same_spellingOut
  | .call_same_spelling a b => do let v ← __kayo_body_same_spelling a b; pure (.ret_same_spelling v)
  | .call_same_spellings xs ys => do let v ← __kayo_body_same_spellings xs ys; pure (.ret_same_spellings v)
def kayo_same_spelling_step (r : kayo_same_spellingIn → Outcome kayo_same_spellingOut) (s : kayo_same_spellingIn) := (kayo_same_spelling_body s).run r
theorem kayo_same_spelling_fuel_mono : FuelMono (runFuel kayo_same_spelling_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_same_spelling_body)
theorem kayo_same_spelling_step_eq (__r : kayo_same_spellingIn → Outcome kayo_same_spellingOut) (a : KorePattern) (b : KorePattern) :
    kayo_same_spelling_step __r (.call_same_spelling a b) =
      KayoProg.run (do let v ← __kayo_body_same_spelling a b; pure (.ret_same_spelling v)) __r := rfl
abbrev kayo_same_spellingsIn := kayo_same_spellingIn
abbrev kayo_same_spellingsOut := kayo_same_spellingOut
abbrev kayo_same_spellings_step := kayo_same_spelling_step
theorem kayo_same_spellings_fuel_mono : FuelMono (runFuel kayo_same_spellings_step) := kayo_same_spelling_fuel_mono
theorem kayo_same_spellings_step_eq (__r : kayo_same_spellingIn → Outcome kayo_same_spellingOut) (xs : (List KorePattern)) (ys : (List KorePattern)) :
    kayo_same_spellings_step __r (.call_same_spellings xs ys) =
      KayoProg.run (do let v ← __kayo_body_same_spellings xs ys; pure (.ret_same_spellings v)) __r := rfl
def __kayo_fn_same_spelling_fuel (fuel : Nat) (a : KorePattern) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_same_spelling_step fuel (.call_same_spelling a b) with
  | .ret_same_spelling v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_same_spelling := @__kayo_fn_same_spelling_fuel
def __kayo_fn_same_spelling (a : KorePattern) (b : KorePattern) : Outcome Bool := __kayo_fn_same_spelling_fuel defaultFuel a b
def __kayo_fn_same_spellings_fuel (fuel : Nat) (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_same_spelling_step fuel (.call_same_spellings xs ys) with
  | .ret_same_spellings v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_same_spellings := @__kayo_fn_same_spellings_fuel
def __kayo_fn_same_spellings (xs : (List KorePattern)) (ys : (List KorePattern)) : Outcome Bool := __kayo_fn_same_spellings_fuel defaultFuel xs ys
end
def __kayo_fn_unused_head (rd : Reader) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.App (KoreApp.App f ss _)) => (do let __k_nb_2 ← (do let __k_fl_0 ← (pure (rd).live); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_applies f ss x)))) __k_fi_1); pure (!__k_nb_2)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_elsewhere (rd : Reader) (body : KorePattern) : Outcome Bool :=
  ((match body with | (KorePattern.Not _ x) => (KayoBody.lift (__kayo_fn_unused_head rd x)) | (KorePattern.In _ _ _ x) => (KayoBody.lift (__kayo_fn_unused_head rd x)) | (KorePattern.Equals _ _ (KorePattern.Ceil _ _ x) _) => (KayoBody.lift (__kayo_fn_unused_head rd x)) | (KorePattern.Implies _ x (KorePattern.Next _ y)) => (do let __k_fl_0 ← (pure (rd).steps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let l := __k_p1_5; (let r := __k_p2_6; (if acc then pure true else (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_same_spelling l x)); if __k_sc_4 then (KayoBody.lift (__kayo_fn_same_spelling r y)) else pure false)))))))) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_beside_start (rd : Reader) (env : (KayoMap String KorePattern)) (p : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_replace_vars env p)); (let q := __k_lv_0; (do let __k_sc_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars q)); pure (!__k_nb_1)); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_occurs q (rd).start)); pure (!__k_nb_3)) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_names_literal (rd : Reader) (l : KorePattern) (r : KorePattern) : Outcome Bool :=
  ((match r with | (KorePattern.Dv _ _) => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_unused_head rd l)); pure (!__k_nb_0)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_point_env (cs : (List KorePattern)) : Outcome (KayoMap String KorePattern) :=
  ((do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KorePattern)); __k_fl_0.foldlM (fun m c => (do let __k_lv_2 ← (match c with | (KorePattern.Equals _ _ a b) => (pure (Option.some (a, b))) | (KorePattern.In _ _ a b) => (pure (Option.some (a, b))) | _ => (pure Option.none)); (let sides := __k_lv_2; (match sides with | (Option.some ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), b)) => (do let __k_k_3 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert m __k_k_3 b)) | (Option.some (a, (KorePattern.ElemVar (KoreElemVar.ElemVar n s)))) => (do let __k_k_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert m __k_k_4 a)) | _ => (pure m))))) __k_fi_1) : KayoBody Unit Unit Empty (KayoMap String KorePattern)).run (fun _ => .timeout)
def __kayo_fn_held_back (rd : Reader) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_lv_2 ← (match body with | (KorePattern.Equals _ _ l r) => (pure (Option.some (([] : List KorePattern), (l, r)))) | (KorePattern.Implies _ req (KorePattern.Equals _ _ l r)) => (do let __k_arg_1 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_flatten_and req)); pure (__k_t1_0, (l, r))); pure (Option.some __k_arg_1)) | _ => (pure Option.none)); (let sides := __k_lv_2; (match sides with | (Option.some (req, (l, r))) => (match l with | (KorePattern.App (KoreApp.App f _ _)) => (if (KayoSet.contains (rd).funcs f) then (pure (KayoMap.contains (rd).hooks f)) else (do let __k_sc_7 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (if (!(__kayo_fn_has_attr attrs "anywhere")) then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_names_literal rd l r)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then (pure (!(__kayo_fn_reversed_equality (rd).funcs l r))) else pure false); if __k_sc_5 then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_point_env req)); KayoBody.lift (__kayo_fn_beside_start rd __k_arg_6 l)) else pure false); if __k_sc_7 then (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_point_env req)); KayoBody.lift (__kayo_fn_beside_start rd __k_arg_8 r)) else pure false)) | _ => (pure false)) | Option.none => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_hook_to_fn_eqn (rd : Reader) (body : KorePattern) (attrs : (List KoreApp)) : Outcome (Option Shape) :=
  ((match body with | (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App h [] xs)) (KorePattern.App (KoreApp.App g [] ys))) => (do let __k_if_9 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (ys != ([] : List KorePattern)) then (pure (KayoMap.contains (rd).hooks h)) else pure false); if __k_sc_0 then (pure (KayoSet.contains (rd).funcs g)) else pure false); if __k_sc_1 then (pure (!(KayoMap.contains (rd).hooks g))) else pure false); if __k_sc_2 then (pure (!(KayoSet.contains (rd).imp_eqns g))) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "priority"))) else pure false); if __k_sc_4 then (pure (!(__kayo_fn_has_attr attrs "owise"))) else pure false); if __k_sc_5 then (pure (__kayo_fn_distinct_vars ys)) else pure false); if __k_sc_6 then (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_var_names (KorePattern.App (KoreApp.App h ([] : List KoreSort) xs)) ([] : List String))); let __k_arg_8 ← (KayoBody.lift (__kayo_fn_var_names (KorePattern.App (KoreApp.App g ([] : List KoreSort) ys)) ([] : List String))); pure (__kayo_fn_subset __k_arg_7 __k_arg_8)) else pure false); if __k_if_9 then (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_priority_of (rd).resolved "equation-owise-beside-priority" T425 attrs)); (let prio := __k_lv_10; (pure (Option.some (Shape.EqnShape g (Eqn.Eqn prio (KorePattern.App (KoreApp.App g ([] : List KoreSort) ys)) ([] : List KorePattern) (KorePattern.App (KoreApp.App h ([] : List KoreSort) xs)) ([] : List KorePattern))))))) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Shape)).run (fun _ => .timeout)
@[expose] section
inductive kayo_ctor_onlyIn where
  | call_ctor_only (ctors : (KayoSet String)) (p : KorePattern) (v : Bool)
inductive kayo_ctor_onlyOut where
  | ret_ctor_only : Bool → kayo_ctor_onlyOut
abbrev __kayo_req_ctor_only {ε : Type} (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) : KayoBody kayo_ctor_onlyIn kayo_ctor_onlyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ctor_only ctors p v)) fun
    | .ret_ctor_only v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctor_only (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) : KayoBody kayo_ctor_onlyIn kayo_ctor_onlyOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure v) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoSet.contains ctors f) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_ctor_only ctors x v)) else pure false)) __k_fi_1) else pure false) | _ => (pure false))
def kayo_ctor_only_body : kayo_ctor_onlyIn → KayoBody kayo_ctor_onlyIn kayo_ctor_onlyOut Empty kayo_ctor_onlyOut
  | .call_ctor_only ctors p v => do let v ← __kayo_body_ctor_only ctors p v; pure (.ret_ctor_only v)
def kayo_ctor_only_step (r : kayo_ctor_onlyIn → Outcome kayo_ctor_onlyOut) (s : kayo_ctor_onlyIn) := (kayo_ctor_only_body s).run r
theorem kayo_ctor_only_fuel_mono : FuelMono (runFuel kayo_ctor_only_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctor_only_body)
def __kayo_fn_ctor_only_fuel (fuel : Nat) (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) : Outcome Bool := do
  match ← runFuel kayo_ctor_only_step fuel (.call_ctor_only ctors p v) with
  | .ret_ctor_only v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctor_only := @__kayo_fn_ctor_only_fuel
def __kayo_fn_ctor_only (ctors : (KayoSet String)) (p : KorePattern) (v : Bool) : Outcome Bool := __kayo_fn_ctor_only_fuel defaultFuel ctors p v
end
def __kayo_fn_ctor_prio (ctors : (KayoSet String)) (prio : Prio) (rhs : KorePattern) (attrs : (List KoreApp)) : Outcome Prio :=
  ((do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (prio == (Prio.Known (50 : Int))) then (pure (!(__kayo_fn_has_attr attrs "priority"))) else pure false); if __k_sc_0 then (pure (!(__kayo_fn_has_attr attrs "owise"))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_ctor_only ctors rhs true)) else pure false); if __k_if_2 then (pure (Prio.Known (40 : Int))) else (pure prio)) : KayoBody Unit Unit Empty Prio).run (fun _ => .timeout)
def __kayo_fn_nears (f : String) (r : KorePattern) : Bool :=
  Id.run ((match r with | (KorePattern.App (KoreApp.App g _ ps)) => (if (g == f) then pure true else (pure (ps == ([] : List KorePattern)))) | _ => (pure false)) : Id Bool)
def __kayo_fn_pointed (funcs : (KayoSet String)) (v : KoreElemVar) (cs : (List KorePattern)) : Outcome Bool :=
  ((match cs with | [(KorePattern.Equals _ _ x y)] => (do let __k_sc_2 ← (do let __k_sc_0 ← (if (x == (KorePattern.ElemVar v)) then (KayoBody.lift (__kayo_fn_ctor_term funcs y)) else pure false); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_vars y)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then pure true else (do let __k_sc_3 ← (if (y == (KorePattern.ElemVar v)) then (KayoBody.lift (__kayo_fn_ctor_term funcs x)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_has_vars x)); pure (!__k_nb_4)) else pure false)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_point_side (funcs : (KayoSet String)) (l : KorePattern) (r : KorePattern) (cs : (List KorePattern)) : Outcome (Option String) :=
  ((match l with | (KorePattern.App (KoreApp.App f _ [(KorePattern.ElemVar v)])) => (do let __k_if_4 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (f != "inj") then (pure (__kayo_fn_nears f r)) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_pointed funcs v cs)) else pure false); if __k_sc_1 then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_var_names r ([] : List String))); let __k_arg_3 ← (KayoBody.lift (__kayo_fn_var_names l ([] : List String))); pure (__kayo_fn_subset __k_arg_2 __k_arg_3)) else pure false); if __k_if_4 then (pure (Option.some f)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
def __kayo_fn_rep_by (ca : Bool) (cb : Bool) (m : Int) (n : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (!ca) then (pure cb) else pure false); if __k_if_0 then (pure REP_WRITTEN) else (do let __k_if_1 ← (if ca then (pure (!cb)) else pure false); if __k_if_1 then (pure REP_MIRROR) else (if (decide (n < m)) then (pure REP_WRITTEN) else (if (decide (m < n)) then (pure REP_MIRROR) else (pure REP_NONE))))) : Id Int)
@[expose] def __kayo_fn_rep_side (ctors : (KayoSet String)) (a : KorePattern) (b : KorePattern) : Outcome Int :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_var_names a ([] : List String))); (let va := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_var_names b ([] : List String))); (let vb := __k_lv_1; (let b_in_a := (__kayo_fn_subset vb va); (let a_in_b := (__kayo_fn_subset va vb); (do let __k_if_4 ← (if b_in_a then (pure a_in_b) else pure false); if __k_if_4 then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_ctor_only ctors a true)); let __k_arg_6 ← (KayoBody.lift (__kayo_fn_ctor_only ctors b true)); let __k_arg_7 ← (KayoBody.lift (__kayo_fn_pat_nodes a)); let __k_arg_8 ← (KayoBody.lift (__kayo_fn_pat_nodes b)); pure (__kayo_fn_rep_by __k_arg_5 __k_arg_6 __k_arg_7 __k_arg_8)) else (if b_in_a then (pure REP_WRITTEN) else (if a_in_b then (pure REP_MIRROR) else (pure REP_NONE)))))))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_ctor_equality (rd : Reader) (req : KorePattern) (lhs : KorePattern) (rhs : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((let funcs := (rd).funcs; (let ctors := (rd).ctors; (let resolved := (rd).resolved; (do let __k_lv_4 ← (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_flatten_and req)); pure (__k_cmp_3 == ([] : List KorePattern))); (let bare := __k_lv_4; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_priority_of resolved "equation-owise-beside-priority" T425 attrs)); (let prio := __k_lv_5; (do let __k_if_9 ← (do let __k_sc_7 ← (if (__kayo_fn_overload_attr attrs) then pure true else (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_ctor_term funcs lhs)); pure (!__k_nb_6))); if __k_sc_7 then pure true else (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_ctor_term funcs rhs)); pure (!__k_nb_8))); if __k_if_9 then (pure (Shape.Unread "equated-constructor")) else (if (!bare) then (do let __k_lv_11 ← (do let __k_scrut_10 ← (KayoBody.lift (__kayo_fn_anywhere_in_point rd lhs rhs req attrs)); (match __k_scrut_10 with | (Option.some eq) => (pure [eq]) | Option.none => (KayoBody.lift (__kayo_fn_flatten_and req)))); (let cs := __k_lv_11; (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_point_side funcs lhs rhs cs)); (match __k_scrut_12 with | (Option.some f) => (pure (Shape.EqnShape f (Eqn.Eqn prio lhs cs rhs ([] : List KorePattern)))) | Option.none => (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_point_side funcs rhs lhs cs)); (match __k_scrut_13 with | (Option.some g) => (pure (Shape.EqnShape g (Eqn.Eqn prio rhs cs lhs ([] : List KorePattern)))) | Option.none => (pure (Shape.Unread "equated-constructor")))))))) else (let __k_scrut_14 := (lhs, rhs); (match __k_scrut_14 with | ((KorePattern.App (KoreApp.App f _ _)), (KorePattern.App (KoreApp.App g _ _))) => (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_rep_side ctors lhs rhs)); (let side := __k_lv_15; (if (side == REP_WRITTEN) then (do let __k_ca_17 ← (do let __k_ca_16 ← (KayoBody.lift (__kayo_fn_ctor_prio ctors prio rhs attrs)); pure (Eqn.Eqn __k_ca_16 lhs ([] : List KorePattern) rhs ([] : List KorePattern))); pure (Shape.EqnShape f __k_ca_17)) else (if (side == REP_MIRROR) then (do let __k_ca_19 ← (do let __k_ca_18 ← (KayoBody.lift (__kayo_fn_ctor_prio ctors prio lhs attrs)); pure (Eqn.Eqn __k_ca_18 rhs ([] : List KorePattern) lhs ([] : List KorePattern))); pure (Shape.EqnShape g __k_ca_19)) else (do let __k_if_20 ← (if (f != "inj") then (pure (g != "inj")) else pure false); if __k_if_20 then (pure (Shape.Known "equated-pair")) else (pure (Shape.Unread "equated-constructor"))))))) | ((KorePattern.App (KoreApp.App f _ _)), _) => (do let __k_if_22 ← (if (f != "inj") then (do let __k_cmp_21 ← (KayoBody.lift (__kayo_fn_rep_side ctors lhs rhs)); pure (__k_cmp_21 == REP_WRITTEN)) else pure false); if __k_if_22 then (do let __k_ca_24 ← (do let __k_ca_23 ← (KayoBody.lift (__kayo_fn_ctor_prio ctors prio rhs attrs)); pure (Eqn.Eqn __k_ca_23 lhs ([] : List KorePattern) rhs ([] : List KorePattern))); pure (Shape.EqnShape f __k_ca_24)) else (pure (Shape.Unread "equated-constructor"))) | _ => (pure (Shape.Unread "equated-constructor"))))))))))))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_read_ctor_sides (rd : Reader) (body : KorePattern) (attrs : (List KoreApp)) : Outcome (Option Shape) :=
  ((match body with | (KorePattern.Equals _ _ l r) => (match l with | (KorePattern.App (KoreApp.App f _ _)) => (if (KayoSet.contains (rd).funcs f) then (pure Option.none) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_ctor_equality rd (KorePattern.Top (KoreSort.Var "R")) l r attrs)); pure (Option.some __k_arg_0))) | _ => (pure Option.none)) | (KorePattern.Implies _ req (KorePattern.Equals _ _ l r)) => (match l with | (KorePattern.App (KoreApp.App f _ _)) => (if (KayoSet.contains (rd).funcs f) then (pure Option.none) else (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_ctor_equality rd req l r attrs)); pure (Option.some __k_arg_1))) | _ => (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Shape)).run (fun _ => .timeout)
def __kayo_fn_read_ctor_equality (rd : Reader) (body : KorePattern) (attrs : (List KoreApp)) : Outcome (Option Shape) :=
  ((let made := (__kayo_fn_turned (rd).funcs body attrs); (if (made != body) then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_classify (rd).funcs (rd).resolved made attrs)); pure (Option.some __k_arg_1)) else (KayoBody.lift (__kayo_fn_read_ctor_sides rd body attrs)))) : KayoBody Unit Unit Empty (Option Shape)).run (fun _ => .timeout)
def __kayo_fn_read_overload (rd : Reader) (body : KorePattern) (attrs : (List KoreApp)) : Outcome (Option Shape) :=
  ((do let __k_scrut_1 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_overload_link ((rd).sig).symbols (rd).funcs (rd).hooks body attrs)); pure (__k_t1_0, body)); (match __k_scrut_1 with | ((Link.Family _ _), _) => (pure (Option.some (Shape.Known "overload"))) | ((Link.Function q _), (KorePattern.Equals _ _ l r)) => (do let __k_if_2 ← (if ((rd).injections == ["inj"]) then (pure ((KayoMap.get (rd).resolved "constructor-overloading-function") != (Option.some "distinct"))) else pure false); if __k_if_2 then (do let __k_arg_5 ← (do let __k_ca_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_priority_of (rd).resolved "equation-owise-beside-priority" T425 attrs)); pure (Eqn.Eqn __k_ca_3 l ([] : List KorePattern) r ([] : List KorePattern))); pure (Shape.EqnShape q __k_ca_4)); pure (Option.some __k_arg_5)) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option Shape)).run (fun _ => .timeout)
def __kayo_fn_read_stated_piece (rd : Reader) (direct : Bool) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((do let __k_if_0 ← (if (!direct) then (KayoBody.lift (__kayo_fn_held_back rd body attrs)) else pure false); if __k_if_0 then (pure (Shape.Known HELD_BACK)) else (do let __k_lv_4 ← (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_hook_to_fn_eqn rd body attrs)); (match __k_scrut_1 with | (Option.some sh) => (pure sh) | Option.none => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_read_overload rd body attrs)); (match __k_scrut_2 with | (Option.some sh) => (pure sh) | Option.none => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_read_ctor_equality rd body attrs)); (match __k_scrut_3 with | (Option.some sh) => (pure sh) | Option.none => (KayoBody.lift (__kayo_fn_classify (rd).funcs (rd).resolved body attrs)))))))); (let shape := __k_lv_4; (match shape with | (Shape.Unread t) => (do let __k_if_5 ← (if (t == UNREAD_AXIOM) then (KayoBody.lift (__kayo_fn_elsewhere rd body)) else pure false); if __k_if_5 then (pure (Shape.Known "elsewhere")) else (pure (Shape.Unread t))) | sh => (pure sh))))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_read_closed_piece (rd : Reader) (direct : Bool) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_empty_image body)); (match __k_scrut_0 with | (Option.some (f, (s, l))) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_unused_head rd l)); if __k_if_1 then (pure (Shape.Known "elsewhere")) else (pure (Shape.EqnShape f (Eqn.Eqn (Prio.Known (50 : Int)) l ([] : List KorePattern) (KorePattern.Bottom s) ([] : List KorePattern))))) | Option.none => (KayoBody.lift (__kayo_fn_read_stated_piece rd direct body attrs)))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_read_piece (rd : Reader) (direct : Bool) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Shape :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_open_sets rd body)); (match __k_scrut_0 with | (Option.some sh) => (pure sh) | Option.none => (KayoBody.lift (__kayo_fn_read_closed_piece rd direct body attrs)))) : KayoBody Unit Unit Empty Shape).run (fun _ => .timeout)
def __kayo_fn_ground_sorts (sig : Sig) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure ((sig).sorts).entries); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let n := __k_p1_4; (let info := __k_p2_5; (match info with | (SortInfo.Sort [] _ _) => (pure (acc ++ [(KoreSort.App n ([] : List KoreSort))])) | _ => (pure acc)))))))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_instance_count (params : (List String)) (sorts : (List KoreSort)) : Int :=
  Id.run ((do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure (1 : Int)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (pure ((acc : Int) * (Int.ofNat (UInt64.ofNat (sorts).length).toNat)))))) __k_fi_1) : Id Int)
def __kayo_checked_instance_count (params : (List String)) (sorts : (List KoreSort)) : KayoRes Int :=
  (do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure (1 : Int)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (KayoLift.kLift (KayoInt.kMul acc (Int.ofNat (UInt64.ofNat (sorts).length).toNat)))))) __k_fi_1)
@[expose] section
inductive kayo_sort_mentionsIn where
  | call_sort_mentions (params : (List String)) (s : KoreSort)
inductive kayo_sort_mentionsOut where
  | ret_sort_mentions : Bool → kayo_sort_mentionsOut
abbrev __kayo_req_sort_mentions {ε : Type} (params : (List String)) (s : KoreSort) : KayoBody kayo_sort_mentionsIn kayo_sort_mentionsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sort_mentions params s)) fun
    | .ret_sort_mentions v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_mentions (params : (List String)) (s : KoreSort) : KayoBody kayo_sort_mentionsIn kayo_sort_mentionsOut Empty Bool :=
  (match s with | (KoreSort.Var n) => (do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == n)))) __k_fi_1) | (KoreSort.App _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_sort_mentions params x)))) __k_fi_3))
def kayo_sort_mentions_body : kayo_sort_mentionsIn → KayoBody kayo_sort_mentionsIn kayo_sort_mentionsOut Empty kayo_sort_mentionsOut
  | .call_sort_mentions params s => do let v ← __kayo_body_sort_mentions params s; pure (.ret_sort_mentions v)
def kayo_sort_mentions_step (r : kayo_sort_mentionsIn → Outcome kayo_sort_mentionsOut) (s : kayo_sort_mentionsIn) := (kayo_sort_mentions_body s).run r
theorem kayo_sort_mentions_fuel_mono : FuelMono (runFuel kayo_sort_mentions_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_mentions_body)
def __kayo_fn_sort_mentions_fuel (fuel : Nat) (params : (List String)) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_sort_mentions_step fuel (.call_sort_mentions params s) with
  | .ret_sort_mentions v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_mentions := @__kayo_fn_sort_mentions_fuel
def __kayo_fn_sort_mentions (params : (List String)) (s : KoreSort) : Outcome Bool := __kayo_fn_sort_mentions_fuel defaultFuel params s
end
@[expose] section
inductive kayo_param_castsIn where
  | call_param_casts (params : (List String)) (p : KorePattern)
inductive kayo_param_castsOut where
  | ret_param_casts : Bool → kayo_param_castsOut
abbrev __kayo_req_param_casts {ε : Type} (params : (List String)) (p : KorePattern) : KayoBody kayo_param_castsIn kayo_param_castsOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_param_casts params p)) fun
    | .ret_param_casts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_param_casts (params : (List String)) (p : KorePattern) : KayoBody kayo_param_castsIn kayo_param_castsOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_sc_2 ← (if (f == "inj") then (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_sort_mentions params x)))) __k_fi_1) else pure false); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_param_casts params x)))) __k_fi_4)) | (KorePattern.Dv s _) => (KayoBody.lift (__kayo_fn_sort_mentions params s)) | _ => (do let __k_fl_5 ← (pure (__kayo_fn_direct_children p)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_param_casts params x)))) __k_fi_6))
def kayo_param_casts_body : kayo_param_castsIn → KayoBody kayo_param_castsIn kayo_param_castsOut Empty kayo_param_castsOut
  | .call_param_casts params p => do let v ← __kayo_body_param_casts params p; pure (.ret_param_casts v)
def kayo_param_casts_step (r : kayo_param_castsIn → Outcome kayo_param_castsOut) (s : kayo_param_castsIn) := (kayo_param_casts_body s).run r
theorem kayo_param_casts_fuel_mono : FuelMono (runFuel kayo_param_casts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_param_casts_body)
def __kayo_fn_param_casts_fuel (fuel : Nat) (params : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_param_casts_step fuel (.call_param_casts params p) with
  | .ret_param_casts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_param_casts := @__kayo_fn_param_casts_fuel
def __kayo_fn_param_casts (params : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_param_casts_fuel defaultFuel params p
end
@[expose] section
inductive kayo_param_usedIn where
  | call_param_used (params : (List String)) (p : KorePattern)
inductive kayo_param_usedOut where
  | ret_param_used : Bool → kayo_param_usedOut
abbrev __kayo_req_param_used {ε : Type} (params : (List String)) (p : KorePattern) : KayoBody kayo_param_usedIn kayo_param_usedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_param_used params p)) fun
    | .ret_param_used v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_param_used (params : (List String)) (p : KorePattern) : KayoBody kayo_param_usedIn kayo_param_usedOut Empty Bool :=
  (do let __k_sc_2 ← (do let __k_fl_0 ← (pure (__kayo_fn_local_sorts p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_sort_mentions params x)))) __k_fi_1); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_direct_children p)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_param_used params x)))) __k_fi_4))
def kayo_param_used_body : kayo_param_usedIn → KayoBody kayo_param_usedIn kayo_param_usedOut Empty kayo_param_usedOut
  | .call_param_used params p => do let v ← __kayo_body_param_used params p; pure (.ret_param_used v)
def kayo_param_used_step (r : kayo_param_usedIn → Outcome kayo_param_usedOut) (s : kayo_param_usedIn) := (kayo_param_used_body s).run r
theorem kayo_param_used_fuel_mono : FuelMono (runFuel kayo_param_used_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_param_used_body)
def __kayo_fn_param_used_fuel (fuel : Nat) (params : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_param_used_step fuel (.call_param_used params p) with
  | .ret_param_used v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_param_used := @__kayo_fn_param_used_fuel
def __kayo_fn_param_used (params : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_param_used_fuel defaultFuel params p
end
def __kayo_fn_param_name (params : (List String)) (n : String) (s : KoreSort) : Outcome String :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_sort_mentions params s)); if __k_if_0 then (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_sort_key s)); pure (KayoConcat.kConcat (KayoConcat.kConcat n "#") __k_b_1)) else (pure n)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_rename_param_varsIn where
  | call_rename_param_vars (params : (List String)) (p : KorePattern)
inductive kayo_rename_param_varsOut where
  | ret_rename_param_vars : KorePattern → kayo_rename_param_varsOut
abbrev __kayo_req_rename_param_vars {ε : Type} (params : (List String)) (p : KorePattern) : KayoBody kayo_rename_param_varsIn kayo_rename_param_varsOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_rename_param_vars params p)) fun
    | .ret_rename_param_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rename_param_vars (params : (List String)) (p : KorePattern) : KayoBody kayo_rename_param_varsIn kayo_rename_param_varsOut Empty KorePattern :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_ca_1 ← (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_param_name params n s)); pure (KoreElemVar.ElemVar __k_ca_0 s)); pure (KorePattern.ElemVar __k_ca_1)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_param_name params n s)); pure (KoreSetVar.SetVar __k_ca_2 s)); pure (KorePattern.SetVar __k_ca_3)) | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_9 ← (do let __k_ca_8 ← (do let __k_fl_4 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_7 ← ((__kayo_req_rename_param_vars params x)); pure (Option.some __k_item_7))))); pure (KoreApp.App f ss __k_ca_8)); pure (KorePattern.App __k_ca_9)) | (KorePattern.Not s x) => (do let __k_ca_10 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Not s __k_ca_10)) | (KorePattern.And s xs) => (do let __k_ca_15 ← (do let __k_fl_11 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_11 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_14 ← ((__kayo_req_rename_param_vars params x)); pure (Option.some __k_item_14))))); pure (KorePattern.And s __k_ca_15)) | (KorePattern.Or s xs) => (do let __k_ca_20 ← (do let __k_fl_16 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_16 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_19 ← ((__kayo_req_rename_param_vars params x)); pure (Option.some __k_item_19))))); pure (KorePattern.Or s __k_ca_20)) | (KorePattern.Implies s x y) => (do let __k_ca_21 ← ((__kayo_req_rename_param_vars params x)); let __k_ca_22 ← ((__kayo_req_rename_param_vars params y)); pure (KorePattern.Implies s __k_ca_21 __k_ca_22)) | (KorePattern.Iff s x y) => (do let __k_ca_23 ← ((__kayo_req_rename_param_vars params x)); let __k_ca_24 ← ((__kayo_req_rename_param_vars params y)); pure (KorePattern.Iff s __k_ca_23 __k_ca_24)) | (KorePattern.Exists s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_26 ← (do let __k_ca_25 ← (KayoBody.lift (__kayo_fn_param_name params n t)); pure (KoreElemVar.ElemVar __k_ca_25 t)); let __k_ca_27 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Exists s __k_ca_26 __k_ca_27)) | (KorePattern.Forall s (KoreElemVar.ElemVar n t) x) => (do let __k_ca_29 ← (do let __k_ca_28 ← (KayoBody.lift (__kayo_fn_param_name params n t)); pure (KoreElemVar.ElemVar __k_ca_28 t)); let __k_ca_30 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Forall s __k_ca_29 __k_ca_30)) | (KorePattern.Mu (KoreSetVar.SetVar n t) x) => (do let __k_ca_32 ← (do let __k_ca_31 ← (KayoBody.lift (__kayo_fn_param_name params n t)); pure (KoreSetVar.SetVar __k_ca_31 t)); let __k_ca_33 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Mu __k_ca_32 __k_ca_33)) | (KorePattern.Nu (KoreSetVar.SetVar n t) x) => (do let __k_ca_35 ← (do let __k_ca_34 ← (KayoBody.lift (__kayo_fn_param_name params n t)); pure (KoreSetVar.SetVar __k_ca_34 t)); let __k_ca_36 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Nu __k_ca_35 __k_ca_36)) | (KorePattern.Ceil a r x) => (do let __k_ca_37 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Ceil a r __k_ca_37)) | (KorePattern.Floor a r x) => (do let __k_ca_38 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Floor a r __k_ca_38)) | (KorePattern.Equals a r x y) => (do let __k_ca_39 ← ((__kayo_req_rename_param_vars params x)); let __k_ca_40 ← ((__kayo_req_rename_param_vars params y)); pure (KorePattern.Equals a r __k_ca_39 __k_ca_40)) | (KorePattern.In a r x y) => (do let __k_ca_41 ← ((__kayo_req_rename_param_vars params x)); let __k_ca_42 ← ((__kayo_req_rename_param_vars params y)); pure (KorePattern.In a r __k_ca_41 __k_ca_42)) | (KorePattern.Next s x) => (do let __k_ca_43 ← ((__kayo_req_rename_param_vars params x)); pure (KorePattern.Next s __k_ca_43)) | (KorePattern.Rewrites s x y) => (do let __k_ca_44 ← ((__kayo_req_rename_param_vars params x)); let __k_ca_45 ← ((__kayo_req_rename_param_vars params y)); pure (KorePattern.Rewrites s __k_ca_44 __k_ca_45)) | _ => (pure p))
def kayo_rename_param_vars_body : kayo_rename_param_varsIn → KayoBody kayo_rename_param_varsIn kayo_rename_param_varsOut Empty kayo_rename_param_varsOut
  | .call_rename_param_vars params p => do let v ← __kayo_body_rename_param_vars params p; pure (.ret_rename_param_vars v)
def kayo_rename_param_vars_step (r : kayo_rename_param_varsIn → Outcome kayo_rename_param_varsOut) (s : kayo_rename_param_varsIn) := (kayo_rename_param_vars_body s).run r
theorem kayo_rename_param_vars_fuel_mono : FuelMono (runFuel kayo_rename_param_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rename_param_vars_body)
def __kayo_fn_rename_param_vars_fuel (fuel : Nat) (params : (List String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_rename_param_vars_step fuel (.call_rename_param_vars params p) with
  | .ret_rename_param_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rename_param_vars := @__kayo_fn_rename_param_vars_fuel
def __kayo_fn_rename_param_vars (params : (List String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_rename_param_vars_fuel defaultFuel params p
end
def __kayo_fn_sort_assignments (params : (List String)) (sorts : (List KoreSort)) : (List (List KoreSort)) :=
  Id.run ((do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure [([] : List KoreSort)]); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (do let __k_fl_4 ← (pure acc); let __k_fi_5 ← (pure ([] : List (List KoreSort))); __k_fl_4.foldlM (fun out xs => (do let __k_b_9 ← (do let __k_fl_6 ← (pure sorts); kayoFilterMapGather (β := (List KoreSort)) __k_fl_6 (fun __fold_el_1 => (let t := __fold_el_1; (pure (Option.some (xs ++ [t])))))); pure (out ++ __k_b_9))) __k_fi_5)))) __k_fi_1) : Id (List (List KoreSort)))
def __kayo_fn_sort_instances (sig : Sig) (params : (List String)) (body : KorePattern) : Outcome (Option (List KorePattern)) :=
  ((let sorts := (__kayo_fn_ground_sorts sig); (do let __k_if_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_param_used params body)); pure (!__k_nb_1)); if __k_if_2 then (pure (Option.some [body])) else (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_instance_count params sorts)); pure (decide (__k_cmp_3 > MAX_SORT_INSTANCES))); if __k_sc_4 then pure true else (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_param_casts params body)); if __k_sc_5 then (pure ((UInt64.ofNat (sorts).length) != (UInt64.ofNat (((sig).sorts).entries).length))) else pure false)); if __k_if_6 then (pure Option.none) else (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_rename_param_vars params body)); (let renamed := __k_lv_7; (do let __k_arg_17 ← (do let __k_fl_8 ← (do let __k_fl_10 ← (pure (__kayo_fn_sort_assignments params sorts)); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_1 => (let xs := __fold_el_1; (do let __k_item_13 ← (KayoBody.lift (__kayo_fn_subst_sort_pat params xs renamed)); pure (Option.some __k_item_13))))); kayoFilterMapGather (β := KorePattern) __k_fl_8 (fun __fold_el_3 => (let q := __fold_el_3; (do let __k_keep_16 ← (do let __k_cmp_15 ← (KayoBody.lift (__kayo_fn_checked (sig).sorts (sig).symbols ([] : List String) q)); pure (__k_cmp_15 != Option.none)); pure (if __k_keep_16 then Option.some __fold_el_3 else Option.none))))); pure (Option.some __k_arg_17))))))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_set_only_underIn where
  | call_set_only_under (v : KoreSetVar) (negated : Bool) (p : KorePattern)
inductive kayo_set_only_underOut where
  | ret_set_only_under : Bool → kayo_set_only_underOut
abbrev __kayo_req_set_only_under {ε : Type} (v : KoreSetVar) (negated : Bool) (p : KorePattern) : KayoBody kayo_set_only_underIn kayo_set_only_underOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_set_only_under v negated p)) fun
    | .ret_set_only_under v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_set_only_under (v : KoreSetVar) (negated : Bool) (p : KorePattern) : KayoBody kayo_set_only_underIn kayo_set_only_underOut Empty Bool :=
  (match p with | (KorePattern.SetVar w) => (if (w != v) then pure true else (pure (!negated))) | (KorePattern.Not _ (KorePattern.SetVar w)) => (if (w != v) then pure true else (pure negated)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_set_only_under v negated x)) else pure false)) __k_fi_1) | (KorePattern.And _ xs) => (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_set_only_under v negated x)) else pure false)) __k_fi_3) | _ => (do let __k_nb_6 ← (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_set_names p ([] : List KoreSetVar))); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun acc w => (if acc then pure true else (pure (w == v)))) __k_fi_5); pure (!__k_nb_6)))
def kayo_set_only_under_body : kayo_set_only_underIn → KayoBody kayo_set_only_underIn kayo_set_only_underOut Empty kayo_set_only_underOut
  | .call_set_only_under v negated p => do let v ← __kayo_body_set_only_under v negated p; pure (.ret_set_only_under v)
def kayo_set_only_under_step (r : kayo_set_only_underIn → Outcome kayo_set_only_underOut) (s : kayo_set_only_underIn) := (kayo_set_only_under_body s).run r
theorem kayo_set_only_under_fuel_mono : FuelMono (runFuel kayo_set_only_under_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_set_only_under_body)
def __kayo_fn_set_only_under_fuel (fuel : Nat) (v : KoreSetVar) (negated : Bool) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_set_only_under_step fuel (.call_set_only_under v negated p) with
  | .ret_set_only_under v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_set_only_under := @__kayo_fn_set_only_under_fuel
def __kayo_fn_set_only_under (v : KoreSetVar) (negated : Bool) (p : KorePattern) : Outcome Bool := __kayo_fn_set_only_under_fuel defaultFuel v negated p
end
def __kayo_fn_set_choice (l : KorePattern) (r : KorePattern) (v : KoreSetVar) : Outcome (Option KorePattern) :=
  ((match v with | (KoreSetVar.SetVar _ s) => (do let __k_if_2 ← (do let __k_nb_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_set_names r ([] : List KoreSetVar))); pure (__kayo_fn_has_set __k_arg_0 v)); pure (!__k_nb_1)); if __k_if_2 then (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_set_only_under v false l)); if __k_if_3 then (pure (Option.some (KorePattern.Top s))) else (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_set_only_under v true l)); if __k_if_4 then (pure (Option.some (KorePattern.Bottom s))) else (pure Option.none))) else (do let __k_if_12 ← (do let __k_sc_7 ← (do let __k_nb_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_set_names l ([] : List KoreSetVar))); pure (__kayo_fn_has_set __k_arg_5 v)); pure (!__k_nb_6)); if __k_sc_7 then (do let __k_fl_8 ← (KayoBody.lift (__kayo_fn_flatten_and r)); let __k_fi_9 ← (pure true); __k_fl_8.foldlM (fun acc x => (if acc then (if (x == (KorePattern.SetVar v)) then pure true else (do let __k_nb_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_set_names x ([] : List KoreSetVar))); pure (__kayo_fn_has_set __k_arg_10 v)); pure (!__k_nb_11))) else pure false)) __k_fi_9) else pure false); if __k_if_12 then (pure (Option.some (KorePattern.Top s))) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_step_sets (resolved : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern :=
  ((match p with | (KorePattern.Rewrites s l r) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_set_names p ([] : List KoreSetVar))); (let vs := __k_lv_0; (do let __k_if_1 ← (if (vs == ([] : List KoreSetVar)) then pure true else (pure ((KayoMap.get resolved FREE_SET) != (Option.some "model-condition")))); if __k_if_1 then (pure p) else (do let __k_lv_7 ← (do let __k_fl_2 ← (pure vs); let __k_fi_3 ← (pure (KayoMap.empty : KayoMap String KorePattern)); __k_fl_2.foldlM (fun m v => (do let __k_scrut_5 ← (do let __k_t2_4 ← (KayoBody.lift (__kayo_fn_set_choice l r v)); pure (v, __k_t2_4)); (match __k_scrut_5 with | ((KoreSetVar.SetVar n t), (Option.some q)) => (do let __k_k_6 ← (KayoBody.lift (__kayo_fn_var_key n t)); pure (KayoMap.insert m __k_k_6 q)) | _ => (pure m)))) __k_fi_3); (let env := __k_lv_7; (do let __k_ca_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_replace_vars env l)); KayoBody.lift (__kayo_fn_prop_fold __k_arg_8)); let __k_ca_10 ← (KayoBody.lift (__kayo_fn_replace_vars env r)); pure (KorePattern.Rewrites s __k_ca_9 __k_ca_10))))))) | _ => (pure p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_valued_factIn where
  | call_valued_fact (valued : (KayoSet String)) (p : KorePattern)
inductive kayo_valued_factOut where
  | ret_valued_fact : KorePattern → kayo_valued_factOut
abbrev __kayo_req_valued_fact {ε : Type} (valued : (KayoSet String)) (p : KorePattern) : KayoBody kayo_valued_factIn kayo_valued_factOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_valued_fact valued p)) fun
    | .ret_valued_fact v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_valued_fact (valued : (KayoSet String)) (p : KorePattern) : KayoBody kayo_valued_factIn kayo_valued_factOut Empty KorePattern :=
  (match p with | (KorePattern.Implies s x y) => (do let __k_scrut_0 ← ((__kayo_req_valued_fact valued y)); (match __k_scrut_0 with | (KorePattern.Top _) => (pure (KorePattern.Top s)) | z => (pure (KorePattern.Implies s x z)))) | (KorePattern.Not s x) => (do let __k_ca_1 ← ((__kayo_req_valued_fact valued x)); pure (KorePattern.Not s __k_ca_1)) | (KorePattern.In a r x y) => (do let __k_if_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_single_valued valued x)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_single_valued valued y)) else pure false); if __k_if_3 then (pure (KorePattern.Equals a r x y)) else (pure p)) | (KorePattern.Ceil _ r x) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_single_valued valued x)); if __k_if_4 then (pure (KorePattern.Top r)) else (pure p)) | _ => (pure p))
def kayo_valued_fact_body : kayo_valued_factIn → KayoBody kayo_valued_factIn kayo_valued_factOut Empty kayo_valued_factOut
  | .call_valued_fact valued p => do let v ← __kayo_body_valued_fact valued p; pure (.ret_valued_fact v)
def kayo_valued_fact_step (r : kayo_valued_factIn → Outcome kayo_valued_factOut) (s : kayo_valued_factIn) := (kayo_valued_fact_body s).run r
theorem kayo_valued_fact_fuel_mono : FuelMono (runFuel kayo_valued_fact_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_valued_fact_body)
def __kayo_fn_valued_fact_fuel (fuel : Nat) (valued : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_valued_fact_step fuel (.call_valued_fact valued p) with
  | .ret_valued_fact v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_valued_fact := @__kayo_fn_valued_fact_fuel
def __kayo_fn_valued_fact (valued : (KayoSet String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_valued_fact_fuel defaultFuel valued p
end
def __kayo_fn_collect_piece (rd : Reader) (params : (List String)) (direct : Bool) (attrs : (List KoreApp)) (acc : Collected) (piece : KorePattern) : Outcome Collected :=
  ((match acc with | (Collected.Collected rules eqns bottom unread flat aside) => (do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_valued_fact (rd).valued piece)); KayoBody.lift (__kayo_fn_oriented __k_arg_0 attrs)); KayoBody.lift (__kayo_fn_bare_const_point rd __k_arg_1 attrs)); KayoBody.lift (__kayo_fn_step_sets (rd).resolved __k_arg_2)); (let body0 := __k_lv_3; (do let __k_lv_5 ← (match body0 with | (KorePattern.Rewrites s l r) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_forced_exists_rhs (rd).hooks r)); pure (KorePattern.Rewrites s l __k_ca_4)) | _ => (pure body0)); (let body := __k_lv_5; (let kept := (flat ++ [(KoreSentence.Axiom params body attrs)]); (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_read_piece rd direct body attrs)); (match __k_scrut_7 with | (Shape.RuleShape r) => (if (decide ((UInt64.ofNat (params).length) > (0 : UInt64))) then (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_sort_instances (rd).sig params body)); (match __k_scrut_8 with | (Option.some bodies) => (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_instance_rules (rd).resolved (rd).funcs bodies attrs rules)); (match __k_scrut_9 with | (Option.some more) => (pure (Collected.Collected more eqns bottom unread kept aside)) | Option.none => (pure (Collected.Collected rules eqns bottom (unread ++ ["parametric-rule"]) kept aside)))) | Option.none => (pure (Collected.Collected rules eqns bottom (unread ++ ["parametric-rule"]) kept aside)))) else (do let __k_ca_10 ← (KayoLift.kLift (__kayo_checked_insert_rule r rules)); pure (Collected.Collected __k_ca_10 eqns bottom unread kept aside))) | (Shape.EqnShape f e) => (do let __k_ca_12 ← (do let __k_v_11 ← (KayoLift.kLift (__kayo_checked_insert_eqn e (KayoMap.getOr eqns f ([] : List Eqn)))); pure (KayoMap.insert eqns f __k_v_11)); pure (Collected.Collected rules __k_ca_12 bottom unread kept aside)) | (Shape.Contradiction ) => (pure (Collected.Collected rules eqns true unread kept aside)) | (Shape.Known k) => (if (k == HELD_BACK) then (pure (Collected.Collected rules eqns bottom unread flat (aside ++ [body]))) else (pure (Collected.Collected rules eqns bottom unread kept aside))) | (Shape.Unread u) => (pure (Collected.Collected rules eqns bottom (unread ++ [u]) kept aside)))))))))) : KayoBody Unit Unit Empty Collected).run (fun _ => .timeout)
def __kayo_fn_direct_equation (funcs : (KayoSet String)) (body : KorePattern) : Bool :=
  Id.run ((match body with | (KorePattern.Equals _ _ l r) => (if (__kayo_fn_is_app l) then pure true else (pure (__kayo_fn_reversed_equality funcs l r))) | (KorePattern.Implies _ _ (KorePattern.Equals _ _ l r)) => (if (__kayo_fn_is_app l) then pure true else (pure (__kayo_fn_reversed_equality funcs l r))) | _ => (pure false)) : Id Bool)
def __kayo_fn_equation_lhs_form (p : KorePattern) : Bool :=
  (match p with | (KorePattern.Implies t _ (KorePattern.Equals _ u (KorePattern.App _) _)) => (t == u) | _ => false)
@[expose] section
inductive kayo_void_patternIn where
  | call_void_pattern (p : KorePattern)
inductive kayo_void_patternOut where
  | ret_void_pattern : Bool → kayo_void_patternOut
abbrev __kayo_req_void_pattern {ε : Type} (p : KorePattern) : KayoBody kayo_void_patternIn kayo_void_patternOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_void_pattern p)) fun
    | .ret_void_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_void_pattern (p : KorePattern) : KayoBody kayo_void_patternIn kayo_void_patternOut Empty Bool :=
  (match p with | (KorePattern.Bottom _) => (pure true) | (KorePattern.Mu (KoreSetVar.SetVar n s) body) => (pure (body == (KorePattern.SetVar (KoreSetVar.SetVar n s)))) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (do let __k_sc_2 ← (if acc then pure true else ((__kayo_req_void_pattern x))); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b y => (if b then pure true else (match y with | (KorePattern.Not _ z) => (pure (z == x)) | _ => (pure false)))) __k_fi_4))) __k_fi_1) | (KorePattern.Or _ xs) => (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc x => (if acc then ((__kayo_req_void_pattern x)) else pure false)) __k_fi_6) | (KorePattern.Next _ x) => ((__kayo_req_void_pattern x)) | (KorePattern.Exists _ _ x) => ((__kayo_req_void_pattern x)) | (KorePattern.Ceil _ _ x) => ((__kayo_req_void_pattern x)) | _ => (pure false))
def kayo_void_pattern_body : kayo_void_patternIn → KayoBody kayo_void_patternIn kayo_void_patternOut Empty kayo_void_patternOut
  | .call_void_pattern p => do let v ← __kayo_body_void_pattern p; pure (.ret_void_pattern v)
def kayo_void_pattern_step (r : kayo_void_patternIn → Outcome kayo_void_patternOut) (s : kayo_void_patternIn) := (kayo_void_pattern_body s).run r
theorem kayo_void_pattern_fuel_mono : FuelMono (runFuel kayo_void_pattern_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_void_pattern_body)
def __kayo_fn_void_pattern_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_void_pattern_step fuel (.call_void_pattern p) with
  | .ret_void_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_void_pattern := @__kayo_fn_void_pattern_fuel
def __kayo_fn_void_pattern (p : KorePattern) : Outcome Bool := __kayo_fn_void_pattern_fuel defaultFuel p
end
@[expose] def __kayo_fn_empty_axiom (params : (List String)) (body : KorePattern) (attrs : (List KoreApp)) : Outcome Bool :=
  ((do let __k_sc_1 ← (if (params == ([] : List String)) then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then (match body with | (KorePattern.Rewrites _ _ _) => (pure false) | _ => (if (!(__kayo_fn_equation_lhs_form body)) then (KayoBody.lift (__kayo_fn_void_pattern body)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_plain_body (p : KorePattern) : Outcome KorePattern :=
  ((match p with | (KorePattern.Or _ _) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_generator_part p)); if __k_if_0 then (pure p) else (KayoBody.lift (__kayo_fn_plain p))) | _ => (KayoBody.lift (__kayo_fn_plain p))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_plain_expanded (aliases : (KayoMap String AliasDef)) (closed : (KayoMap String AliasDef)) (raw : KorePattern) (attrs : (List KoreApp)) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_expand_aliases aliases closed raw)); (match __k_scrut_0 with | (Option.some p) => (do let __k_arg_2 ← (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_1 then (pure p) else (KayoBody.lift (__kayo_fn_plain_body p))); pure (Option.some __k_arg_2)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_freed_body (prem : (List KorePattern)) (v : KoreElemVar) (x : KorePattern) : Outcome KorePattern :=
  ((match v with | (KoreElemVar.ElemVar n t) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_var_key n t)); (let key := __k_lv_0; (do let __k_if_3 ← (do let __k_fl_1 ← (pure prem); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc q => (if acc then pure true else (KayoBody.lift (__kayo_fn_free_in key q)))) __k_fi_2); if __k_if_3 then (do let __k_lv_6 ← (do let __k_fl_4 ← (pure prem); let __k_fi_5 ← (pure (KayoMap.empty : KayoMap String KorePattern)); __k_fl_4.foldlM (fun m q => (pure (KayoMap.insert m (toString ((Int.ofNat (UInt64.ofNat ((m).entries).length).toNat) : Int)) q))) __k_fi_5); (let env := __k_lv_6; (do let __k_arg_10 ← (do let __k_v_9 ← (do let __k_ca_8 ← (do let __k_ca_7 ← (KayoBody.lift (__kayo_fn_fresh_name env n t x)); pure (KoreElemVar.ElemVar __k_ca_7 t)); pure (KorePattern.ElemVar __k_ca_8)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) key __k_v_9)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_10 x)))) else (pure x))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_premised (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) : KayoRes KorePattern :=
  (if (prem == ([] : List KorePattern)) then (pure p) else (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_joined_m6theory s prem)); pure (KorePattern.Implies s __k_ca_0 p)))
def __kayo_fn_strip_top (p : KorePattern) : Outcome KorePattern :=
  ((match p with | (KorePattern.And s _) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_flatten_and p)); (match __k_scrut_0 with | [] => (pure (KorePattern.Top s)) | [x] => (pure x) | _ => (pure p))) | _ => (pure p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_sentence_piecesIn where
  | call_sentence_pieces (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern)
inductive kayo_sentence_piecesOut where
  | ret_sentence_pieces : (List KorePattern) → kayo_sentence_piecesOut
abbrev __kayo_req_sentence_pieces {ε : Type} (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) : KayoBody kayo_sentence_piecesIn kayo_sentence_piecesOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_sentence_pieces s prem p)) fun
    | .ret_sentence_pieces v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sentence_pieces (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) : KayoBody kayo_sentence_piecesIn kayo_sentence_piecesOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Top _) => (pure ([] : List KorePattern)) | (KorePattern.And _ xs) => (do let __k_arg_3 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_sentence_pieces s prem x)); pure (acc ++ __k_b_2))) __k_fi_1); pure (__kayo_fn_unique_pats __k_arg_3)) | (KorePattern.Or t xs) => (do let __k_scrut_8 ← (do let __k_arg_7 ← (do let __k_fl_4 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_1 => (let x := __fold_el_1; (pure (if (x != (KorePattern.Bottom t)) then Option.some __fold_el_1 else Option.none))))); pure (__kayo_fn_unique_pats __k_arg_7)); (match __k_scrut_8 with | [] => (do let __k_el_9 ← (KayoLift.kLift (__kayo_fn_premised s prem (KorePattern.Bottom t))); pure [__k_el_9]) | [x] => ((__kayo_req_sentence_pieces s prem x)) | _ => (do let __k_el_10 ← (KayoLift.kLift (__kayo_fn_premised s prem p)); pure [__k_el_10]))) | (KorePattern.Forall _ v x) => (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_freed_body prem v x)); (__kayo_req_sentence_pieces s prem __k_arg_11)) | (KorePattern.Not _ (KorePattern.Not _ x)) => ((__kayo_req_sentence_pieces s prem x)) | (KorePattern.Implies t x y) => (match y with | (KorePattern.App _) => (do let __k_if_13 ← (do let __k_cmp_12 ← (KayoBody.lift (__kayo_fn_flatten_and x)); pure (__k_cmp_12 == ([] : List KorePattern))); if __k_if_13 then (do let __k_el_14 ← (KayoLift.kLift (__kayo_fn_premised t prem y)); pure [__k_el_14]) else (do let __k_el_15 ← (KayoLift.kLift (__kayo_fn_premised t prem p)); pure [__k_el_15])) | _ => (do let __k_arg_17 ← (do let __k_b_16 ← (KayoBody.lift (__kayo_fn_flatten_and x)); pure (prem ++ __k_b_16)); (__kayo_req_sentence_pieces t __k_arg_17 y))) | (KorePattern.Equals a r x y) => (do let __k_el_21 ← (do let __k_arg_20 ← (do let __k_ca_18 ← (KayoBody.lift (__kayo_fn_strip_top x)); let __k_ca_19 ← (KayoBody.lift (__kayo_fn_strip_top y)); pure (KorePattern.Equals a r __k_ca_18 __k_ca_19)); KayoLift.kLift (__kayo_fn_premised s prem __k_arg_20)); pure [__k_el_21]) | _ => (do let __k_el_22 ← (KayoLift.kLift (__kayo_fn_premised s prem p)); pure [__k_el_22]))
def kayo_sentence_pieces_body : kayo_sentence_piecesIn → KayoBody kayo_sentence_piecesIn kayo_sentence_piecesOut Empty kayo_sentence_piecesOut
  | .call_sentence_pieces s prem p => do let v ← __kayo_body_sentence_pieces s prem p; pure (.ret_sentence_pieces v)
def kayo_sentence_pieces_step (r : kayo_sentence_piecesIn → Outcome kayo_sentence_piecesOut) (s : kayo_sentence_piecesIn) := (kayo_sentence_pieces_body s).run r
theorem kayo_sentence_pieces_fuel_mono : FuelMono (runFuel kayo_sentence_pieces_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sentence_pieces_body)
def __kayo_fn_sentence_pieces_fuel (fuel : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_sentence_pieces_step fuel (.call_sentence_pieces s prem p) with
  | .ret_sentence_pieces v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sentence_pieces := @__kayo_fn_sentence_pieces_fuel
def __kayo_fn_sentence_pieces (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_sentence_pieces_fuel defaultFuel s prem p
end
def __kayo_fn_collect (rd : Reader) (aliases : (KayoMap String AliasDef)) (closed : (KayoMap String AliasDef)) (ss : (List KoreSentence)) : Outcome Collected :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (Collected.Collected ([] : List Rule) (KayoMap.empty : KayoMap String (List Eqn)) false ([] : List String) ([] : List KoreSentence) ([] : List KorePattern))); __k_fl_0.foldlM (fun acc s => (match acc with | (Collected.Collected rules eqns bottom unread flat aside) => (match s with | (KoreSentence.Axiom params raw attrs) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_plain_expanded aliases closed raw attrs)); (match __k_scrut_2 with | Option.none => (pure (Collected.Collected rules eqns bottom (unread ++ ["alias"]) (flat ++ [s]) aside)) | (Option.some body) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_empty_axiom params body attrs)); if __k_if_3 then (pure (Collected.Collected rules eqns true unread (flat ++ [s]) aside)) else (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_4 then (pure (Collected.Collected rules eqns bottom unread (flat ++ [s]) aside)) else (let direct := (__kayo_fn_direct_equation (rd).funcs body); (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_sentence_pieces (KoreSort.Var "R") ([] : List KorePattern) body)); (match __k_scrut_6 with | [] => (do let __k_ca_7 ← (if ((__kayo_fn_attr_pairs attrs) == ([] : List (String × String))) then (pure flat) else (pure (flat ++ [s]))); pure (Collected.Collected rules eqns bottom unread __k_ca_7 aside)) | pieces => (do let __k_fl_8 ← (pure pieces); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a piece => (KayoBody.lift (__kayo_fn_collect_piece rd params direct attrs a piece))) __k_fi_9)))))))) | _ => (pure (Collected.Collected rules eqns bottom unread (flat ++ [s]) aside))))) __k_fi_1) : KayoBody Unit Unit Empty Collected).run (fun _ => .timeout)
def __kayo_fn_function_names (ss : (List KoreSentence)) (resolved : (KayoMap String String)) : (KayoSet String) :=
  Id.run ((let by_name := ((KayoMap.get resolved "function-attribute-with-arguments") == (Option.some "by-name")); (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_3 ← (if (__kayo_fn_bare attrs "function") then pure true else (if by_name then (pure (__kayo_fn_has_attr attrs "function")) else pure false)); if __k_if_3 then (pure (KayoSet.insert acc n)) else (pure acc)) | (KoreSentence.HookedSymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_if_4 ← (if (__kayo_fn_bare attrs "function") then pure true else (if by_name then (pure (__kayo_fn_has_attr attrs "function")) else pure false)); if __k_if_4 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_2)) : Id (KayoSet String))
def __kayo_fn_imp_eqn_heads (funcs : (KayoSet String)) (ss : (List KoreSentence)) : Outcome (KayoSet String) :=
  ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_0.foldlM (fun acc s => (match s with | (KoreSentence.Axiom _ (KorePattern.Implies _ _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App f _ _)) _)) attrs) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_2)); if __k_sc_3 then (pure (KayoSet.contains funcs f)) else pure false); if __k_if_4 then (pure (KayoSet.insert acc f)) else (pure acc)) | _ => (pure acc))) __k_fi_1) : KayoBody Unit Unit Empty (KayoSet String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_named_inIn where
  | call_named_in (c : String) (d : KorePattern) (p : KorePattern)
inductive kayo_named_inOut where
  | ret_named_in : KorePattern → kayo_named_inOut
abbrev __kayo_req_named_in {ε : Type} (c : String) (d : KorePattern) (p : KorePattern) : KayoBody kayo_named_inIn kayo_named_inOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_named_in c d p)) fun
    | .ret_named_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_named_in (c : String) (d : KorePattern) (p : KorePattern) : KayoBody kayo_named_inIn kayo_named_inOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_if_0 ← (if (f == c) then (pure (ps == ([] : List KorePattern))) else pure false); if __k_if_0 then (pure d) else (do let __k_ca_6 ← (do let __k_ca_5 ← (do let __k_fl_1 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_named_in c d x)); pure (Option.some __k_item_4))))); pure (KoreApp.App f fs __k_ca_5)); pure (KorePattern.App __k_ca_6))) | (KorePattern.And s xs) => (do let __k_ca_11 ← (do let __k_fl_7 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_7 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_10 ← ((__kayo_req_named_in c d x)); pure (Option.some __k_item_10))))); pure (KorePattern.And s __k_ca_11)) | (KorePattern.Rewrites s x y) => (do let __k_ca_12 ← ((__kayo_req_named_in c d x)); let __k_ca_13 ← ((__kayo_req_named_in c d y)); pure (KorePattern.Rewrites s __k_ca_12 __k_ca_13)) | _ => (pure p))
def kayo_named_in_body : kayo_named_inIn → KayoBody kayo_named_inIn kayo_named_inOut Empty kayo_named_inOut
  | .call_named_in c d p => do let v ← __kayo_body_named_in c d p; pure (.ret_named_in v)
def kayo_named_in_step (r : kayo_named_inIn → Outcome kayo_named_inOut) (s : kayo_named_inIn) := (kayo_named_in_body s).run r
theorem kayo_named_in_fuel_mono : FuelMono (runFuel kayo_named_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_named_in_body)
def __kayo_fn_named_in_fuel (fuel : Nat) (c : String) (d : KorePattern) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_named_in_step fuel (.call_named_in c d p) with
  | .ret_named_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_named_in := @__kayo_fn_named_in_fuel
def __kayo_fn_named_in (c : String) (d : KorePattern) (p : KorePattern) : Outcome KorePattern := __kayo_fn_named_in_fuel defaultFuel c d p
end
def __kayo_fn_built_names (ss : (List KoreSentence)) (s : KoreSort) : (List (String × Bool)) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (String × Bool)) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.SymbolDecl (KoreHead.Head n []) args r attrs) => (do let __k_if_4 ← (do let __k_sc_3 ← (if (r == s) then (pure (__kayo_fn_bare attrs "constructor")) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_if_4 then (pure (Option.some (n, (args == ([] : List KoreSort))))) else (pure Option.none)) | _ => (pure Option.none))))) : Id (List (String × Bool)))
@[expose] section
inductive kayo_cover_headIn where
  | call_cover_head (p : KorePattern)
inductive kayo_cover_headOut where
  | ret_cover_head : (Option String) → kayo_cover_headOut
abbrev __kayo_req_cover_head {ε : Type} (p : KorePattern) : KayoBody kayo_cover_headIn kayo_cover_headOut ε (Option String) :=
  KayoBody.bind (KayoBody.request (.call_cover_head p)) fun
    | .ret_cover_head v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cover_head (p : KorePattern) : KayoBody kayo_cover_headIn kayo_cover_headOut Empty (Option String) :=
  (match p with | (KorePattern.Exists _ _ x) => ((__kayo_req_cover_head x)) | (KorePattern.App (KoreApp.App f _ _)) => (pure (Option.some f)) | _ => (pure Option.none))
def kayo_cover_head_body : kayo_cover_headIn → KayoBody kayo_cover_headIn kayo_cover_headOut Empty kayo_cover_headOut
  | .call_cover_head p => do let v ← __kayo_body_cover_head p; pure (.ret_cover_head v)
def kayo_cover_head_step (r : kayo_cover_headIn → Outcome kayo_cover_headOut) (s : kayo_cover_headIn) := (kayo_cover_head_body s).run r
theorem kayo_cover_head_fuel_mono : FuelMono (runFuel kayo_cover_head_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cover_head_body)
def __kayo_fn_cover_head_fuel (fuel : Nat) (p : KorePattern) : Outcome (Option String) := do
  match ← runFuel kayo_cover_head_step fuel (.call_cover_head p) with
  | .ret_cover_head v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cover_head := @__kayo_fn_cover_head_fuel
def __kayo_fn_cover_head (p : KorePattern) : Outcome (Option String) := __kayo_fn_cover_head_fuel defaultFuel p
end
@[expose] section
inductive kayo_cover_partsIn where
  | call_cover_parts (p : KorePattern)
inductive kayo_cover_partsOut where
  | ret_cover_parts : (List KorePattern) → kayo_cover_partsOut
abbrev __kayo_req_cover_parts {ε : Type} (p : KorePattern) : KayoBody kayo_cover_partsIn kayo_cover_partsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_cover_parts p)) fun
    | .ret_cover_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_cover_parts (p : KorePattern) : KayoBody kayo_cover_partsIn kayo_cover_partsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Or _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc x => (do let __k_b_2 ← ((__kayo_req_cover_parts x)); pure (acc ++ __k_b_2))) __k_fi_1) | (KorePattern.Bottom _) => (pure ([] : List KorePattern)) | _ => (pure [p]))
def kayo_cover_parts_body : kayo_cover_partsIn → KayoBody kayo_cover_partsIn kayo_cover_partsOut Empty kayo_cover_partsOut
  | .call_cover_parts p => do let v ← __kayo_body_cover_parts p; pure (.ret_cover_parts v)
def kayo_cover_parts_step (r : kayo_cover_partsIn → Outcome kayo_cover_partsOut) (s : kayo_cover_partsIn) := (kayo_cover_parts_body s).run r
theorem kayo_cover_parts_fuel_mono : FuelMono (runFuel kayo_cover_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_cover_parts_body)
def __kayo_fn_cover_parts_fuel (fuel : Nat) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_cover_parts_step fuel (.call_cover_parts p) with
  | .ret_cover_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_cover_parts := @__kayo_fn_cover_parts_fuel
def __kayo_fn_cover_parts (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_cover_parts_fuel defaultFuel p
end
def __kayo_fn_sole_literal (ss : (List KoreSentence)) (body : KorePattern) : Outcome (Option (String × KorePattern)) :=
  ((do let __k_lv_8 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_cover_parts body)); let __k_fi_1 ← (pure (([] : List (KoreSort × String)), ([] : List (Option String)))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let ds := __k_p1_6; (let hs := __k_p2_7; (let p := __fold_elem; (match p with | (KorePattern.Dv s raw) => (pure ((ds ++ [(s, raw)]), hs)) | _ => (do let __k_t2_5 ← (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_cover_head p)); pure (hs ++ [__k_e_4])); pure (ds, __k_t2_5))))))))) __k_fi_1); (let __k_p1_29 := (__k_lv_8).1; let __k_p2_30 := (__k_lv_8).2; (let lits := __k_p1_29; (let rest := __k_p2_30; (match lits with | [(s, raw)] => (let built := (__kayo_fn_built_names ss s); (do let __k_lv_18 ← (if (rest != ([] : List (Option String))) then (do let __k_fl_10 ← (pure rest); let __k_fi_11 ← (pure true); __k_fl_10.foldlM (fun acc h => (if acc then (do let __k_fl_12 ← (pure built); let __k_fi_13 ← (pure false); __k_fl_12.foldlM (fun __fold_acc __fold_elem => (let b := __fold_acc; (do let __k_lv_15 ← (pure __fold_elem); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let n := __k_p1_16; (if b then pure true else (pure (h == (Option.some n))))))))) __k_fi_13) else pure false)) __k_fi_11) else pure false); (let read := __k_lv_18; (do let __k_scrut_28 ← (do let __k_fl_19 ← (pure built); kayoFilterMapGather (β := (String × Bool)) __k_fl_19 (fun __fold_el_1 => (do let __k_lv_21 ← (pure __fold_el_1); (let __k_p1_26 := (__k_lv_21).1; let __k_p2_27 := (__k_lv_21).2; (let n := __k_p1_26; (do let __k_keep_25 ← (do let __k_nb_24 ← (do let __k_fl_22 ← (pure rest); let __k_fi_23 ← (pure false); __k_fl_22.foldlM (fun acc h => (if acc then pure true else (pure (h == (Option.some n))))) __k_fi_23); pure (!__k_nb_24)); pure (if __k_keep_25 then Option.some __fold_el_1 else Option.none))))))); (match __k_scrut_28 with | [(c, true)] => (if read then (pure (Option.some (c, (KorePattern.Dv s raw)))) else (pure Option.none)) | _ => (pure Option.none)))))) | _ => (pure Option.none)))))) : KayoBody Unit Unit Empty (Option (String × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_left_literals (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (String × KorePattern)) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.Axiom _ (KorePattern.Or s xs) attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (KayoBody.lift (__kayo_fn_sole_literal ss (KorePattern.Or s xs)))) | _ => (pure Option.none))))); (let found := __k_lv_4; (do let __k_fl_5 ← (pure found); let __k_fi_6 ← (pure ss); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_8 ← (pure __fold_elem); (let __k_p1_14 := (__k_lv_8).1; let __k_p2_15 := (__k_lv_8).2; (let c := __k_p1_14; (let d := __k_p2_15; (do let __k_fl_9 ← (pure acc); kayoFilterMapGather (β := KoreSentence) __k_fl_9 (fun __fold_el_4 => (let x := __fold_el_4; (do let __k_item_13 ← (match x with | (KoreSentence.Axiom ps (KorePattern.Rewrites s l r) attrs) => (do let __k_ca_12 ← (KayoBody.lift (__kayo_fn_named_in c d (KorePattern.Rewrites s l r))); pure (KoreSentence.Axiom ps __k_ca_12 attrs)) | _ => (pure x)); pure (Option.some __k_item_13))))))))))) __k_fi_6))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_lone_empty_eqns (funcs : (KayoSet String)) (ss : (List KoreSentence)) (eqns : (KayoMap String (List Eqn))) : Outcome (KayoMap String (List Eqn)) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KoreSort) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom _ body attrs) => (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_if_3 then (pure Option.none) else (KayoBody.lift (__kayo_fn_equated_carrier body))) | _ => (pure Option.none))))); (let ones := __k_lv_4; (if (ones == ([] : List KoreSort)) then (pure eqns) else (do let __k_lv_7 ← (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_one_value_names ss)); let __k_fi_6 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_5.foldlM (fun acc n => (pure (KayoSet.insert acc n))) __k_fi_6); (let valued := __k_lv_7; (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_apart_table ss)); (let split := __k_lv_8; (do let __k_fl_9 ← (pure ss); let __k_fi_10 ← (pure eqns); __k_fl_9.foldlM (fun m s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head f []) [] r _) => (do let __k_if_15 ← (do let __k_sc_14 ← (do let __k_sc_11 ← (if (KayoSet.contains funcs f) then (pure (!(KayoMap.contains m f))) else pure false); if __k_sc_11 then (do let __k_fl_12 ← (pure ones); let __k_fi_13 ← (pure false); __k_fl_12.foldlM (fun b t => (if b then pure true else (pure (t == r)))) __k_fi_13) else pure false); if __k_sc_14 then (KayoBody.lift (__kayo_fn_apart_const_head ss split valued r f ([] : List KoreSort))) else pure false); if __k_if_15 then (pure (KayoMap.insert m f [(Eqn.Eqn (Prio.Known (50 : Int)) (KorePattern.App (KoreApp.App f ([] : List KoreSort) ([] : List KorePattern))) ([] : List KorePattern) (KorePattern.Bottom r) ([] : List KorePattern))])) else (pure m)) | _ => (pure m))) __k_fi_10)))))))) : KayoBody Unit Unit Empty (KayoMap String (List Eqn))).run (fun _ => .timeout)
def __kayo_fn_int_spelled (raw : String) : Outcome Bool :=
  ((do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)); pure (__k_cmp_1 != Option.none)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_literal_names (ss : (List KoreSentence)) : Outcome (List (KoreSort × ((List Int) × String))) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (KoreSort × ((List Int) × String))) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (match x with | (KoreSentence.Axiom _ body attrs) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_stated_body body)); (match __k_scrut_3 with | (KorePattern.Equals _ _ (KorePattern.Dv s a) (KorePattern.Dv _ b)) => (do let __k_if_7 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); if __k_sc_4 then pure true else (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_int_spelled a)); let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_int_spelled b)); pure (__k_cmp_5 == __k_cmp_6))); if __k_if_7 then (pure Option.none) else (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_int_spelled b)); if __k_if_8 then (do let __k_arg_11 ← (do let __k_t2_10 ← (do let __k_t1_9 ← (KayoBody.lift (__kayo_fn_lit_codes a)); pure (__k_t1_9, b)); pure (s, __k_t2_10)); pure (Option.some __k_arg_11)) else (do let __k_arg_14 ← (do let __k_t2_13 ← (do let __k_t1_12 ← (KayoBody.lift (__kayo_fn_lit_codes b)); pure (__k_t1_12, a)); pure (s, __k_t2_13)); pure (Option.some __k_arg_14)))) | _ => (pure Option.none))) | _ => (pure Option.none))))) : KayoBody Unit Unit Empty (List (KoreSort × ((List Int) × String)))).run (fun _ => .timeout)
def __kayo_fn_sort_admits (general : KoreSort) (s : KoreSort) : Bool :=
  Id.run ((if (general == s) then pure true else (match general with | (KoreSort.Var _) => (pure true) | _ => (pure false))) : Id Bool)
@[expose] section
inductive kayo_with_namesIn where
  | call_with_names (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern)
inductive kayo_with_namesOut where
  | ret_with_names : KorePattern → kayo_with_namesOut
abbrev __kayo_req_with_names {ε : Type} (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) : KayoBody kayo_with_namesIn kayo_with_namesOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_with_names ints names p)) fun
    | .ret_with_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_with_names (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) : KayoBody kayo_with_namesIn kayo_with_namesOut Empty KorePattern :=
  (match p with | (KorePattern.Dv (KoreSort.App n []) raw) => (if (KayoSet.contains ints n) then (do let __k_fl_0 ← (pure names); let __k_fi_1 ← (pure p); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let s := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let codes := __k_p1_8; (let v := __k_p2_9; (do let __k_if_5 ← (if (__kayo_fn_sort_admits s (KoreSort.App n ([] : List KoreSort))) then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (codes == __k_cmp_4)) else pure false); if __k_if_5 then (pure (KorePattern.Dv (KoreSort.App n ([] : List KoreSort)) v)) else (pure acc)))))))))) __k_fi_1) else (pure p)) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_ca_15 ← (do let __k_ca_14 ← (do let __k_fl_10 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_13 ← ((__kayo_req_with_names ints names x)); pure (Option.some __k_item_13))))); pure (KoreApp.App f fs __k_ca_14)); pure (KorePattern.App __k_ca_15)) | (KorePattern.And s xs) => (do let __k_ca_20 ← (do let __k_fl_16 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_16 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_19 ← ((__kayo_req_with_names ints names x)); pure (Option.some __k_item_19))))); pure (KorePattern.And s __k_ca_20)) | (KorePattern.Rewrites s x y) => (do let __k_ca_21 ← ((__kayo_req_with_names ints names x)); let __k_ca_22 ← ((__kayo_req_with_names ints names y)); pure (KorePattern.Rewrites s __k_ca_21 __k_ca_22)) | (KorePattern.Implies s x y) => (do let __k_ca_23 ← ((__kayo_req_with_names ints names x)); let __k_ca_24 ← ((__kayo_req_with_names ints names y)); pure (KorePattern.Implies s __k_ca_23 __k_ca_24)) | (KorePattern.Equals a r x y) => (do let __k_ca_25 ← ((__kayo_req_with_names ints names x)); let __k_ca_26 ← ((__kayo_req_with_names ints names y)); pure (KorePattern.Equals a r __k_ca_25 __k_ca_26)) | _ => (pure p))
def kayo_with_names_body : kayo_with_namesIn → KayoBody kayo_with_namesIn kayo_with_namesOut Empty kayo_with_namesOut
  | .call_with_names ints names p => do let v ← __kayo_body_with_names ints names p; pure (.ret_with_names v)
def kayo_with_names_step (r : kayo_with_namesIn → Outcome kayo_with_namesOut) (s : kayo_with_namesIn) := (kayo_with_names_body s).run r
theorem kayo_with_names_fuel_mono : FuelMono (runFuel kayo_with_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_with_names_body)
def __kayo_fn_with_names_fuel (fuel : Nat) (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_with_names_step fuel (.call_with_names ints names p) with
  | .ret_with_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_with_names := @__kayo_fn_with_names_fuel
def __kayo_fn_with_names (ints : (KayoSet String)) (names : (List (KoreSort × ((List Int) × String)))) (p : KorePattern) : Outcome KorePattern := __kayo_fn_with_names_fuel defaultFuel ints names p
end
def __kayo_fn_named_literals (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_literal_names ss)); (let names := __k_lv_0; (if (names == ([] : List (KoreSort × ((List Int) × String)))) then (pure ss) else (do let __k_lv_5 ← (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun acc x => (match x with | (KoreSentence.HookedSortDecl n _ attrs) => (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_hook_name attrs)); pure (__k_cmp_3 == (Option.some "INT.Int"))); if __k_if_4 then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_2); (let ints := __k_lv_5; (do let __k_fl_6 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_6 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_11 ← (match x with | (KoreSentence.Axiom ps (KorePattern.Rewrites s l r) attrs) => (do let __k_ca_9 ← (KayoBody.lift (__kayo_fn_with_names ints names (KorePattern.Rewrites s l r))); pure (KoreSentence.Axiom ps __k_ca_9 attrs)) | (KoreSentence.Axiom ps (KorePattern.Implies s l r) attrs) => (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_with_names ints names (KorePattern.Implies s l r))); pure (KoreSentence.Axiom ps __k_ca_10 attrs)) | _ => (pure x)); pure (Option.some __k_item_11)))))))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_overload_faced (l : KorePattern) (r : KorePattern) (attrs : (List KoreApp)) : Bool :=
  Id.run ((do let __k_lv_0 ← (match l with | (KorePattern.App (KoreApp.App "inj" (_ :: [_]) [(KorePattern.App (KoreApp.App h _ _))])) => (pure (Option.some h)) | (KorePattern.App (KoreApp.App h _ _)) => (pure (Option.some h)) | _ => (pure Option.none)); (let lf := __k_lv_0; (let __k_scrut_1 := (lf, r); (match __k_scrut_1 with | ((Option.some f), (KorePattern.App (KoreApp.App g _ _))) => (if (f == g) then pure true else (do let __k_nb_5 ← (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc a => (if acc then pure true else (match a with | (KoreApp.App n _ ((KorePattern.App (KoreApp.App wide _ _)) :: [(KorePattern.App (KoreApp.App narrow _ _))])) => (do let __k_sc_4 ← (if (n == "symbol-overload") then (pure (wide == g)) else pure false); if __k_sc_4 then (pure (narrow == f)) else pure false) | _ => (pure false)))) __k_fi_3); pure (!__k_nb_5))) | _ => (pure true))))) : Id Bool)
@[expose] section
inductive kayo_face_overloadIn where
  | call_face_overload (p : KorePattern) (attrs : (List KoreApp))
inductive kayo_face_overloadOut where
  | ret_face_overload : KorePattern → kayo_face_overloadOut
abbrev __kayo_req_face_overload {ε : Type} (p : KorePattern) (attrs : (List KoreApp)) : KayoBody kayo_face_overloadIn kayo_face_overloadOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_face_overload p attrs)) fun
    | .ret_face_overload v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_face_overload (p : KorePattern) (attrs : (List KoreApp)) : KayoBody kayo_face_overloadIn kayo_face_overloadOut Empty KorePattern :=
  (match p with | (KorePattern.Equals a t l r) => (if (__kayo_fn_overload_faced l r attrs) then (pure p) else (pure (KorePattern.Equals a t r l))) | (KorePattern.Forall s x body) => (do let __k_ca_0 ← ((__kayo_req_face_overload body attrs)); pure (KorePattern.Forall s x __k_ca_0)) | (KorePattern.And s xs) => (do let __k_ca_5 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_face_overload x attrs)); pure (Option.some __k_item_4))))); pure (KorePattern.And s __k_ca_5)) | _ => (pure p))
def kayo_face_overload_body : kayo_face_overloadIn → KayoBody kayo_face_overloadIn kayo_face_overloadOut Empty kayo_face_overloadOut
  | .call_face_overload p attrs => do let v ← __kayo_body_face_overload p attrs; pure (.ret_face_overload v)
def kayo_face_overload_step (r : kayo_face_overloadIn → Outcome kayo_face_overloadOut) (s : kayo_face_overloadIn) := (kayo_face_overload_body s).run r
theorem kayo_face_overload_fuel_mono : FuelMono (runFuel kayo_face_overload_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_face_overload_body)
def __kayo_fn_face_overload_fuel (fuel : Nat) (p : KorePattern) (attrs : (List KoreApp)) : Outcome KorePattern := do
  match ← runFuel kayo_face_overload_step fuel (.call_face_overload p attrs) with
  | .ret_face_overload v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_face_overload := @__kayo_fn_face_overload_fuel
def __kayo_fn_face_overload (p : KorePattern) (attrs : (List KoreApp)) : Outcome KorePattern := __kayo_fn_face_overload_fuel defaultFuel p attrs
end
def __kayo_fn_overloads_faced (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← (match x with | (KoreSentence.Axiom ps body attrs) => (if (__kayo_fn_has_attr attrs "symbol-overload") then (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_face_overload body attrs)); pure (KoreSentence.Axiom ps __k_ca_3 attrs)) else (pure x)) | _ => (pure x)); pure (Option.some __k_item_4))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_drop_one_str (xs : (List String)) (target : String) : (List String) :=
  Id.run ((do let __k_lv_7 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (([] : List String), false)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let acc := __k_p1_5; (let dropped := __k_p2_6; (let x := __fold_elem; (do let __k_if_4 ← (if (!dropped) then (pure (x == target)) else pure false); if __k_if_4 then (pure (acc, true)) else (pure ((acc ++ [x]), dropped))))))))) __k_fi_1); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let out := __k_p1_8; (pure out)))) : Id (List String))
def __kayo_fn_plain_fn_eq_target (funcs : (KayoSet String)) (eqns : (KayoMap String (List Eqn))) (body : KorePattern) : Outcome (Option KorePattern) :=
  ((do let __k_lv_2 ← (match body with | (KorePattern.Equals a r l rhs) => (pure (Option.some (a, (r, (l, rhs))))) | (KorePattern.Implies _ req (KorePattern.Equals a r l rhs)) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_flatten_and req)); pure (__k_cmp_0 == ([] : List KorePattern))); if __k_if_1 then (pure (Option.some (a, (r, (l, rhs))))) else (pure Option.none)) | _ => (pure Option.none)); (let eq := __k_lv_2; (match eq with | (Option.some (a, (r, (lhs, rhs)))) => (do let __k_if_4 ← (if (!(__kayo_fn_is_app lhs)) then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_has_vars rhs)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_plain lhs)); (let pl := __k_lv_5; (match pl with | (KorePattern.App (KoreApp.App f [] _)) => (do let __k_if_7 ← (if (KayoSet.contains funcs f) then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_has_vars pl)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (let __k_scrut_8 := (KayoMap.getOr eqns f ([] : List Eqn)); (match __k_scrut_8 with | [(Eqn.Eqn _ elhs [] erhs [])] => (do let __k_if_10 ← (if (elhs == pl) then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_has_vars erhs)); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure (Option.some (KorePattern.Equals a r erhs rhs))) else (pure Option.none)) | _ => (pure Option.none))) else (pure Option.none)) | _ => (pure Option.none)))) else (pure Option.none)) | Option.none => (pure Option.none)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_resolve_plain_fn_eqs (funcs : (KayoSet String)) (eqns : (KayoMap String (List Eqn))) (unread : (List String)) (flat : (List KoreSentence)) : Outcome ((List String) × (List KoreSentence)) :=
  ((if (!(__kayo_fn_has unread UNREAD_AXIOM)) then (pure (unread, flat)) else (do let __k_fl_0 ← (pure flat); let __k_fi_1 ← (pure (unread, ([] : List KoreSentence))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let u := __k_p1_6; (let acc := __k_p2_7; (let s := __fold_elem; (match s with | (KoreSentence.Axiom ps body attrs) => (do let __k_if_4 ← (if (attrs == ([] : List KoreApp)) then (pure (__kayo_fn_has u UNREAD_AXIOM)) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_plain_fn_eq_target funcs eqns body)); (match __k_scrut_5 with | (Option.some eq_pat) => (pure ((__kayo_fn_drop_one_str u UNREAD_AXIOM), (acc ++ [(KoreSentence.Axiom ps eq_pat attrs)]))) | Option.none => (pure (u, (acc ++ [s]))))) else (pure (u, (acc ++ [s])))) | _ => (pure (u, (acc ++ [s])))))))))) __k_fi_1)) : KayoBody Unit Unit Empty ((List String) × (List KoreSentence))).run (fun _ => .timeout)
def __kayo_fn_rule_ends (ss : (List KoreSentence)) : (List (KorePattern × KorePattern)) :=
  Id.run ((do let __k_fl_0 ← (pure ss); kayoFilterMapGather (β := (KorePattern × KorePattern)) __k_fl_0 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom _ (KorePattern.Rewrites _ l r) _) => (pure (Option.some (l, r))) | _ => (pure Option.none))))) : Id (List (KorePattern × KorePattern)))
def __kayo_fn_either (o : (Option KorePattern)) (p : KorePattern) : KorePattern :=
  (match o with | (Option.some q) => q | Option.none => p)
def __kayo_fn_pairs_in_order (xs : (List KorePattern)) (ys : (List KorePattern)) (zs : (List KorePattern)) : Bool :=
  Id.run ((do let __k_lv_10 ← (do let __k_fl_0 ← (pure zs); let __k_fi_1 ← (pure (true, (xs, ys))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_6 := (__k_lv_2).1; let __k_p2_7 := (__k_lv_2).2; (let good := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let ls := __k_p1_8; (let rs := __k_p2_9; (let z := __fold_elem; (let __k_scrut_4 := (ls, rs); (match __k_scrut_4 with | ((x :: lr), (y :: rr)) => (do let __k_t1_5 ← (if good then (match z with | (KorePattern.And _ (a :: [b])) => (if (a == x) then (pure (b == y)) else pure false) | _ => (pure false)) else pure false); pure (__k_t1_5, (lr, rr))) | _ => (pure (false, (([] : List KorePattern), ([] : List KorePattern)))))))))))))) __k_fi_1); (let __k_p1_12 := (__k_lv_10).1; let __k_p2_13 := (__k_lv_10).2; (let ok := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let spare_xs := __k_p1_14; (let spare_ys := __k_p2_15; (do let __k_sc_11 ← (if ok then (pure (spare_xs == ([] : List KorePattern))) else pure false); if __k_sc_11 then (pure (spare_ys == ([] : List KorePattern))) else pure false))))))) : Id Bool)
def __kayo_fn_unit_erratum (names : (KayoSet String)) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.Not _ _) => (let __k_scrut_0 := (__kayo_fn_apart_heads p); (match __k_scrut_0 with | (Option.some (f, ([], (g, [])))) => (if (KayoSet.contains names f) then pure true else (pure (KayoSet.contains names g))) | _ => (pure false))) | (KorePattern.Implies _ (KorePattern.And _ ((KorePattern.App (KoreApp.App f [] xs)) :: [(KorePattern.App (KoreApp.App _ _ ys))])) (KorePattern.App (KoreApp.App _ _ zs))) => (if (KayoSet.contains names f) then (let __k_scrut_1 := (__kayo_fn_injective_app p); (match __k_scrut_1 with | (Option.some _) => (pure (__kayo_fn_pairs_in_order xs ys zs)) | Option.none => (pure false))) else pure false) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_unit_settledIn where
  | call_unit_settled (units : (KayoMap String String)) (p : KorePattern)
inductive kayo_unit_settledOut where
  | ret_unit_settled : KorePattern → kayo_unit_settledOut
abbrev __kayo_req_unit_settled {ε : Type} (units : (KayoMap String String)) (p : KorePattern) : KayoBody kayo_unit_settledIn kayo_unit_settledOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_unit_settled units p)) fun
    | .ret_unit_settled v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unit_settled (units : (KayoMap String String)) (p : KorePattern) : KayoBody kayo_unit_settledIn kayo_unit_settledOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_unit_settled units x)); pure (Option.some __k_item_3))))); (let xs := __k_lv_4; (pure (__kayo_fn_either (__kayo_fn_unit_value units f xs) (KorePattern.App (KoreApp.App f ss xs)))))) | (KorePattern.Not s x) => (do let __k_ca_5 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Not s __k_ca_5)) | (KorePattern.And s xs) => (do let __k_ca_10 ← (do let __k_fl_6 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_9 ← ((__kayo_req_unit_settled units x)); pure (Option.some __k_item_9))))); pure (KorePattern.And s __k_ca_10)) | (KorePattern.Or s xs) => (do let __k_ca_15 ← (do let __k_fl_11 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_11 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_item_14 ← ((__kayo_req_unit_settled units x)); pure (Option.some __k_item_14))))); pure (KorePattern.Or s __k_ca_15)) | (KorePattern.Implies s x y) => (do let __k_ca_16 ← ((__kayo_req_unit_settled units x)); let __k_ca_17 ← ((__kayo_req_unit_settled units y)); pure (KorePattern.Implies s __k_ca_16 __k_ca_17)) | (KorePattern.Iff s x y) => (do let __k_ca_18 ← ((__kayo_req_unit_settled units x)); let __k_ca_19 ← ((__kayo_req_unit_settled units y)); pure (KorePattern.Iff s __k_ca_18 __k_ca_19)) | (KorePattern.Ceil a r x) => (do let __k_ca_20 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Ceil a r __k_ca_20)) | (KorePattern.Floor a r x) => (do let __k_ca_21 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Floor a r __k_ca_21)) | (KorePattern.Equals a r x y) => (do let __k_ca_22 ← ((__kayo_req_unit_settled units x)); let __k_ca_23 ← ((__kayo_req_unit_settled units y)); pure (KorePattern.Equals a r __k_ca_22 __k_ca_23)) | (KorePattern.In a r x y) => (do let __k_ca_24 ← ((__kayo_req_unit_settled units x)); let __k_ca_25 ← ((__kayo_req_unit_settled units y)); pure (KorePattern.In a r __k_ca_24 __k_ca_25)) | (KorePattern.Next s x) => (do let __k_ca_26 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Next s __k_ca_26)) | (KorePattern.Rewrites s x y) => (do let __k_ca_27 ← ((__kayo_req_unit_settled units x)); let __k_ca_28 ← ((__kayo_req_unit_settled units y)); pure (KorePattern.Rewrites s __k_ca_27 __k_ca_28)) | (KorePattern.Exists s v x) => (do let __k_ca_29 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Exists s v __k_ca_29)) | (KorePattern.Forall s v x) => (do let __k_ca_30 ← ((__kayo_req_unit_settled units x)); pure (KorePattern.Forall s v __k_ca_30)) | _ => (pure p))
def kayo_unit_settled_body : kayo_unit_settledIn → KayoBody kayo_unit_settledIn kayo_unit_settledOut Empty kayo_unit_settledOut
  | .call_unit_settled units p => do let v ← __kayo_body_unit_settled units p; pure (.ret_unit_settled v)
def kayo_unit_settled_step (r : kayo_unit_settledIn → Outcome kayo_unit_settledOut) (s : kayo_unit_settledIn) := (kayo_unit_settled_body s).run r
theorem kayo_unit_settled_fuel_mono : FuelMono (runFuel kayo_unit_settled_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unit_settled_body)
def __kayo_fn_unit_settled_fuel (fuel : Nat) (units : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_unit_settled_step fuel (.call_unit_settled units p) with
  | .ret_unit_settled v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unit_settled := @__kayo_fn_unit_settled_fuel
def __kayo_fn_unit_settled (units : (KayoMap String String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_unit_settled_fuel defaultFuel units p
end
def __kayo_fn_unit_law_applied (units : (KayoMap String String)) (low : (KayoMap String String)) (aliases : (KayoMap String AliasDef)) (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_if_0 ← (if (units == (KayoMap.empty : KayoMap String String)) then (pure (low == (KayoMap.empty : KayoMap String String))) else pure false); if __k_if_0 then (pure ss) else (do let __k_lv_7 ← (do let __k_fl_1 ← (pure ((units).entries ++ (low).entries)); let __k_fi_2 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let n := __k_p1_5; (pure (KayoSet.insert acc n))))))) __k_fi_2); (let names := __k_lv_7; (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_closed_aliases aliases)); (let closed := __k_lv_8; (do let __k_fl_9 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_9 (fun __fold_el_1 => (let s := __fold_el_1; (match s with | (KoreSentence.Axiom ps body attrs) => (do let __k_lv_13 ← (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_expand_aliases aliases closed body)); pure (__kayo_fn_either __k_arg_12 body)); (let plain := __k_lv_13; (do let __k_if_14 ← (if (ps == ([] : List String)) then (pure (__kayo_fn_unit_erratum names plain)) else pure false); if __k_if_14 then (pure Option.none) else (do let __k_arg_16 ← (do let __k_ca_15 ← (KayoBody.lift (__kayo_fn_unit_settled units body)); pure (KoreSentence.Axiom ps __k_ca_15 attrs)); pure (Option.some __k_arg_16))))) | _ => (pure (Option.some s))))))))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_unit_reads (units : (KayoMap String String)) (ss : (List KoreSentence)) : Outcome Bool :=
  ((if (units != (KayoMap.empty : KayoMap String String)) then (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Rewrites _ _ _) _) => (pure false) | (KoreSentence.Axiom _ body _) => (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_unit_settled units body)); pure (__k_cmp_2 != body)) | _ => (pure false)))) __k_fi_1) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_off_single (heads : (List String)) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.ElemVar _), (KorePattern.App (KoreApp.App f fs _))) => (do let __k_fl_1 ← (pure heads); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc h => (if acc then pure true else (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (h == __k_cmp_3)))) __k_fi_2) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_unmet_inIn where
  | call_unmet_in (heads : (List String)) (p : KorePattern)
inductive kayo_unmet_inOut where
  | ret_unmet_in : KorePattern → kayo_unmet_inOut
abbrev __kayo_req_unmet_in {ε : Type} (heads : (List String)) (p : KorePattern) : KayoBody kayo_unmet_inIn kayo_unmet_inOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_unmet_in heads p)) fun
    | .ret_unmet_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unmet_in (heads : (List String)) (p : KorePattern) : KayoBody kayo_unmet_inIn kayo_unmet_inOut Empty KorePattern :=
  (match p with | (KorePattern.Equals _ r x y) => (do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_off_single heads x y)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_off_single heads y x))); if __k_if_1 then (pure (KorePattern.Bottom r)) else (pure p)) | (KorePattern.Not s x) => (do let __k_ca_2 ← ((__kayo_req_unmet_in heads x)); pure (KorePattern.Not s __k_ca_2)) | (KorePattern.And s xs) => (do let __k_ca_7 ← (do let __k_fl_3 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_3 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_6 ← ((__kayo_req_unmet_in heads x)); pure (Option.some __k_item_6))))); pure (KorePattern.And s __k_ca_7)) | (KorePattern.Implies s x y) => (do let __k_ca_8 ← ((__kayo_req_unmet_in heads x)); pure (KorePattern.Implies s __k_ca_8 y)) | (KorePattern.Rewrites s x y) => (do let __k_ca_9 ← ((__kayo_req_unmet_in heads x)); pure (KorePattern.Rewrites s __k_ca_9 y)) | _ => (pure p))
def kayo_unmet_in_body : kayo_unmet_inIn → KayoBody kayo_unmet_inIn kayo_unmet_inOut Empty kayo_unmet_inOut
  | .call_unmet_in heads p => do let v ← __kayo_body_unmet_in heads p; pure (.ret_unmet_in v)
def kayo_unmet_in_step (r : kayo_unmet_inIn → Outcome kayo_unmet_inOut) (s : kayo_unmet_inIn) := (kayo_unmet_in_body s).run r
theorem kayo_unmet_in_fuel_mono : FuelMono (runFuel kayo_unmet_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unmet_in_body)
def __kayo_fn_unmet_in_fuel (fuel : Nat) (heads : (List String)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_unmet_in_step fuel (.call_unmet_in heads p) with
  | .ret_unmet_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unmet_in := @__kayo_fn_unmet_in_fuel
def __kayo_fn_unmet_in (heads : (List String)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_unmet_in_fuel defaultFuel heads p
end
def __kayo_fn_unmet_equalities (resolved : (KayoMap String String)) (ss : (List KoreSentence)) : Outcome (List KoreSentence) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_never_one ss (!(__kayo_fn_counts_open resolved)))); (let heads := __k_lv_0; (if (heads == ([] : List String)) then (pure ss) else (do let __k_fl_1 ← (pure ss); kayoFilterMapGather (β := KoreSentence) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_6 ← (match x with | (KoreSentence.Axiom ps (KorePattern.Rewrites s l r) attrs) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_unmet_in heads (KorePattern.Rewrites s l r))); pure (KoreSentence.Axiom ps __k_ca_4 attrs)) | (KoreSentence.Axiom ps (KorePattern.Implies s l r) attrs) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_unmet_in heads (KorePattern.Implies s l r))); pure (KoreSentence.Axiom ps __k_ca_5 attrs)) | _ => (pure x)); pure (Option.some __k_item_6)))))))) : KayoBody Unit Unit Empty (List KoreSentence)).run (fun _ => .timeout)
def __kayo_fn_beside_top (p : KorePattern) : KorePattern :=
  (match p with | (KorePattern.And _ ((KorePattern.Top _) :: [(KorePattern.Dv s raw)])) => (KorePattern.Dv s raw) | (KorePattern.And _ ((KorePattern.Dv s raw) :: [(KorePattern.Top _)])) => (KorePattern.Dv s raw) | _ => p)
def __kayo_fn_untopped (x : KoreSentence) : KoreSentence :=
  (match x with | (KoreSentence.Axiom ps (KorePattern.Equals s t (KorePattern.Dv d raw) r) attrs) => (KoreSentence.Axiom ps (KorePattern.Equals s t (KorePattern.Dv d raw) (__kayo_fn_beside_top r)) attrs) | (KoreSentence.Axiom ps (KorePattern.Equals s t l (KorePattern.Dv d raw)) attrs) => (KoreSentence.Axiom ps (KorePattern.Equals s t (__kayo_fn_beside_top l) (KorePattern.Dv d raw)) attrs) | _ => x)
@[expose] def __kayo_fn_build_theory (nmods : (List KoreModule)) (root : String) (mode : KoreMode) (resolved : (KayoMap String String)) (start : KorePattern) : Outcome Built :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_scope_sentences nmods root)); (let written := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_word_table written start resolved)); (let words := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_literal_ticket words resolved written start)); (match __k_scrut_2 with | (Option.some t) => (pure (Built.Stop (KoreEnd.Unsupported t))) | Option.none => (do let __k_lv_6 ← (do let __k_fl_3 ← (KayoBody.lift (__kayo_fn_respell_sentences words resolved written)); kayoFilterMapGather (β := KoreSentence) __k_fl_3 (fun __fold_el_1 => (let x := __fold_el_1; (pure (Option.some (__kayo_fn_untopped x)))))); (let respelt := __k_lv_6; (let sig := (__kayo_fn_sig_of_module nmods root); (let aliases := (__kayo_fn_alias_table respelt); (do let __k_lv_15 ← (do let __k_arg_14 ← (do let __k_arg_13 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_low_unit_table respelt)); let __k_arg_10 ← (KayoBody.lift (__kayo_fn_overloads_faced respelt)); KayoBody.lift (__kayo_fn_unit_law_applied (__kayo_fn_unit_table respelt) __k_arg_9 aliases __k_arg_10)); KayoBody.lift (__kayo_fn_unmet_equalities resolved __k_arg_11)); KayoBody.lift (__kayo_fn_left_literals __k_arg_12)); KayoBody.lift (__kayo_fn_named_literals __k_arg_13)); KayoBody.lift (__kayo_fn_apart_floors __k_arg_14)); (let ss := __k_lv_15; (let funcs := (__kayo_fn_function_names ss resolved); (let ends := (__kayo_fn_rule_ends ss); (do let __k_lv_31 ← (do let __k_sf_18 ← (KayoLift.kLift (__kayo_fn_hook_table ss)); let __k_sf_25 ← (do let __k_fl_19 ← (pure ends); let __k_fi_20 ← (pure [start]); __k_fl_19.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_22 ← (pure __fold_elem); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let l := __k_p1_23; (let r := __k_p2_24; (pure ((acc ++ [l]) ++ [r])))))))) __k_fi_20); let __k_sf_26 ← (KayoBody.lift (__kayo_fn_total_table ss resolved)); let __k_sf_29 ← (do let __k_fl_27 ← (pure ss); let __k_fi_28 ← (pure (KayoSet.empty : KayoSet String)); __k_fl_27.foldlM (fun acc s => (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) [] _ attrs) => (if (attrs == ([] : List KoreApp)) then (pure (KayoSet.insert acc n)) else (pure acc)) | _ => (pure acc))) __k_fi_28); let __k_sf_30 ← (KayoBody.lift (__kayo_fn_imp_eqn_heads funcs ss)); pure ({ sig := sig, funcs := funcs, ctors := (__kayo_fn_constructor_names ss), hooks := __k_sf_18, injections := (__kayo_fn_cast_names ss), resolved := resolved, start := start, live := __k_sf_25, steps := ends, valued := __k_sf_26, bare_consts := __k_sf_29, imp_eqns := __k_sf_30 } : Reader)); (let rd := __k_lv_31; (do let __k_scrut_33 ← (do let __k_arg_32 ← (KayoBody.lift (__kayo_fn_closed_aliases aliases)); KayoBody.lift (__kayo_fn_collect rd aliases __k_arg_32 ss)); (match __k_scrut_33 with | (Collected.Collected rules eqns bottom unread flat aside) => (do let __k_lv_34 ← (KayoBody.lift (__kayo_fn_resolve_plain_fn_eqs funcs eqns unread flat)); (let __k_p1_37 := (__k_lv_34).1; let __k_p2_38 := (__k_lv_34).2; (let unread2 := __k_p1_37; (let flat2 := __k_p2_38; (do let __k_arg_35 ← (KayoBody.lift (__kayo_fn_lone_empty_eqns funcs flat2 eqns)); let __k_arg_36 ← (KayoBody.lift (__kayo_fn_unit_reads (__kayo_fn_unit_table respelt) respelt)); KayoBody.lift (__kayo_fn_assemble (sig).symbols funcs ss flat2 aside rules __k_arg_35 bottom unread2 mode resolved words __k_arg_36)))))))))))))))))))))))) : KayoBody Unit Unit Empty Built).run (fun _ => .timeout)

theorem subst_sort_pat_raw_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_subst_sort_pat_step (__k + 1) (.call_subst_sort_pat ps xs p) =
      tagOutcome kayo_subst_sort_patOut.ret_subst_sort_pat (KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) kayo_subst_sort_patOut.ret_subst_sort_pat

theorem subst_sort_pat_succ (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_subst_sort_pat_fuel (__k + 1) ps xs p = KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) := by
  unfold __kayo_fn_subst_sort_pat_fuel
  rw [subst_sort_pat_raw_succ]
  cases KayoProg.run (__kayo_body_subst_sort_pat ps xs p) (runFuel kayo_subst_sort_pat_step __k) <;> rfl

theorem subst_sort_pat_dispatch (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_subst_sort_pat_step __k (.call_subst_sort_pat ps xs p) = tagOutcome kayo_subst_sort_patOut.ret_subst_sort_pat (__kayo_fn_subst_sort_pat_fuel __k ps xs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [subst_sort_pat_raw_succ, subst_sort_pat_succ]

theorem subst_sort_pat_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_subst_sort_pat (ε := ε) ps xs p) (runFuel kayo_subst_sort_pat_step __k) =
      match __kayo_fn_subst_sort_pat_fuel __k ps xs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_subst_sort_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, subst_sort_pat_dispatch]
  cases __kayo_fn_subst_sort_pat_fuel __k ps xs p <;> rfl

theorem subst_sort_pat_request_run (__k : Nat) (ps : (List String)) (xs : (List KoreSort)) (p : KorePattern) :
    KayoProg.run (__kayo_req_subst_sort_pat (ε := Empty) ps xs p) (runFuel kayo_subst_sort_pat_step __k) = __kayo_fn_subst_sort_pat_fuel __k ps xs p := by
  unfold KayoProg.run
  rw [subst_sort_pat_request_eval]
  cases __kayo_fn_subst_sort_pat_fuel __k ps xs p <;> rfl

end KayoSpec
