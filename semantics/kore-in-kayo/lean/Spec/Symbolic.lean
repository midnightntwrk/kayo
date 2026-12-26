module
public import Spec.Types
public import Spec.Ast
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_marked_name (n : String) : Bool :=
  Id.run ((if (kayoStrStartsWith n START_MARK) then pure true else (pure (kayoStrStartsWith n FRESH_MARK))) : Id Bool)
@[expose] section
inductive kayo_bound_overIn where
  | call_bound_over (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern)
inductive kayo_bound_overOut where
  | ret_bound_over : KorePattern → kayo_bound_overOut
abbrev __kayo_req_bound_over {ε : Type} (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) : KayoBody kayo_bound_overIn kayo_bound_overOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_bound_over s vs p)) fun
    | .ret_bound_over v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bound_over (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) : KayoBody kayo_bound_overIn kayo_bound_overOut Empty KorePattern :=
  (match vs with | [] => (pure p) | (v :: rest) => (do let __k_ca_0 ← ((__kayo_req_bound_over s rest p)); pure (KorePattern.Exists s v __k_ca_0)))
def kayo_bound_over_body : kayo_bound_overIn → KayoBody kayo_bound_overIn kayo_bound_overOut Empty kayo_bound_overOut
  | .call_bound_over s vs p => do let v ← __kayo_body_bound_over s vs p; pure (.ret_bound_over v)
def kayo_bound_over_step (r : kayo_bound_overIn → Outcome kayo_bound_overOut) (s : kayo_bound_overIn) := (kayo_bound_over_body s).run r
theorem kayo_bound_over_fuel_mono : FuelMono (runFuel kayo_bound_over_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bound_over_body)
def __kayo_fn_bound_over_fuel (fuel : Nat) (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_bound_over_step fuel (.call_bound_over s vs p) with
  | .ret_bound_over v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bound_over := @__kayo_fn_bound_over_fuel
def __kayo_fn_bound_over (s : KoreSort) (vs : (List KoreElemVar)) (p : KorePattern) : Outcome KorePattern := __kayo_fn_bound_over_fuel defaultFuel s vs p
end
@[expose] section
inductive kayo_has_markedIn where
  | call_has_marked (p : KorePattern)
inductive kayo_has_markedOut where
  | ret_has_marked : Bool → kayo_has_markedOut
abbrev __kayo_req_has_marked {ε : Type} (p : KorePattern) : KayoBody kayo_has_markedIn kayo_has_markedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_marked p)) fun
    | .ret_has_marked v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_marked (p : KorePattern) : KayoBody kayo_has_markedIn kayo_has_markedOut Empty Bool :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n _)) => (pure (__kayo_fn_marked_name n)) | _ => (do let __k_fl_0 ← (pure (__kayo_fn_direct_children p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_has_marked x)))) __k_fi_1))
def kayo_has_marked_body : kayo_has_markedIn → KayoBody kayo_has_markedIn kayo_has_markedOut Empty kayo_has_markedOut
  | .call_has_marked p => do let v ← __kayo_body_has_marked p; pure (.ret_has_marked v)
def kayo_has_marked_step (r : kayo_has_markedIn → Outcome kayo_has_markedOut) (s : kayo_has_markedIn) := (kayo_has_marked_body s).run r
theorem kayo_has_marked_fuel_mono : FuelMono (runFuel kayo_has_marked_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_marked_body)
def __kayo_fn_has_marked_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_has_marked_step fuel (.call_has_marked p) with
  | .ret_has_marked v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_marked := @__kayo_fn_has_marked_fuel
def __kayo_fn_has_marked (p : KorePattern) : Outcome Bool := __kayo_fn_has_marked_fuel defaultFuel p
end
@[expose] section
inductive kayo_open_vars_m8symbolicIn where
  | call_open_vars_m8symbolic (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar))
inductive kayo_open_vars_m8symbolicOut where
  | ret_open_vars_m8symbolic : (List KoreElemVar) → kayo_open_vars_m8symbolicOut
abbrev __kayo_req_open_vars_m8symbolic {ε : Type} (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : KayoBody kayo_open_vars_m8symbolicIn kayo_open_vars_m8symbolicOut ε (List KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_open_vars_m8symbolic p bound acc)) fun
    | .ret_open_vars_m8symbolic v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_vars_m8symbolic (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : KayoBody kayo_open_vars_m8symbolicIn kayo_open_vars_m8symbolicOut Empty (List KoreElemVar) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (let v := (KoreElemVar.ElemVar n s); (do let __k_if_7 ← (do let __k_sc_4 ← (do let __k_fl_1 ← (pure bound); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun b k => (if b then pure true else (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_3)))) __k_fi_2); if __k_sc_4 then pure true else (do let __k_fl_5 ← (pure acc); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_6)); if __k_if_7 then (pure acc) else (pure (acc ++ [v])))) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_9 ← (do let __k_e_8 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_8])); (__kayo_req_open_vars_m8symbolic x __k_arg_9 acc)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_11 ← (do let __k_e_10 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (bound ++ [__k_e_10])); (__kayo_req_open_vars_m8symbolic x __k_arg_11 acc)) | _ => (do let __k_fl_12 ← (pure (__kayo_fn_direct_children p)); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun a x => ((__kayo_req_open_vars_m8symbolic x bound a))) __k_fi_13))
def kayo_open_vars_m8symbolic_body : kayo_open_vars_m8symbolicIn → KayoBody kayo_open_vars_m8symbolicIn kayo_open_vars_m8symbolicOut Empty kayo_open_vars_m8symbolicOut
  | .call_open_vars_m8symbolic p bound acc => do let v ← __kayo_body_open_vars_m8symbolic p bound acc; pure (.ret_open_vars_m8symbolic v)
def kayo_open_vars_m8symbolic_step (r : kayo_open_vars_m8symbolicIn → Outcome kayo_open_vars_m8symbolicOut) (s : kayo_open_vars_m8symbolicIn) := (kayo_open_vars_m8symbolic_body s).run r
theorem kayo_open_vars_m8symbolic_fuel_mono : FuelMono (runFuel kayo_open_vars_m8symbolic_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_vars_m8symbolic_body)
def __kayo_fn_open_vars_m8symbolic_fuel (fuel : Nat) (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := do
  match ← runFuel kayo_open_vars_m8symbolic_step fuel (.call_open_vars_m8symbolic p bound acc) with
  | .ret_open_vars_m8symbolic v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_vars_m8symbolic := @__kayo_fn_open_vars_m8symbolic_fuel
def __kayo_fn_open_vars_m8symbolic (p : KorePattern) (bound : (List String)) (acc : (List KoreElemVar)) : Outcome (List KoreElemVar) := __kayo_fn_open_vars_m8symbolic_fuel defaultFuel p bound acc
end
@[expose] def __kayo_fn_loose_elems (p : KorePattern) : Outcome (List KoreElemVar) :=
  ((KayoBody.lift (__kayo_fn_open_vars_m8symbolic p ([] : List String) ([] : List KoreElemVar))) : KayoBody Unit Unit Empty (List KoreElemVar)).run (fun _ => .timeout)
def __kayo_fn_elem_named (v : KoreElemVar) : String :=
  (match v with | (KoreElemVar.ElemVar n _) => n)
@[expose] section
inductive kayo_unused_markIn where
  | call_unused_mark (p : KorePattern) (k : Int)
inductive kayo_unused_markOut where
  | ret_unused_mark : Int → kayo_unused_markOut
abbrev __kayo_req_unused_mark {ε : Type} (p : KorePattern) (k : Int) : KayoBody kayo_unused_markIn kayo_unused_markOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_unused_mark p k)) fun
    | .ret_unused_mark v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unused_mark (p : KorePattern) (k : Int) : KayoBody kayo_unused_markIn kayo_unused_markOut Empty Int :=
  (do let __k_if_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_loose_elems p)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc v => (if acc then pure true else (pure ((__kayo_fn_elem_named v) == (KayoConcat.kConcat FRESH_MARK (toString (k : Int))))))) __k_fi_1); if __k_if_2 then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd k (1 : Int))); (__kayo_req_unused_mark p __k_arg_3)) else (pure k))
def kayo_unused_mark_body : kayo_unused_markIn → KayoBody kayo_unused_markIn kayo_unused_markOut Empty kayo_unused_markOut
  | .call_unused_mark p k => do let v ← __kayo_body_unused_mark p k; pure (.ret_unused_mark v)
def kayo_unused_mark_step (r : kayo_unused_markIn → Outcome kayo_unused_markOut) (s : kayo_unused_markIn) := (kayo_unused_mark_body s).run r
theorem kayo_unused_mark_fuel_mono : FuelMono (runFuel kayo_unused_mark_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unused_mark_body)
def __kayo_fn_unused_mark_fuel (fuel : Nat) (p : KorePattern) (k : Int) : Outcome Int := do
  match ← runFuel kayo_unused_mark_step fuel (.call_unused_mark p k) with
  | .ret_unused_mark v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unused_mark := @__kayo_fn_unused_mark_fuel
def __kayo_fn_unused_mark (p : KorePattern) (k : Int) : Outcome Int := __kayo_fn_unused_mark_fuel defaultFuel p k
end
@[expose] def __kayo_fn_with_fresh (p : KorePattern) (tied : (List KorePattern)) : Outcome KorePattern :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure tied); let __k_fi_1 ← (pure ([] : List KoreElemVar)); __k_fl_0.foldlM (fun acc c => (KayoBody.lift (__kayo_fn_open_vars_m8symbolic c ([] : List String) acc))) __k_fi_1); (let held := __k_lv_2; (do let __k_fl_3 ← (KayoBody.lift (__kayo_fn_loose_elems p)); let __k_fi_4 ← (pure p); __k_fl_3.foldlM (fun acc v => (match v with | (KoreElemVar.ElemVar n s) => (do let __k_if_7 ← (if (__kayo_fn_marked_name n) then pure true else (do let __k_fl_5 ← (pure held); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun b w => (if b then pure true else (pure (w == v)))) __k_fi_6)); if __k_if_7 then (pure acc) else (do let __k_arg_14 ← (do let __k_k_8 ← (KayoBody.lift (__kayo_fn_var_key n s)); let __k_v_13 ← (do let __k_ca_12 ← (do let __k_ca_11 ← (do let __k_b_10 ← (do let __k_iv_9 ← (KayoBody.lift (__kayo_fn_unused_mark acc (0 : Int))); pure (toString (__k_iv_9 : Int))); pure (KayoConcat.kConcat FRESH_MARK __k_b_10)); pure (KoreElemVar.ElemVar __k_ca_11 s)); pure (KorePattern.ElemVar __k_ca_12)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_8 __k_v_13)); KayoBody.lift (__kayo_fn_replace_vars __k_arg_14 acc))))) __k_fi_4))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] section
inductive kayo_only_markedIn where
  | call_only_marked (p : KorePattern)
inductive kayo_only_markedOut where
  | ret_only_marked : Bool → kayo_only_markedOut
abbrev __kayo_req_only_marked {ε : Type} (p : KorePattern) : KayoBody kayo_only_markedIn kayo_only_markedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_only_marked p)) fun
    | .ret_only_marked v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_only_marked (p : KorePattern) : KayoBody kayo_only_markedIn kayo_only_markedOut Empty Bool :=
  (match p with | (KorePattern.SetVar _) => (pure false) | (KorePattern.ElemVar (KoreElemVar.ElemVar n _)) => (pure (__kayo_fn_marked_name n)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_only_marked x)) else pure false)) __k_fi_1) | (KorePattern.Dv _ _) => (pure true) | _ => (do let __k_sc_3 ← (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_has_marked p)); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_loose_elems p)); pure (__k_cmp_4 == ([] : List KoreElemVar))) else pure false))
def kayo_only_marked_body : kayo_only_markedIn → KayoBody kayo_only_markedIn kayo_only_markedOut Empty kayo_only_markedOut
  | .call_only_marked p => do let v ← __kayo_body_only_marked p; pure (.ret_only_marked v)
def kayo_only_marked_step (r : kayo_only_markedIn → Outcome kayo_only_markedOut) (s : kayo_only_markedIn) := (kayo_only_marked_body s).run r
theorem kayo_only_marked_fuel_mono : FuelMono (runFuel kayo_only_marked_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_only_marked_body)
def __kayo_fn_only_marked_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_only_marked_step fuel (.call_only_marked p) with
  | .ret_only_marked v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_only_marked := @__kayo_fn_only_marked_fuel
def __kayo_fn_only_marked (p : KorePattern) : Outcome Bool := __kayo_fn_only_marked_fuel defaultFuel p
end
@[expose] def __kayo_fn_fresh_elems (p : KorePattern) : Outcome (List KoreElemVar) :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_loose_elems p)); let __k_fi_1 ← (pure ([] : List KoreElemVar)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (if (kayoStrStartsWith (__kayo_fn_elem_named v) FRESH_MARK) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : KayoBody Unit Unit Empty (List KoreElemVar)).run (fun _ => .timeout)
@[expose] def __kayo_fn_closed_final (s : KoreSort) (p : KorePattern) : Outcome KorePattern :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_fresh_elems p)); KayoBody.lift (__kayo_fn_bound_over s __k_arg_0 p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] def __kayo_fn_has_fresh (p : KorePattern) : Outcome Bool :=
  ((do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_fresh_elems p)); pure (__k_cmp_0 != ([] : List KoreElemVar))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_mark_start (p : KorePattern) : Outcome KorePattern :=
  ((do let __k_arg_3 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_loose_elems p)); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KorePattern)); __k_fl_0.foldlM (fun m v => (match v with | (KoreElemVar.ElemVar n s) => (do let __k_k_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert m __k_k_2 (KorePattern.ElemVar (KoreElemVar.ElemVar (KayoConcat.kConcat START_MARK n) s)))))) __k_fi_1); KayoBody.lift (__kayo_fn_replace_vars __k_arg_3 p)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
@[expose] def __kayo_fn_unmark_end (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_loose_elems start)); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KorePattern)); __k_fl_0.foldlM (fun m v => (match v with | (KoreElemVar.ElemVar n s) => (do let __k_k_2 ← (KayoBody.lift (__kayo_fn_var_key (KayoConcat.kConcat START_MARK n) s)); pure (KayoMap.insert m __k_k_2 (KorePattern.ElemVar (KoreElemVar.ElemVar n s)))))) __k_fi_1); (let back := __k_lv_3; (match e with | (KoreEnd.Finals ps) => (if (back == (KayoMap.empty : KayoMap String KorePattern)) then (pure e) else (do let __k_ca_8 ← (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure ([] : List KorePattern)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_7 ← (KayoBody.lift (__kayo_fn_replace_vars back p)); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_5); pure (KoreEnd.Finals __k_ca_8))) | _ => (pure e)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)

end KayoSpec
