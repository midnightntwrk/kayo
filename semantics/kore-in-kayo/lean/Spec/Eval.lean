module
public import Spec.EvalCmp
public import Spec.EvalCanon
public import Spec.Hooks
public import Spec.Unwritten
public import Spec.Loose
public import Spec.Carriers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_noted (p : KorePattern) (ps : (List KorePattern)) : (List KorePattern) :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == p)))) __k_fi_1); if __k_if_2 then (pure ps) else (pure (ps ++ [p]))) : Id (List KorePattern))
@[expose] section
inductive kayo_held_literalsIn where
  | call_held_literals (th : Theory) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_held_literalsOut where
  | ret_held_literals : (List KorePattern) → kayo_held_literalsOut
abbrev __kayo_req_held_literals {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_held_literalsIn kayo_held_literalsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_held_literals th p acc)) fun
    | .ret_held_literals v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_literals (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_held_literalsIn kayo_held_literalsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Dv _ _) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_held th p)); if __k_if_0 then (pure (__kayo_fn_noted p acc)) else (pure acc)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a x => ((__kayo_req_held_literals th x a))) __k_fi_2) | _ => (pure acc))
def kayo_held_literals_body : kayo_held_literalsIn → KayoBody kayo_held_literalsIn kayo_held_literalsOut Empty kayo_held_literalsOut
  | .call_held_literals th p acc => do let v ← __kayo_body_held_literals th p acc; pure (.ret_held_literals v)
def kayo_held_literals_step (r : kayo_held_literalsIn → Outcome kayo_held_literalsOut) (s : kayo_held_literalsIn) := (kayo_held_literals_body s).run r
theorem kayo_held_literals_fuel_mono : FuelMono (runFuel kayo_held_literals_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_literals_body)
def __kayo_fn_held_literals_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_held_literals_step fuel (.call_held_literals th p acc) with
  | .ret_held_literals v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_literals := @__kayo_fn_held_literals_fuel
def __kayo_fn_held_literals (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_held_literals_fuel defaultFuel th p acc
end
def __kayo_fn_flatten_all (ps : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc p => (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_flatten_and p)); pure (acc ++ __k_b_2))) __k_fi_1) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_same_absent (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((if (a == b) then pure true else (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.Dv s x), (KorePattern.Dv t y)) => (if (s == t) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_lit_codes x)); let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_lit_codes y)); pure (__k_cmp_1 == __k_cmp_2)) else pure false) | _ => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_named_literal (th : Theory) (q : KorePattern) : Outcome Bool :=
  ((do let __k_sc_13 ← (do let __k_fl_0 ← (pure ((th).eqns).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_3).1; let __k_p2_12 := (__k_lv_3).2; (let es := __k_p2_12; (if acc then pure true else (do let __k_fl_4 ← (pure es); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b e => (if b then pure true else (match e with | (Eqn.Eqn _ (KorePattern.App (KoreApp.App g _ [])) conds r posts) => (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_7 ← (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_flatten_all conds)); pure (__k_cmp_6 == ([] : List KorePattern))); if __k_sc_7 then (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_flatten_all posts)); pure (__k_cmp_8 == ([] : List KorePattern))) else pure false); if __k_sc_9 then (pure (KayoSet.contains (th).total g)) else pure false); if __k_sc_10 then (pure (r == q)) else pure false) | _ => (pure false)))) __k_fi_5))))))) __k_fi_1); if __k_sc_13 then pure true else (do let __k_fl_14 ← (pure (th).sentences); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w r)) attrs) => (do let __k_sc_18 ← (do let __k_sc_17 ← (do let __k_nb_16 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_16)); if __k_sc_17 then (pure (w == (KorePattern.ElemVar v))) else pure false); if __k_sc_18 then (KayoBody.lift (__kayo_fn_same_absent r q)) else pure false) | _ => (pure false)))) __k_fi_15)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_absent_literal (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_held_literals th p ([] : List KorePattern))); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc q => (if acc then pure true else (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_named_literal th q)); pure (!__k_nb_2)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_has_absent (ps : (List KorePattern)) (p : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_same_absent x p)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_hook_of (th : Theory) (f : String) : (Option String) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).hooks f); (match __k_scrut_0 with | (Option.some h) => (if (h == "") then (pure Option.none) else (pure (Option.some h))) | Option.none => (pure Option.none))) : Id (Option String))
def __kayo_fn_familied (key : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ["FLOAT.", "MINT.", "STRING.", "BYTES.", "RANGEMAP.", "LIST.", "SET.", "MAP.", "JSON."]); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (pure (kayoStrStartsWith key p)))) __k_fi_1) : Id Bool)
def __kayo_fn_stands_unread (th : Theory) (key : String) : Bool :=
  Id.run ((if (!(KayoMap.contains (th).readings UNNAMED)) then (do let __k_sc_0 ← (if (!(th).explicit) then (pure (!(KayoMap.contains (th).readings PROBING))) else pure false); if __k_sc_0 then pure true else (pure (!(__kayo_fn_familied key)))) else pure false) : Id Bool)
def __kayo_fn_stands_out (th : Theory) (key : String) (out : HookOut) : Bool :=
  Id.run ((if (out == HookOut.Itself) then pure true else (if (out == HookOut.Unknown) then (pure (__kayo_fn_stands_unread th key)) else pure false)) : Id Bool)
@[expose] section
inductive kayo_absent_partsIn where
  | call_absent_parts (th : Theory) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_absent_partsOut where
  | ret_absent_parts : (List KorePattern) → kayo_absent_partsOut
abbrev __kayo_req_absent_parts {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_absent_partsIn kayo_absent_partsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_absent_parts th p acc)) fun
    | .ret_absent_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_absent_parts (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_absent_partsIn kayo_absent_partsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Dv _ _) => (do let __k_if_4 ← (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_held th p)); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_has_absent acc p)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_named_literal th p)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (pure (acc ++ [p])) else (pure acc)) | (KorePattern.App (KoreApp.App f ss ps)) => (let __k_scrut_5 := (__kayo_fn_hook_of th f); (match __k_scrut_5 with | (Option.some key) => (do let __k_if_11 ← (do let __k_sc_9 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (if (!(__kayo_fn_is_coll_ctor key)) then (if (th).explicit then pure true else (pure (key != "KREFLECTION.printKORE"))) else pure false); if __k_sc_6 then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_7 then (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_range_kept th p)); pure (!__k_nb_8)) else pure false); if __k_sc_9 then (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_dispatch th key f ss ps)); pure (__kayo_fn_stands_out th key __k_arg_10)) else pure false); if __k_if_11 then (pure (__kayo_fn_noted p acc)) else (do let __k_fl_12 ← (pure ps); let __k_fi_13 ← (pure acc); __k_fl_12.foldlM (fun a x => ((__kayo_req_absent_parts th x a))) __k_fi_13)) | Option.none => (do let __k_fl_14 ← (pure ps); let __k_fi_15 ← (pure acc); __k_fl_14.foldlM (fun a x => ((__kayo_req_absent_parts th x a))) __k_fi_15))) | _ => (pure acc))
def kayo_absent_parts_body : kayo_absent_partsIn → KayoBody kayo_absent_partsIn kayo_absent_partsOut Empty kayo_absent_partsOut
  | .call_absent_parts th p acc => do let v ← __kayo_body_absent_parts th p acc; pure (.ret_absent_parts v)
def kayo_absent_parts_step (r : kayo_absent_partsIn → Outcome kayo_absent_partsOut) (s : kayo_absent_partsIn) := (kayo_absent_parts_body s).run r
theorem kayo_absent_parts_fuel_mono : FuelMono (runFuel kayo_absent_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_absent_parts_body)
def __kayo_fn_absent_parts_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_absent_parts_step fuel (.call_absent_parts th p acc) with
  | .ret_absent_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_absent_parts := @__kayo_fn_absent_parts_fuel
def __kayo_fn_absent_parts (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_absent_parts_fuel defaultFuel th p acc
end
@[expose] def __kayo_fn_has_pat (ps : (List KorePattern)) (p : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == p)))) __k_fi_1) : Id Bool)
@[expose] def __kayo_fn_cite (ids : (List String)) (cited : (List String)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure cited); __k_fl_0.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_insert_sorted_uniq x acc))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_sort_hooked (th : Theory) (s : KoreSort) (h : String) : Bool :=
  Id.run ((match s with | (KoreSort.App n []) => (pure ((KayoMap.get (th).sort_hooks n) == (Option.some h))) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_held_appIn where
  | call_held_app (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern))
inductive kayo_held_appOut where
  | ret_held_app : Bool → kayo_held_appOut
abbrev __kayo_req_held_app {ε : Type} (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : KayoBody kayo_held_appIn kayo_held_appOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_held_app th k f ss ps)) fun
    | .ret_held_app v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_app (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : KayoBody kayo_held_appIn kayo_held_appOut Empty Bool :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_dispatch th k f ss ps)); (match __k_scrut_0 with | (HookOut.Raw ) => (pure true) | (HookOut.Itself ) => (pure true) | _ => (pure false)))
def kayo_held_app_body : kayo_held_appIn → KayoBody kayo_held_appIn kayo_held_appOut Empty kayo_held_appOut
  | .call_held_app th k f ss ps => do let v ← __kayo_body_held_app th k f ss ps; pure (.ret_held_app v)
def kayo_held_app_step (r : kayo_held_appIn → Outcome kayo_held_appOut) (s : kayo_held_appIn) := (kayo_held_app_body s).run r
theorem kayo_held_app_fuel_mono : FuelMono (runFuel kayo_held_app_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_app_body)
def __kayo_fn_held_app_fuel (fuel : Nat) (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_held_app_step fuel (.call_held_app th k f ss ps) with
  | .ret_held_app v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_app := @__kayo_fn_held_app_fuel
def __kayo_fn_held_app (th : Theory) (k : String) (f : String) (ss : (List KoreSort)) (ps : (List KorePattern)) : Outcome Bool := __kayo_fn_held_app_fuel defaultFuel th k f ss ps
end
@[expose] section
inductive kayo_denotes_oneIn where
  | call_denotes_one (th : Theory) (p : KorePattern)
inductive kayo_denotes_oneOut where
  | ret_denotes_one : Bool → kayo_denotes_oneOut
abbrev __kayo_req_denotes_one {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_denotes_oneIn kayo_denotes_oneOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_denotes_one th p)) fun
    | .ret_denotes_one v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_denotes_one (th : Theory) (p : KorePattern) : KayoBody kayo_denotes_oneIn kayo_denotes_oneOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_made_of th p)); (match __k_scrut_0 with | (Option.some (_, x)) => ((__kayo_req_denotes_one th x)) | Option.none => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).total f) then pure true else (KayoBody.lift (__kayo_fn_linked_cast th f fs))); if __k_sc_1 then pure true else (if ((__kayo_fn_reading th "constructor-term-value-count") == (Option.some "one-value")) then (pure (KayoSet.contains (th).plain_terms f)) else pure false)); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_denotes_one th x)) else pure false)) __k_fi_4) else pure false))) | _ => (pure false))
def kayo_denotes_one_body : kayo_denotes_oneIn → KayoBody kayo_denotes_oneIn kayo_denotes_oneOut Empty kayo_denotes_oneOut
  | .call_denotes_one th p => do let v ← __kayo_body_denotes_one th p; pure (.ret_denotes_one v)
def kayo_denotes_one_step (r : kayo_denotes_oneIn → Outcome kayo_denotes_oneOut) (s : kayo_denotes_oneIn) := (kayo_denotes_one_body s).run r
theorem kayo_denotes_one_fuel_mono : FuelMono (runFuel kayo_denotes_one_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_denotes_one_body)
def __kayo_fn_denotes_one_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_denotes_one_step fuel (.call_denotes_one th p) with
  | .ret_denotes_one v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_denotes_one := @__kayo_fn_denotes_one_fuel
def __kayo_fn_denotes_one (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_denotes_one_fuel defaultFuel th p
end
@[expose] section
inductive kayo_held_builtIn where
  | call_held_built (th : Theory) (p : KorePattern)
inductive kayo_held_builtOut where
  | ret_held_built : Bool → kayo_held_builtOut
abbrev __kayo_req_held_built {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_held_builtIn kayo_held_builtOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_held_built th p)) fun
    | .ret_held_built v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_built (th : Theory) (p : KorePattern) : KayoBody kayo_held_builtIn kayo_held_builtOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (pure (KayoSet.contains (th).ctors f))); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_held_built th x)) else pure false)) __k_fi_3) else pure false) | _ => (pure false))
def kayo_held_built_body : kayo_held_builtIn → KayoBody kayo_held_builtIn kayo_held_builtOut Empty kayo_held_builtOut
  | .call_held_built th p => do let v ← __kayo_body_held_built th p; pure (.ret_held_built v)
def kayo_held_built_step (r : kayo_held_builtIn → Outcome kayo_held_builtOut) (s : kayo_held_builtIn) := (kayo_held_built_body s).run r
theorem kayo_held_built_fuel_mono : FuelMono (runFuel kayo_held_built_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_built_body)
def __kayo_fn_held_built_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_held_built_step fuel (.call_held_built th p) with
  | .ret_held_built v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_built := @__kayo_fn_held_built_fuel
def __kayo_fn_held_built (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_held_built_fuel defaultFuel th p
end
def __kayo_fn_held_key (th : Theory) (p : KorePattern) : Outcome Int :=
  ((do let __k_a_6 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); if __k_if_0 then (pure (2 : Int)) else (pure (0 : Int))); KayoLift.kLift (KayoInt.kMul __k_a_1 (1000000 : Int))); let __k_b_5 ← (do let __k_a_4 ← (do let __k_if_3 ← (KayoBody.lift (__kayo_fn_held_built th p)); if __k_if_3 then (pure (0 : Int)) else (pure (1 : Int))); KayoLift.kLift (KayoInt.kMul __k_a_4 (100000 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_2 __k_b_5)); let __k_b_7 ← (KayoBody.lift (__kayo_fn_pat_nodes p)); KayoLift.kLift (KayoInt.kAdd __k_a_6 __k_b_7)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_held_first_class (th : Theory) (xs : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); __k_fl_0.foldlM (fun acc x => (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_held_key th x)); (let k := __k_lv_2; (do let __k_if_3 ← (if (decide (acc < (0 : Int))) then pure true else (pure (decide (k < acc)))); if __k_if_3 then (pure k) else (pure acc))))) __k_fi_1); (let best := __k_lv_4; (do let __k_fl_5 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_5 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_keep_9 ← (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_held_key th x)); pure (__k_cmp_8 == best)); pure (if __k_keep_9 then Option.some __fold_el_1 else Option.none))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_held_choice (th : Theory) (xs : (List KorePattern)) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_held_first_class th xs)); (match __k_scrut_0 with | [v] => (pure (Option.some v)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_hit_values (hs : (List (Prio × ((Option KorePattern) × Bool)))) : (List KorePattern) :=
  Id.run ((do let __k_fl_0 ← (pure hs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let __k_p1_5 := (__k_p2_4).1; let __k_p2_6 := (__k_p2_4).2; (let s := __k_p1_5; (pure s))))))) : Id (List KorePattern))
@[expose] def __kayo_fn_app_head (p : KorePattern) : String :=
  (match p with | (KorePattern.App (KoreApp.App f _ _)) => f | _ => "")
@[expose] def __kayo_fn_instantiate (env : Env) (p : KorePattern) : Outcome KorePattern :=
  ((let pairs := ((env).sorts).entries; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_subst_env env p)); (let filled := __k_lv_1; (match pairs with | [] => (pure filled) | _ => (do let __k_arg_7 ← (do let __k_fl_2 ← (pure pairs); kayoFilterMapGather (β := String) __k_fl_2 (fun __fold_el_1 => (do let __k_lv_4 ← (pure __fold_el_1); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let k := __k_p1_5; (pure (Option.some k))))))); let __k_arg_13 ← (do let __k_fl_8 ← (pure pairs); kayoFilterMapGather (β := KoreSort) __k_fl_8 (fun __fold_el_3 => (do let __k_lv_10 ← (pure __fold_el_3); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let v := __k_p2_12; (pure (Option.some v))))))); KayoBody.lift (__kayo_fn_subst_sort_pat __k_arg_7 __k_arg_13 filled)))))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_told_loose (th : Theory) (app : KorePattern) (e : Eqn) : Outcome (Option Fire) :=
  ((if ((th).assumed == ([] : List KorePattern)) then (pure Option.none) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_loose_premise th app e)); (match __k_scrut_0 with | (Option.some (q, env)) => (do let __k_lv_1 ← (pure e); (match __k_lv_1 with | Eqn.Eqn __k_cv_5 __k_cv_6 __k_cv_7 __k_cv_8 __k_cv_9 => (let p := __k_cv_5; (let rhs := __k_cv_8; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_instantiate env rhs)); (let value := __k_lv_2; (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_assumed_truth th q)); (match __k_scrut_3 with | (Option.some false) => (pure (Option.some Fire.Skip)) | (Option.some true) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_has_vars value)); if __k_if_4 then (pure Option.none) else (pure (Option.some (Fire.Hit p (Option.some value))))) | Option.none => (pure Option.none))))))))) | Option.none => (pure Option.none)))) : KayoBody Unit Unit Empty (Option Fire)).run (fun _ => .timeout)
def __kayo_fn_first_hit (fires : (List Fire)) : (Option Fire) :=
  Id.run ((do let __k_fl_0 ← (pure fires); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc f => (let __k_scrut_2 := (acc, f); (match __k_scrut_2 with | (Option.none, (Fire.Hit p v)) => (pure (Option.some (Fire.Hit p v))) | (Option.none, (Fire.Many [(p, (v, false))])) => (pure (Option.some (Fire.Many [(p, (v, false))]))) | _ => (pure acc)))) __k_fi_1) : Id (Option Fire))
@[expose] section
inductive kayo_count_varIn where
  | call_count_var (k : String) (p : KorePattern)
inductive kayo_count_varOut where
  | ret_count_var : Int → kayo_count_varOut
abbrev __kayo_req_count_var {ε : Type} (k : String) (p : KorePattern) : KayoBody kayo_count_varIn kayo_count_varOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_count_var k p)) fun
    | .ret_count_var v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_count_var (k : String) (p : KorePattern) : KayoBody kayo_count_varIn kayo_count_varOut Empty Int :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_cmp_0 == k)); if __k_if_1 then (pure (1 : Int)) else (pure (0 : Int))) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure (0 : Int)); __k_fl_2.foldlM (fun acc x => (do let __k_b_4 ← ((__kayo_req_count_var k x)); KayoLift.kLift (KayoInt.kAdd acc __k_b_4))) __k_fi_3))
def kayo_count_var_body : kayo_count_varIn → KayoBody kayo_count_varIn kayo_count_varOut Empty kayo_count_varOut
  | .call_count_var k p => do let v ← __kayo_body_count_var k p; pure (.ret_count_var v)
def kayo_count_var_step (r : kayo_count_varIn → Outcome kayo_count_varOut) (s : kayo_count_varIn) := (kayo_count_var_body s).run r
theorem kayo_count_var_fuel_mono : FuelMono (runFuel kayo_count_var_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_count_var_body)
def __kayo_fn_count_var_fuel (fuel : Nat) (k : String) (p : KorePattern) : Outcome Int := do
  match ← runFuel kayo_count_var_step fuel (.call_count_var k p) with
  | .ret_count_var v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_count_var := @__kayo_fn_count_var_fuel
def __kayo_fn_count_var (k : String) (p : KorePattern) : Outcome Int := __kayo_fn_count_var_fuel defaultFuel k p
end
def __kayo_fn_binds_many (th : Theory) (env : Env) (lhs : KorePattern) (rhs : KorePattern) : Outcome Bool :=
  ((if ((th).manifold != (KayoSet.empty : KayoSet String)) then (do let __k_fl_0 ← (pure ((env).terms).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let k := __k_p1_9; (let p := __k_p2_10; (if acc then pure true else (match p with | (KorePattern.App (KoreApp.App f fs _)) => (do let __k_sc_5 ← (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.contains (th).manifold __k_e_4)); if __k_sc_5 then (do let __k_sc_7 ← (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_count_var k rhs)); pure (decide (__k_cmp_6 > (0 : Int)))); if __k_sc_7 then pure true else (do let __k_cmp_8 ← (KayoBody.lift (__kayo_fn_count_var k lhs)); pure (decide (__k_cmp_8 > (1 : Int))))) else pure false) | _ => (pure false))))))))) __k_fi_1) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_bindersIn where
  | call_binders (p : KorePattern) (keys : (List String))
inductive kayo_bindersOut where
  | ret_binders : ((List String) × KorePattern) → kayo_bindersOut
abbrev __kayo_req_binders {ε : Type} (p : KorePattern) (keys : (List String)) : KayoBody kayo_bindersIn kayo_bindersOut ε ((List String) × KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_binders p keys)) fun
    | .ret_binders v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_binders (p : KorePattern) (keys : (List String)) : KayoBody kayo_bindersIn kayo_bindersOut Empty ((List String) × KorePattern) :=
  (match p with | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) body) => (do let __k_arg_1 ← (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (keys ++ [__k_e_0])); (__kayo_req_binders body __k_arg_1)) | _ => (pure (keys, p)))
def kayo_binders_body : kayo_bindersIn → KayoBody kayo_bindersIn kayo_bindersOut Empty kayo_bindersOut
  | .call_binders p keys => do let v ← __kayo_body_binders p keys; pure (.ret_binders v)
def kayo_binders_step (r : kayo_bindersIn → Outcome kayo_bindersOut) (s : kayo_bindersIn) := (kayo_binders_body s).run r
theorem kayo_binders_fuel_mono : FuelMono (runFuel kayo_binders_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_binders_body)
def __kayo_fn_binders_fuel (fuel : Nat) (p : KorePattern) (keys : (List String)) : Outcome ((List String) × KorePattern) := do
  match ← runFuel kayo_binders_step fuel (.call_binders p keys) with
  | .ret_binders v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_binders := @__kayo_fn_binders_fuel
def __kayo_fn_binders (p : KorePattern) (keys : (List String)) : Outcome ((List String) × KorePattern) := __kayo_fn_binders_fuel defaultFuel p keys
end
def __kayo_fn_several_against_one (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((match a with | (KorePattern.Top s) => (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_one_value th b)); if __k_sc_0 then (do let __k_fl_1 ← (pure ["BOOL.Bool", "INT.Int", "STRING.String", "BYTES.Bytes"]); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc h => (if acc then pure true else (pure (__kayo_fn_sort_hooked th s h)))) __k_fi_2) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_unsupported (ticket : String) : KoreEnd :=
  (KoreEnd.Unsupported ticket)
def __kayo_fn_decide_rest (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Truth :=
  ((do let __k_if_0 ← (if (__kayo_fn_is_bottom a) then pure true else (pure (__kayo_fn_is_bottom b))); if __k_if_0 then (pure Truth.Fails) else (do let __k_if_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_several_against_one th a b)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_several_against_one th b a))); if __k_if_2 then (pure Truth.Fails) else (pure (Truth.Undecided (__kayo_fn_unsupported "undecided-condition"))))) : KayoBody Unit Unit Empty Truth).run (fun _ => .timeout)
def __kayo_fn_decide_same (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Truth :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_same_value th a b)); (match __k_scrut_0 with | (Option.some true) => (pure Truth.Holds) | (Option.some false) => (pure Truth.Fails) | Option.none => (KayoBody.lift (__kayo_fn_decide_rest th a b)))) : KayoBody Unit Unit Empty Truth).run (fun _ => .timeout)
@[expose] section
inductive kayo_mentions_equatedIn where
  | call_mentions_equated (th : Theory) (p : KorePattern)
inductive kayo_mentions_equatedOut where
  | ret_mentions_equated : Bool → kayo_mentions_equatedOut
abbrev __kayo_req_mentions_equated {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_mentions_equatedIn kayo_mentions_equatedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_mentions_equated th p)) fun
    | .ret_mentions_equated v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_mentions_equated (th : Theory) (p : KorePattern) : KayoBody kayo_mentions_equatedIn kayo_mentions_equatedOut Empty Bool :=
  (if (!(th).equated_on) then (pure false) else (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (KayoSet.contains (th).equated f) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_mentions_equated th x)))) __k_fi_1)) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_mentions_equated th x)))) __k_fi_3)))
def kayo_mentions_equated_body : kayo_mentions_equatedIn → KayoBody kayo_mentions_equatedIn kayo_mentions_equatedOut Empty kayo_mentions_equatedOut
  | .call_mentions_equated th p => do let v ← __kayo_body_mentions_equated th p; pure (.ret_mentions_equated v)
def kayo_mentions_equated_step (r : kayo_mentions_equatedIn → Outcome kayo_mentions_equatedOut) (s : kayo_mentions_equatedIn) := (kayo_mentions_equated_body s).run r
theorem kayo_mentions_equated_fuel_mono : FuelMono (runFuel kayo_mentions_equated_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_mentions_equated_body)
def __kayo_fn_mentions_equated_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_mentions_equated_step fuel (.call_mentions_equated th p) with
  | .ret_mentions_equated v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_mentions_equated := @__kayo_fn_mentions_equated_fuel
def __kayo_fn_mentions_equated (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_mentions_equated_fuel defaultFuel th p
end
@[expose] section
inductive kayo_sort_has_varIn where
  | call_sort_has_var (s : KoreSort)
inductive kayo_sort_has_varOut where
  | ret_sort_has_var : Bool → kayo_sort_has_varOut
abbrev __kayo_req_sort_has_var {ε : Type} (s : KoreSort) : KayoBody kayo_sort_has_varIn kayo_sort_has_varOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_sort_has_var s)) fun
    | .ret_sort_has_var v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_sort_has_var (s : KoreSort) : KayoBody kayo_sort_has_varIn kayo_sort_has_varOut Empty Bool :=
  (match s with | (KoreSort.Var _) => (pure true) | (KoreSort.App _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_sort_has_var x)))) __k_fi_1))
def kayo_sort_has_var_body : kayo_sort_has_varIn → KayoBody kayo_sort_has_varIn kayo_sort_has_varOut Empty kayo_sort_has_varOut
  | .call_sort_has_var s => do let v ← __kayo_body_sort_has_var s; pure (.ret_sort_has_var v)
def kayo_sort_has_var_step (r : kayo_sort_has_varIn → Outcome kayo_sort_has_varOut) (s : kayo_sort_has_varIn) := (kayo_sort_has_var_body s).run r
theorem kayo_sort_has_var_fuel_mono : FuelMono (runFuel kayo_sort_has_var_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_sort_has_var_body)
def __kayo_fn_sort_has_var_fuel (fuel : Nat) (s : KoreSort) : Outcome Bool := do
  match ← runFuel kayo_sort_has_var_step fuel (.call_sort_has_var s) with
  | .ret_sort_has_var v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_sort_has_var := @__kayo_fn_sort_has_var_fuel
def __kayo_fn_sort_has_var (s : KoreSort) : Outcome Bool := __kayo_fn_sort_has_var_fuel defaultFuel s
end
@[expose] section
inductive kayo_pat_has_sort_varIn where
  | call_pat_has_sort_var (p : KorePattern)
inductive kayo_pat_has_sort_varOut where
  | ret_pat_has_sort_var : Bool → kayo_pat_has_sort_varOut
abbrev __kayo_req_pat_has_sort_var {ε : Type} (p : KorePattern) : KayoBody kayo_pat_has_sort_varIn kayo_pat_has_sort_varOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pat_has_sort_var p)) fun
    | .ret_pat_has_sort_var v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_has_sort_var (p : KorePattern) : KayoBody kayo_pat_has_sort_varIn kayo_pat_has_sort_varOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ ss ps)) => (do let __k_sc_2 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (KayoBody.lift (__kayo_fn_sort_has_var s)))) __k_fi_1); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_pat_has_sort_var x)))) __k_fi_4)) | (KorePattern.Dv s _) => (KayoBody.lift (__kayo_fn_sort_has_var s)) | _ => (do let __k_fl_5 ← (pure (__kayo_fn_direct_children p)); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_pat_has_sort_var x)))) __k_fi_6))
def kayo_pat_has_sort_var_body : kayo_pat_has_sort_varIn → KayoBody kayo_pat_has_sort_varIn kayo_pat_has_sort_varOut Empty kayo_pat_has_sort_varOut
  | .call_pat_has_sort_var p => do let v ← __kayo_body_pat_has_sort_var p; pure (.ret_pat_has_sort_var v)
def kayo_pat_has_sort_var_step (r : kayo_pat_has_sort_varIn → Outcome kayo_pat_has_sort_varOut) (s : kayo_pat_has_sort_varIn) := (kayo_pat_has_sort_var_body s).run r
theorem kayo_pat_has_sort_var_fuel_mono : FuelMono (runFuel kayo_pat_has_sort_var_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_has_sort_var_body)
def __kayo_fn_pat_has_sort_var_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_pat_has_sort_var_step fuel (.call_pat_has_sort_var p) with
  | .ret_pat_has_sort_var v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_has_sort_var := @__kayo_fn_pat_has_sort_var_fuel
def __kayo_fn_pat_has_sort_var (p : KorePattern) : Outcome Bool := __kayo_fn_pat_has_sort_var_fuel defaultFuel p
end
def __kayo_fn_sort_instance_same (th : Theory) (pat : KorePattern) (ground : KorePattern) : Outcome Bool :=
  ((do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_pat_has_sort_var pat)); if __k_sc_0 then (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_pat_has_sort_var ground)); pure (!__k_nb_1)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_denotes_one th ground)) else pure false); if __k_sc_3 then (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) pat ground)); (match __k_scrut_4 with | (Matches.Envs [env]) => (do let __k_sc_5 ← (if (!(env).doubt) then (pure ((env).loose == ([] : List String))) else pure false); if __k_sc_5 then (pure (((env).terms).entries == ([] : List (String × KorePattern)))) else pure false) | _ => (pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stated_apart_m4eval (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f fs _)), (KorePattern.App (KoreApp.App g gs _))) => (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_e_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoConcat.kConcat __k_a_1 "|")); let __k_b_3 ← (KayoBody.lift (__kayo_fn_head_key g gs)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoSet.contains (th).apart __k_e_4)); if __k_sc_5 then (KayoBody.lift (__kayo_fn_denotes_one th a)) else pure false); if __k_sc_6 then (KayoBody.lift (__kayo_fn_denotes_one th b)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_syn_match_patIn where
  | call_syn_match_pat (env : Env) (p : KorePattern) (t : KorePattern)
inductive kayo_syn_match_patOut where
  | ret_syn_match_pat : (Option Env) → kayo_syn_match_patOut
abbrev __kayo_req_syn_match_pat {ε : Type} (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_syn_match_patIn kayo_syn_match_patOut ε (Option Env) :=
  KayoBody.bind (KayoBody.request (.call_syn_match_pat env p t)) fun
    | .ret_syn_match_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_syn_match_pat (env : Env) (p : KorePattern) (t : KorePattern) : KayoBody kayo_syn_match_patIn kayo_syn_match_patOut Empty (Option Env) :=
  (let __k_scrut_0 := (p, t); (match __k_scrut_0 with | ((KorePattern.ElemVar (KoreElemVar.ElemVar n s)), _) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); (let k := __k_lv_1; (let __k_scrut_2 := (KayoMap.get (env).terms k); (match __k_scrut_2 with | (Option.some old) => (if (old == t) then (pure (Option.some env)) else (pure Option.none)) | Option.none => (pure (Option.some ({ env with terms := (KayoMap.insert (env).terms k t) } : Env))))))) | ((KorePattern.App (KoreApp.App f fs ps)), (KorePattern.App (KoreApp.App g gs qs))) => (do let __k_if_4 ← (do let __k_sc_3 ← (if (f == g) then (pure ((UInt64.ofNat (fs).length) == (UInt64.ofNat (gs).length))) else pure false); if __k_sc_3 then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length))) else pure false); if __k_if_4 then (do let __k_lv_13 ← (do let __k_fl_5 ← (pure fs); let __k_fi_6 ← (pure ((Option.some (env).sorts), gs)); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_7 ← (pure __fold_acc); (let __k_p1_11 := (__k_lv_7).1; let __k_p2_12 := (__k_lv_7).2; (let acc := __k_p1_11; (let rest := __k_p2_12; (let s1 := __fold_elem; (let __k_scrut_9 := (acc, rest); (match __k_scrut_9 with | ((Option.some sm), (s2 :: more)) => (do let __k_t1_10 ← (KayoBody.lift (__kayo_fn_bind_sort sm s1 s2)); pure (__k_t1_10, more)) | _ => (pure (Option.none, ([] : List KoreSort))))))))))) __k_fi_6); (let senv := __k_lv_13; (match senv with | ((Option.some sm), _) => (do let __k_lv_22 ← (do let __k_fl_14 ← (pure ps); let __k_fi_15 ← (pure ((Option.some ({ env with sorts := sm } : Env)), qs)); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_16).1; let __k_p2_21 := (__k_lv_16).2; (let acc := __k_p1_20; (let rest := __k_p2_21; (let x := __fold_elem; (let __k_scrut_18 := (acc, rest); (match __k_scrut_18 with | ((Option.some e), (y :: more)) => (do let __k_t1_19 ← ((__kayo_req_syn_match_pat e x y)); pure (__k_t1_19, more)) | _ => (pure (Option.none, ([] : List KorePattern))))))))))) __k_fi_15); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let out := __k_p1_23; (pure out)))) | _ => (pure Option.none)))) else (pure Option.none)) | _ => (if (p == t) then (pure (Option.some env)) else (pure Option.none))))
def kayo_syn_match_pat_body : kayo_syn_match_patIn → KayoBody kayo_syn_match_patIn kayo_syn_match_patOut Empty kayo_syn_match_patOut
  | .call_syn_match_pat env p t => do let v ← __kayo_body_syn_match_pat env p t; pure (.ret_syn_match_pat v)
def kayo_syn_match_pat_step (r : kayo_syn_match_patIn → Outcome kayo_syn_match_patOut) (s : kayo_syn_match_patIn) := (kayo_syn_match_pat_body s).run r
theorem kayo_syn_match_pat_fuel_mono : FuelMono (runFuel kayo_syn_match_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_syn_match_pat_body)
def __kayo_fn_syn_match_pat_fuel (fuel : Nat) (env : Env) (p : KorePattern) (t : KorePattern) : Outcome (Option Env) := do
  match ← runFuel kayo_syn_match_pat_step fuel (.call_syn_match_pat env p t) with
  | .ret_syn_match_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_syn_match_pat := @__kayo_fn_syn_match_pat_fuel
def __kayo_fn_syn_match_pat (env : Env) (p : KorePattern) (t : KorePattern) : Outcome (Option Env) := __kayo_fn_syn_match_pat_fuel defaultFuel env p t
end
def __kayo_fn_pair_matches_ground (th : Theory) (p : KorePattern) (q : KorePattern) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_syn_match_pat (__kayo_fn_empty_env ) p a)); (match __k_scrut_0 with | (Option.some e1) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_syn_match_pat e1 q b)); (match __k_scrut_1 with | (Option.some e2) => (do let __k_fl_2 ← (pure ((e2).terms).entries); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let ok := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let v := __k_p2_7; (if ok then (KayoBody.lift (__kayo_fn_denotes_one th v)) else pure false)))))) __k_fi_3) | Option.none => (pure false))) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stated_unequal (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_denotes_one th a)); if __k_sc_0 then (KayoBody.lift (__kayo_fn_denotes_one th b)) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure (th).sentences); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Not _ (KorePattern.Equals _ _ p q)) attrs) => (do let __k_sc_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_4)); if __k_sc_5 then (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_pair_matches_ground th p q a b)); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_pair_matches_ground th q p a b))) else pure false) | _ => (pure false)))) __k_fi_3) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_decide_eq (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Truth :=
  ((do let __k_if_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_stated_apart_m4eval th a b)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_stated_unequal th a b))); if __k_if_1 then (pure Truth.Fails) else (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_sort_instance_same th a b)); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_sort_instance_same th b a))); if __k_sc_3 then pure true else (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_same_value th a b)); pure (__k_cmp_4 == (Option.some true)))); if __k_if_5 then (pure Truth.Holds) else (do let __k_if_7 ← (if (a != b) then (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_mentions_equated th a)); if __k_sc_6 then pure true else (KayoBody.lift (__kayo_fn_mentions_equated th b))) else pure false); if __k_if_7 then (pure (Truth.Undecided (__kayo_fn_unsupported "equated-constructor"))) else (KayoBody.lift (__kayo_fn_decide_same th a b))))) : KayoBody Unit Unit Empty Truth).run (fun _ => .timeout)
def __kayo_fn_lost_parts (before : (List KorePattern)) (after : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_fl_0 ← (pure before); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_has_absent after p)); pure (!__k_nb_3)); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] def __kayo_fn_dropped_literals (th : Theory) (raw : KorePattern) (v : KorePattern) : Outcome (List KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_held_literals th raw ([] : List KorePattern))); (match __k_scrut_0 with | [] => (pure ([] : List KorePattern)) | before => (do let __k_fl_1 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_held_literals th v ([] : List KorePattern))); KayoBody.lift (__kayo_fn_lost_parts before __k_arg_3)); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let p := __fold_el_1; (do let __k_keep_6 ← (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_named_literal th p)); pure (!__k_nb_5)); pure (if __k_keep_6 then Option.some __fold_el_1 else Option.none))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_stated_valuedIn where
  | call_stated_valued (th : Theory) (p : KorePattern)
inductive kayo_stated_valuedOut where
  | ret_stated_valued : Bool → kayo_stated_valuedOut
abbrev __kayo_req_stated_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_stated_valuedIn kayo_stated_valuedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_stated_valued th p)) fun
    | .ret_stated_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stated_valued (th : Theory) (p : KorePattern) : KayoBody kayo_stated_valuedIn kayo_stated_valuedOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_number_named th p)); pure (__k_cmp_0 != p)); if __k_sc_1 then pure true else (do let __k_sc_5 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_surely_valued th x)); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_has_choice th x))) else pure false)) __k_fi_3); if __k_sc_5 then (do let __k_fl_6 ← (pure (th).sentences); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w (KorePattern.App (KoreApp.App g gs qs)))) attrs) => (do let __k_sc_13 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (if (g == f) then (pure (gs == fs)) else pure false); if __k_sc_8 then (pure (w == (KorePattern.ElemVar v))) else pure false); if __k_sc_9 then (do let __k_fl_10 ← (pure qs); let __k_fi_11 ← (pure true); __k_fl_10.foldlM (fun b q => (do let __k_sc_12 ← (if b then (pure (__kayo_fn_is_elem_var q)) else pure false); if __k_sc_12 then (pure (q != w)) else pure false)) __k_fi_11) else pure false); if __k_sc_13 then (do let __k_nb_14 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_14)) else pure false) | _ => (pure false)))) __k_fi_7) else pure false)) | _ => (pure false))
def kayo_stated_valued_body : kayo_stated_valuedIn → KayoBody kayo_stated_valuedIn kayo_stated_valuedOut Empty kayo_stated_valuedOut
  | .call_stated_valued th p => do let v ← __kayo_body_stated_valued th p; pure (.ret_stated_valued v)
def kayo_stated_valued_step (r : kayo_stated_valuedIn → Outcome kayo_stated_valuedOut) (s : kayo_stated_valuedIn) := (kayo_stated_valued_body s).run r
theorem kayo_stated_valued_fuel_mono : FuelMono (runFuel kayo_stated_valued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stated_valued_body)
def __kayo_fn_stated_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_stated_valued_step fuel (.call_stated_valued th p) with
  | .ret_stated_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stated_valued := @__kayo_fn_stated_valued_fuel
def __kayo_fn_stated_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_stated_valued_fuel defaultFuel th p
end
@[expose] section
inductive kayo_strictly_insideIn where
  | call_strictly_inside (x : KorePattern) (p : KorePattern)
inductive kayo_strictly_insideOut where
  | ret_strictly_inside : Bool → kayo_strictly_insideOut
abbrev __kayo_req_strictly_inside {ε : Type} (x : KorePattern) (p : KorePattern) : KayoBody kayo_strictly_insideIn kayo_strictly_insideOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_strictly_inside x p)) fun
    | .ret_strictly_inside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_strictly_inside (x : KorePattern) (p : KorePattern) : KayoBody kayo_strictly_insideIn kayo_strictly_insideOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc q => (do let __k_sc_2 ← (if acc then pure true else (pure (q == x))); if __k_sc_2 then pure true else ((__kayo_req_strictly_inside x q)))) __k_fi_1) | _ => (pure false))
def kayo_strictly_inside_body : kayo_strictly_insideIn → KayoBody kayo_strictly_insideIn kayo_strictly_insideOut Empty kayo_strictly_insideOut
  | .call_strictly_inside x p => do let v ← __kayo_body_strictly_inside x p; pure (.ret_strictly_inside v)
def kayo_strictly_inside_step (r : kayo_strictly_insideIn → Outcome kayo_strictly_insideOut) (s : kayo_strictly_insideIn) := (kayo_strictly_inside_body s).run r
theorem kayo_strictly_inside_fuel_mono : FuelMono (runFuel kayo_strictly_inside_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_strictly_inside_body)
def __kayo_fn_strictly_inside_fuel (fuel : Nat) (x : KorePattern) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_strictly_inside_step fuel (.call_strictly_inside x p) with
  | .ret_strictly_inside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_strictly_inside := @__kayo_fn_strictly_inside_fuel
def __kayo_fn_strictly_inside (x : KorePattern) (p : KorePattern) : Outcome Bool := __kayo_fn_strictly_inside_fuel defaultFuel x p
end
def __kayo_fn_held_within (ps : (List KorePattern)) (x : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (do let __k_sc_2 ← (if acc then pure true else (pure (p == x))); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_strictly_inside x p)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_held_callsIn where
  | call_held_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_held_callsOut where
  | ret_held_calls : (List KorePattern) → kayo_held_callsOut
abbrev __kayo_req_held_calls {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_held_callsIn kayo_held_callsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_held_calls th p acc)) fun
    | .ret_held_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_held_callsIn kayo_held_callsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (let __k_scrut_0 := (__kayo_fn_hook_of th f); (match __k_scrut_0 with | (Option.some key) => (do let __k_if_1 ← (if (!(__kayo_fn_is_coll_ctor key)) then (KayoBody.lift (__kayo_fn_held th p)) else pure false); if __k_if_1 then (pure (__kayo_fn_noted p acc)) else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => ((__kayo_req_held_calls th x a))) __k_fi_3)) | Option.none => (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_held_calls th x a))) __k_fi_5))) | _ => (pure acc))
def kayo_held_calls_body : kayo_held_callsIn → KayoBody kayo_held_callsIn kayo_held_callsOut Empty kayo_held_callsOut
  | .call_held_calls th p acc => do let v ← __kayo_body_held_calls th p acc; pure (.ret_held_calls v)
def kayo_held_calls_step (r : kayo_held_callsIn → Outcome kayo_held_callsOut) (s : kayo_held_callsIn) := (kayo_held_calls_body s).run r
theorem kayo_held_calls_fuel_mono : FuelMono (runFuel kayo_held_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_calls_body)
def __kayo_fn_held_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_held_calls_step fuel (.call_held_calls th p acc) with
  | .ret_held_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_calls := @__kayo_fn_held_calls_fuel
def __kayo_fn_held_calls (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_held_calls_fuel defaultFuel th p acc
end
def __kayo_fn_negate (t : Truth) : Truth :=
  (match t with | (Truth.Holds ) => (Truth.Fails ) | (Truth.Fails ) => (Truth.Holds ) | _ => t)
def __kayo_fn_point_of (me : KorePattern) (x : KorePattern) (y : KorePattern) (x_stands : Bool) (y_stands : Bool) (c : KorePattern) : (Option (KorePattern × KorePattern)) :=
  Id.run ((do let __k_if_0 ← (if (x == me) then (pure y_stands) else pure false); if __k_if_0 then (pure (Option.some (y, c))) else (do let __k_if_1 ← (if (y == me) then (pure x_stands) else pure false); if __k_if_1 then (pure (Option.some (x, c))) else (pure Option.none))) : Id (Option (KorePattern × KorePattern)))
def __kayo_fn_point_stands (th : Theory) (k : String) (t : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_free_in k t)); pure (!__k_nb_0)); if __k_sc_1 then (match t with | (KorePattern.ElemVar _) => (pure true) | _ => (KayoBody.lift (__kayo_fn_one_value th t))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_one_point (th : Theory) (v : KoreElemVar) (cs : (List KorePattern)) : Outcome (Option (List KorePattern)) :=
  ((match v with | (KoreElemVar.ElemVar n s) => (let me := (KorePattern.ElemVar v); (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); (let k := __k_lv_1; (do let __k_lv_8 ← (do let __k_fl_2 ← (pure cs); let __k_fi_3 ← (pure Option.none); __k_fl_2.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (match c with | (KorePattern.In _ _ x y) => (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_point_stands th k x)); let __k_arg_5 ← (KayoBody.lift (__kayo_fn_point_stands th k y)); pure (__kayo_fn_point_of me x y __k_arg_4 __k_arg_5 c)) | (KorePattern.Equals _ _ x y) => (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_point_stands th k x)); let __k_arg_7 ← (KayoBody.lift (__kayo_fn_point_stands th k y)); pure (__kayo_fn_point_of me x y __k_arg_6 __k_arg_7 c)) | _ => (pure Option.none)))) __k_fi_3); (let point := __k_lv_8; (match point with | Option.none => (do let __k_if_11 ← (do let __k_fl_9 ← (pure cs); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc c => (if acc then pure true else (KayoBody.lift (__kayo_fn_free_in k c)))) __k_fi_10); if __k_if_11 then (pure Option.none) else (pure (Option.some cs))) | (Option.some (t, c)) => (do let __k_arg_19 ← (do let __k_fl_12 ← (do let __k_fl_14 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_14 (fun __fold_el_1 => (let x := __fold_el_1; (pure (if (x != c) then Option.some __fold_el_1 else Option.none))))); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_18 ← (KayoBody.lift (__kayo_fn_replace_vars (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) k t) x)); pure (Option.some __k_item_18))))); pure (Option.some __k_arg_19))))))))) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_premise_leaf (p : KorePattern) (wanted : Bool) : KorePattern :=
  (if wanted then p else (KorePattern.Not (match (__kayo_fn_annotated p) with | (Option.some s) => s | Option.none => (KoreSort.Var "R")) p))
@[expose] section
inductive kayo_premise_nnfIn where
  | call_premise_nnf (th : Theory) (p : KorePattern) (wanted : Bool)
inductive kayo_premise_nnfOut where
  | ret_premise_nnf : KorePattern → kayo_premise_nnfOut
abbrev __kayo_req_premise_nnf {ε : Type} (th : Theory) (p : KorePattern) (wanted : Bool) : KayoBody kayo_premise_nnfIn kayo_premise_nnfOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_premise_nnf th p wanted)) fun
    | .ret_premise_nnf v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_premise_nnf (th : Theory) (p : KorePattern) (wanted : Bool) : KayoBody kayo_premise_nnfIn kayo_premise_nnfOut Empty KorePattern :=
  (match p with | (KorePattern.Not _ x) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_is_predicate x)); if __k_if_0 then ((__kayo_req_premise_nnf th x (!wanted))) else (pure (__kayo_fn_premise_leaf p wanted))) | (KorePattern.And s xs) => (do let __k_lv_5 ← (do let __k_fl_1 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_premise_nnf th x wanted)); pure (Option.some __k_item_4))))); (let ys := __k_lv_5; (if wanted then (pure (KorePattern.And s ys)) else (pure (KorePattern.Or s ys))))) | (KorePattern.Or s xs) => (do let __k_lv_10 ← (do let __k_fl_6 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_9 ← ((__kayo_req_premise_nnf th x wanted)); pure (Option.some __k_item_9))))); (let ys := __k_lv_10; (if wanted then (pure (KorePattern.Or s ys)) else (pure (KorePattern.And s ys))))) | (KorePattern.Implies s x y) => ((__kayo_req_premise_nnf th (KorePattern.Or s [(KorePattern.Not s x), y]) wanted)) | (KorePattern.Forall s v x) => ((__kayo_req_premise_nnf th (KorePattern.Exists s v (KorePattern.Not s x)) (!wanted))) | (KorePattern.Exists s v x) => (do let __k_scrut_16 ← (do let __k_arg_15 ← (do let __k_fl_11 ← (do let __k_arg_13 ← ((__kayo_req_premise_nnf th x true)); KayoBody.lift (__kayo_fn_flatten_and __k_arg_13)); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun acc y => (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_flatten_and y)); pure (acc ++ __k_b_14))) __k_fi_12); KayoBody.lift (__kayo_fn_one_point th v __k_arg_15)); (match __k_scrut_16 with | (Option.some ys) => ((__kayo_req_premise_nnf th (KorePattern.And s ys) wanted)) | Option.none => (pure (__kayo_fn_premise_leaf (KorePattern.Exists s v x) wanted)))) | (KorePattern.Equals a r x (KorePattern.Bottom _)) => ((__kayo_req_premise_nnf th (KorePattern.Ceil a r x) (!wanted))) | (KorePattern.Equals a r (KorePattern.Bottom _) x) => ((__kayo_req_premise_nnf th (KorePattern.Ceil a r x) (!wanted))) | (KorePattern.Ceil _ r (KorePattern.ElemVar _)) => (if wanted then (pure (KorePattern.Top r)) else (pure (KorePattern.Bottom r))) | (KorePattern.Ceil a r (KorePattern.And s xs)) => (do let __k_lv_17 ← (KayoBody.lift (__kayo_fn_flatten_and (KorePattern.And s xs))); (let parts := __k_lv_17; (do let __k_lv_22 ← (do let __k_fl_18 ← (pure parts); kayoFilterMapGather (β := KorePattern) __k_fl_18 (fun __fold_el_5 => (let x := __fold_el_5; (do let __k_keep_21 ← (KayoBody.lift (__kayo_fn_is_predicate x)); pure (if __k_keep_21 then Option.some __fold_el_5 else Option.none))))); (let told := __k_lv_22; (do let __k_scrut_28 ← (do let __k_fl_23 ← (pure parts); kayoFilterMapGather (β := KorePattern) __k_fl_23 (fun __fold_el_7 => (let x := __fold_el_7; (do let __k_keep_27 ← (do let __k_nb_26 ← (KayoBody.lift (__kayo_fn_is_predicate x)); pure (!__k_nb_26)); pure (if __k_keep_27 then Option.some __fold_el_7 else Option.none))))); (match __k_scrut_28 with | [] => ((__kayo_req_premise_nnf th (KorePattern.And r told) wanted)) | [x] => (if (told == ([] : List KorePattern)) then (pure (__kayo_fn_premise_leaf p wanted)) else ((__kayo_req_premise_nnf th (KorePattern.And r (told ++ [(KorePattern.Ceil a r x)])) wanted))) | _ => (pure (__kayo_fn_premise_leaf p wanted)))))))) | (KorePattern.Top s) => (if wanted then (pure p) else (pure (KorePattern.Bottom s))) | (KorePattern.Bottom s) => (if wanted then (pure p) else (pure (KorePattern.Top s))) | _ => (pure (__kayo_fn_premise_leaf p wanted)))
def kayo_premise_nnf_body : kayo_premise_nnfIn → KayoBody kayo_premise_nnfIn kayo_premise_nnfOut Empty kayo_premise_nnfOut
  | .call_premise_nnf th p wanted => do let v ← __kayo_body_premise_nnf th p wanted; pure (.ret_premise_nnf v)
def kayo_premise_nnf_step (r : kayo_premise_nnfIn → Outcome kayo_premise_nnfOut) (s : kayo_premise_nnfIn) := (kayo_premise_nnf_body s).run r
theorem kayo_premise_nnf_fuel_mono : FuelMono (runFuel kayo_premise_nnf_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_premise_nnf_body)
def __kayo_fn_premise_nnf_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (wanted : Bool) : Outcome KorePattern := do
  match ← runFuel kayo_premise_nnf_step fuel (.call_premise_nnf th p wanted) with
  | .ret_premise_nnf v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_nnf := @__kayo_fn_premise_nnf_fuel
def __kayo_fn_premise_nnf (th : Theory) (p : KorePattern) (wanted : Bool) : Outcome KorePattern := __kayo_fn_premise_nnf_fuel defaultFuel th p wanted
end
@[expose] section
inductive kayo_strayIn where
  | call_stray (env : Env) (keys : (List String)) (p : KorePattern)
inductive kayo_strayOut where
  | ret_stray : Bool → kayo_strayOut
abbrev __kayo_req_stray {ε : Type} (env : Env) (keys : (List String)) (p : KorePattern) : KayoBody kayo_strayIn kayo_strayOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_stray env keys p)) fun
    | .ret_stray v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stray (env : Env) (keys : (List String)) (p : KorePattern) : KayoBody kayo_strayIn kayo_strayOut Empty Bool :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_sc_2 ← (do let __k_nb_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_0)); pure (!__k_nb_1)); if __k_sc_2 then (do let __k_nb_6 ← (do let __k_fl_3 ← (pure keys); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc k => (if acc then pure true else (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_5)))) __k_fi_4); pure (!__k_nb_6)) else pure false) | (KorePattern.SetVar _) => (pure true) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_7 ← (pure ps); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_stray env keys x)))) __k_fi_8) | (KorePattern.And _ xs) => (do let __k_fl_9 ← (pure xs); let __k_fi_10 ← (pure false); __k_fl_9.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_stray env keys x)))) __k_fi_10) | (KorePattern.Dv _ _) => (pure false) | (KorePattern.Top _) => (pure false) | _ => (pure true))
def kayo_stray_body : kayo_strayIn → KayoBody kayo_strayIn kayo_strayOut Empty kayo_strayOut
  | .call_stray env keys p => do let v ← __kayo_body_stray env keys p; pure (.ret_stray v)
def kayo_stray_step (r : kayo_strayIn → Outcome kayo_strayOut) (s : kayo_strayIn) := (kayo_stray_body s).run r
theorem kayo_stray_fuel_mono : FuelMono (runFuel kayo_stray_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stray_body)
def __kayo_fn_stray_fuel (fuel : Nat) (env : Env) (keys : (List String)) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_stray_step fuel (.call_stray env keys p) with
  | .ret_stray v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stray := @__kayo_fn_stray_fuel
def __kayo_fn_stray (env : Env) (keys : (List String)) (p : KorePattern) : Outcome Bool := __kayo_fn_stray_fuel defaultFuel env keys p
end
@[expose] section
inductive kayo_unboundIn where
  | call_unbound (env : Env) (p : KorePattern)
inductive kayo_unboundOut where
  | ret_unbound : Bool → kayo_unboundOut
abbrev __kayo_req_unbound {ε : Type} (env : Env) (p : KorePattern) : KayoBody kayo_unboundIn kayo_unboundOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_unbound env p)) fun
    | .ret_unbound v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unbound (env : Env) (p : KorePattern) : KayoBody kayo_unboundIn kayo_unboundOut Empty Bool :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_nb_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_0)); pure (!__k_nb_1)) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_nb_3 ← (do let __k_k_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_2)); pure (!__k_nb_3)) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_6 ← (do let __k_sf_5 ← (do let __k_k_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (env).terms __k_k_4 (KorePattern.Top s))); pure ({ env with terms := __k_sf_5 } : Env)); (__kayo_req_unbound __k_arg_6 x)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_arg_9 ← (do let __k_sf_8 ← (do let __k_k_7 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (env).terms __k_k_7 (KorePattern.Top s))); pure ({ env with terms := __k_sf_8 } : Env)); (__kayo_req_unbound __k_arg_9 x)) | _ => (do let __k_fl_10 ← (pure (__kayo_fn_direct_children p)); let __k_fi_11 ← (pure false); __k_fl_10.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_unbound env x)))) __k_fi_11))
def kayo_unbound_body : kayo_unboundIn → KayoBody kayo_unboundIn kayo_unboundOut Empty kayo_unboundOut
  | .call_unbound env p => do let v ← __kayo_body_unbound env p; pure (.ret_unbound v)
def kayo_unbound_step (r : kayo_unboundIn → Outcome kayo_unboundOut) (s : kayo_unboundIn) := (kayo_unbound_body s).run r
theorem kayo_unbound_fuel_mono : FuelMono (runFuel kayo_unbound_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unbound_body)
def __kayo_fn_unbound_fuel (fuel : Nat) (env : Env) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_unbound_step fuel (.call_unbound env p) with
  | .ret_unbound v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unbound := @__kayo_fn_unbound_fuel
def __kayo_fn_unbound (env : Env) (p : KorePattern) : Outcome Bool := __kayo_fn_unbound_fuel defaultFuel env p
end
def __kayo_fn_binding_pair (env : Env) (keys : (List String)) (a : KorePattern) (b : KorePattern) : Outcome (Option (KorePattern × KorePattern)) :=
  ((do let __k_if_4 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_unbound env a)); pure (!__k_nb_0)); if __k_sc_1 then (KayoBody.lift (__kayo_fn_unbound env b)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_stray env keys b)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (pure (Option.some (a, b))) else (do let __k_if_9 ← (do let __k_sc_7 ← (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_unbound env a)); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_unbound env b)); pure (!__k_nb_6)) else pure false); if __k_sc_7 then (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_stray env keys a)); pure (!__k_nb_8)) else pure false); if __k_if_9 then (pure (Option.some (b, a))) else (pure Option.none))) : KayoBody Unit Unit Empty (Option (KorePattern × KorePattern))).run (fun _ => .timeout)
def __kayo_fn_binder_of (env : Env) (keys : (List String)) (c : KorePattern) : Outcome (Option (KorePattern × KorePattern)) :=
  ((match c with | (KorePattern.In _ _ a b) => (KayoBody.lift (__kayo_fn_binding_pair env keys a b)) | (KorePattern.Equals _ _ a b) => (KayoBody.lift (__kayo_fn_binding_pair env keys a b)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (KorePattern × KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_injective_patIn where
  | call_injective_pat (th : Theory) (p : KorePattern)
inductive kayo_injective_patOut where
  | ret_injective_pat : Bool → kayo_injective_patOut
abbrev __kayo_req_injective_pat {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_injective_patIn kayo_injective_patOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_injective_pat th p)) fun
    | .ret_injective_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_injective_pat (th : Theory) (p : KorePattern) : KayoBody kayo_injective_patIn kayo_injective_patOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_0 then pure true else (do let __k_e_1 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoSet.contains (th).injective __k_e_1))); if __k_sc_2 then pure true else (if (__kayo_fn_ctors_rigid th) then (pure (KayoSet.contains (th).ctors f)) else pure false)); if __k_sc_3 then (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc x => (if acc then ((__kayo_req_injective_pat th x)) else pure false)) __k_fi_5) else pure false) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.And _ xs) => (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun acc x => (if acc then ((__kayo_req_injective_pat th x)) else pure false)) __k_fi_7) | (KorePattern.Top _) => (pure true) | _ => (pure false))
def kayo_injective_pat_body : kayo_injective_patIn → KayoBody kayo_injective_patIn kayo_injective_patOut Empty kayo_injective_patOut
  | .call_injective_pat th p => do let v ← __kayo_body_injective_pat th p; pure (.ret_injective_pat v)
def kayo_injective_pat_step (r : kayo_injective_patIn → Outcome kayo_injective_patOut) (s : kayo_injective_patIn) := (kayo_injective_pat_body s).run r
theorem kayo_injective_pat_fuel_mono : FuelMono (runFuel kayo_injective_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_injective_pat_body)
def __kayo_fn_injective_pat_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_injective_pat_step fuel (.call_injective_pat th p) with
  | .ret_injective_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_injective_pat := @__kayo_fn_injective_pat_fuel
def __kayo_fn_injective_pat (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_injective_pat_fuel defaultFuel th p
end
def __kayo_fn_pick_binder (th : Theory) (env : Env) (keys : (List String)) (xs : (List KorePattern)) (rigid : Bool) : Outcome (Option KorePattern) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_binder_of env keys x)); (match __k_scrut_2 with | Option.none => (pure Option.none) | (Option.some (_, pat)) => (do let __k_if_3 ← (if (!rigid) then pure true else (KayoBody.lift (__kayo_fn_injective_pat th pat))); if __k_if_3 then (pure (Option.some x)) else (pure Option.none)))))) __k_fi_1) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_first_binder (th : Theory) (env : Env) (keys : (List String)) (xs : (List KorePattern)) : Outcome (Option KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_pick_binder th env keys xs true)); (match __k_scrut_0 with | (Option.some x) => (pure (Option.some x)) | Option.none => (KayoBody.lift (__kayo_fn_pick_binder th env keys xs false)))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_first_closed (env : Env) (xs : (List KorePattern)) : Outcome (Option KorePattern) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_unbound env x)); if __k_if_2 then (pure Option.none) else (pure (Option.some x))))) __k_fi_1) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_ground_ctorIn where
  | call_ground_ctor (th : Theory) (p : KorePattern)
inductive kayo_ground_ctorOut where
  | ret_ground_ctor : Bool → kayo_ground_ctorOut
abbrev __kayo_req_ground_ctor {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_ground_ctorIn kayo_ground_ctorOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ground_ctor th p)) fun
    | .ret_ground_ctor v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ground_ctor (th : Theory) (p : KorePattern) : KayoBody kayo_ground_ctorIn kayo_ground_ctorOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (let __k_scrut_0 := (__kayo_fn_hook_of th f); (match __k_scrut_0 with | (Option.some h) => (pure (__kayo_fn_is_coll_ctor h)) | Option.none => (pure (!(KayoSet.contains (th).funcs f))))); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_ground_ctor th x)) else pure false)) __k_fi_3) else pure false) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.Dv _ _) => (pure true) | (KorePattern.And _ xs) => (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc x => (if acc then ((__kayo_req_ground_ctor th x)) else pure false)) __k_fi_5) | (KorePattern.Top _) => (pure true) | _ => (pure false))
def kayo_ground_ctor_body : kayo_ground_ctorIn → KayoBody kayo_ground_ctorIn kayo_ground_ctorOut Empty kayo_ground_ctorOut
  | .call_ground_ctor th p => do let v ← __kayo_body_ground_ctor th p; pure (.ret_ground_ctor v)
def kayo_ground_ctor_step (r : kayo_ground_ctorIn → Outcome kayo_ground_ctorOut) (s : kayo_ground_ctorIn) := (kayo_ground_ctor_body s).run r
theorem kayo_ground_ctor_fuel_mono : FuelMono (runFuel kayo_ground_ctor_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ground_ctor_body)
def __kayo_fn_ground_ctor_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_ground_ctor_step fuel (.call_ground_ctor th p) with
  | .ret_ground_ctor v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ground_ctor := @__kayo_fn_ground_ctor_fuel
def __kayo_fn_ground_ctor (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_ground_ctor_fuel defaultFuel th p
end
def __kayo_fn_several_or_none (th : Theory) (pat : KorePattern) (v : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (pat, v); (match __k_scrut_0 with | ((KorePattern.ElemVar _), (KorePattern.App (KoreApp.App f _ _))) => (do let __k_sc_1 ← (if (KayoSet.contains (th).uncounted_terms f) then (pure (!(KayoSet.contains (th).plain_terms f))) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_denotes_one th v)); pure (!__k_nb_2)) else pure false) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_apart_nameIn where
  | call_apart_name (env : Env) (keys : (List String)) (n : String) (s : KoreSort)
inductive kayo_apart_nameOut where
  | ret_apart_name : String → kayo_apart_nameOut
abbrev __kayo_req_apart_name {ε : Type} (env : Env) (keys : (List String)) (n : String) (s : KoreSort) : KayoBody kayo_apart_nameIn kayo_apart_nameOut ε String :=
  KayoBody.bind (KayoBody.request (.call_apart_name env keys n s)) fun
    | .ret_apart_name v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_apart_name (env : Env) (keys : (List String)) (n : String) (s : KoreSort) : KayoBody kayo_apart_nameIn kayo_apart_nameOut Empty String :=
  (do let __k_if_5 ← (do let __k_sc_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_0)); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure keys); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc k => (if acc then pure true else (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_4)))) __k_fi_3)); if __k_if_5 then ((__kayo_req_apart_name env keys (KayoConcat.kConcat n "'") s)) else (pure n))
def kayo_apart_name_body : kayo_apart_nameIn → KayoBody kayo_apart_nameIn kayo_apart_nameOut Empty kayo_apart_nameOut
  | .call_apart_name env keys n s => do let v ← __kayo_body_apart_name env keys n s; pure (.ret_apart_name v)
def kayo_apart_name_step (r : kayo_apart_nameIn → Outcome kayo_apart_nameOut) (s : kayo_apart_nameIn) := (kayo_apart_name_body s).run r
theorem kayo_apart_name_fuel_mono : FuelMono (runFuel kayo_apart_name_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_apart_name_body)
def __kayo_fn_apart_name_fuel (fuel : Nat) (env : Env) (keys : (List String)) (n : String) (s : KoreSort) : Outcome String := do
  match ← runFuel kayo_apart_name_step fuel (.call_apart_name env keys n s) with
  | .ret_apart_name v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_apart_name := @__kayo_fn_apart_name_fuel
def __kayo_fn_apart_name (env : Env) (keys : (List String)) (n : String) (s : KoreSort) : Outcome String := __kayo_fn_apart_name_fuel defaultFuel env keys n s
end
@[expose] section
inductive kayo_premise_flatIn where
  | call_premise_flat (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern))
inductive kayo_premise_flatOut where
  | ret_premise_flat : ((List String) × (List KorePattern)) → kayo_premise_flatOut
abbrev __kayo_req_premise_flat {ε : Type} (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) : KayoBody kayo_premise_flatIn kayo_premise_flatOut ε ((List String) × (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_premise_flat env keys cs done)) fun
    | .ret_premise_flat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_premise_flat (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) : KayoBody kayo_premise_flatIn kayo_premise_flatOut Empty ((List String) × (List KorePattern)) :=
  (match cs with | [] => (pure (keys, done)) | ((KorePattern.Exists _ (KoreElemVar.ElemVar n s) body) :: rest) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_apart_name env keys n s)); (let m := __k_lv_0; (do let __k_lv_3 ← (if (m == n) then (pure body) else (do let __k_arg_2 ← (do let __k_k_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (KayoMap.empty : KayoMap String KorePattern) __k_k_1 (KorePattern.ElemVar (KoreElemVar.ElemVar m s)))); KayoBody.lift (__kayo_fn_replace_vars __k_arg_2 body))); (let inner := __k_lv_3; (do let __k_arg_5 ← (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_var_key m s)); pure (keys ++ [__k_e_4])); let __k_arg_7 ← (do let __k_a_6 ← (KayoBody.lift (__kayo_fn_flatten_and inner)); pure (__k_a_6 ++ rest)); (__kayo_req_premise_flat env __k_arg_5 __k_arg_7 done)))))) | ((KorePattern.And s xs) :: rest) => (do let __k_arg_9 ← (do let __k_a_8 ← (KayoBody.lift (__kayo_fn_flatten_and (KorePattern.And s xs))); pure (__k_a_8 ++ rest)); (__kayo_req_premise_flat env keys __k_arg_9 done)) | ((KorePattern.Top _) :: rest) => ((__kayo_req_premise_flat env keys rest done)) | (c :: rest) => ((__kayo_req_premise_flat env keys rest (done ++ [c]))))
def kayo_premise_flat_body : kayo_premise_flatIn → KayoBody kayo_premise_flatIn kayo_premise_flatOut Empty kayo_premise_flatOut
  | .call_premise_flat env keys cs done => do let v ← __kayo_body_premise_flat env keys cs done; pure (.ret_premise_flat v)
def kayo_premise_flat_step (r : kayo_premise_flatIn → Outcome kayo_premise_flatOut) (s : kayo_premise_flatIn) := (kayo_premise_flat_body s).run r
theorem kayo_premise_flat_fuel_mono : FuelMono (runFuel kayo_premise_flat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_premise_flat_body)
def __kayo_fn_premise_flat_fuel (fuel : Nat) (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) : Outcome ((List String) × (List KorePattern)) := do
  match ← runFuel kayo_premise_flat_step fuel (.call_premise_flat env keys cs done) with
  | .ret_premise_flat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_flat := @__kayo_fn_premise_flat_fuel
def __kayo_fn_premise_flat (env : Env) (keys : (List String)) (cs : (List KorePattern)) (done : (List KorePattern)) : Outcome ((List String) × (List KorePattern)) := __kayo_fn_premise_flat_fuel defaultFuel env keys cs done
end
@[expose] section
inductive kayo_first_openIn where
  | call_first_open (env : Env) (keys : (List String)) (p : KorePattern)
inductive kayo_first_openOut where
  | ret_first_open : (Option KoreElemVar) → kayo_first_openOut
abbrev __kayo_req_first_open {ε : Type} (env : Env) (keys : (List String)) (p : KorePattern) : KayoBody kayo_first_openIn kayo_first_openOut ε (Option KoreElemVar) :=
  KayoBody.bind (KayoBody.request (.call_first_open env keys p)) fun
    | .ret_first_open v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_first_open (env : Env) (keys : (List String)) (p : KorePattern) : KayoBody kayo_first_openIn kayo_first_openOut Empty (Option KoreElemVar) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_6 ← (do let __k_sc_2 ← (do let __k_nb_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_0)); pure (!__k_nb_1)); if __k_sc_2 then (do let __k_fl_3 ← (pure keys); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc k => (if acc then pure true else (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_5)))) __k_fi_4) else pure false); if __k_if_6 then (pure (Option.some (KoreElemVar.ElemVar n s))) else (pure Option.none)) | (KorePattern.Exists _ _ _) => (pure Option.none) | (KorePattern.Forall _ _ _) => (pure Option.none) | _ => (do let __k_fl_7 ← (pure (__kayo_fn_direct_children p)); let __k_fi_8 ← (pure Option.none); __k_fl_7.foldlM (fun acc x => (match acc with | (Option.some _) => (pure acc) | Option.none => ((__kayo_req_first_open env keys x)))) __k_fi_8))
def kayo_first_open_body : kayo_first_openIn → KayoBody kayo_first_openIn kayo_first_openOut Empty kayo_first_openOut
  | .call_first_open env keys p => do let v ← __kayo_body_first_open env keys p; pure (.ret_first_open v)
def kayo_first_open_step (r : kayo_first_openIn → Outcome kayo_first_openOut) (s : kayo_first_openIn) := (kayo_first_open_body s).run r
theorem kayo_first_open_fuel_mono : FuelMono (runFuel kayo_first_open_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_first_open_body)
def __kayo_fn_first_open_fuel (fuel : Nat) (env : Env) (keys : (List String)) (p : KorePattern) : Outcome (Option KoreElemVar) := do
  match ← runFuel kayo_first_open_step fuel (.call_first_open env keys p) with
  | .ret_first_open v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_first_open := @__kayo_fn_first_open_fuel
def __kayo_fn_first_open (env : Env) (keys : (List String)) (p : KorePattern) : Outcome (Option KoreElemVar) := __kayo_fn_first_open_fuel defaultFuel env keys p
end
@[expose] section
inductive kayo_witnessesIn where
  | call_witnesses (th : Theory) (s : KoreSort) (depth : Int)
inductive kayo_witnessesOut where
  | ret_witnesses : (List KorePattern) → kayo_witnessesOut
abbrev __kayo_req_witnesses {ε : Type} (th : Theory) (s : KoreSort) (depth : Int) : KayoBody kayo_witnessesIn kayo_witnessesOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_witnesses th s depth)) fun
    | .ret_witnesses v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_witnesses (th : Theory) (s : KoreSort) (depth : Int) : KayoBody kayo_witnessesIn kayo_witnessesOut Empty (List KorePattern) :=
  (if (__kayo_fn_sort_hooked th s "BOOL.Bool") then (pure [(KorePattern.Dv s "\"true\""), (KorePattern.Dv s "\"false\"")]) else (if (__kayo_fn_sort_hooked th s "INT.Int") then (do let __k_fl_0 ← (pure [(0 : Int), (1 : Int), (2 : Int), (3 : Int), (4 : Int), (5 : Int), (6 : Int), (7 : Int)]); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let k := __fold_el_1; (pure (Option.some (KorePattern.Dv s (KayoConcat.kConcat (KayoConcat.kConcat "\"" (toString (k : Int))) "\""))))))) else (if (depth == (0 : Int)) then (pure ([] : List KorePattern)) else (do let __k_l_22 ← (do let __k_fl_3 ← (pure ((th).syms).entries); let __k_fi_4 ← (pure ([] : List KorePattern)); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_6 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_6).1; let __k_p2_21 := (__k_lv_6).2; (let f := __k_p1_20; (let info := __k_p2_21; (match info with | (SymInfo.Sym [] args r) => (do let __k_if_8 ← (do let __k_sc_7 ← (if (r != s) then pure true else (pure (KayoSet.contains (th).funcs f))); if __k_sc_7 then pure true else (pure (KayoMap.contains (th).hooks f))); if __k_if_8 then (pure acc) else (match args with | [] => (let v := (KorePattern.App (KoreApp.App f ([] : List KoreSort) ([] : List KorePattern))); (do let __k_if_10 ← (KayoBody.lift (__kayo_fn_one_value th v)); if __k_if_10 then (pure ([v] ++ acc)) else (pure acc))) | [a] => (do let __k_b_19 ← (do let __k_fl_11 ← (do let __k_fl_13 ← (do let __k_arg_15 ← (KayoLift.kLift (KayoInt.kSub depth (1 : Int))); (__kayo_req_witnesses th a __k_arg_15)); kayoFilterMapGather (β := KorePattern) __k_fl_13 (fun __fold_el_3 => (let x := __fold_el_3; (pure (Option.some (KorePattern.App (KoreApp.App f ([] : List KoreSort) [x]))))))); kayoFilterMapGather (β := KorePattern) __k_fl_11 (fun __fold_el_5 => (let v := __fold_el_5; (do let __k_keep_18 ← (KayoBody.lift (__kayo_fn_one_value th v)); pure (if __k_keep_18 then Option.some __fold_el_5 else Option.none))))); pure (acc ++ __k_b_19)) | _ => (pure acc))) | _ => (pure acc)))))))) __k_fi_4); pure (kayoListTake __k_l_22 (UInt64.ofInt WITNESS_BOUND))))))
def kayo_witnesses_body : kayo_witnessesIn → KayoBody kayo_witnessesIn kayo_witnessesOut Empty kayo_witnessesOut
  | .call_witnesses th s depth => do let v ← __kayo_body_witnesses th s depth; pure (.ret_witnesses v)
def kayo_witnesses_step (r : kayo_witnessesIn → Outcome kayo_witnessesOut) (s : kayo_witnessesIn) := (kayo_witnesses_body s).run r
theorem kayo_witnesses_fuel_mono : FuelMono (runFuel kayo_witnesses_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_witnesses_body)
def __kayo_fn_witnesses_fuel (fuel : Nat) (th : Theory) (s : KoreSort) (depth : Int) : Outcome (List KorePattern) := do
  match ← runFuel kayo_witnesses_step fuel (.call_witnesses th s depth) with
  | .ret_witnesses v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_witnesses := @__kayo_fn_witnesses_fuel
def __kayo_fn_witnesses (th : Theory) (s : KoreSort) (depth : Int) : Outcome (List KorePattern) := __kayo_fn_witnesses_fuel defaultFuel th s depth
end
def __kayo_fn_told_true (th : Theory) (p : KorePattern) (v : KorePattern) : Outcome Bool :=
  ((do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_is_predicate p)); if __k_sc_0 then (pure (!(__kayo_fn_is_bottom p))) else pure false); if __k_sc_1 then (match v with | (KorePattern.Dv s raw) => (if (__kayo_fn_sort_hooked th s "BOOL.Bool") then (pure (raw == "\"true\"")) else pure false) | _ => (pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_twice_negatedIn where
  | call_twice_negated (p : KorePattern)
inductive kayo_twice_negatedOut where
  | ret_twice_negated : KorePattern → kayo_twice_negatedOut
abbrev __kayo_req_twice_negated {ε : Type} (p : KorePattern) : KayoBody kayo_twice_negatedIn kayo_twice_negatedOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_twice_negated p)) fun
    | .ret_twice_negated v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_twice_negated (p : KorePattern) : KayoBody kayo_twice_negatedIn kayo_twice_negatedOut Empty KorePattern :=
  (match p with | (KorePattern.Not _ (KorePattern.Not _ x)) => ((__kayo_req_twice_negated x)) | _ => (pure p))
def kayo_twice_negated_body : kayo_twice_negatedIn → KayoBody kayo_twice_negatedIn kayo_twice_negatedOut Empty kayo_twice_negatedOut
  | .call_twice_negated p => do let v ← __kayo_body_twice_negated p; pure (.ret_twice_negated v)
def kayo_twice_negated_step (r : kayo_twice_negatedIn → Outcome kayo_twice_negatedOut) (s : kayo_twice_negatedIn) := (kayo_twice_negated_body s).run r
theorem kayo_twice_negated_fuel_mono : FuelMono (runFuel kayo_twice_negated_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_twice_negated_body)
def __kayo_fn_twice_negated_fuel (fuel : Nat) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_twice_negated_step fuel (.call_twice_negated p) with
  | .ret_twice_negated v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_twice_negated := @__kayo_fn_twice_negated_fuel
def __kayo_fn_twice_negated (p : KorePattern) : Outcome KorePattern := __kayo_fn_twice_negated_fuel defaultFuel p
end
def __kayo_fn_x_sort (p : KorePattern) : KoreSort :=
  (match p with | (KorePattern.Ceil _ r _) => r | _ => (KoreSort.Var ""))
def __kayo_fn_unasking (th : Theory) : Theory :=
  Id.run ((pure ({ th with readings := (KayoMap.remove (th).readings KEYS_ASKED) } : Theory)) : Id Theory)
def __kayo_fn_is_top_m4eval (p : KorePattern) : Bool :=
  (match p with | (KorePattern.Top _) => true | _ => false)
def __kayo_fn_all_args_denote_one (th : Theory) (app : KorePattern) : Outcome Bool :=
  ((match app with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_denotes_one th x)) else pure false)) __k_fi_1) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_total_bottom_halt (th : Theory) (app : KorePattern) : Outcome KoreEnd :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_all_args_denote_one th app)); if __k_if_0 then (pure (KoreEnd.NoModel ["kk:t836-written-facts-no-denotation"])) else (pure (__kayo_fn_unsupported "total-bottom"))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_total_head (th : Theory) (app : KorePattern) : Outcome Bool :=
  ((match app with | (KorePattern.App (KoreApp.App f fs _)) => (if (KayoSet.contains (th).total f) then (KayoBody.lift (__kayo_fn_instance_valued (th).sentences f fs)) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_firm_keysIn where
  | call_firm_keys (th : Theory) (p : KorePattern) (acc : (List String))
inductive kayo_firm_keysOut where
  | ret_firm_keys : (List String) → kayo_firm_keysOut
abbrev __kayo_req_firm_keys {ε : Type} (th : Theory) (p : KorePattern) (acc : (List String)) : KayoBody kayo_firm_keysIn kayo_firm_keysOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_firm_keys th p acc)) fun
    | .ret_firm_keys v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_firm_keys (th : Theory) (p : KorePattern) (acc : (List String)) : KayoBody kayo_firm_keysIn kayo_firm_keysOut Empty (List String) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (acc ++ [__k_e_0])) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_one_way_head th f fs)); if __k_if_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => ((__kayo_req_firm_keys th x a))) __k_fi_3) else (pure acc)) | (KorePattern.And _ xs) => (do let __k_fl_4 ← (pure xs); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_firm_keys th x a))) __k_fi_5) | _ => (pure acc))
def kayo_firm_keys_body : kayo_firm_keysIn → KayoBody kayo_firm_keysIn kayo_firm_keysOut Empty kayo_firm_keysOut
  | .call_firm_keys th p acc => do let v ← __kayo_body_firm_keys th p acc; pure (.ret_firm_keys v)
def kayo_firm_keys_step (r : kayo_firm_keysIn → Outcome kayo_firm_keysOut) (s : kayo_firm_keysIn) := (kayo_firm_keys_body s).run r
theorem kayo_firm_keys_fuel_mono : FuelMono (runFuel kayo_firm_keys_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_firm_keys_body)
def __kayo_fn_firm_keys_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_firm_keys_step fuel (.call_firm_keys th p acc) with
  | .ret_firm_keys v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_firm_keys := @__kayo_fn_firm_keys_fuel
def __kayo_fn_firm_keys (th : Theory) (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_firm_keys_fuel defaultFuel th p acc
end
def __kayo_fn_firmed (th : Theory) (parts : (List KorePattern)) (env : Env) : Outcome Env :=
  ((if ((env).loose == ([] : List String)) then (pure env) else (do let __k_lv_2 ← (do let __k_fl_0 ← (pure parts); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun a x => (KayoBody.lift (__kayo_fn_firm_keys th x a))) __k_fi_1); (let firm := __k_lv_2; (do let __k_sf_10 ← (do let __k_fl_3 ← (pure (env).loose); kayoFilterMapGather (β := String) __k_fl_3 (fun __fold_el_1 => (let k := __fold_el_1; (do let __k_keep_9 ← (do let __k_nb_8 ← (do let __k_fl_6 ← (pure firm); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else (pure (x == k)))) __k_fi_7); pure (!__k_nb_8)); pure (if __k_keep_9 then Option.some __fold_el_1 else Option.none))))); pure ({ env with loose := __k_sf_10 } : Env))))) : KayoBody Unit Unit Empty Env).run (fun _ => .timeout)
@[expose] section
inductive kayo_bound_keysIn where
  | call_bound_keys (p : KorePattern) (acc : (List String))
inductive kayo_bound_keysOut where
  | ret_bound_keys : (List String) → kayo_bound_keysOut
abbrev __kayo_req_bound_keys {ε : Type} (p : KorePattern) (acc : (List String)) : KayoBody kayo_bound_keysIn kayo_bound_keysOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_bound_keys p acc)) fun
    | .ret_bound_keys v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bound_keys (p : KorePattern) (acc : (List String)) : KayoBody kayo_bound_keysIn kayo_bound_keysOut Empty (List String) :=
  (match p with | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) body) => (do let __k_arg_1 ← (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (acc ++ [__k_e_0])); (__kayo_req_bound_keys body __k_arg_1)) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) body) => (do let __k_arg_3 ← (do let __k_e_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (acc ++ [__k_e_2])); (__kayo_req_bound_keys body __k_arg_3)) | _ => (do let __k_fl_4 ← (pure (__kayo_fn_direct_children p)); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_bound_keys x a))) __k_fi_5))
def kayo_bound_keys_body : kayo_bound_keysIn → KayoBody kayo_bound_keysIn kayo_bound_keysOut Empty kayo_bound_keysOut
  | .call_bound_keys p acc => do let v ← __kayo_body_bound_keys p acc; pure (.ret_bound_keys v)
def kayo_bound_keys_step (r : kayo_bound_keysIn → Outcome kayo_bound_keysOut) (s : kayo_bound_keysIn) := (kayo_bound_keys_body s).run r
theorem kayo_bound_keys_fuel_mono : FuelMono (runFuel kayo_bound_keys_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bound_keys_body)
def __kayo_fn_bound_keys_fuel (fuel : Nat) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_bound_keys_step fuel (.call_bound_keys p acc) with
  | .ret_bound_keys v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bound_keys := @__kayo_fn_bound_keys_fuel
def __kayo_fn_bound_keys (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_bound_keys_fuel defaultFuel p acc
end
@[expose] section
inductive kayo_hoistedIn where
  | call_hoisted (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern))
inductive kayo_hoistedOut where
  | ret_hoisted : ((List KorePattern) × (List String)) → kayo_hoistedOut
abbrev __kayo_req_hoisted {ε : Type} (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) : KayoBody kayo_hoistedIn kayo_hoistedOut ε ((List KorePattern) × (List String)) :=
  KayoBody.bind (KayoBody.request (.call_hoisted cs keys done)) fun
    | .ret_hoisted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_hoisted (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) : KayoBody kayo_hoistedIn kayo_hoistedOut Empty ((List KorePattern) × (List String)) :=
  (match cs with | [] => (pure (done, keys)) | ((KorePattern.Exists _ (KoreElemVar.ElemVar n s) body) :: rest) => (do let __k_if_3 ← (do let __k_fl_0 ← (pure keys); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc k => (if acc then pure true else (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (k == __k_cmp_2)))) __k_fi_1); if __k_if_3 then (pure ((done ++ cs), keys)) else (do let __k_arg_5 ← (do let __k_a_4 ← (KayoBody.lift (__kayo_fn_flatten_and body)); pure (__k_a_4 ++ rest)); let __k_arg_7 ← (do let __k_e_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (keys ++ [__k_e_6])); (__kayo_req_hoisted __k_arg_5 __k_arg_7 done))) | ((KorePattern.And s xs) :: rest) => (do let __k_arg_9 ← (do let __k_a_8 ← (KayoBody.lift (__kayo_fn_flatten_and (KorePattern.And s xs))); pure (__k_a_8 ++ rest)); (__kayo_req_hoisted __k_arg_9 keys done)) | (c :: rest) => ((__kayo_req_hoisted rest keys (done ++ [c]))))
def kayo_hoisted_body : kayo_hoistedIn → KayoBody kayo_hoistedIn kayo_hoistedOut Empty kayo_hoistedOut
  | .call_hoisted cs keys done => do let v ← __kayo_body_hoisted cs keys done; pure (.ret_hoisted v)
def kayo_hoisted_step (r : kayo_hoistedIn → Outcome kayo_hoistedOut) (s : kayo_hoistedIn) := (kayo_hoisted_body s).run r
theorem kayo_hoisted_fuel_mono : FuelMono (runFuel kayo_hoisted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hoisted_body)
def __kayo_fn_hoisted_fuel (fuel : Nat) (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) : Outcome ((List KorePattern) × (List String)) := do
  match ← runFuel kayo_hoisted_step fuel (.call_hoisted cs keys done) with
  | .ret_hoisted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_hoisted := @__kayo_fn_hoisted_fuel
def __kayo_fn_hoisted (cs : (List KorePattern)) (keys : (List String)) (done : (List KorePattern)) : Outcome ((List KorePattern) × (List String)) := __kayo_fn_hoisted_fuel defaultFuel cs keys done
end
@[expose] section
inductive kayo_var_keysIn where
  | call_var_keys (p : KorePattern) (acc : (List String))
inductive kayo_var_keysOut where
  | ret_var_keys : (List String) → kayo_var_keysOut
abbrev __kayo_req_var_keys {ε : Type} (p : KorePattern) (acc : (List String)) : KayoBody kayo_var_keysIn kayo_var_keysOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_var_keys p acc)) fun
    | .ret_var_keys v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_var_keys (p : KorePattern) (acc : (List String)) : KayoBody kayo_var_keysIn kayo_var_keysOut Empty (List String) :=
  (match p with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_e_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (acc ++ [__k_e_0])) | (KorePattern.SetVar (KoreSetVar.SetVar n s)) => (do let __k_e_1 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (acc ++ [__k_e_1])) | _ => (do let __k_fl_2 ← (pure (__kayo_fn_direct_children p)); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a x => ((__kayo_req_var_keys x a))) __k_fi_3))
def kayo_var_keys_body : kayo_var_keysIn → KayoBody kayo_var_keysIn kayo_var_keysOut Empty kayo_var_keysOut
  | .call_var_keys p acc => do let v ← __kayo_body_var_keys p acc; pure (.ret_var_keys v)
def kayo_var_keys_step (r : kayo_var_keysIn → Outcome kayo_var_keysOut) (s : kayo_var_keysIn) := (kayo_var_keys_body s).run r
theorem kayo_var_keys_fuel_mono : FuelMono (runFuel kayo_var_keys_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_var_keys_body)
def __kayo_fn_var_keys_fuel (fuel : Nat) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_var_keys_step fuel (.call_var_keys p acc) with
  | .ret_var_keys v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_var_keys := @__kayo_fn_var_keys_fuel
def __kayo_fn_var_keys (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_var_keys_fuel defaultFuel p acc
end
@[expose] section
inductive kayo_stuck_functionIn where
  | call_stuck_function (th : Theory) (p : KorePattern)
inductive kayo_stuck_functionOut where
  | ret_stuck_function : Bool → kayo_stuck_functionOut
abbrev __kayo_req_stuck_function {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_stuck_functionIn kayo_stuck_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_stuck_function th p)) fun
    | .ret_stuck_function v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stuck_function (th : Theory) (p : KorePattern) : KayoBody kayo_stuck_functionIn kayo_stuck_functionOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_sc_14 ← (if (KayoSet.contains (th).funcs f) then (let __k_scrut_0 := (KayoMap.get (th).hooks f); (match __k_scrut_0 with | (Option.some k) => (do let __k_sc_12 ← (do let __k_sc_10 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (k != "") then (pure (!(__kayo_fn_unnamed_value_key k))) else pure false); if __k_sc_1 then (pure (!(__kayo_fn_is_coll_ctor k))) else pure false); if __k_sc_2 then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_standing th p)); pure (__k_cmp_3 == Option.none)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_float_unnamed th p)); pure (!__k_nb_5)) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_made_of th p)); pure (__k_cmp_7 == Option.none)) else pure false); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_kept_residual th p)); pure (!__k_nb_9)) else pure false); if __k_sc_10 then (do let __k_nb_11 ← (KayoBody.lift (__kayo_fn_range_kept th p)); pure (!__k_nb_11)) else pure false); if __k_sc_12 then (do let __k_nb_13 ← (KayoBody.lift (__kayo_fn_held_app th k f ss ps)); pure (!__k_nb_13)) else pure false) | Option.none => (pure true))) else pure false); if __k_sc_14 then pure true else (do let __k_fl_15 ← (pure ps); let __k_fi_16 ← (pure false); __k_fl_15.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_stuck_function th x)))) __k_fi_16)) | _ => (do let __k_fl_17 ← (pure (__kayo_fn_direct_children p)); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_stuck_function th x)))) __k_fi_18))
def kayo_stuck_function_body : kayo_stuck_functionIn → KayoBody kayo_stuck_functionIn kayo_stuck_functionOut Empty kayo_stuck_functionOut
  | .call_stuck_function th p => do let v ← __kayo_body_stuck_function th p; pure (.ret_stuck_function v)
def kayo_stuck_function_step (r : kayo_stuck_functionIn → Outcome kayo_stuck_functionOut) (s : kayo_stuck_functionIn) := (kayo_stuck_function_body s).run r
theorem kayo_stuck_function_fuel_mono : FuelMono (runFuel kayo_stuck_function_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stuck_function_body)
def __kayo_fn_stuck_function_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_stuck_function_step fuel (.call_stuck_function th p) with
  | .ret_stuck_function v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stuck_function := @__kayo_fn_stuck_function_fuel
def __kayo_fn_stuck_function (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_stuck_function_fuel defaultFuel th p
end
@[expose] section
inductive kayo_unvaluedIn where
  | call_unvalued (th : Theory) (p : KorePattern)
inductive kayo_unvaluedOut where
  | ret_unvalued : Bool → kayo_unvaluedOut
abbrev __kayo_req_unvalued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_unvaluedIn kayo_unvaluedOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_unvalued th p)) fun
    | .ret_unvalued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unvalued (th : Theory) (p : KorePattern) : KayoBody kayo_unvaluedIn kayo_unvaluedOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_unvalued th x)))) __k_fi_3)) | _ => (pure false))
def kayo_unvalued_body : kayo_unvaluedIn → KayoBody kayo_unvaluedIn kayo_unvaluedOut Empty kayo_unvaluedOut
  | .call_unvalued th p => do let v ← __kayo_body_unvalued th p; pure (.ret_unvalued v)
def kayo_unvalued_step (r : kayo_unvaluedIn → Outcome kayo_unvaluedOut) (s : kayo_unvaluedIn) := (kayo_unvalued_body s).run r
theorem kayo_unvalued_fuel_mono : FuelMono (runFuel kayo_unvalued_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unvalued_body)
def __kayo_fn_unvalued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_unvalued_step fuel (.call_unvalued th p) with
  | .ret_unvalued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unvalued := @__kayo_fn_unvalued_fuel
def __kayo_fn_unvalued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_unvalued_fuel defaultFuel th p
end
def __kayo_fn_undecided_match (th : Theory) (t : KorePattern) : Outcome KoreEnd :=
  ((do let __k_if_3 ← (do let __k_sc_0 ← (if (th).explicit then (pure ((__kayo_fn_reading th "function-application-without-equation") == Option.none)) else pure false); if __k_sc_0 then (do let __k_fl_1 ← (pure (__kayo_fn_direct_children t)); let __k_fi_2 ← (KayoBody.lift (__kayo_fn_stuck_function th t)); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_unvalued th x)))) __k_fi_2) else pure false); if __k_if_3 then (pure (KoreEnd.Open [T13])) else (pure (__kayo_fn_unsupported UNDECIDED_MATCH))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_denotes_nonemptyIn where
  | call_denotes_nonempty (th : Theory) (p : KorePattern)
inductive kayo_denotes_nonemptyOut where
  | ret_denotes_nonempty : Bool → kayo_denotes_nonemptyOut
abbrev __kayo_req_denotes_nonempty {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_denotes_nonemptyIn kayo_denotes_nonemptyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_denotes_nonempty th p)) fun
    | .ret_denotes_nonempty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_denotes_nonempty (th : Theory) (p : KorePattern) : KayoBody kayo_denotes_nonemptyIn kayo_denotes_nonemptyOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_made_of th p)); (match __k_scrut_0 with | (Option.some (_, x)) => ((__kayo_req_denotes_nonempty th x)) | Option.none => (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).total f) then pure true else (KayoBody.lift (__kayo_fn_linked_cast th f fs))); if __k_sc_1 then pure true else (pure (KayoSet.contains (th).plain_terms f))); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_denotes_nonempty th x)) else pure false)) __k_fi_4) else pure false))) | _ => (pure false))
def kayo_denotes_nonempty_body : kayo_denotes_nonemptyIn → KayoBody kayo_denotes_nonemptyIn kayo_denotes_nonemptyOut Empty kayo_denotes_nonemptyOut
  | .call_denotes_nonempty th p => do let v ← __kayo_body_denotes_nonempty th p; pure (.ret_denotes_nonempty v)
def kayo_denotes_nonempty_step (r : kayo_denotes_nonemptyIn → Outcome kayo_denotes_nonemptyOut) (s : kayo_denotes_nonemptyIn) := (kayo_denotes_nonempty_body s).run r
theorem kayo_denotes_nonempty_fuel_mono : FuelMono (runFuel kayo_denotes_nonempty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_denotes_nonempty_body)
def __kayo_fn_denotes_nonempty_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_denotes_nonempty_step fuel (.call_denotes_nonempty th p) with
  | .ret_denotes_nonempty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_denotes_nonempty := @__kayo_fn_denotes_nonempty_fuel
def __kayo_fn_denotes_nonempty (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_denotes_nonempty_fuel defaultFuel th p
end
def __kayo_fn_dropped_undefined (th : Theory) (env : Env) (lhs : KorePattern) (rhs : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_var_keys rhs ([] : List String))); (let kept := __k_lv_0; (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_var_keys lhs ([] : List String))); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc k => (if acc then pure true else (do let __k_sc_6 ← (do let __k_nb_5 ← (do let __k_fl_3 ← (pure kept); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b x => (if b then pure true else (pure (x == k)))) __k_fi_4); pure (!__k_nb_5)); if __k_sc_6 then (let __k_scrut_7 := (KayoMap.get (env).terms k); (match __k_scrut_7 with | (Option.some v) => (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_denotes_nonempty th v)); pure (!__k_nb_8)) | Option.none => (pure true))) else pure false))) __k_fi_2))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_args_gapIn where
  | call_args_gap (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern))
  | call_head_gap (th : Theory) (l : KorePattern) (s : KorePattern)
inductive kayo_args_gapOut where
  | ret_args_gap : Bool → kayo_args_gapOut
  | ret_head_gap : Bool → kayo_args_gapOut
abbrev __kayo_req_args_gap {ε : Type} (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) : KayoBody kayo_args_gapIn kayo_args_gapOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_args_gap th ls xs)) fun
    | .ret_args_gap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_head_gap {ε : Type} (th : Theory) (l : KorePattern) (s : KorePattern) : KayoBody kayo_args_gapIn kayo_args_gapOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_head_gap th l s)) fun
    | .ret_head_gap v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_args_gap (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) : KayoBody kayo_args_gapIn kayo_args_gapOut Empty Bool :=
  (let __k_scrut_0 := (ls, xs); (match __k_scrut_0 with | ((a :: ra), (b :: rb)) => (do let __k_sc_1 ← ((__kayo_req_head_gap th a b)); if __k_sc_1 then pure true else ((__kayo_req_args_gap th ra rb))) | _ => (pure false)))
def __kayo_body_head_gap (th : Theory) (l : KorePattern) (s : KorePattern) : KayoBody kayo_args_gapIn kayo_args_gapOut Empty Bool :=
  (let __k_scrut_0 := (l, s); (match __k_scrut_0 with | ((KorePattern.ElemVar _), _) => (pure false) | ((KorePattern.SetVar _), _) => (pure false) | ((KorePattern.App (KoreApp.App f fs ls)), (KorePattern.App (KoreApp.App g gs xs))) => (do let __k_if_2 ← (do let __k_sc_1 ← (if (f == g) then (pure (fs == gs)) else pure false); if __k_sc_1 then (pure ((UInt64.ofNat (ls).length) == (UInt64.ofNat (xs).length))) else pure false); if __k_if_2 then (do let __k_sc_3 ← (if (KayoSet.contains (th).equated f) then (pure (ls != xs)) else pure false); if __k_sc_3 then pure true else ((__kayo_req_args_gap th ls xs))) else (do let __k_sc_4 ← (if (KayoSet.contains (th).equated f) then pure true else (pure (KayoSet.contains (th).equated g))); if __k_sc_4 then (do let __k_nb_9 ← (do let __k_e_8 ← (do let __k_a_6 ← (do let __k_a_5 ← (KayoBody.lift (__kayo_fn_head_key f fs)); pure (KayoConcat.kConcat __k_a_5 "|")); let __k_b_7 ← (KayoBody.lift (__kayo_fn_head_key g gs)); pure (KayoConcat.kConcat __k_a_6 __k_b_7)); pure (KayoSet.contains (th).apart __k_e_8)); pure (!__k_nb_9)) else pure false)) | ((KorePattern.App (KoreApp.App f _ _)), _) => (if (KayoSet.contains (th).equated f) then pure true else (KayoBody.lift (__kayo_fn_mentions_equated th s))) | (_, (KorePattern.App (KoreApp.App g _ _))) => (if (KayoSet.contains (th).equated g) then pure true else (KayoBody.lift (__kayo_fn_mentions_equated th l))) | _ => (do let __k_sc_10 ← (KayoBody.lift (__kayo_fn_mentions_equated th l)); if __k_sc_10 then pure true else (KayoBody.lift (__kayo_fn_mentions_equated th s)))))
def kayo_args_gap_body : kayo_args_gapIn → KayoBody kayo_args_gapIn kayo_args_gapOut Empty kayo_args_gapOut
  | .call_args_gap th ls xs => do let v ← __kayo_body_args_gap th ls xs; pure (.ret_args_gap v)
  | .call_head_gap th l s => do let v ← __kayo_body_head_gap th l s; pure (.ret_head_gap v)
def kayo_args_gap_step (r : kayo_args_gapIn → Outcome kayo_args_gapOut) (s : kayo_args_gapIn) := (kayo_args_gap_body s).run r
theorem kayo_args_gap_fuel_mono : FuelMono (runFuel kayo_args_gap_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_args_gap_body)
theorem kayo_args_gap_step_eq (__r : kayo_args_gapIn → Outcome kayo_args_gapOut) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) :
    kayo_args_gap_step __r (.call_args_gap th ls xs) =
      KayoProg.run (do let v ← __kayo_body_args_gap th ls xs; pure (.ret_args_gap v)) __r := rfl
abbrev kayo_head_gapIn := kayo_args_gapIn
abbrev kayo_head_gapOut := kayo_args_gapOut
abbrev kayo_head_gap_step := kayo_args_gap_step
theorem kayo_head_gap_fuel_mono : FuelMono (runFuel kayo_head_gap_step) := kayo_args_gap_fuel_mono
theorem kayo_head_gap_step_eq (__r : kayo_args_gapIn → Outcome kayo_args_gapOut) (th : Theory) (l : KorePattern) (s : KorePattern) :
    kayo_head_gap_step __r (.call_head_gap th l s) =
      KayoProg.run (do let v ← __kayo_body_head_gap th l s; pure (.ret_head_gap v)) __r := rfl
def __kayo_fn_args_gap_fuel (fuel : Nat) (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_args_gap_step fuel (.call_args_gap th ls xs) with
  | .ret_args_gap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_args_gap := @__kayo_fn_args_gap_fuel
def __kayo_fn_args_gap (th : Theory) (ls : (List KorePattern)) (xs : (List KorePattern)) : Outcome Bool := __kayo_fn_args_gap_fuel defaultFuel th ls xs
def __kayo_fn_head_gap_fuel (fuel : Nat) (th : Theory) (l : KorePattern) (s : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_args_gap_step fuel (.call_head_gap th l s) with
  | .ret_head_gap v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_head_gap := @__kayo_fn_head_gap_fuel
def __kayo_fn_head_gap (th : Theory) (l : KorePattern) (s : KorePattern) : Outcome Bool := __kayo_fn_head_gap_fuel defaultFuel th l s
end
def __kayo_fn_repeats (xs : (List String)) : Bool :=
  Id.run ((do let __k_lv_7 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (false, (KayoSet.empty : KayoSet String))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let d := __k_p1_5; (let seen := __k_p2_6; (let x := __fold_elem; (do let __k_t1_4 ← (if d then pure true else (pure (KayoSet.contains seen x))); pure (__k_t1_4, (KayoSet.insert seen x))))))))) __k_fi_1); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let dup := __k_p1_8; (pure dup)))) : Id Bool)
@[expose] def __kayo_fn_equated_gap (th : Theory) (l : KorePattern) (s : KorePattern) : Outcome Bool :=
  ((if (th).equated_on then (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_head_gap th l s)); if __k_sc_0 then pure true else (do let __k_sc_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_var_keys l ([] : List String))); pure (__kayo_fn_repeats __k_arg_1)); if __k_sc_2 then (KayoBody.lift (__kayo_fn_mentions_equated th s)) else pure false)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_held_veiledIn where
  | call_held_veiled (th : Theory) (p : KorePattern)
inductive kayo_held_veiledOut where
  | ret_held_veiled : KorePattern → kayo_held_veiledOut
abbrev __kayo_req_held_veiled {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_held_veiledIn kayo_held_veiledOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_held_veiled th p)) fun
    | .ret_held_veiled v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_held_veiled (th : Theory) (p : KorePattern) : KayoBody kayo_held_veiledIn kayo_held_veiledOut Empty KorePattern :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms p)); pure ((__kayo_fn_hook_of th f), __k_t2_0)); (match __k_scrut_1 with | ((Option.some key), (Option.some s)) => (do let __k_if_2 ← (if (!(__kayo_fn_is_coll_ctor key)) then (KayoBody.lift (__kayo_fn_held th p)) else pure false); if __k_if_2 then (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (KayoConcat.kConcat "!held " __k_b_3)); pure (KoreElemVar.ElemVar __k_ca_4 s)); pure (KorePattern.ElemVar __k_ca_5)) else (do let __k_ca_11 ← (do let __k_ca_10 ← (do let __k_fl_6 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_9 ← ((__kayo_req_held_veiled th x)); pure (Option.some __k_item_9))))); pure (KoreApp.App f ss __k_ca_10)); pure (KorePattern.App __k_ca_11))) | _ => (do let __k_ca_17 ← (do let __k_ca_16 ← (do let __k_fl_12 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_15 ← ((__kayo_req_held_veiled th x)); pure (Option.some __k_item_15))))); pure (KoreApp.App f ss __k_ca_16)); pure (KorePattern.App __k_ca_17)))) | _ => (pure p))
def kayo_held_veiled_body : kayo_held_veiledIn → KayoBody kayo_held_veiledIn kayo_held_veiledOut Empty kayo_held_veiledOut
  | .call_held_veiled th p => do let v ← __kayo_body_held_veiled th p; pure (.ret_held_veiled v)
def kayo_held_veiled_step (r : kayo_held_veiledIn → Outcome kayo_held_veiledOut) (s : kayo_held_veiledIn) := (kayo_held_veiled_body s).run r
theorem kayo_held_veiled_fuel_mono : FuelMono (runFuel kayo_held_veiled_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_held_veiled_body)
def __kayo_fn_held_veiled_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_held_veiled_step fuel (.call_held_veiled th p) with
  | .ret_held_veiled v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_veiled := @__kayo_fn_held_veiled_fuel
def __kayo_fn_held_veiled (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_held_veiled_fuel defaultFuel th p
end
def __kayo_fn_held_unread (th : Theory) (lhs : KorePattern) (state : KorePattern) : Outcome Bool :=
  ((do let __k_sc_2 ← (do let __k_sc_0 ← (if (!(KayoMap.contains (th).readings UNNAMED)) then (KayoBody.lift (__kayo_fn_held th state)) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_held_calls th state ([] : List KorePattern))); pure (__k_cmp_1 != ([] : List KorePattern))) else pure false); if __k_sc_2 then (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_held_veiled th state)); KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs __k_arg_3)); (match __k_scrut_4 with | (Matches.Envs es) => (do let __k_fl_5 ← (pure es); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc e => (do let __k_sc_7 ← (if acc then pure true else (pure (e).doubt)); if __k_sc_7 then pure true else (pure ((e).loose != ([] : List String))))) __k_fi_6) | _ => (pure true))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_higher (p : Prio) (q : Prio) : Bool :=
  (decide ((__kayo_fn_prio_value p) < (__kayo_fn_prio_value q)))
def __kayo_checked_higher (p : Prio) (q : Prio) : KayoRes Bool :=
  (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_prio_value p)); let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_prio_value q)); pure (decide (__k_cmp_0 < __k_cmp_1)))
@[expose] section
inductive kayo_withdrawnIn where
  | call_withdrawn (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern)
inductive kayo_withdrawnOut where
  | ret_withdrawn : (Option Bool) → kayo_withdrawnOut
abbrev __kayo_req_withdrawn {ε : Type} (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) : KayoBody kayo_withdrawnIn kayo_withdrawnOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_withdrawn th app p lhs)) fun
    | .ret_withdrawn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_withdrawn (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) : KayoBody kayo_withdrawnIn kayo_withdrawnOut Empty (Option Bool) :=
  (do let __k_fl_0 ← (pure (KayoMap.getOr (th).eqns (__kayo_fn_app_head app) ([] : List Eqn))); let __k_fi_1 ← (pure (Option.some false)); __k_fl_0.foldlM (fun acc e => (match e with | (Eqn.Eqn q head conds _ _) => (do let __k_if_3 ← (if (acc != (Option.some false)) then pure true else (do let __k_nb_2 ← (KayoLift.kLift (__kayo_checked_higher q p)); pure (!__k_nb_2))); if __k_if_3 then (pure acc) else (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs head)); (match __k_scrut_4 with | (Matches.Envs [env]) => (do let __k_if_6 ← (do let __k_sc_5 ← (if (conds == ([] : List KorePattern)) then (pure (!(env).doubt)) else pure false); if __k_sc_5 then (pure ((env).loose == ([] : List String))) else pure false); if __k_if_6 then (pure (Option.some true)) else (pure Option.none)) | (Matches.Envs []) => (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) head lhs)); (match __k_scrut_7 with | (Matches.Envs []) => (pure (Option.some false)) | _ => (pure Option.none))) | _ => (pure Option.none)))))) __k_fi_1)
def kayo_withdrawn_body : kayo_withdrawnIn → KayoBody kayo_withdrawnIn kayo_withdrawnOut Empty kayo_withdrawnOut
  | .call_withdrawn th app p lhs => do let v ← __kayo_body_withdrawn th app p lhs; pure (.ret_withdrawn v)
def kayo_withdrawn_step (r : kayo_withdrawnIn → Outcome kayo_withdrawnOut) (s : kayo_withdrawnIn) := (kayo_withdrawn_body s).run r
theorem kayo_withdrawn_fuel_mono : FuelMono (runFuel kayo_withdrawn_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_withdrawn_body)
def __kayo_fn_withdrawn_fuel (fuel : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_withdrawn_step fuel (.call_withdrawn th app p lhs) with
  | .ret_withdrawn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_withdrawn := @__kayo_fn_withdrawn_fuel
def __kayo_fn_withdrawn (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) : Outcome (Option Bool) := __kayo_fn_withdrawn_fuel defaultFuel th app p lhs
end
@[expose] section
inductive kayo_span_fireIn where
  | call_span_fire (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern)
inductive kayo_span_fireOut where
  | ret_span_fire : Fire → kayo_span_fireOut
abbrev __kayo_req_span_fire {ε : Type} (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) : KayoBody kayo_span_fireIn kayo_span_fireOut ε Fire :=
  KayoBody.bind (KayoBody.request (.call_span_fire th app p lhs rhs)) fun
    | .ret_span_fire v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_span_fire (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) : KayoBody kayo_span_fireIn kayo_span_fireOut Empty Fire :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs app)); (match __k_scrut_0 with | (Matches.Envs []) => (pure Fire.Skip) | (Matches.Envs [env]) => (do let __k_if_1 ← (if (env).doubt then pure true else (pure ((env).loose != ([] : List String)))); if __k_if_1 then (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_undecided_match th app)); pure (Fire.Halt __k_ca_2)) else (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_withdrawn th app p lhs)); (match __k_scrut_3 with | Option.none => (pure (Fire.Halt (__kayo_fn_unsupported (__kayo_fn_unsure_ticket th)))) | (Option.some true) => (pure (Fire.Dead p)) | (Option.some false) => (if (__kayo_fn_is_bottom rhs) then (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_total_head th app)); if __k_if_4 then (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_total_bottom_halt th app)); pure (Fire.Halt __k_ca_5)) else (pure (Fire.Hit p (Option.some rhs)))) else (do let __k_if_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_total_head th app)); if __k_sc_6 then (pure (!(__kayo_fn_is_top_m4eval rhs))) else pure false); if __k_if_7 then (do let __k_ca_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_instantiate env rhs)); pure (Option.some __k_arg_8)); pure (Fire.Hit p __k_ca_9)) else (pure (Fire.Dead p))))))) | _ => (pure (Fire.Halt (__kayo_fn_unsupported (__kayo_fn_unsure_ticket th))))))
def kayo_span_fire_body : kayo_span_fireIn → KayoBody kayo_span_fireIn kayo_span_fireOut Empty kayo_span_fireOut
  | .call_span_fire th app p lhs rhs => do let v ← __kayo_body_span_fire th app p lhs rhs; pure (.ret_span_fire v)
def kayo_span_fire_step (r : kayo_span_fireIn → Outcome kayo_span_fireOut) (s : kayo_span_fireIn) := (kayo_span_fire_body s).run r
theorem kayo_span_fire_fuel_mono : FuelMono (runFuel kayo_span_fire_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_span_fire_body)
def __kayo_fn_span_fire_fuel (fuel : Nat) (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) : Outcome Fire := do
  match ← runFuel kayo_span_fire_step fuel (.call_span_fire th app p lhs rhs) with
  | .ret_span_fire v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_span_fire := @__kayo_fn_span_fire_fuel
def __kayo_fn_span_fire (th : Theory) (app : KorePattern) (p : Prio) (lhs : KorePattern) (rhs : KorePattern) : Outcome Fire := __kayo_fn_span_fire_fuel defaultFuel th app p lhs rhs
end
def __kayo_fn_total_alone (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((do let __k_sc_4 ← (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (do let __k_sc_3 ← (do let __k_sc_2 ← (if (n == (__kayo_fn_app_head p)) then (pure (__kayo_fn_has_attr attrs "total")) else pure false); if __k_sc_2 then (pure (!(__kayo_fn_has_attr attrs "function"))) else pure false); if __k_sc_3 then (pure (!(__kayo_fn_has_attr attrs "functional"))) else pure false) | _ => (pure false)))) __k_fi_1); if __k_sc_4 then (do let __k_nb_7 ← (do let __k_fl_5 ← (pure (th).sentences); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ _ (KorePattern.Equals _ _ (KorePattern.ElemVar _) t)) _) => (pure ((__kayo_fn_app_head t) == (__kayo_fn_app_head p))) | _ => (pure false)))) __k_fi_6); pure (!__k_nb_7)) else pure false) : Id Bool)
def __kayo_fn_marked_head (th : Theory) (f : String) : Bool :=
  Id.run ((if (__kayo_fn_touches (th).ovl f) then pure true else (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n _) _ _ attrs) => (if (n == f) then (if (__kayo_fn_has_attr attrs "constructor") then pure true else (pure (__kayo_fn_has_attr attrs "injective"))) else pure false) | _ => (pure false)))) __k_fi_1)) : Id Bool)
def __kayo_fn_mark_unread (th : Theory) (f : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if ((__kayo_fn_reading th "constructor-attribute-meaning") == Option.none) then pure true else (pure ((__kayo_fn_reading th "injective-attribute-meaning") == Option.none))); if __k_sc_0 then (pure (__kayo_fn_marked_head th f)) else pure false) : Id Bool)
def __kayo_fn_swaps (th : Theory) (f : String) : Outcome Bool :=
  ((if (!(__kayo_fn_mark_unread th f)) then (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.SymbolDecl (KoreHead.Head n []) (a :: [b]) r attrs) => (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (n == f) then (pure (a == b)) else pure false); if __k_sc_2 then (pure (r == a)) else pure false); if __k_sc_3 then (pure (__kayo_fn_bare attrs "comm")) else pure false); if __k_sc_4 then (pure (!(KayoSet.contains (th).funcs f))) else pure false) | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.App (KoreApp.App g _ (x :: [y]))) (KorePattern.App (KoreApp.App h _ (u :: [v])))) attrs) => (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (if (g == f) then (pure (h == f)) else pure false); if __k_sc_5 then (pure (x == v)) else pure false); if __k_sc_6 then (pure (y == u)) else pure false); if __k_sc_7 then (pure (__kayo_fn_is_elem_var x)) else pure false); if __k_sc_8 then (pure (__kayo_fn_is_elem_var y)) else pure false); if __k_sc_9 then (pure (x != y)) else pure false); if __k_sc_10 then (do let __k_nb_11 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_11)) else pure false) | _ => (pure false)))) __k_fi_1) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_turned_argsIn where
  | call_turned_args (th : Theory) (ps : (List KorePattern))
  | call_turned_inside (th : Theory) (p : KorePattern)
inductive kayo_turned_argsOut where
  | ret_turned_args : (List (List KorePattern)) → kayo_turned_argsOut
  | ret_turned_inside : (List KorePattern) → kayo_turned_argsOut
abbrev __kayo_req_turned_args {ε : Type} (th : Theory) (ps : (List KorePattern)) : KayoBody kayo_turned_argsIn kayo_turned_argsOut ε (List (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_turned_args th ps)) fun
    | .ret_turned_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_turned_inside {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_turned_argsIn kayo_turned_argsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_turned_inside th p)) fun
    | .ret_turned_inside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_turned_args (th : Theory) (ps : (List KorePattern)) : KayoBody kayo_turned_argsIn kayo_turned_argsOut Empty (List (List KorePattern)) :=
  (match ps with | [] => (pure [([] : List KorePattern)]) | (x :: rest) => (do let __k_lv_1 ← (do let __k_b_0 ← ((__kayo_req_turned_inside th x)); pure ([x] ++ __k_b_0)); (let xs := __k_lv_1; (do let __k_lv_2 ← ((__kayo_req_turned_args th rest)); (let tails := __k_lv_2; (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure ([] : List (List KorePattern))); __k_fl_3.foldlM (fun acc y => (do let __k_fl_5 ← (pure tails); let __k_fi_6 ← (pure acc); __k_fl_5.foldlM (fun out tl => (if (decide ((UInt64.ofNat (out).length) >= (16 : UInt64))) then (pure out) else (pure (out ++ [([y] ++ tl)])))) __k_fi_6)) __k_fi_4))))))
def __kayo_body_turned_inside (th : Theory) (p : KorePattern) : KayoBody kayo_turned_argsIn kayo_turned_argsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_lv_0 ← ((__kayo_req_turned_args th ps)); (let combos := __k_lv_0; (do let __k_lv_11 ← (do let __k_fl_1 ← (pure combos); let __k_fi_2 ← (pure ([] : List KorePattern)); __k_fl_1.foldlM (fun acc args => (let direct := (KorePattern.App (KoreApp.App f fs args)); (do let __k_lv_5 ← (do let __k_if_4 ← (if (decide ((UInt64.ofNat (acc).length) >= (16 : UInt64))) then pure true else (pure (__kayo_fn_has_pat acc direct))); if __k_if_4 then (pure acc) else (pure (acc ++ [direct]))); (let acc1 := __k_lv_5; (match args with | (a :: [b]) => (do let __k_if_8 ← (do let __k_sc_7 ← (if (a != b) then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_6)) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_swaps th f)) else pure false); if __k_if_8 then (let flipped := (KorePattern.App (KoreApp.App f fs [b, a])); (do let __k_if_10 ← (if (decide ((UInt64.ofNat (acc1).length) >= (16 : UInt64))) then pure true else (pure (__kayo_fn_has_pat acc1 flipped))); if __k_if_10 then (pure acc1) else (pure (acc1 ++ [flipped])))) else (pure acc1)) | _ => (pure acc1)))))) __k_fi_2); (let built := __k_lv_11; (do let __k_fl_12 ← (pure built); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_1 => (let q := __fold_el_1; (pure (if (q != p) then Option.some __fold_el_1 else Option.none))))))))) | _ => (pure ([] : List KorePattern)))
def kayo_turned_args_body : kayo_turned_argsIn → KayoBody kayo_turned_argsIn kayo_turned_argsOut Empty kayo_turned_argsOut
  | .call_turned_args th ps => do let v ← __kayo_body_turned_args th ps; pure (.ret_turned_args v)
  | .call_turned_inside th p => do let v ← __kayo_body_turned_inside th p; pure (.ret_turned_inside v)
def kayo_turned_args_step (r : kayo_turned_argsIn → Outcome kayo_turned_argsOut) (s : kayo_turned_argsIn) := (kayo_turned_args_body s).run r
theorem kayo_turned_args_fuel_mono : FuelMono (runFuel kayo_turned_args_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_turned_args_body)
theorem kayo_turned_args_step_eq (__r : kayo_turned_argsIn → Outcome kayo_turned_argsOut) (th : Theory) (ps : (List KorePattern)) :
    kayo_turned_args_step __r (.call_turned_args th ps) =
      KayoProg.run (do let v ← __kayo_body_turned_args th ps; pure (.ret_turned_args v)) __r := rfl
abbrev kayo_turned_insideIn := kayo_turned_argsIn
abbrev kayo_turned_insideOut := kayo_turned_argsOut
abbrev kayo_turned_inside_step := kayo_turned_args_step
theorem kayo_turned_inside_fuel_mono : FuelMono (runFuel kayo_turned_inside_step) := kayo_turned_args_fuel_mono
theorem kayo_turned_inside_step_eq (__r : kayo_turned_argsIn → Outcome kayo_turned_argsOut) (th : Theory) (p : KorePattern) :
    kayo_turned_inside_step __r (.call_turned_inside th p) =
      KayoProg.run (do let v ← __kayo_body_turned_inside th p; pure (.ret_turned_inside v)) __r := rfl
def __kayo_fn_turned_args_fuel (fuel : Nat) (th : Theory) (ps : (List KorePattern)) : Outcome (List (List KorePattern)) := do
  match ← runFuel kayo_turned_args_step fuel (.call_turned_args th ps) with
  | .ret_turned_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_turned_args := @__kayo_fn_turned_args_fuel
def __kayo_fn_turned_args (th : Theory) (ps : (List KorePattern)) : Outcome (List (List KorePattern)) := __kayo_fn_turned_args_fuel defaultFuel th ps
def __kayo_fn_turned_inside_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_turned_args_step fuel (.call_turned_inside th p) with
  | .ret_turned_inside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_turned_inside := @__kayo_fn_turned_inside_fuel
def __kayo_fn_turned_inside (th : Theory) (p : KorePattern) : Outcome (List KorePattern) := __kayo_fn_turned_inside_fuel defaultFuel th p
end
@[expose] section
inductive kayo_spanning_valueIn where
  | call_spanning_value (th : Theory) (eqs : (List Eqn)) (app : KorePattern)
inductive kayo_spanning_valueOut where
  | ret_spanning_value : (Option KorePattern) → kayo_spanning_valueOut
abbrev __kayo_req_spanning_value {ε : Type} (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : KayoBody kayo_spanning_valueIn kayo_spanning_valueOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_spanning_value th eqs app)) fun
    | .ret_spanning_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_spanning_value (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : KayoBody kayo_spanning_valueIn kayo_spanning_valueOut Empty (Option KorePattern) :=
  (do let __k_fl_0 ← (pure eqs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := (acc, e); (match __k_scrut_2 with | (Option.none, (Eqn.Eqn p lhs [] rhs [])) => (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_spans lhs)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_total_head th app)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_has_vars rhs)); pure (!__k_nb_5)) else pure false); if __k_if_6 then (do let __k_scrut_7 ← (KayoBody.lift (__kayo_fn_span_fire th app p lhs rhs)); (match __k_scrut_7 with | (Fire.Hit _ v) => (pure v) | _ => (pure Option.none))) else (pure Option.none)) | _ => (pure acc)))) __k_fi_1)
def kayo_spanning_value_body : kayo_spanning_valueIn → KayoBody kayo_spanning_valueIn kayo_spanning_valueOut Empty kayo_spanning_valueOut
  | .call_spanning_value th eqs app => do let v ← __kayo_body_spanning_value th eqs app; pure (.ret_spanning_value v)
def kayo_spanning_value_step (r : kayo_spanning_valueIn → Outcome kayo_spanning_valueOut) (s : kayo_spanning_valueIn) := (kayo_spanning_value_body s).run r
theorem kayo_spanning_value_fuel_mono : FuelMono (runFuel kayo_spanning_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_spanning_value_body)
def __kayo_fn_spanning_value_fuel (fuel : Nat) (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_spanning_value_step fuel (.call_spanning_value th eqs app) with
  | .ret_spanning_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_spanning_value := @__kayo_fn_spanning_value_fuel
def __kayo_fn_spanning_value (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_spanning_value_fuel defaultFuel th eqs app
end
def __kayo_fn_unordered (th : Theory) (id : String) : KoreEnd :=
  Id.run ((do let __k_if_0 ← (if (id == T409) then (pure (!(th).explicit)) else pure false); if __k_if_0 then (pure (__kayo_fn_unsupported UNORDERED)) else (pure (KoreEnd.Open [id]))) : Id KoreEnd)
@[expose] section
inductive kayo_calls_outIn where
  | call_calls_out (th : Theory) (p : KorePattern)
inductive kayo_calls_outOut where
  | ret_calls_out : Bool → kayo_calls_outOut
abbrev __kayo_req_calls_out {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_calls_outIn kayo_calls_outOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_out th p)) fun
    | .ret_calls_out v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_out (th : Theory) (p : KorePattern) : KayoBody kayo_calls_outIn kayo_calls_outOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (!(KayoSet.contains (th).ctors f)) then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_out th x)))) __k_fi_1)) | (KorePattern.Dv _ _) => (pure false) | _ => (pure true))
def kayo_calls_out_body : kayo_calls_outIn → KayoBody kayo_calls_outIn kayo_calls_outOut Empty kayo_calls_outOut
  | .call_calls_out th p => do let v ← __kayo_body_calls_out th p; pure (.ret_calls_out v)
def kayo_calls_out_step (r : kayo_calls_outIn → Outcome kayo_calls_outOut) (s : kayo_calls_outIn) := (kayo_calls_out_body s).run r
theorem kayo_calls_out_fuel_mono : FuelMono (runFuel kayo_calls_out_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_out_body)
def __kayo_fn_calls_out_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_out_step fuel (.call_calls_out th p) with
  | .ret_calls_out v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_out := @__kayo_fn_calls_out_fuel
def __kayo_fn_calls_out (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_out_fuel defaultFuel th p
end
def __kayo_fn_nested_fuel (fuel : Int) (frames : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (decide (fuel < STEP_FUEL)) then pure true else (pure (decide (((fuel : Int) % STEP_FUEL) <= frames)))); if __k_if_0 then (pure (0 : Int)) else (pure ((fuel : Int) - frames))) : Id Int)
def __kayo_checked_nested_fuel (fuel : Int) (frames : Int) : KayoRes Int :=
  (do let __k_if_1 ← (if (decide (fuel < STEP_FUEL)) then pure true else (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem fuel STEP_FUEL)); pure (decide (__k_cmp_0 <= frames)))); if __k_if_1 then (pure (0 : Int)) else (KayoLift.kLift (KayoInt.kSub fuel frames)))
def __kayo_fn_reads_point (hook : String) (key : String) : Bool :=
  Id.run ((if (hook == "BYTES.memset") then (if (kayoStrStartsWith key "memset-") then pure true else (pure (key == "bytes-negative-start"))) else (if (hook == "BYTES.replaceAt") then (pure (key == "bytes-negative-start")) else (if (hook == "BYTES.decodeBytes") then (pure (key == "decodebytes-ill-formed-input")) else pure false))) : Id Bool)
def __kayo_fn_claims_point (th : Theory) (key : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ((th).hooks).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let f := __k_p1_4; (let hook := __k_p2_5; (if acc then pure true else (if (__kayo_fn_reads_point hook key) then (pure (KayoSet.contains (th).claimed f)) else pure false)))))))) __k_fi_1) : Id Bool)
def __kayo_fn_point_use (key : String) : Int :=
  Id.run ((do let __k_if_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "hook-at-declared-sort") then pure true else (pure (key == "hook-constant-recognition"))); if __k_sc_0 then pure true else (pure (key == "count-empty-needle"))); if __k_sc_1 then pure true else (pure (key == "replace-empty-needle"))); if __k_sc_2 then pure true else (pure (key == "replace-negative-count"))); if __k_sc_3 then pure true else (pure (key == "rfind-below-zero"))); if __k_sc_4 then pure true else (pure (key == "rfind-direction"))); if __k_sc_5 then pure true else (pure (key == "string-count-overlapping-occurrences"))); if __k_sc_6 then pure true else (pure (key == "substr-empty-range-inside"))); if __k_sc_7 then pure true else (pure (key == "base2string-letter-case"))); if __k_sc_8 then pure true else (pure (key == "search-at-length"))); if __k_sc_9 then pure true else (pure (key == "bytes-conversion-added-enum-constructor"))); if __k_if_10 then (pure POINT_CITED) else (do let __k_if_16 ← (do let __k_sc_15 ← (do let __k_sc_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (do let __k_sc_11 ← (if (key == "memset-bounds") then pure true else (pure (key == "memset-value-range"))); if __k_sc_11 then pure true else (pure (key == "memset-negative-count"))); if __k_sc_12 then pure true else (pure (key == "memset-empty-value-range"))); if __k_sc_13 then pure true else (pure (key == "bytes-negative-start"))); if __k_sc_14 then pure true else (pure (key == "decodebytes-ill-formed-input"))); if __k_sc_15 then pure true else (pure (key == "int-powmod-negative"))); if __k_if_16 then (pure POINT_SILENT) else (pure POINT_LEFT))) : Id Int)
def __kayo_fn_key_default (key : String) : KayoRes (Option (String × String)) :=
  (let __k_scrut_0 := (__kayo_fn_find_param key); (match __k_scrut_0 with | (Option.some p) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_param_default p)); (match __k_scrut_1 with | (Option.some v) => (pure (Option.some ((__kayo_fn_param_entry p), v))) | Option.none => (pure Option.none))) | Option.none => (pure Option.none)))
def __kayo_fn_unread_hook_key (th : Theory) (out : HookOut) : KayoRes (Option (String × String)) :=
  (if (!(th).explicit) then (pure Option.none) else (match out with | (HookOut.Stop (KoreEnd.Unsupported t)) => (let __k_scrut_0 := (kayoStrStripPrefix t "reading:"); (match __k_scrut_0 with | (Option.some k) => (if (KayoMap.contains (th).readings k) then (pure Option.none) else (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_key_default k)); (match __k_scrut_1 with | (Option.some (_, v)) => (pure (Option.some (k, v))) | Option.none => (pure Option.none)))) | Option.none => (pure Option.none))) | _ => (pure Option.none)))
@[expose] section
inductive kayo_dispatch_readIn where
  | call_dispatch_read (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern))
inductive kayo_dispatch_readOut where
  | ret_dispatch_read : HookOut → kayo_dispatch_readOut
abbrev __kayo_req_dispatch_read {ε : Type} (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) : KayoBody kayo_dispatch_readIn kayo_dispatch_readOut ε HookOut :=
  KayoBody.bind (KayoBody.request (.call_dispatch_read th key g gs gargs)) fun
    | .ret_dispatch_read v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_dispatch_read (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) : KayoBody kayo_dispatch_readIn kayo_dispatch_readOut Empty HookOut :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_dispatch th key g gs gargs)); (let out := __k_lv_0; (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_unread_hook_key th out)); (match __k_scrut_1 with | Option.none => (pure out) | (Option.some (k, v)) => (let how := (__kayo_fn_point_use k); (do let __k_if_3 ← (if (how == POINT_SILENT) then (pure (!(__kayo_fn_claims_point th k))) else pure false); if __k_if_3 then ((__kayo_req_dispatch_read ({ th with readings := (KayoMap.insert (th).readings k v) } : Theory) key g gs gargs)) else (pure out)))))))
def kayo_dispatch_read_body : kayo_dispatch_readIn → KayoBody kayo_dispatch_readIn kayo_dispatch_readOut Empty kayo_dispatch_readOut
  | .call_dispatch_read th key g gs gargs => do let v ← __kayo_body_dispatch_read th key g gs gargs; pure (.ret_dispatch_read v)
def kayo_dispatch_read_step (r : kayo_dispatch_readIn → Outcome kayo_dispatch_readOut) (s : kayo_dispatch_readIn) := (kayo_dispatch_read_body s).run r
theorem kayo_dispatch_read_fuel_mono : FuelMono (runFuel kayo_dispatch_read_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_dispatch_read_body)
def __kayo_fn_dispatch_read_fuel (fuel : Nat) (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) : Outcome HookOut := do
  match ← runFuel kayo_dispatch_read_step fuel (.call_dispatch_read th key g gs gargs) with
  | .ret_dispatch_read v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_dispatch_read := @__kayo_fn_dispatch_read_fuel
def __kayo_fn_dispatch_read (th : Theory) (key : String) (g : String) (gs : (List KoreSort)) (gargs : (List KorePattern)) : Outcome HookOut := __kayo_fn_dispatch_read_fuel defaultFuel th key g gs gargs
end
@[expose] def __kayo_fn_inj_collapse (th : Theory) (t : KorePattern) : Outcome KorePattern :=
  ((match t with | (KorePattern.App (KoreApp.App f (a :: [b]) [(KorePattern.App (KoreApp.App g (c :: [a2]) [y]))])) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (f == "inj") then (pure (g == "inj")) else pure false); if __k_sc_0 then (pure (a2 == a)) else pure false); if __k_sc_1 then (pure (c != b)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_inj_link th c a)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_inj_link th a b)) else pure false); if __k_if_4 then (pure (KorePattern.App (KoreApp.App "inj" [c, b] [y]))) else (pure t)) | _ => (pure t)) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_under_unit (th : Theory) (f : String) (x : KorePattern) : Outcome (Option KorePattern) :=
  ((let __k_scrut_0 := ((KayoMap.get (th).syms f), x); (match __k_scrut_0 with | ((Option.some (SymInfo.Sym [] _ r)), (KorePattern.App (KoreApp.App "inj" (d :: [_]) ps))) => (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_inj_link th d r)); if __k_if_1 then (pure (Option.some (KorePattern.App (KoreApp.App "inj" [d, r] ps)))) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_unit_step (th : Theory) (f : String) (ps : (List KorePattern)) : Outcome (Option KorePattern) :=
  ((let __k_scrut_0 := (__kayo_fn_unit_value (th).units f ps); (match __k_scrut_0 with | (Option.some v) => (pure (Option.some v)) | Option.none => (let __k_scrut_1 := (__kayo_fn_unit_value (th).low_units f ps); (match __k_scrut_1 with | (Option.some v) => (KayoBody.lift (__kayo_fn_under_unit th f v)) | Option.none => (pure Option.none))))) : KayoBody Unit Unit Empty (Option KorePattern)).run (fun _ => .timeout)
def __kayo_fn_unneeding (p : KorePattern) : (KorePattern × (List KorePattern)) :=
  (match p with | (KorePattern.App (KoreApp.App "#needs" [] (v :: ns))) => (v, ns) | _ => (p, []))
def __kayo_fn_written_call (th : Theory) (t : KorePattern) (args : (List KorePattern)) : KorePattern :=
  Id.run ((match t with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc p => (let v := (kayoListGetOr args (UInt64.ofNat (acc).length) p); (do let __k_e_3 ← (match v with | (KorePattern.App (KoreApp.App g _ _)) => (if (__kayo_fn_is_coll_ctor (KayoMap.getOr (th).hooks g "")) then (pure v) else (pure p)) | _ => (pure p)); pure (acc ++ [__k_e_3])))) __k_fi_1); pure (KoreApp.App f ss __k_ca_4)); pure (KorePattern.App __k_ca_5)) | _ => (pure t)) : Id KorePattern)
def __kayo_fn_meet (th : Theory) (s : KoreSort) (vs : (List KorePattern)) : Outcome Ev :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure vs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let v := __fold_el_1; (do let __k_keep_3 ← (match v with | (KorePattern.Top _) => (pure false) | _ => (pure true)); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none))))); (let parts := __k_lv_4; (do let __k_if_7 ← (do let __k_fl_5 ← (pure parts); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc v => (if acc then pure true else (pure (__kayo_fn_is_bottom v)))) __k_fi_6); if __k_if_7 then (pure (Ev.Val (KorePattern.Bottom s))) else (match parts with | [] => (pure (Ev.Val (KorePattern.Top s))) | (v :: rest) => (do let __k_if_10 ← (do let __k_fl_8 ← (pure rest); let __k_fi_9 ← (pure true); __k_fl_8.foldlM (fun acc w => (if acc then (pure (w == v)) else pure false)) __k_fi_9); if __k_if_10 then (pure (Ev.Val v)) else (do let __k_if_13 ← (do let __k_fl_11 ← (pure parts); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun acc w => (if acc then pure true else (KayoBody.lift (__kayo_fn_mentions_equated th w)))) __k_fi_12); if __k_if_13 then (pure (Ev.Stop (__kayo_fn_unsupported "equated-constructor"))) else (do let __k_if_17 ← (do let __k_fl_14 ← (pure rest); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc w => (if acc then pure true else (do let __k_cmp_16 ← (KayoBody.lift (__kayo_fn_same_value th v w)); pure (__k_cmp_16 == (Option.some false))))) __k_fi_15); if __k_if_17 then (pure (Ev.Val (KorePattern.Bottom s))) else (pure (Ev.Stop (__kayo_fn_unsupported "conjunction")))))))))) : KayoBody Unit Unit Empty Ev).run (fun _ => .timeout)
def __kayo_fn_unnested_fuel (spare : Int) (fuel : Int) : Int :=
  (if (decide (spare < STEP_FUEL)) then (0 : Int) else ((((spare : Int) - ((spare : Int) % STEP_FUEL)) : Int) + ((fuel : Int) % STEP_FUEL)))
def __kayo_checked_unnested_fuel (spare : Int) (fuel : Int) : KayoRes Int :=
  (if (decide (spare < STEP_FUEL)) then (pure (0 : Int)) else (do let __k_a_1 ← (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kRem spare STEP_FUEL)); KayoLift.kLift (KayoInt.kSub spare __k_b_0)); let __k_b_2 ← (KayoLift.kLift (KayoInt.kRem fuel STEP_FUEL)); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)))
@[expose] section
inductive kayo_apply_functionIn where
  | call_apply_function (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern)
  | call_apply_written (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern)
  | call_compare (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern)
  | call_doubted_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env))
  | call_dropped_calls (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern)
  | call_drops_call (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern)
  | call_either_side (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern)
  | call_eqn_at (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern))
  | call_equality_atom (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern)
  | call_eval_app (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool)
  | call_existence_atom (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern)
  | call_gives_value (th : Theory) (fuel : Int) (p : KorePattern)
  | call_held_equated (th : Theory) (fuel : Int) (f : String) (app : KorePattern)
  | call_held_loose (th : Theory) (fuel : Int) (xs : (List KorePattern))
  | call_holds (th : Theory) (fuel : Int) (env : Env) (c : KorePattern)
  | call_holds_all (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern))
  | call_holds_any (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern))
  | call_holds_as_true (th : Theory) (fuel : Int) (env : Env) (p : KorePattern)
  | call_holds_plain (th : Theory) (fuel : Int) (env : Env) (c : KorePattern)
  | call_lazy_ite (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern))
  | call_may_be_empty (th : Theory) (fuel : Int) (env : Env) (p : KorePattern)
  | call_may_miss (th : Theory) (p : KorePattern) (acc : (List KorePattern))
  | call_member_side (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern)
  | call_missed_inside (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern))
  | call_norm (th : Theory) (fuel : Int) (t : KorePattern)
  | call_norm_list (th : Theory) (fuel : Int) (xs : (List KorePattern))
  | call_normal_ground (th : Theory) (env : Env) (p : KorePattern)
  | call_one_member (th : Theory) (env : Env) (c : KorePattern)
  | call_premise_atom (th : Theory) (env : Env) (c : KorePattern)
  | call_premise_denied (th : Theory) (env : Env) (cs : (List KorePattern))
  | call_premise_of (th : Theory) (env : Env) (cs : (List KorePattern))
  | call_refuted (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern))
  | call_settled_beside (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn)
  | call_solve (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern))
  | call_solve_split (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern))
  | call_solve_witness (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern))
  | call_told_by_assumption (th : Theory) (env : Env) (c : KorePattern)
  | call_tried_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn)
  | call_try_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn)
  | call_turned_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn)
  | call_undecided_conds (th : Theory) (env : Env) (cs : (List KorePattern))
  | call_valued_by_equation (th : Theory) (p : KorePattern)
  | call_with_members (th : Theory) (env : Env) (cs : (List KorePattern))
  | call_written_agrees (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern)
inductive kayo_apply_functionOut where
  | ret_apply_function : (Ev × Int) → kayo_apply_functionOut
  | ret_apply_written : (Ev × Int) → kayo_apply_functionOut
  | ret_compare : (Truth × Int) → kayo_apply_functionOut
  | ret_doubted_eqn : (Fire × Int) → kayo_apply_functionOut
  | ret_dropped_calls : (Evs × Int) → kayo_apply_functionOut
  | ret_drops_call : Bool → kayo_apply_functionOut
  | ret_either_side : (Option (String × KorePattern)) → kayo_apply_functionOut
  | ret_eqn_at : (Fire × Int) → kayo_apply_functionOut
  | ret_equality_atom : (Option KorePattern) → kayo_apply_functionOut
  | ret_eval_app : (Ev × Int) → kayo_apply_functionOut
  | ret_existence_atom : (Option KorePattern) → kayo_apply_functionOut
  | ret_gives_value : Bool → kayo_apply_functionOut
  | ret_held_equated : (Ev × Int) → kayo_apply_functionOut
  | ret_held_loose : (Bool × Int) → kayo_apply_functionOut
  | ret_holds : (Truth × Int) → kayo_apply_functionOut
  | ret_holds_all : (Truth × Int) → kayo_apply_functionOut
  | ret_holds_any : (Truth × Int) → kayo_apply_functionOut
  | ret_holds_as_true : (Truth × Int) → kayo_apply_functionOut
  | ret_holds_plain : (Truth × Int) → kayo_apply_functionOut
  | ret_lazy_ite : (Ev × Int) → kayo_apply_functionOut
  | ret_may_be_empty : Bool → kayo_apply_functionOut
  | ret_may_miss : (List KorePattern) → kayo_apply_functionOut
  | ret_member_side : (Option (String × KorePattern)) → kayo_apply_functionOut
  | ret_missed_inside : (List KorePattern) → kayo_apply_functionOut
  | ret_norm : (Ev × Int) → kayo_apply_functionOut
  | ret_norm_list : (Evs × Int) → kayo_apply_functionOut
  | ret_normal_ground : (Option KorePattern) → kayo_apply_functionOut
  | ret_one_member : (Option (String × KorePattern)) → kayo_apply_functionOut
  | ret_premise_atom : (Option KorePattern) → kayo_apply_functionOut
  | ret_premise_denied : Bool → kayo_apply_functionOut
  | ret_premise_of : (Option KorePattern) → kayo_apply_functionOut
  | ret_refuted : (Bool × Int) → kayo_apply_functionOut
  | ret_settled_beside : (Option KorePattern) → kayo_apply_functionOut
  | ret_solve : (Truth × Int) → kayo_apply_functionOut
  | ret_solve_split : (Truth × Int) → kayo_apply_functionOut
  | ret_solve_witness : (Truth × Int) → kayo_apply_functionOut
  | ret_told_by_assumption : (Option Bool) → kayo_apply_functionOut
  | ret_tried_eqn : (Fire × Int) → kayo_apply_functionOut
  | ret_try_eqn : (Fire × Int) → kayo_apply_functionOut
  | ret_turned_eqn : (Fire × Int) → kayo_apply_functionOut
  | ret_undecided_conds : (List KorePattern) → kayo_apply_functionOut
  | ret_valued_by_equation : Bool → kayo_apply_functionOut
  | ret_with_members : Env → kayo_apply_functionOut
  | ret_written_agrees : (Ev × Int) → kayo_apply_functionOut
abbrev __kayo_req_apply_function {ε : Type} (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_apply_function th eqs fuel f app)) fun
    | .ret_apply_function v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_apply_written {ε : Type} (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_apply_written th eqs fuel f app)) fun
    | .ret_apply_written v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_compare {ε : Type} (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_compare th fuel env a b)) fun
    | .ret_compare v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_doubted_eqn {ε : Type} (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_doubted_eqn th fuel app e es)) fun
    | .ret_doubted_eqn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_dropped_calls {ε : Type} (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Evs × Int) :=
  KayoBody.bind (KayoBody.request (.call_dropped_calls th fuel raw v)) fun
    | .ret_dropped_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_drops_call {ε : Type} (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_drops_call th fuel raw v)) fun
    | .ret_drops_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_either_side {ε : Type} (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option (String × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_either_side th env x y)) fun
    | .ret_either_side v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eqn_at {ε : Type} (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_eqn_at th fuel app p lhs matched conds rhs posts)) fun
    | .ret_eqn_at v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_equality_atom {ε : Type} (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_equality_atom th env a x y)) fun
    | .ret_equality_atom v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_app {ε : Type} (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_eval_app th fuel t f ss args read)) fun
    | .ret_eval_app v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_existence_atom {ε : Type} (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_existence_atom th env v body)) fun
    | .ret_existence_atom v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_gives_value {ε : Type} (th : Theory) (fuel : Int) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_gives_value th fuel p)) fun
    | .ret_gives_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_held_equated {ε : Type} (th : Theory) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_held_equated th fuel f app)) fun
    | .ret_held_equated v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_held_loose {ε : Type} (th : Theory) (fuel : Int) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Bool × Int) :=
  KayoBody.bind (KayoBody.request (.call_held_loose th fuel xs)) fun
    | .ret_held_loose v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_holds {ε : Type} (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_holds th fuel env c)) fun
    | .ret_holds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_holds_all {ε : Type} (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_holds_all th fuel env conds)) fun
    | .ret_holds_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_holds_any {ε : Type} (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_holds_any th fuel env xs)) fun
    | .ret_holds_any v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_holds_as_true {ε : Type} (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_holds_as_true th fuel env p)) fun
    | .ret_holds_as_true v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_holds_plain {ε : Type} (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_holds_plain th fuel env c)) fun
    | .ret_holds_plain v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_lazy_ite {ε : Type} (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_lazy_ite th fuel t f ss args)) fun
    | .ret_lazy_ite v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_may_be_empty {ε : Type} (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_may_be_empty th fuel env p)) fun
    | .ret_may_be_empty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_may_miss {ε : Type} (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_may_miss th p acc)) fun
    | .ret_may_miss v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_member_side {ε : Type} (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option (String × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_member_side th env x t)) fun
    | .ret_member_side v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_missed_inside {ε : Type} (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_missed_inside th p inside acc)) fun
    | .ret_missed_inside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_norm {ε : Type} (th : Theory) (fuel : Int) (t : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_norm th fuel t)) fun
    | .ret_norm v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_norm_list {ε : Type} (th : Theory) (fuel : Int) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Evs × Int) :=
  KayoBody.bind (KayoBody.request (.call_norm_list th fuel xs)) fun
    | .ret_norm_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_normal_ground {ε : Type} (th : Theory) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_normal_ground th env p)) fun
    | .ret_normal_ground v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_one_member {ε : Type} (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option (String × KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_one_member th env c)) fun
    | .ret_one_member v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_premise_atom {ε : Type} (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_premise_atom th env c)) fun
    | .ret_premise_atom v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_premise_denied {ε : Type} (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_premise_denied th env cs)) fun
    | .ret_premise_denied v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_premise_of {ε : Type} (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_premise_of th env cs)) fun
    | .ret_premise_of v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_refuted {ε : Type} (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Bool × Int) :=
  KayoBody.bind (KayoBody.request (.call_refuted th fuel env conds)) fun
    | .ret_refuted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settled_beside {ε : Type} (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_settled_beside th fuel eqs app e)) fun
    | .ret_settled_beside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_solve {ε : Type} (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_solve th fuel env keys cs)) fun
    | .ret_solve v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_solve_split {ε : Type} (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_solve_split th fuel env keys cs)) fun
    | .ret_solve_split v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_solve_witness {ε : Type} (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Truth × Int) :=
  KayoBody.bind (KayoBody.request (.call_solve_witness th fuel env keys cs)) fun
    | .ret_solve_witness v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_told_by_assumption {ε : Type} (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_told_by_assumption th env c)) fun
    | .ret_told_by_assumption v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_tried_eqn {ε : Type} (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_tried_eqn th fuel app e)) fun
    | .ret_tried_eqn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_eqn {ε : Type} (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_try_eqn th fuel app e)) fun
    | .ret_try_eqn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_turned_eqn {ε : Type} (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_turned_eqn th fuel app e)) fun
    | .ret_turned_eqn v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_undecided_conds {ε : Type} (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_undecided_conds th env cs)) fun
    | .ret_undecided_conds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_valued_by_equation {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_valued_by_equation th p)) fun
    | .ret_valued_by_equation v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_with_members {ε : Type} (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε Env :=
  KayoBody.bind (KayoBody.request (.call_with_members th env cs)) fun
    | .ret_with_members v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_written_agrees {ε : Type} (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_written_agrees th fuel f app v)) fun
    | .ret_written_agrees v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_apply_function (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (match app with | (KorePattern.App (KoreApp.App g gs (a :: [b]))) => (do let __k_if_0 ← (if (a == b) then pure true else (pure (!(KayoSet.contains (th).comm_heads g)))); if __k_if_0 then (do let __k_arg_1 ← (KayoLift.kLift (__kayo_checked_nested_fuel fuel (3 : Int))); (__kayo_req_apply_written th eqs __k_arg_1 f app)) else (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_nested_fuel fuel (3 : Int))); (__kayo_req_apply_written th eqs __k_arg_2 f app)); (match __k_scrut_3 with | ((Ev.Val v), fl) => (do let __k_if_6 ← (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_is_value th v)); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_calls_out th v)); pure (!__k_nb_5)) else pure false); if __k_if_6 then (pure ((Ev.Val v), fl)) else (do let __k_scrut_7 ← ((__kayo_req_apply_written th eqs fl f (KorePattern.App (KoreApp.App g gs [b, a])))); (match __k_scrut_7 with | ((Ev.Val w), rest) => (do let __k_t1_12 ← (do let __k_ca_11 ← (do let __k_if_10 ← (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_is_value th w)); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_calls_out th w)); pure (!__k_nb_9)) else pure false); if __k_if_10 then (pure w) else (pure v)); pure (Ev.Val __k_ca_11)); pure (__k_t1_12, rest)) | (_, rest) => (pure ((Ev.Val v), rest))))) | other => (pure other)))) | _ => (do let __k_arg_13 ← (KayoLift.kLift (__kayo_checked_nested_fuel fuel (3 : Int))); (__kayo_req_apply_written th eqs __k_arg_13 f app)))
def __kayo_body_apply_written (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (let several := (decide ((UInt64.ofNat (eqs).length) > (1 : UInt64))); (do let __k_lv_2 ← (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_spanning_value th eqs app)); (match __k_scrut_1 with | (Option.some v) => (pure (Pick.Spanned v)) | Option.none => (pure Pick.Scanning))); (let first := __k_lv_2; (do let __k_lv_20 ← (do let __k_fl_3 ← (pure eqs); let __k_fi_4 ← (pure (first, fuel)); __k_fl_3.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_5 ← (pure __fold_acc); (let __k_p1_18 := (__k_lv_5).1; let __k_p2_19 := (__k_lv_5).2; (let acc := __k_p1_18; (let fu := __k_p2_19; (let e := __fold_elem; (match acc with | (Pick.Halted _) => (pure (acc, fu)) | (Pick.Spanned _) => (pure (acc, fu)) | (Pick.Found p rs) => (do let __k_if_9 ← (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_eqn_prio e))); let __k_cmp_8 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_cmp_7 == __k_cmp_8)); if __k_if_9 then (do let __k_scrut_10 ← ((__kayo_req_try_eqn th fu app e)); (match __k_scrut_10 with | ((Fire.Hit _ (Option.some r)), rest) => (pure ((Pick.Found p (rs ++ [r])), rest)) | ((Fire.Many hs), rest) => (pure ((Pick.Found p (rs ++ (__kayo_fn_hit_values hs))), rest)) | ((Fire.Halt x), rest) => (do let __k_t1_13 ← (do let __k_if_12 ← (do let __k_cmp_11 ← ((__kayo_req_settled_beside th rest eqs app e)); pure (__k_cmp_11 == Option.none)); if __k_if_12 then (pure (Pick.Halted x)) else (pure acc)); pure (__k_t1_13, rest)) | (_, rest) => (pure (acc, rest)))) else (pure (acc, fu))) | (Pick.Scanning ) => (do let __k_scrut_14 ← ((__kayo_req_try_eqn th fu app e)); (match __k_scrut_14 with | ((Fire.Hit p (Option.some r)), rest) => (match p with | (Prio.Unknown id) => (if several then (pure ((Pick.Halted (__kayo_fn_unordered th id)), rest)) else (pure ((Pick.Found p [r]), rest))) | (Prio.Known _) => (pure ((Pick.Found p [r]), rest))) | ((Fire.Many hs), rest) => (let __k_scrut_15 := ((__kayo_fn_eqn_prio e), (__kayo_fn_hit_values hs)); (match __k_scrut_15 with | (_, []) => (pure (acc, rest)) | ((Prio.Unknown id), _) => (if several then (pure ((Pick.Halted (__kayo_fn_unordered th id)), rest)) else (pure ((Pick.Found (__kayo_fn_eqn_prio e) (__kayo_fn_hit_values hs)), rest))) | (q, vs) => (pure ((Pick.Found q vs), rest)))) | ((Fire.Halt x), rest) => (do let __k_t1_17 ← (do let __k_scrut_16 ← ((__kayo_req_settled_beside th rest eqs app e)); (match __k_scrut_16 with | (Option.some v) => (pure (Pick.Found (__kayo_fn_eqn_prio e) [v])) | Option.none => (pure (Pick.Halted x)))); pure (__k_t1_17, rest)) | ((Fire.Dead p), rest) => (pure ((Pick.Found p ([] : List KorePattern)), rest)) | (_, rest) => (pure (acc, rest))))))))))) __k_fi_4); (let __k_p1_51 := (__k_lv_20).1; let __k_p2_52 := (__k_lv_20).2; (let pick := __k_p1_51; (let fl := __k_p2_52; (match pick with | (Pick.Halted e) => (do let __k_if_21 ← (if (e == (__kayo_fn_unsupported UNORDERED)) then pure true else (pure (__kayo_fn_has_pat (th).residuals app))); if __k_if_21 then (pure ((Ev.Val app), fl)) else (do let __k_scrut_22 ← (KayoBody.lift (__kayo_fn_emptied_call th eqs app)); (match __k_scrut_22 with | (Option.some v) => (pure ((Ev.Val v), fl)) | Option.none => (pure ((Ev.Stop e), fl))))) | (Pick.Spanned v) => ((__kayo_req_norm th fl v)) | (Pick.Scanning ) => (if ((__kayo_fn_hook_of th f) != Option.none) then (pure ((Ev.Stop (__kayo_fn_unsupported (KayoConcat.kConcat "hook:" (KayoMap.getOr (th).hooks f "?")))), fl)) else (pure ((Ev.Val app), fl))) | (Pick.Found _ rs) => (let ur := (__kayo_fn_unique_pats rs); (do let __k_if_30 ← (do let __k_sc_26 ← (do let __k_fl_24 ← (pure ur); let __k_fi_25 ← (pure false); __k_fl_24.foldlM (fun acc r => (if acc then pure true else (pure (__kayo_fn_is_bottom r)))) __k_fi_25); if __k_sc_26 then (do let __k_fl_27 ← (pure ur); let __k_fi_28 ← (pure true); __k_fl_27.foldlM (fun acc r => (if acc then (do let __k_nb_29 ← (KayoBody.lift (__kayo_fn_denotes_one th r)); pure (!__k_nb_29)) else pure false)) __k_fi_28) else pure false); if __k_if_30 then (do let __k_t1_34 ← (do let __k_ca_33 ← (do let __k_fl_31 ← (pure ur); let __k_fi_32 ← (pure app); __k_fl_31.foldlM (fun acc r => (if (__kayo_fn_is_bottom r) then (pure r) else (pure acc))) __k_fi_32); pure (Ev.Val __k_ca_33)); pure (__k_t1_34, fl)) else (if (ur == [app]) then (pure ((Ev.Val app), fl)) else (do let __k_if_35 ← (if (!(KayoSet.contains (th).funcs f)) then (pure (decide ((UInt64.ofNat (ur).length) > (1 : UInt64)))) else pure false); if __k_if_35 then (do let __k_scrut_36 ← (KayoBody.lift (__kayo_fn_held_choice th ur)); (match __k_scrut_36 with | (Option.some v) => ((__kayo_req_norm th fl v)) | Option.none => (do let __k_scrut_37 ← ((__kayo_req_held_loose th fl ur)); (match __k_scrut_37 with | (true, rest) => (pure ((Ev.Val app), rest)) | (false, rest) => (pure ((Ev.Stop (__kayo_fn_unsupported "equation-overlap")), rest)))))) else (do let __k_scrut_38 ← ((__kayo_req_norm_list th fl ur)); (match __k_scrut_38 with | ((Evs.Halt e), rest) => (pure ((Ev.Stop e), rest)) | ((Evs.Vals vs), rest) => (match vs with | (v :: more) => (do let __k_if_46 ← (do let __k_fl_39 ← (pure more); let __k_fi_40 ← (pure true); __k_fl_39.foldlM (fun acc w => (if acc then (do let __k_sc_43 ← (do let __k_sc_42 ← (if (w == v) then pure true else (do let __k_cmp_41 ← (KayoBody.lift (__kayo_fn_same_value th v w)); pure (__k_cmp_41 == (Option.some true)))); if __k_sc_42 then pure true else (KayoBody.lift (__kayo_fn_ground_cc_equal th v w))); if __k_sc_43 then pure true else (do let __k_cmp_44 ← (KayoBody.lift (__kayo_fn_respell_floats th v)); let __k_cmp_45 ← (KayoBody.lift (__kayo_fn_respell_floats th w)); pure (__k_cmp_44 == __k_cmp_45))) else pure false)) __k_fi_40); if __k_if_46 then (pure ((Ev.Val v), rest)) else (do let __k_if_50 ← (if ((th).assumed != ([] : List KorePattern)) then (do let __k_fl_47 ← (pure more); let __k_fi_48 ← (pure false); __k_fl_47.foldlM (fun acc w => (if acc then pure true else (do let __k_cmp_49 ← (KayoBody.lift (__kayo_fn_same_value th v w)); pure (__k_cmp_49 == (Option.some false))))) __k_fi_48) else pure false); if __k_if_50 then (pure ((Ev.Stop (__kayo_fn_unsupported BRANCH_VOID)), rest)) else (pure ((Ev.Stop (__kayo_fn_unsupported "equation-overlap")), rest)))) | [] => (pure ((Ev.Val app), rest)))))))))))))))))
def __kayo_body_compare (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_scrut_3 ← (do let __k_arg_2 ← (do let __k_el_0 ← (KayoBody.lift (__kayo_fn_instantiate env a)); let __k_el_1 ← (KayoBody.lift (__kayo_fn_instantiate env b)); pure [__k_el_0, __k_el_1]); (__kayo_req_norm_list th fuel __k_arg_2)); (match __k_scrut_3 with | ((Evs.Halt e), fl) => (pure ((Truth.Undecided e), fl)) | ((Evs.Vals (x :: [y])), fl) => (do let __k_if_9 ← (if (!(KayoMap.contains (th).readings UNNAMED)) then (do let __k_sc_6 ← (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_instantiate env a)); KayoBody.lift (__kayo_fn_dropped_literals th __k_arg_4 x)); pure (__k_cmp_5 != ([] : List KorePattern))); if __k_sc_6 then pure true else (do let __k_cmp_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_instantiate env b)); KayoBody.lift (__kayo_fn_dropped_literals th __k_arg_7 y)); pure (__k_cmp_8 != ([] : List KorePattern)))) else pure false); if __k_if_9 then (pure ((Truth.Undecided (__kayo_fn_unsupported "held-dv")), fl)) else (do let __k_if_13 ← (if (!(KayoMap.contains (th).readings UNNAMED)) then (do let __k_sc_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_instantiate env a)); (__kayo_req_drops_call th fl __k_arg_10 x)); if __k_sc_11 then pure true else (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_instantiate env b)); (__kayo_req_drops_call th fl __k_arg_12 y))) else pure false); if __k_if_13 then (pure ((Truth.Undecided (__kayo_fn_unsupported "residual-dropped")), fl)) else (do let __k_t1_14 ← (KayoBody.lift (__kayo_fn_decide_eq th x y)); pure (__k_t1_14, fl)))) | (_, fl) => (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fl))))
def __kayo_body_doubted_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Fire × Int) :=
  (match e with | (Eqn.Eqn p lhs conds rhs posts) => (let parts := (__kayo_fn_direct_children lhs); (do let __k_lv_22 ← (do let __k_fl_1 ← (do let __k_fl_3 ← (pure es); kayoFilterMapGather (β := Env) __k_fl_3 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_6 ← (KayoBody.lift (__kayo_fn_firmed th parts x)); pure (Option.some __k_item_6))))); let __k_fi_2 ← (pure (([] : List (Prio × ((Option KorePattern) × Bool))), (Option.none, fuel))); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_7 ← (pure __fold_acc); (let __k_p1_18 := (__k_lv_7).1; let __k_p2_19 := (__k_lv_7).2; (let hs := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let halt := __k_p1_20; (let fl := __k_p2_21; (let env := __fold_elem; (if (env).doubt then (do let __k_scrut_9 ← ((__kayo_req_refuted th fl (__kayo_fn_without_loose env) conds)); (match __k_scrut_9 with | (true, rest) => (pure (hs, (halt, rest))) | (_, rest) => (do let __k_t2_12 ← (do let __k_t1_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_undecided_match th app)); pure (Option.some __k_arg_10)); pure (__k_t1_11, rest)); pure (hs, __k_t2_12)))) else (do let __k_scrut_13 ← ((__kayo_req_eqn_at th fl app p lhs env conds rhs posts)); (match __k_scrut_13 with | ((Fire.Hit q s), rest) => (pure ((hs ++ [(q, (s, false))]), (halt, rest))) | ((Fire.Skip ), rest) => (if ((env).loose == ([] : List String)) then (pure (hs, (halt, rest))) else (do let __k_scrut_14 ← ((__kayo_req_refuted th rest (__kayo_fn_without_loose env) conds)); (match __k_scrut_14 with | (true, more) => (pure (hs, (halt, more))) | (_, more) => (do let __k_t2_17 ← (do let __k_t1_16 ← (do let __k_arg_15 ← (KayoBody.lift (__kayo_fn_undecided_match th app)); pure (Option.some __k_arg_15)); pure (__k_t1_16, more)); pure (hs, __k_t2_17))))) | ((Fire.Halt x), rest) => (pure (hs, ((Option.some x), rest))) | (_, rest) => (pure (hs, (halt, rest)))))))))))))) __k_fi_2); (let __k_p1_23 := (__k_lv_22).1; let __k_p2_24 := (__k_lv_22).2; (let hits := __k_p1_23; (let __k_p1_25 := (__k_p2_24).1; let __k_p2_26 := (__k_p2_24).2; (let stop := __k_p1_25; (let spare := __k_p2_26; (if (hits != ([] : List (Prio × ((Option KorePattern) × Bool)))) then (pure ((Fire.Many hits), spare)) else (match stop with | (Option.some x) => (if (KayoSet.contains (th).funcs (__kayo_fn_app_head app)) then (pure ((Fire.Halt x), spare)) else (pure (Fire.Skip, spare))) | Option.none => (pure (Fire.Skip, spare))))))))))))
def __kayo_body_dropped_calls (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Evs × Int) :=
  (do let __k_lv_5 ← (do let __k_fl_0 ← ((__kayo_req_may_miss th v ([] : List KorePattern))); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let k := __fold_el_1; (do let __k_item_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_respell_floats th k)); KayoBody.lift (__kayo_fn_canon th __k_arg_3)); pure (Option.some __k_item_4))))); (let kept := __k_lv_5; (do let __k_fl_6 ← ((__kayo_req_missed_inside th raw false ([] : List KorePattern))); let __k_fi_7 ← (pure ((Evs.Vals ([] : List KorePattern)), fuel)); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_8 ← (pure __fold_acc); (let __k_p1_19 := (__k_lv_8).1; let __k_p2_20 := (__k_lv_8).2; (let acc := __k_p1_19; (let fl := __k_p2_20; (let t := __fold_elem; (match acc with | (Evs.Halt _) => (pure (acc, fl)) | (Evs.Vals ds) => (do let __k_scrut_10 ← ((__kayo_req_norm th fl t)); (match __k_scrut_10 with | ((Ev.Stop e), more) => (pure ((Evs.Halt e), more)) | ((Ev.Val (KorePattern.App (KoreApp.App "#needs" _ _))), more) => (pure (acc, more)) | ((Ev.Val u), more) => (do let __k_t1_18 ← (do let __k_ca_17 ← (if (__kayo_fn_is_bottom u) then (pure (__kayo_fn_noted u ds)) else (do let __k_fl_11 ← ((__kayo_req_may_miss th u ([] : List KorePattern))); let __k_fi_12 ← (pure ds); __k_fl_11.foldlM (fun a x => (do let __k_if_16 ← (do let __k_sc_15 ← (do let __k_arg_14 ← (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_respell_floats th x)); KayoBody.lift (__kayo_fn_canon th __k_arg_13)); KayoBody.lift (__kayo_fn_held_within kept __k_arg_14)); if __k_sc_15 then pure true else ((__kayo_req_gives_value th more x))); if __k_if_16 then (pure a) else (pure (__kayo_fn_noted x a)))) __k_fi_12)); pure (Evs.Vals __k_ca_17)); pure (__k_t1_18, more))))))))))) __k_fi_7)))
def __kayo_body_drops_call (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Bool :=
  (if (!(__kayo_fn_is_bottom v)) then (do let __k_scrut_0 ← ((__kayo_req_dropped_calls th fuel raw v)); (match __k_scrut_0 with | ((Evs.Vals []), _) => (pure false) | _ => (pure true))) else pure false)
def __kayo_body_either_side (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option (String × KorePattern)) :=
  (do let __k_scrut_0 ← ((__kayo_req_member_side th env x y)); (match __k_scrut_0 with | (Option.some b) => (pure (Option.some b)) | Option.none => ((__kayo_req_member_side th env y x))))
def __kayo_body_eqn_at (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Fire × Int) :=
  (do let __k_lv_0 ← ((__kayo_req_with_members th matched conds)); (let env := __k_lv_0; (do let __k_scrut_1 ← ((__kayo_req_holds_all th fuel env conds)); (match __k_scrut_1 with | ((Truth.Holds ), fl) => (do let __k_scrut_2 ← ((__kayo_req_holds_all th fl env posts)); (match __k_scrut_2 with | ((Truth.Holds ), rest) => (if (__kayo_fn_is_top_m4eval rhs) then (pure ((Fire.Halt (__kayo_fn_unsupported "eq-rhs")), rest)) else (do let __k_if_3 ← (if (__kayo_fn_is_bottom rhs) then (KayoBody.lift (__kayo_fn_total_head th app)) else pure false); if __k_if_3 then (do let __k_t1_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_total_bottom_halt th app)); pure (Fire.Halt __k_ca_4)); pure (__k_t1_5, rest)) else (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_binds_many th env lhs rhs)); if __k_if_6 then (pure ((Fire.Halt (__kayo_fn_unsupported "undecided-condition")), rest)) else (do let __k_t1_9 ← (do let __k_ca_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_instantiate env rhs)); pure (Option.some __k_arg_7)); pure (Fire.Hit p __k_ca_8)); pure (__k_t1_9, rest))))) | ((Truth.Fails ), rest) => (do let __k_if_10 ← (KayoBody.lift (__kayo_fn_total_head th app)); if __k_if_10 then (do let __k_t1_12 ← (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_total_bottom_halt th app)); pure (Fire.Halt __k_ca_11)); pure (__k_t1_12, rest)) else (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_result_in (th).syms app)); (match __k_scrut_13 with | (Option.some s) => (pure ((Fire.Hit p (Option.some (KorePattern.Bottom s))), rest)) | Option.none => (pure ((Fire.Halt (__kayo_fn_unsupported "off-sort")), rest))))) | ((Truth.Undecided x), rest) => (pure ((Fire.Halt x), rest)))) | ((Truth.Fails ), fl) => (pure (Fire.Skip, fl)) | ((Truth.Undecided x), fl) => (do let __k_if_14 ← ((__kayo_req_premise_denied th env conds)); if __k_if_14 then (pure (Fire.Skip, fl)) else (pure ((Fire.Halt x), fl)))))))
def __kayo_body_equality_atom (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (do let __k_scrut_2 ← (do let __k_t1_0 ← ((__kayo_req_normal_ground th env x)); let __k_t2_1 ← ((__kayo_req_normal_ground th env y)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((Option.some u), (Option.some v)) => (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_names_one th u)); pure (!__k_nb_3)); if __k_sc_4 then pure true else (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_names_one th v)); pure (!__k_nb_5))); if __k_if_6 then (pure Option.none) else (do let __k_if_7 ← (KayoBody.lift (__kayo_fn_pat_lt v u)); if __k_if_7 then (pure (Option.some (KorePattern.Equals a (KoreSort.Var PLACE) v u))) else (pure (Option.some (KorePattern.Equals a (KoreSort.Var PLACE) u v))))) | _ => (pure Option.none)))
def __kayo_body_eval_app (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (do let __k_scrut_2 ← (if read then (do let __k_t2_0 ← (KayoLift.kLift (KayoInt.kSub fuel STEP_FUEL)); pure ((Evs.Vals args), __k_t2_0)) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub fuel STEP_FUEL)); (__kayo_req_norm_list th __k_arg_1 args))); (match __k_scrut_2 with | ((Evs.Halt e), fl) => (pure ((Ev.Stop e), fl)) | ((Evs.Vals vs), fl) => (do let __k_if_5 ← (do let __k_fl_3 ← (pure vs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc v => (if acc then pure true else (pure (__kayo_fn_is_bottom v)))) __k_fi_4); if __k_if_5 then (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); (match __k_scrut_6 with | (Option.some s) => (pure ((Ev.Val (KorePattern.Bottom s)), fl)) | Option.none => (pure ((Ev.Stop (__kayo_fn_unsupported "off-sort")), fl)))) else (do let __k_if_9 ← (do let __k_fl_7 ← (pure vs); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc v => (if acc then pure true else (pure ((__kayo_fn_unneeding v) != (v, ([] : List KorePattern)))))) __k_fi_8); if __k_if_9 then (do let __k_lv_22 ← (do let __k_fl_10 ← (pure vs); let __k_fi_11 ← (pure (([] : List KorePattern), ([] : List KorePattern))); __k_fl_10.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_12 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_12).1; let __k_p2_21 := (__k_lv_12).2; (let xs := __k_p1_20; (let acc := __k_p2_21; (let v := __fold_elem; (do let __k_lv_14 ← (pure (__kayo_fn_unneeding v)); (let __k_p1_18 := (__k_lv_14).1; let __k_p2_19 := (__k_lv_14).2; (let w := __k_p1_18; (let ns := __k_p2_19; (do let __k_t2_17 ← (do let __k_fl_15 ← (pure ns); let __k_fi_16 ← (pure acc); __k_fl_15.foldlM (fun a n => (pure (__kayo_fn_noted n a))) __k_fi_16); pure ((xs ++ [w]), __k_t2_17)))))))))))) __k_fi_11); (let __k_p1_32 := (__k_lv_22).1; let __k_p2_33 := (__k_lv_22).2; (let ws := __k_p1_32; (let needs := __k_p2_33; (do let __k_scrut_23 ← ((__kayo_req_eval_app th fl (KorePattern.App (KoreApp.App f ss ws)) f ss ws true)); (match __k_scrut_23 with | ((Ev.Val v), rest) => (if (__kayo_fn_is_bottom v) then (pure ((Ev.Val v), rest)) else (do let __k_lv_24 ← (pure (__kayo_fn_unneeding v)); (let __k_p1_30 := (__k_lv_24).1; let __k_p2_31 := (__k_lv_24).2; (let w := __k_p1_30; (let ns := __k_p2_31; (do let __k_t1_29 ← (do let __k_ca_28 ← (do let __k_arg_27 ← (do let __k_fl_25 ← (pure ns); let __k_fi_26 ← (pure needs); __k_fl_25.foldlM (fun a n => (pure (__kayo_fn_noted n a))) __k_fi_26); pure (__kayo_fn_needing w __k_arg_27)); pure (Ev.Val __k_ca_28)); pure (__k_t1_29, rest))))))) | other => (pure other))))))) else (do let __k_lv_34 ← (KayoBody.lift (__kayo_fn_inj_collapse th (KorePattern.App (KoreApp.App f ss vs)))); (let app := __k_lv_34; (match app with | (KorePattern.App (KoreApp.App g gs gargs)) => (do let __k_scrut_35 ← (KayoBody.lift (__kayo_fn_unit_step th g gargs)); (match __k_scrut_35 with | (Option.some v) => (pure ((Ev.Val v), fl)) | Option.none => (let __k_scrut_36 := (__kayo_fn_hook_of th g); (match __k_scrut_36 with | (Option.some key) => (do let __k_scrut_37 ← (KayoBody.lift (__kayo_fn_dispatch_read th key g gs gargs)); (match __k_scrut_37 with | (HookOut.Value v) => ((__kayo_req_written_agrees th fl g app v)) | (HookOut.Undefined ) => (do let __k_scrut_38 ← (KayoBody.lift (__kayo_fn_result_in (th).syms app)); (match __k_scrut_38 with | (Option.some s) => ((__kayo_req_written_agrees th fl g app (KorePattern.Bottom s))) | Option.none => (pure ((Ev.Stop (__kayo_fn_unsupported "off-sort")), fl)))) | (HookOut.Stop e) => (pure ((Ev.Stop e), fl)) | (HookOut.Itself ) => (if (KayoMap.contains (th).eqns g) then ((__kayo_req_held_equated th fl g app)) else (pure ((Ev.Val app), fl))) | (HookOut.Raw ) => (do let __k_t1_40 ← (do let __k_ca_39 ← (if (KayoMap.contains (th).readings AS_WRITTEN) then (pure (__kayo_fn_written_call th t vs)) else (pure app)); pure (Ev.Val __k_ca_39)); pure (__k_t1_40, fl)) | (HookOut.Unknown ) => (if (KayoSet.contains (th).funcs g) then (if (__kayo_fn_stands_unread th key) then ((__kayo_req_held_equated th fl g app)) else ((__kayo_req_apply_function th (KayoMap.getOr (th).eqns g ([] : List Eqn)) fl g app))) else (pure ((Ev.Stop (__kayo_fn_unsupported (KayoConcat.kConcat "hook:" key))), fl))))) | Option.none => (do let __k_if_41 ← (if (KayoSet.contains (th).funcs g) then pure true else (pure (KayoMap.contains (th).eqns g))); if __k_if_41 then ((__kayo_req_apply_function th (KayoMap.getOr (th).eqns g ([] : List Eqn)) fl g app)) else (pure ((Ev.Val app), fl))))))) | _ => (pure ((Ev.Val app), fl)))))))))
def __kayo_body_existence_atom (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (let me := (KorePattern.ElemVar v); (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_flatten_and body)); (let cs := __k_lv_1; (do let __k_lv_2 ← (pure v); (match __k_lv_2 with | KoreElemVar.ElemVar __k_cv_20 __k_cv_21 => (let n := __k_cv_20; (let s := __k_cv_21; (let here := (KoreSort.Var PLACE); (do let __k_scrut_7 ← (do let __k_fl_4 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_1 => (let c := __fold_el_1; (pure (__kayo_fn_member_term me c))))); (match __k_scrut_7 with | (t :: _) => (do let __k_if_10 ← (do let __k_sc_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_free_in __k_arg_8 t)); if __k_sc_9 then pure true else (pure (!(__kayo_fn_whole_member me cs t)))); if __k_if_10 then (pure Option.none) else (do let __k_scrut_11 ← ((__kayo_req_normal_ground th env t)); (match __k_scrut_11 with | Option.none => (pure Option.none) | (Option.some u) => (do let __k_if_16 ← (do let __k_cmp_15 ← (do let __k_fl_12 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_12 (fun __fold_el_4 => (let c := __fold_el_4; (pure (__kayo_fn_point_term me c))))); pure (__k_cmp_15 == ([] : List KorePattern))); if __k_if_16 then (pure (Option.some (KorePattern.Ceil s here u))) else (do let __k_arg_19 ← (do let __k_ca_18 ← (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_bound_over here [v] (KorePattern.Equals s here me u))); KayoBody.lift (__kayo_fn_alpha_form __k_arg_17)); pure (KorePattern.Ceil here here __k_ca_18)); pure (Option.some __k_arg_19)))))) | [] => (pure Option.none)))))))))))
def __kayo_body_gives_value (th : Theory) (fuel : Int) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Bool :=
  (do let __k_fl_0 ← (pure (KayoMap.getOr (th).eqns (__kayo_fn_app_head p) ([] : List Eqn))); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (do let __k_scrut_2 ← ((__kayo_req_try_eqn th fuel p e)); (match __k_scrut_2 with | ((Fire.Hit _ (Option.some v)), _) => (do let __k_cmp_3 ← ((__kayo_req_may_miss th v ([] : List KorePattern))); pure (__k_cmp_3 == ([] : List KorePattern))) | _ => (pure false))))) __k_fi_1)
def __kayo_body_held_equated (th : Theory) (fuel : Int) (f : String) (app : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (do let __k_scrut_0 ← ((__kayo_req_apply_function th (KayoMap.getOr (th).eqns f ([] : List Eqn)) fuel f app)); (match __k_scrut_0 with | ((Ev.Val v), fl) => (pure ((Ev.Val v), fl)) | ((Ev.Stop e), fl) => (if (e == (__kayo_fn_unsupported (KayoConcat.kConcat "hook:" (KayoMap.getOr (th).hooks f "?")))) then (pure ((Ev.Val app), fl)) else (pure ((Ev.Stop e), fl)))))
def __kayo_body_held_loose (th : Theory) (fuel : Int) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Bool × Int) :=
  (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_held_first_class th xs)); let __k_fi_1 ← (pure (true, fuel)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let acc := __k_p1_7; (let fu := __k_p2_8; (let x := __fold_elem; (do let __k_if_5 ← (if acc then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_held_built th x)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (do let __k_scrut_6 ← ((__kayo_req_norm th fu x)); (match __k_scrut_6 with | ((Ev.Val v), rest) => (pure ((v == x), rest)) | (_, rest) => (pure (false, rest)))) else (pure (false, fu))))))))) __k_fi_1)
def __kayo_body_holds (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (if (KayoMap.contains (th).readings KEYS_ASKED) then ((__kayo_req_holds (__kayo_fn_unasking th) fuel env c)) else (do let __k_scrut_0 ← ((__kayo_req_holds_plain th fuel env c)); (match __k_scrut_0 with | ((Truth.Undecided e), fl) => (do let __k_scrut_1 ← ((__kayo_req_told_by_assumption th env c)); (match __k_scrut_1 with | (Option.some true) => (pure (Truth.Holds, fl)) | (Option.some false) => (pure (Truth.Fails, fl)) | Option.none => (pure ((Truth.Undecided e), fl)))) | other => (pure other))))
def __kayo_body_holds_all (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_fl_0 ← (pure conds); let __k_fi_1 ← (pure (Truth.Holds, fuel)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let acc := __k_p1_5; (let fl := __k_p2_6; (let c := __fold_elem; (match acc with | (Truth.Fails ) => (pure (acc, fl)) | _ => (do let __k_scrut_4 ← ((__kayo_req_holds th fl env c)); (match __k_scrut_4 with | ((Truth.Holds ), rest) => (pure (acc, rest)) | ((Truth.Fails ), rest) => (pure (Truth.Fails, rest)) | ((Truth.Undecided e), rest) => (match acc with | (Truth.Undecided _) => (pure (acc, rest)) | _ => (pure ((Truth.Undecided e), rest)))))))))))) __k_fi_1)
def __kayo_body_holds_any (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure (Truth.Fails, fuel)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let acc := __k_p1_5; (let fl := __k_p2_6; (let x := __fold_elem; (match acc with | (Truth.Holds ) => (pure (acc, fl)) | _ => (do let __k_scrut_4 ← ((__kayo_req_holds th fl env x)); (match __k_scrut_4 with | ((Truth.Holds ), rest) => (pure (Truth.Holds, rest)) | ((Truth.Fails ), rest) => (pure (acc, rest)) | ((Truth.Undecided e), rest) => (match acc with | (Truth.Undecided _) => (pure (acc, rest)) | _ => (pure ((Truth.Undecided e), rest)))))))))))) __k_fi_1)
def __kayo_body_holds_as_true (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (let __k_scrut_0 := (__kayo_fn_reading th "requires-predicate-at-bool"); (match __k_scrut_0 with | (Option.some "can-evaluate-to-true") => ((__kayo_req_holds th fuel env p)) | (Option.some "evaluates-to-true") => (pure (Truth.Fails, fuel)) | _ => (pure ((Truth.Undecided (__kayo_fn_unsupported "reading:requires-predicate-at-bool")), fuel))))
def __kayo_body_holds_plain (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (match c with | (KorePattern.Top _) => (pure (Truth.Holds, fuel)) | (KorePattern.Bottom _) => (pure (Truth.Fails, fuel)) | (KorePattern.Equals _ _ a b) => (if (a == b) then (pure (Truth.Holds, fuel)) else (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_told_true th a b)); if __k_if_0 then ((__kayo_req_holds_as_true th fuel env a)) else (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_told_true th b a)); if __k_if_1 then ((__kayo_req_holds_as_true th fuel env b)) else ((__kayo_req_compare th fuel env a b))))) | (KorePattern.In s r a b) => (if (a == b) then ((__kayo_req_holds th fuel env (KorePattern.Ceil s r a))) else (do let __k_scrut_2 ← ((__kayo_req_compare th fuel env a b)); (match __k_scrut_2 with | ((Truth.Holds ), fl) => (do let __k_if_3 ← ((__kayo_req_may_be_empty th fl env a)); if __k_if_3 then (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), fl)) else (pure (Truth.Holds, fl))) | other => (pure other)))) | (KorePattern.Ceil _ _ a) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_unbound env a)); if __k_if_4 then (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel)) else (do let __k_scrut_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_instantiate env a)); (__kayo_req_norm th fuel __k_arg_5)); (match __k_scrut_6 with | ((Ev.Stop e), fl) => (do let __k_t1_8 ← (do let __k_ca_7 ← (if (e == (__kayo_fn_unsupported "held-dv")) then (pure (__kayo_fn_unsupported "eq-silent")) else (pure e)); pure (Truth.Undecided __k_ca_7)); pure (__k_t1_8, fl)) | ((Ev.Val v), fl) => (if (__kayo_fn_is_bottom v) then (pure (Truth.Fails, fl)) else (do let __k_if_11 ← (if (!(KayoMap.contains (th).readings UNNAMED)) then (do let __k_cmp_10 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_instantiate env a)); KayoBody.lift (__kayo_fn_dropped_literals th __k_arg_9 v)); pure (__k_cmp_10 != ([] : List KorePattern))) else pure false); if __k_if_11 then (pure ((Truth.Undecided (__kayo_fn_unsupported "eq-silent")), fl)) else (do let __k_if_12 ← (KayoBody.lift (__kayo_fn_held th v)); if __k_if_12 then (do let __k_t1_16 ← (do let __k_ca_15 ← (do let __k_if_14 ← (do let __k_cmp_13 ← (KayoBody.lift (__kayo_fn_held_calls th v ([] : List KorePattern))); pure (__k_cmp_13 == ([] : List KorePattern))); if __k_if_14 then (pure (__kayo_fn_unsupported "undecided-condition")) else (pure (__kayo_fn_unsupported "eq-silent"))); pure (Truth.Undecided __k_ca_15)); pure (__k_t1_16, fl)) else (do let __k_if_18 ← (do let __k_sc_17 ← (KayoBody.lift (__kayo_fn_is_value th v)); if __k_sc_17 then pure true else (KayoBody.lift (__kayo_fn_settled_value th v))); if __k_if_18 then (pure (Truth.Holds, fl)) else (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), fl))))))))) | (KorePattern.Not _ x) => (do let __k_scrut_19 ← ((__kayo_req_holds th fuel env x)); (match __k_scrut_19 with | (t, fl) => (pure ((__kayo_fn_negate t), fl)))) | (KorePattern.And _ xs) => ((__kayo_req_holds_all th fuel env xs)) | (KorePattern.Or _ xs) => ((__kayo_req_holds_any ({ th with readings := (KayoMap.insert (th).readings "requires-predicate-at-bool" "evaluates-to-true") } : Theory) fuel env xs)) | (KorePattern.Implies _ x y) => (do let __k_scrut_20 ← ((__kayo_req_holds th fuel env x)); (match __k_scrut_20 with | ((Truth.Fails ), fl) => (pure (Truth.Holds, fl)) | ((Truth.Holds ), fl) => ((__kayo_req_holds th fl env y)) | ((Truth.Undecided e), fl) => (do let __k_scrut_21 ← ((__kayo_req_holds th fl env y)); (match __k_scrut_21 with | ((Truth.Holds ), rest) => (pure (Truth.Holds, rest)) | (_, rest) => (pure ((Truth.Undecided e), rest)))))) | (KorePattern.Iff _ x y) => (do let __k_scrut_22 ← ((__kayo_req_holds th fuel env x)); (match __k_scrut_22 with | ((Truth.Undecided e), fl) => (pure ((Truth.Undecided e), fl)) | (tx, fl) => (do let __k_scrut_23 ← ((__kayo_req_holds th fl env y)); (match __k_scrut_23 with | ((Truth.Undecided e), rest) => (pure ((Truth.Undecided e), rest)) | (ty, rest) => (if (tx == ty) then (pure (Truth.Holds, rest)) else (pure (Truth.Fails, rest))))))) | (KorePattern.Nu (KoreSetVar.SetVar n s) x) => (do let __k_if_25 ← (do let __k_cmp_24 ← (KayoBody.lift (__kayo_fn_flatten_and x)); pure (__k_cmp_24 == [(KorePattern.SetVar (KoreSetVar.SetVar n s))])); if __k_if_25 then (pure (Truth.Holds, fuel)) else (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel))) | (KorePattern.Mu (KoreSetVar.SetVar n s) x) => (if (x == (KorePattern.SetVar (KoreSetVar.SetVar n s))) then (pure (Truth.Fails, fuel)) else (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel))) | (KorePattern.Floor a r x) => (do let __k_if_26 ← (KayoBody.lift (__kayo_fn_is_predicate x)); if __k_if_26 then ((__kayo_req_holds th fuel env x)) else (match x with | (KorePattern.Iff _ y z) => (do let __k_arg_29 ← (do let __k_ca_27 ← (KayoBody.lift (__kayo_fn_twice_negated y)); let __k_ca_28 ← (KayoBody.lift (__kayo_fn_twice_negated z)); pure (KorePattern.Equals a r __k_ca_27 __k_ca_28)); (__kayo_req_holds th fuel env __k_arg_29)) | _ => (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel)))) | (KorePattern.Forall _ (KoreElemVar.ElemVar n s) x) => (do let __k_if_32 ← (do let __k_nb_31 ← (do let __k_arg_30 ← (KayoBody.lift (__kayo_fn_var_key n s)); KayoBody.lift (__kayo_fn_free_in __k_arg_30 x)); pure (!__k_nb_31)); if __k_if_32 then ((__kayo_req_holds th fuel env x)) else (if (x == (KorePattern.Ceil s (__kayo_fn_x_sort x) (KorePattern.ElemVar (KoreElemVar.ElemVar n s)))) then (pure (Truth.Holds, fuel)) else (do let __k_scrut_35 ← (do let __k_arg_34 ← (do let __k_ca_33 ← (KayoBody.lift (__kayo_fn_premise_nnf th x false)); pure (KorePattern.Exists (__kayo_fn_x_sort x) (KoreElemVar.ElemVar n s) __k_ca_33)); (__kayo_req_holds th fuel env __k_arg_34)); (match __k_scrut_35 with | (t, fl) => (pure ((__kayo_fn_negate t), fl)))))) | (KorePattern.Exists _ (KoreElemVar.ElemVar n s) body) => (do let __k_lv_38 ← (do let __k_arg_37 ← (do let __k_el_36 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure [__k_el_36]); KayoBody.lift (__kayo_fn_binders body __k_arg_37)); (let __k_p1_44 := (__k_lv_38).1; let __k_p2_45 := (__k_lv_38).2; (let keys := __k_p1_44; (let inner := __k_p2_45; (do let __k_arg_42 ← (do let __k_sf_41 ← (do let __k_fl_39 ← (pure keys); let __k_fi_40 ← (pure (env).terms); __k_fl_39.foldlM (fun m k => (pure (KayoMap.remove m k))) __k_fi_40); pure ({ env with terms := __k_sf_41 } : Env)); let __k_arg_43 ← (KayoBody.lift (__kayo_fn_flatten_and inner)); (__kayo_req_solve th fuel __k_arg_42 keys __k_arg_43)))))) | _ => (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel)))
def __kayo_body_lazy_ite (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (match args with | (c :: (a :: [b])) => (do let __k_scrut_0 ← ((__kayo_req_norm th fuel c)); (match __k_scrut_0 with | ((Ev.Stop e), fl) => (pure ((Ev.Stop e), fl)) | ((Ev.Val k), fl) => (if (__kayo_fn_is_bottom k) then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); (match __k_scrut_1 with | (Option.some s) => (pure ((Ev.Val (KorePattern.Bottom s)), fl)) | Option.none => (pure ((Ev.Stop (__kayo_fn_unsupported "off-sort")), fl)))) else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_dispatch th "KEQUAL.ite" f ss [k, a, b])); (match __k_scrut_2 with | (HookOut.Value v) => (do let __k_if_4 ← (do let __k_sc_3 ← (KayoBody.lift (__kayo_fn_surely_valued th a)); if __k_sc_3 then (KayoBody.lift (__kayo_fn_surely_valued th b)) else pure false); if __k_if_4 then ((__kayo_req_norm th fl v)) else ((__kayo_req_eval_app th fl t f ss args false))) | (HookOut.Stop e) => (pure ((Ev.Stop e), fl)) | _ => ((__kayo_req_eval_app th fl t f ss args false))))))) | _ => ((__kayo_req_eval_app th fuel t f ss args false)))
def __kayo_body_may_be_empty (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Bool :=
  (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_instantiate env p)); (__kayo_req_norm th fuel __k_arg_0)); (match __k_scrut_1 with | ((Ev.Val v), _) => (KayoBody.lift (__kayo_fn_held th v)) | _ => (pure false)))
def __kayo_body_may_miss (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_if_7 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).funcs f) then pure true else (if (KayoSet.contains (th).uncounted_terms f) then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); pure (!__k_nb_0)) else pure false)); if __k_sc_1 then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_2 then (pure ((__kayo_fn_hook_of th f) == Option.none)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← ((__kayo_req_valued_by_equation th p)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_stated_valued th p)); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure (__kayo_fn_noted p acc)) else (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a x => ((__kayo_req_may_miss th x a))) __k_fi_9)) | _ => (pure acc))
def __kayo_body_member_side (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option (String × KorePattern)) :=
  (match x with | (KorePattern.ElemVar (KoreElemVar.ElemVar n s)) => (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.contains (env).terms __k_k_0)); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_unbound env t))); if __k_if_2 then (pure Option.none) else (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_instantiate env t)); (__kayo_req_norm th MAX_FUEL __k_arg_3)); (match __k_scrut_4 with | ((Ev.Val v), _) => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_names_one th v)); if __k_if_5 then (do let __k_arg_7 ← (do let __k_t1_6 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (__k_t1_6, v)); pure (Option.some __k_arg_7)) else (pure Option.none)) | _ => (pure Option.none)))) | _ => (pure Option.none))
def __kayo_body_missed_inside (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (List KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_lv_1 ← (if inside then (do let __k_cmp_0 ← ((__kayo_req_may_miss th (KorePattern.App (KoreApp.App f ([] : List KoreSort) ([] : List KorePattern))) ([] : List KorePattern))); pure (__k_cmp_0 != ([] : List KorePattern))) else (pure false)); (let missing := __k_lv_1; (if missing then (pure (__kayo_fn_noted p acc)) else (do let __k_lv_3 ← (if inside then pure true else (let __k_scrut_2 := (__kayo_fn_hook_of th f); (match __k_scrut_2 with | (Option.some key) => (pure (!(__kayo_fn_is_coll_ctor key))) | Option.none => (pure false)))); (let deeper := __k_lv_3; (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun a x => ((__kayo_req_missed_inside th x deeper a))) __k_fi_5)))))) | _ => (pure acc))
def __kayo_body_norm (th : Theory) (fuel : Int) (t : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_nested_fuel fuel (3 : Int))); (let inner := __k_lv_0; (if (decide (inner < STEP_FUEL)) then (pure ((Ev.Stop (__kayo_fn_unsupported "budget")), (0 : Int))) else (do let __k_lv_16 ← (match t with | (KorePattern.App (KoreApp.App f ss args)) => (do let __k_if_1 ← (if ((__kayo_fn_hook_of th f) == (Option.some "KEQUAL.ite")) then (pure ((UInt64.ofNat (args).length) == (3 : UInt64))) else pure false); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub inner STEP_FUEL)); (__kayo_req_lazy_ite th __k_arg_2 t f ss args)) else ((__kayo_req_eval_app th inner t f ss args false))) | (KorePattern.And s xs) => (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub inner STEP_FUEL)); (__kayo_req_norm_list th __k_arg_3 xs)); (match __k_scrut_4 with | ((Evs.Halt e), fl) => (pure ((Ev.Stop e), fl)) | ((Evs.Vals vs), fl) => (do let __k_t1_5 ← (KayoBody.lift (__kayo_fn_meet th s vs)); pure (__k_t1_5, fl)))) | (KorePattern.Or s xs) => (do let __k_scrut_7 ← (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kSub inner STEP_FUEL)); (__kayo_req_norm_list th __k_arg_6 xs)); (match __k_scrut_7 with | ((Evs.Halt e), fl) => (pure ((Ev.Stop e), fl)) | ((Evs.Vals vs), fl) => (do let __k_scrut_11 ← (do let __k_fl_8 ← (pure vs); kayoFilterMapGather (β := KorePattern) __k_fl_8 (fun __fold_el_1 => (let v := __fold_el_1; (pure (if (!(__kayo_fn_is_bottom v)) then Option.some __fold_el_1 else Option.none))))); (match __k_scrut_11 with | [] => (pure ((Ev.Val (KorePattern.Bottom s)), fl)) | [v] => (pure ((Ev.Val v), fl)) | (v :: more) => (do let __k_if_15 ← (do let __k_fl_12 ← (pure more); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun acc w => (if acc then (do let __k_cmp_14 ← (KayoBody.lift (__kayo_fn_same_value th v w)); pure (__k_cmp_14 == (Option.some true))) else pure false)) __k_fi_13); if __k_if_15 then (pure ((Ev.Val v), fl)) else (pure ((Ev.Stop (__kayo_fn_unsupported "disjunction")), fl))))))) | (KorePattern.ElemVar _) => (pure ((Ev.Val t), inner)) | (KorePattern.SetVar _) => (pure ((Ev.Val t), inner)) | (KorePattern.Dv _ _) => (pure ((Ev.Val t), inner)) | (KorePattern.Top _) => (pure ((Ev.Val t), inner)) | (KorePattern.Bottom _) => (pure ((Ev.Val t), inner)) | _ => (pure ((Ev.Stop (__kayo_fn_unsupported "connective")), inner))); (let __k_p1_18 := (__k_lv_16).1; let __k_p2_19 := (__k_lv_16).2; (let out := __k_p1_18; (let spare := __k_p2_19; (do let __k_t2_17 ← (KayoLift.kLift (__kayo_checked_unnested_fuel spare fuel)); pure (out, __k_t2_17)))))))))
def __kayo_body_norm_list (th : Theory) (fuel : Int) (xs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Evs × Int) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ((Evs.Vals ([] : List KorePattern)), fuel)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let acc := __k_p1_5; (let fl := __k_p2_6; (let x := __fold_elem; (match acc with | (Evs.Halt _) => (pure (acc, fl)) | (Evs.Vals done) => (do let __k_scrut_4 ← ((__kayo_req_norm th fl x)); (match __k_scrut_4 with | ((Ev.Val v), rest) => (pure ((Evs.Vals (done ++ [v])), rest)) | ((Ev.Stop e), rest) => (pure ((Evs.Halt e), rest))))))))))) __k_fi_1)
def __kayo_body_normal_ground (th : Theory) (env : Env) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_instantiate env p)); (let x := __k_lv_0; (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_has_vars x)); if __k_if_1 then (pure Option.none) else (do let __k_scrut_2 ← ((__kayo_req_norm th MAX_FUEL x)); (match __k_scrut_2 with | ((Ev.Val v), _) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_spelled_m8premises th v)); pure (Option.some __k_arg_3)) | _ => (pure Option.none))))))
def __kayo_body_one_member (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option (String × KorePattern)) :=
  (match c with | (KorePattern.In _ _ x y) => ((__kayo_req_either_side th env x y)) | _ => (pure Option.none))
def __kayo_body_premise_atom (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (match c with | (KorePattern.Equals a _ x y) => ((__kayo_req_equality_atom th env a x y)) | (KorePattern.Ceil a _ x) => (do let __k_scrut_0 ← ((__kayo_req_normal_ground th env x)); (match __k_scrut_0 with | (Option.some u) => (pure (Option.some (KorePattern.Ceil a (KoreSort.Var PLACE) u))) | Option.none => (pure Option.none))) | (KorePattern.Exists _ v body) => (do let __k_scrut_1 ← ((__kayo_req_existence_atom th env v body)); (match __k_scrut_1 with | (Option.some q) => (pure (Option.some q)) | Option.none => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_instantiate env c)); KayoBody.lift (__kayo_fn_loose_witness th __k_arg_2)))) | _ => (pure Option.none))
def __kayo_body_premise_denied (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Bool :=
  (if ((th).assumed != ([] : List KorePattern)) then (do let __k_scrut_0 ← ((__kayo_req_premise_of th env cs)); (match __k_scrut_0 with | (Option.some q) => (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_assumed_truth th q)); pure (__k_cmp_1 == (Option.some false))) | Option.none => (pure false))) else pure false)
def __kayo_body_premise_of (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (let plain := (__kayo_fn_assuming th ([] : List KorePattern)); (do let __k_lv_5 ← (do let __k_fl_1 ← ((__kayo_req_undecided_conds plain env cs)); kayoFilterMapGather (β := (Option KorePattern)) __k_fl_1 (fun __fold_el_1 => (let c := __fold_el_1; (do let __k_item_4 ← ((__kayo_req_premise_atom plain env c)); pure (Option.some __k_item_4))))); (let atoms := __k_lv_5; (do let __k_lv_9 ← (do let __k_fl_6 ← (pure atoms); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_3 => (let a := __fold_el_3; (pure a)))); (let parts := __k_lv_9; (do let __k_if_10 ← (if (parts == ([] : List KorePattern)) then pure true else (pure ((UInt64.ofNat (parts).length) != (UInt64.ofNat (atoms).length)))); if __k_if_10 then (pure Option.none) else (do let __k_arg_14 ← (do let __k_arg_13 ← (do let __k_fl_11 ← (KayoBody.lift (__kayo_fn_sort_pats parts)); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun acc p => (if (__kayo_fn_has_pat acc p) then (pure acc) else (pure (acc ++ [p])))) __k_fi_12); KayoBody.lift (__kayo_fn_right_chain (KoreSort.Var PLACE) __k_arg_13)); pure (Option.some __k_arg_14))))))))
def __kayo_body_refuted (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Bool × Int) :=
  (do let __k_lv_7 ← (do let __k_fl_0 ← (pure conds); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc c => (do let __k_fl_2 ← (KayoBody.lift (__kayo_fn_var_keys c ([] : List String))); let __k_fi_3 ← (pure acc); __k_fl_2.foldlM (fun a k => (do let __k_if_6 ← (if (KayoMap.contains (env).terms k) then pure true else (do let __k_fl_4 ← (pure a); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b x => (if b then pure true else (pure (x == k)))) __k_fi_5)); if __k_if_6 then (pure a) else (pure (a ++ [k])))) __k_fi_3)) __k_fi_1); (let free := __k_lv_7; (do let __k_lv_10 ← (do let __k_fl_8 ← (pure conds); let __k_fi_9 ← (pure ([] : List String)); __k_fl_8.foldlM (fun acc c => (KayoBody.lift (__kayo_fn_bound_keys c acc))) __k_fi_9); (let bound := __k_lv_10; (do let __k_lv_18 ← (do let __k_fl_11 ← (pure free); kayoFilterMapGather (β := String) __k_fl_11 (fun __fold_el_1 => (let k := __fold_el_1; (do let __k_keep_17 ← (do let __k_nb_16 ← (do let __k_fl_14 ← (pure bound); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc x => (if acc then pure true else (pure (x == k)))) __k_fi_15); pure (!__k_nb_16)); pure (if __k_keep_17 then Option.some __fold_el_1 else Option.none))))); (let «open» := __k_lv_18; (do let __k_lv_19 ← (KayoBody.lift (__kayo_fn_hoisted conds «open» ([] : List KorePattern))); (let __k_p1_21 := (__k_lv_19).1; let __k_p2_22 := (__k_lv_19).2; (let cs := __k_p1_21; (let keys := __k_p2_22; (do let __k_scrut_20 ← ((__kayo_req_solve th fuel ({ env with loose := ([] : List String), doubt := false } : Env) keys cs)); (match __k_scrut_20 with | ((Truth.Fails ), spare) => (pure (true, spare)) | (_, spare) => (pure (false, spare))))))))))))))
def __kayo_body_settled_beside (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option KorePattern) :=
  (match e with | (Eqn.Eqn p _ (_ :: _) rhs []) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_has_vars rhs)); if __k_if_0 then (pure Option.none) else (do let __k_fl_1 ← (pure eqs); let __k_fi_2 ← (pure Option.none); __k_fl_1.foldlM (fun acc o => (let __k_scrut_3 := (acc, o); (match __k_scrut_3 with | (Option.none, (Eqn.Eqn q _ _ other [])) => (do let __k_if_7 ← (do let __k_sc_4 ← (if (o == e) then pure true else (pure (other != rhs))); if __k_sc_4 then pure true else (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_prio_value q)); let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_cmp_5 != __k_cmp_6))); if __k_if_7 then (pure Option.none) else (do let __k_scrut_8 ← ((__kayo_req_try_eqn th fuel app o)); (match __k_scrut_8 with | ((Fire.Hit _ v), _) => (pure v) | _ => (pure Option.none)))) | _ => (pure acc)))) __k_fi_2)) | _ => (pure Option.none))
def __kayo_body_solve (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_first_closed env cs)); (match __k_scrut_0 with | (Option.some c) => (do let __k_scrut_1 ← ((__kayo_req_holds th fuel env c)); (match __k_scrut_1 with | ((Truth.Holds ), fl) => (do let __k_arg_5 ← (do let __k_fl_2 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_2 (fun __fold_el_1 => (let x := __fold_el_1; (pure (if (x != c) then Option.some __fold_el_1 else Option.none))))); (__kayo_req_solve th fl env keys __k_arg_5)) | ((Truth.Fails ), fl) => (pure (Truth.Fails, fl)) | ((Truth.Undecided e), fl) => (do let __k_scrut_10 ← (do let __k_arg_9 ← (do let __k_fl_6 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_3 => (let x := __fold_el_3; (pure (if (x != c) then Option.some __fold_el_3 else Option.none))))); (__kayo_req_solve th fl env keys __k_arg_9)); (match __k_scrut_10 with | ((Truth.Fails ), rest) => (pure (Truth.Fails, rest)) | (_, rest) => (pure ((Truth.Undecided e), rest)))))) | Option.none => (match cs with | [] => (pure (Truth.Holds, fuel)) | _ => (do let __k_scrut_11 ← (KayoBody.lift (__kayo_fn_first_binder th env keys cs)); (match __k_scrut_11 with | Option.none => ((__kayo_req_solve_split th fuel env keys cs)) | (Option.some c) => (do let __k_scrut_12 ← (KayoBody.lift (__kayo_fn_binder_of env keys c)); (match __k_scrut_12 with | Option.none => (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel)) | (Option.some (known, pat)) => (do let __k_scrut_14 ← (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_instantiate env known)); (__kayo_req_norm th fuel __k_arg_13)); (match __k_scrut_14 with | ((Ev.Stop e), fl) => (pure ((Truth.Undecided e), fl)) | ((Ev.Val v), fl) => (if (__kayo_fn_is_bottom v) then (pure (Truth.Fails, fl)) else (do let __k_if_15 ← (KayoBody.lift (__kayo_fn_several_or_none th pat v)); if __k_if_15 then (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), fl)) else (do let __k_scrut_16 ← (KayoBody.lift (__kayo_fn_match_in th env pat v)); (match __k_scrut_16 with | (Matches.Unsure ) => (pure ((Truth.Undecided (__kayo_fn_unsupported "coll-match")), fl)) | (Matches.Maybe ) => (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), fl)) | (Matches.Envs []) => (do let __k_if_18 ← (do let __k_sc_17 ← (KayoBody.lift (__kayo_fn_ground_ctor th pat)); if __k_sc_17 then (KayoBody.lift (__kayo_fn_is_value th v)) else pure false); if __k_if_18 then (pure (Truth.Fails, fl)) else (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), fl))) | (Matches.Envs es) => (do let __k_scrut_30 ← (do let __k_fl_19 ← (pure es); let __k_fi_20 ← (pure (Truth.Fails, fl)); __k_fl_19.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_21 ← (pure __fold_acc); (let __k_p1_28 := (__k_lv_21).1; let __k_p2_29 := (__k_lv_21).2; (let acc := __k_p1_28; (let fu := __k_p2_29; (let env2 := __fold_elem; (match acc with | (Truth.Holds ) => (pure (acc, fu)) | _ => (do let __k_scrut_27 ← (do let __k_arg_26 ← (do let __k_fl_23 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_23 (fun __fold_el_5 => (let x := __fold_el_5; (pure (if (x != c) then Option.some __fold_el_5 else Option.none))))); (__kayo_req_solve th fu ({ env2 with doubt := false } : Env) keys __k_arg_26)); (match __k_scrut_27 with | ((Truth.Holds ), more) => (if (env2).doubt then (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), more)) else (pure (Truth.Holds, more))) | ((Truth.Fails ), more) => (pure (acc, more)) | ((Truth.Undecided e), more) => (pure ((Truth.Undecided e), more))))))))))) __k_fi_20); (match __k_scrut_30 with | ((Truth.Fails ), more) => (do let __k_if_31 ← (KayoBody.lift (__kayo_fn_injective_pat th pat)); if __k_if_31 then (pure (Truth.Fails, more)) else (pure ((Truth.Undecided (__kayo_fn_unsupported "undecided-condition")), more))) | other => (pure other))))))))))))))))
def __kayo_body_solve_split (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_lv_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let c := __fold_el_1; (do let __k_item_3 ← (KayoBody.lift (__kayo_fn_premise_nnf th c true)); pure (Option.some __k_item_3))))); KayoBody.lift (__kayo_fn_premise_flat env keys __k_arg_4 ([] : List KorePattern))); (let __k_p1_24 := (__k_lv_5).1; let __k_p2_25 := (__k_lv_5).2; (let more := __k_p1_24; (let flat := __k_p2_25; (if (flat != cs) then ((__kayo_req_solve th fuel env more flat)) else (do let __k_scrut_9 ← (do let __k_fl_6 ← (pure cs); let __k_fi_7 ← (pure Option.none); __k_fl_6.foldlM (fun acc c => (let __k_scrut_8 := (acc, c); (match __k_scrut_8 with | (Option.none, (KorePattern.Or _ xs)) => (pure (Option.some (c, xs))) | _ => (pure acc)))) __k_fi_7); (match __k_scrut_9 with | (Option.some (c, xs)) => (do let __k_lv_13 ← (do let __k_fl_10 ← (pure cs); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_3 => (let x := __fold_el_3; (pure (if (x != c) then Option.some __fold_el_3 else Option.none))))); (let others := __k_lv_13; (do let __k_fl_14 ← (pure xs); let __k_fi_15 ← (pure (Truth.Fails, fuel)); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_16 ← (pure __fold_acc); (let __k_p1_22 := (__k_lv_16).1; let __k_p2_23 := (__k_lv_16).2; (let acc := __k_p1_22; (let fl := __k_p2_23; (let x := __fold_elem; (match acc with | (Truth.Holds ) => (pure (acc, fl)) | _ => (do let __k_scrut_20 ← (do let __k_arg_19 ← (do let __k_a_18 ← (KayoBody.lift (__kayo_fn_flatten_and x)); pure (__k_a_18 ++ others)); (__kayo_req_solve th fl env keys __k_arg_19)); (match __k_scrut_20 with | ((Truth.Fails ), rest) => (pure (acc, rest)) | ((Truth.Holds ), rest) => (pure (Truth.Holds, rest)) | ((Truth.Undecided e), rest) => (do let __k_t1_21 ← (match acc with | (Truth.Undecided _) => (pure acc) | _ => (pure (Truth.Undecided e))); pure (__k_t1_21, rest))))))))))) __k_fi_15))) | Option.none => ((__kayo_req_solve_witness th fuel env keys cs)))))))))
def __kayo_body_solve_witness (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Truth × Int) :=
  (do let __k_scrut_2 ← (do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => (KayoBody.lift (__kayo_fn_first_open env keys c)))) __k_fi_1); (match __k_scrut_2 with | Option.none => (pure ((Truth.Undecided (__kayo_fn_unsupported "condition")), fuel)) | (Option.some (KoreElemVar.ElemVar n s)) => (let every := (__kayo_fn_sort_hooked th s "BOOL.Bool"); (do let __k_lv_4 ← (if every then (pure Truth.Fails) else (pure (Truth.Undecided (__kayo_fn_unsupported "condition")))); (let start := __k_lv_4; (do let __k_fl_5 ← (KayoBody.lift (__kayo_fn_witnesses th s (2 : Int))); let __k_fi_6 ← (pure (start, fuel)); __k_fl_5.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_7 ← (pure __fold_acc); (let __k_p1_13 := (__k_lv_7).1; let __k_p2_14 := (__k_lv_7).2; (let acc := __k_p1_13; (let fl := __k_p2_14; (let v := __fold_elem; (match acc with | (Truth.Holds ) => (pure (acc, fl)) | _ => (do let __k_scrut_12 ← (do let __k_arg_11 ← (do let __k_sf_10 ← (do let __k_k_9 ← (KayoBody.lift (__kayo_fn_var_key n s)); pure (KayoMap.insert (env).terms __k_k_9 v)); pure ({ env with terms := __k_sf_10 } : Env)); (__kayo_req_solve th fl __k_arg_11 keys cs)); (match __k_scrut_12 with | ((Truth.Holds ), rest) => (pure (Truth.Holds, rest)) | ((Truth.Fails ), rest) => (pure (acc, rest)) | ((Truth.Undecided e), rest) => (pure ((Truth.Undecided e), rest))))))))))) __k_fi_6))))))
def __kayo_body_told_by_assumption (th : Theory) (env : Env) (c : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Option Bool) :=
  (if ((th).assumed == ([] : List KorePattern)) then (pure Option.none) else (do let __k_scrut_0 ← ((__kayo_req_premise_atom (__kayo_fn_assuming th ([] : List KorePattern)) env c)); (match __k_scrut_0 with | (Option.some q) => (KayoBody.lift (__kayo_fn_assumed_truth th q)) | Option.none => (pure Option.none))))
def __kayo_body_tried_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Fire × Int) :=
  (match e with | (Eqn.Eqn p lhs conds rhs posts) => (do let __k_if_0 ← (if (th).jw_on then (KayoBody.lift (__kayo_fn_meets_standing th lhs app)) else pure false); if __k_if_0 then (pure ((Fire.Halt (__kayo_fn_unsupported "standing-match")), fuel)) else (do let __k_if_1 ← (KayoBody.lift (__kayo_fn_held_unread th lhs app)); if __k_if_1 then (pure ((Fire.Halt (__kayo_fn_unsupported "held-dv")), fuel)) else (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (conds == ([] : List KorePattern)) then (pure (posts == ([] : List KorePattern))) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_spans lhs)) else pure false); if __k_sc_3 then (pure (KayoSet.contains (th).funcs (__kayo_fn_app_head app))) else pure false); if __k_if_4 then (do let __k_t1_5 ← (KayoBody.lift (__kayo_fn_span_fire th app p lhs rhs)); pure (__k_t1_5, fuel)) else (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_match_call th (__kayo_fn_empty_env ) lhs app)); (match __k_scrut_6 with | (Matches.Unsure ) => (pure ((Fire.Halt (__kayo_fn_unsupported (__kayo_fn_unsure_ticket th))), fuel)) | (Matches.Maybe ) => (do let __k_t1_8 ← (do let __k_ca_7 ← (KayoBody.lift (__kayo_fn_undecided_match th app)); pure (Fire.Halt __k_ca_7)); pure (__k_t1_8, fuel)) | (Matches.Envs []) => (do let __k_if_9 ← (if (KayoSet.contains (th).funcs (__kayo_fn_app_head app)) then (KayoBody.lift (__kayo_fn_equated_gap th lhs app)) else pure false); if __k_if_9 then (pure ((Fire.Halt (__kayo_fn_unsupported "equated-constructor")), fuel)) else (pure (Fire.Skip, fuel))) | (Matches.Envs [env]) => (do let __k_if_10 ← (if (env).doubt then pure true else (pure ((env).loose != ([] : List String)))); if __k_if_10 then ((__kayo_req_doubted_eqn th fuel app e [env])) else (do let __k_if_11 ← (KayoBody.lift (__kayo_fn_drops_residual th env rhs)); if __k_if_11 then (pure ((Fire.Halt (__kayo_fn_unsupported "residual-dropped")), fuel)) else (do let __k_if_22 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (if (conds != ([] : List KorePattern)) then (pure (KayoSet.contains (th).equated (__kayo_fn_app_head app))) else pure false); if __k_sc_12 then (pure (!(KayoSet.contains (th).funcs (__kayo_fn_app_head app)))) else pure false); if __k_sc_13 then (do let __k_fl_14 ← (pure ((env).terms).entries); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_17 ← (pure __fold_elem); (let __k_p1_20 := (__k_lv_17).1; let __k_p2_21 := (__k_lv_17).2; (let v := __k_p2_21; (do let __k_sc_19 ← (if acc then pure true else (do let __k_nb_18 ← (KayoBody.lift (__kayo_fn_denotes_one th v)); pure (!__k_nb_18))); if __k_sc_19 then pure true else (pure (__kayo_fn_total_alone th v)))))))) __k_fi_15) else pure false); if __k_if_22 then (pure ((Fire.Halt (__kayo_fn_unsupported "equated-constructor")), fuel)) else (do let __k_if_24 ← (do let __k_sc_23 ← (if (th).equated_on then (pure (!(KayoSet.contains (th).funcs (__kayo_fn_app_head app)))) else pure false); if __k_sc_23 then (KayoBody.lift (__kayo_fn_dropped_undefined th env lhs rhs)) else pure false); if __k_if_24 then (pure ((Fire.Halt (__kayo_fn_unsupported "equated-constructor")), fuel)) else ((__kayo_req_eqn_at th fuel app p lhs env conds rhs posts)))))) | (Matches.Envs es) => (do let __k_if_28 ← (do let __k_fl_25 ← (pure es); let __k_fi_26 ← (pure false); __k_fl_25.foldlM (fun acc x => (do let __k_sc_27 ← (if acc then pure true else (pure (x).doubt)); if __k_sc_27 then pure true else (pure ((x).loose != ([] : List String))))) __k_fi_26); if __k_if_28 then ((__kayo_req_doubted_eqn th fuel app e es)) else (do let __k_fl_29 ← (pure es); let __k_fi_30 ← (pure ((Fire.Many ([] : List (Prio × ((Option KorePattern) × Bool)))), fuel)); __k_fl_29.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_31 ← (pure __fold_acc); (let __k_p1_34 := (__k_lv_31).1; let __k_p2_35 := (__k_lv_31).2; (let acc := __k_p1_34; (let fl := __k_p2_35; (let env := __fold_elem; (match acc with | (Fire.Many hs) => (do let __k_scrut_33 ← ((__kayo_req_eqn_at th fl app p lhs env conds rhs posts)); (match __k_scrut_33 with | ((Fire.Hit q s), rest) => (pure ((Fire.Many (hs ++ [(q, (s, false))])), rest)) | ((Fire.Skip ), rest) => (pure (acc, rest)) | (other, rest) => (pure (other, rest)))) | _ => (pure (acc, fl))))))))) __k_fi_30))))))))
def __kayo_body_try_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Fire × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_told_loose th app e)); (match __k_scrut_0 with | (Option.some f) => (pure (f, fuel)) | Option.none => (do let __k_scrut_1 ← ((__kayo_req_turned_eqn th fuel app e)); (match __k_scrut_1 with | ((Fire.Halt x), rest) => (do let __k_t1_4 ← (do let __k_ca_3 ← (do let __k_if_2 ← (if (KayoSet.contains (th).equated (__kayo_fn_app_head app)) then (pure (!(KayoSet.contains (th).funcs (__kayo_fn_app_head app)))) else pure false); if __k_if_2 then (pure (__kayo_fn_unsupported "equated-constructor")) else (pure x)); pure (Fire.Halt __k_ca_3)); pure (__k_t1_4, rest)) | other => (pure other)))))
def __kayo_body_turned_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Fire × Int) :=
  (do let __k_scrut_0 ← ((__kayo_req_tried_eqn th fuel app e)); (match __k_scrut_0 with | ((Fire.Halt x), rest) => (do let __k_scrut_9 ← (do let __k_arg_8 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_turned_inside th app)); kayoFilterMapGather (β := Fire) __k_fl_1 (fun __fold_el_1 => (let q := __fold_el_1; (do let __k_item_7 ← (do let __k_lv_4 ← ((__kayo_req_tried_eqn th fuel q e)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let f := __k_p1_5; (pure f)))); pure (Option.some __k_item_7))))); pure (__kayo_fn_first_hit __k_arg_8)); (match __k_scrut_9 with | (Option.some f) => (pure (f, rest)) | Option.none => (pure ((Fire.Halt x), rest)))) | got => (pure got)))
def __kayo_body_undecided_conds (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (List KorePattern) :=
  (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flat_conds cs)); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let c := __fold_el_1; (do let __k_keep_4 ← (do let __k_scrut_3 ← ((__kayo_req_holds th MAX_FUEL env c)); (match __k_scrut_3 with | ((Truth.Undecided _), _) => (pure true) | _ => (pure false))); pure (if __k_keep_4 then Option.some __fold_el_1 else Option.none)))))
def __kayo_body_valued_by_equation (th : Theory) (p : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ ss ps)) => (do let __k_fl_0 ← (pure ((th).eqns).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let g := __k_p1_9; (let es := __k_p2_10; (do let __k_sc_7 ← (if acc then pure true else (do let __k_fl_4 ← (pure es); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun b e => (if b then pure true else (match e with | (Eqn.Eqn _ l [] r []) => (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_strictly_inside p l)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_one_value th r)) else pure false) | _ => (pure false)))) __k_fi_5)); if __k_sc_7 then pure true else (if (KayoSet.contains (th).total g) then (do let __k_scrut_8 ← ((__kayo_req_norm th MAX_FUEL (KorePattern.App (KoreApp.App g ss ps)))); (match __k_scrut_8 with | ((Ev.Val v), _) => (pure (v == p)) | _ => (pure false))) else pure false)))))))) __k_fi_1) | _ => (pure false))
def __kayo_body_with_members (th : Theory) (env : Env) (cs : (List KorePattern)) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty Env :=
  (do let __k_scrut_2 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_flat_conds cs)); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc c => (match acc with | (Option.some _) => (pure acc) | Option.none => ((__kayo_req_one_member th env c)))) __k_fi_1); (match __k_scrut_2 with | Option.none => (pure env) | (Option.some (k, v)) => ((__kayo_req_with_members th ({ env with terms := (KayoMap.insert (env).terms k v) } : Env) cs))))
def __kayo_body_written_agrees (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) : KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty (Ev × Int) :=
  (if (!(KayoMap.contains (th).eqns f)) then (pure ((Ev.Val v), fuel)) else (do let __k_scrut_0 ← ((__kayo_req_apply_function ({ th with eqns := (KayoMap.remove (th).eqns f) } : Theory) (KayoMap.getOr (th).eqns f ([] : List Eqn)) fuel f app)); (match __k_scrut_0 with | ((Ev.Val w), fl) => (do let __k_if_3 ← (do let __k_sc_1 ← (if (__kayo_fn_is_bottom v) then (pure (__kayo_fn_is_bottom w)) else pure false); if __k_sc_1 then pure true else (if (!(__kayo_fn_is_bottom v)) then (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_same_value th v w)); pure (__k_cmp_2 == (Option.some true))) else pure false)); if __k_if_3 then (pure ((Ev.Val v), fl)) else (pure ((Ev.Stop (__kayo_fn_unsupported "hook-equated")), fl))) | ((Ev.Stop (KoreEnd.Unsupported t)), fl) => (do let __k_if_4 ← (if (t == UNDECIDED_MATCH) then pure true else (pure (t == (KayoConcat.kConcat "hook:" (KayoMap.getOr (th).hooks f "?"))))); if __k_if_4 then (pure ((Ev.Val v), fl)) else (pure ((Ev.Stop (__kayo_fn_unsupported "hook-equated")), fl))) | ((Ev.Stop (KoreEnd.Open [id])), fl) => (if (id == T13) then (pure ((Ev.Val v), fl)) else (pure ((Ev.Stop (__kayo_fn_unsupported "hook-equated")), fl))) | ((Ev.Stop _), fl) => (pure ((Ev.Stop (__kayo_fn_unsupported "hook-equated")), fl)))))
def kayo_apply_function_body : kayo_apply_functionIn → KayoBody kayo_apply_functionIn kayo_apply_functionOut Empty kayo_apply_functionOut
  | .call_apply_function th eqs fuel f app => do let v ← __kayo_body_apply_function th eqs fuel f app; pure (.ret_apply_function v)
  | .call_apply_written th eqs fuel f app => do let v ← __kayo_body_apply_written th eqs fuel f app; pure (.ret_apply_written v)
  | .call_compare th fuel env a b => do let v ← __kayo_body_compare th fuel env a b; pure (.ret_compare v)
  | .call_doubted_eqn th fuel app e es => do let v ← __kayo_body_doubted_eqn th fuel app e es; pure (.ret_doubted_eqn v)
  | .call_dropped_calls th fuel raw v => do let v ← __kayo_body_dropped_calls th fuel raw v; pure (.ret_dropped_calls v)
  | .call_drops_call th fuel raw v => do let v ← __kayo_body_drops_call th fuel raw v; pure (.ret_drops_call v)
  | .call_either_side th env x y => do let v ← __kayo_body_either_side th env x y; pure (.ret_either_side v)
  | .call_eqn_at th fuel app p lhs matched conds rhs posts => do let v ← __kayo_body_eqn_at th fuel app p lhs matched conds rhs posts; pure (.ret_eqn_at v)
  | .call_equality_atom th env a x y => do let v ← __kayo_body_equality_atom th env a x y; pure (.ret_equality_atom v)
  | .call_eval_app th fuel t f ss args read => do let v ← __kayo_body_eval_app th fuel t f ss args read; pure (.ret_eval_app v)
  | .call_existence_atom th env v body => do let v ← __kayo_body_existence_atom th env v body; pure (.ret_existence_atom v)
  | .call_gives_value th fuel p => do let v ← __kayo_body_gives_value th fuel p; pure (.ret_gives_value v)
  | .call_held_equated th fuel f app => do let v ← __kayo_body_held_equated th fuel f app; pure (.ret_held_equated v)
  | .call_held_loose th fuel xs => do let v ← __kayo_body_held_loose th fuel xs; pure (.ret_held_loose v)
  | .call_holds th fuel env c => do let v ← __kayo_body_holds th fuel env c; pure (.ret_holds v)
  | .call_holds_all th fuel env conds => do let v ← __kayo_body_holds_all th fuel env conds; pure (.ret_holds_all v)
  | .call_holds_any th fuel env xs => do let v ← __kayo_body_holds_any th fuel env xs; pure (.ret_holds_any v)
  | .call_holds_as_true th fuel env p => do let v ← __kayo_body_holds_as_true th fuel env p; pure (.ret_holds_as_true v)
  | .call_holds_plain th fuel env c => do let v ← __kayo_body_holds_plain th fuel env c; pure (.ret_holds_plain v)
  | .call_lazy_ite th fuel t f ss args => do let v ← __kayo_body_lazy_ite th fuel t f ss args; pure (.ret_lazy_ite v)
  | .call_may_be_empty th fuel env p => do let v ← __kayo_body_may_be_empty th fuel env p; pure (.ret_may_be_empty v)
  | .call_may_miss th p acc => do let v ← __kayo_body_may_miss th p acc; pure (.ret_may_miss v)
  | .call_member_side th env x t => do let v ← __kayo_body_member_side th env x t; pure (.ret_member_side v)
  | .call_missed_inside th p inside acc => do let v ← __kayo_body_missed_inside th p inside acc; pure (.ret_missed_inside v)
  | .call_norm th fuel t => do let v ← __kayo_body_norm th fuel t; pure (.ret_norm v)
  | .call_norm_list th fuel xs => do let v ← __kayo_body_norm_list th fuel xs; pure (.ret_norm_list v)
  | .call_normal_ground th env p => do let v ← __kayo_body_normal_ground th env p; pure (.ret_normal_ground v)
  | .call_one_member th env c => do let v ← __kayo_body_one_member th env c; pure (.ret_one_member v)
  | .call_premise_atom th env c => do let v ← __kayo_body_premise_atom th env c; pure (.ret_premise_atom v)
  | .call_premise_denied th env cs => do let v ← __kayo_body_premise_denied th env cs; pure (.ret_premise_denied v)
  | .call_premise_of th env cs => do let v ← __kayo_body_premise_of th env cs; pure (.ret_premise_of v)
  | .call_refuted th fuel env conds => do let v ← __kayo_body_refuted th fuel env conds; pure (.ret_refuted v)
  | .call_settled_beside th fuel eqs app e => do let v ← __kayo_body_settled_beside th fuel eqs app e; pure (.ret_settled_beside v)
  | .call_solve th fuel env keys cs => do let v ← __kayo_body_solve th fuel env keys cs; pure (.ret_solve v)
  | .call_solve_split th fuel env keys cs => do let v ← __kayo_body_solve_split th fuel env keys cs; pure (.ret_solve_split v)
  | .call_solve_witness th fuel env keys cs => do let v ← __kayo_body_solve_witness th fuel env keys cs; pure (.ret_solve_witness v)
  | .call_told_by_assumption th env c => do let v ← __kayo_body_told_by_assumption th env c; pure (.ret_told_by_assumption v)
  | .call_tried_eqn th fuel app e => do let v ← __kayo_body_tried_eqn th fuel app e; pure (.ret_tried_eqn v)
  | .call_try_eqn th fuel app e => do let v ← __kayo_body_try_eqn th fuel app e; pure (.ret_try_eqn v)
  | .call_turned_eqn th fuel app e => do let v ← __kayo_body_turned_eqn th fuel app e; pure (.ret_turned_eqn v)
  | .call_undecided_conds th env cs => do let v ← __kayo_body_undecided_conds th env cs; pure (.ret_undecided_conds v)
  | .call_valued_by_equation th p => do let v ← __kayo_body_valued_by_equation th p; pure (.ret_valued_by_equation v)
  | .call_with_members th env cs => do let v ← __kayo_body_with_members th env cs; pure (.ret_with_members v)
  | .call_written_agrees th fuel f app v => do let v ← __kayo_body_written_agrees th fuel f app v; pure (.ret_written_agrees v)
def kayo_apply_function_step (r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (s : kayo_apply_functionIn) := (kayo_apply_function_body s).run r
theorem kayo_apply_function_fuel_mono : FuelMono (runFuel kayo_apply_function_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_apply_function_body)
theorem kayo_apply_function_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    kayo_apply_function_step __r (.call_apply_function th eqs fuel f app) =
      KayoProg.run (do let v ← __kayo_body_apply_function th eqs fuel f app; pure (.ret_apply_function v)) __r := rfl
abbrev kayo_apply_writtenIn := kayo_apply_functionIn
abbrev kayo_apply_writtenOut := kayo_apply_functionOut
abbrev kayo_apply_written_step := kayo_apply_function_step
theorem kayo_apply_written_fuel_mono : FuelMono (runFuel kayo_apply_written_step) := kayo_apply_function_fuel_mono
theorem kayo_apply_written_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) :
    kayo_apply_written_step __r (.call_apply_written th eqs fuel f app) =
      KayoProg.run (do let v ← __kayo_body_apply_written th eqs fuel f app; pure (.ret_apply_written v)) __r := rfl
abbrev kayo_compareIn := kayo_apply_functionIn
abbrev kayo_compareOut := kayo_apply_functionOut
abbrev kayo_compare_step := kayo_apply_function_step
theorem kayo_compare_fuel_mono : FuelMono (runFuel kayo_compare_step) := kayo_apply_function_fuel_mono
theorem kayo_compare_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) :
    kayo_compare_step __r (.call_compare th fuel env a b) =
      KayoProg.run (do let v ← __kayo_body_compare th fuel env a b; pure (.ret_compare v)) __r := rfl
abbrev kayo_doubted_eqnIn := kayo_apply_functionIn
abbrev kayo_doubted_eqnOut := kayo_apply_functionOut
abbrev kayo_doubted_eqn_step := kayo_apply_function_step
theorem kayo_doubted_eqn_fuel_mono : FuelMono (runFuel kayo_doubted_eqn_step) := kayo_apply_function_fuel_mono
theorem kayo_doubted_eqn_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) :
    kayo_doubted_eqn_step __r (.call_doubted_eqn th fuel app e es) =
      KayoProg.run (do let v ← __kayo_body_doubted_eqn th fuel app e es; pure (.ret_doubted_eqn v)) __r := rfl
abbrev kayo_dropped_callsIn := kayo_apply_functionIn
abbrev kayo_dropped_callsOut := kayo_apply_functionOut
abbrev kayo_dropped_calls_step := kayo_apply_function_step
theorem kayo_dropped_calls_fuel_mono : FuelMono (runFuel kayo_dropped_calls_step) := kayo_apply_function_fuel_mono
theorem kayo_dropped_calls_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    kayo_dropped_calls_step __r (.call_dropped_calls th fuel raw v) =
      KayoProg.run (do let v ← __kayo_body_dropped_calls th fuel raw v; pure (.ret_dropped_calls v)) __r := rfl
abbrev kayo_drops_callIn := kayo_apply_functionIn
abbrev kayo_drops_callOut := kayo_apply_functionOut
abbrev kayo_drops_call_step := kayo_apply_function_step
theorem kayo_drops_call_fuel_mono : FuelMono (runFuel kayo_drops_call_step) := kayo_apply_function_fuel_mono
theorem kayo_drops_call_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) :
    kayo_drops_call_step __r (.call_drops_call th fuel raw v) =
      KayoProg.run (do let v ← __kayo_body_drops_call th fuel raw v; pure (.ret_drops_call v)) __r := rfl
abbrev kayo_either_sideIn := kayo_apply_functionIn
abbrev kayo_either_sideOut := kayo_apply_functionOut
abbrev kayo_either_side_step := kayo_apply_function_step
theorem kayo_either_side_fuel_mono : FuelMono (runFuel kayo_either_side_step) := kayo_apply_function_fuel_mono
theorem kayo_either_side_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) :
    kayo_either_side_step __r (.call_either_side th env x y) =
      KayoProg.run (do let v ← __kayo_body_either_side th env x y; pure (.ret_either_side v)) __r := rfl
abbrev kayo_eqn_atIn := kayo_apply_functionIn
abbrev kayo_eqn_atOut := kayo_apply_functionOut
abbrev kayo_eqn_at_step := kayo_apply_function_step
theorem kayo_eqn_at_fuel_mono : FuelMono (runFuel kayo_eqn_at_step) := kayo_apply_function_fuel_mono
theorem kayo_eqn_at_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) :
    kayo_eqn_at_step __r (.call_eqn_at th fuel app p lhs matched conds rhs posts) =
      KayoProg.run (do let v ← __kayo_body_eqn_at th fuel app p lhs matched conds rhs posts; pure (.ret_eqn_at v)) __r := rfl
abbrev kayo_equality_atomIn := kayo_apply_functionIn
abbrev kayo_equality_atomOut := kayo_apply_functionOut
abbrev kayo_equality_atom_step := kayo_apply_function_step
theorem kayo_equality_atom_fuel_mono : FuelMono (runFuel kayo_equality_atom_step) := kayo_apply_function_fuel_mono
theorem kayo_equality_atom_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) :
    kayo_equality_atom_step __r (.call_equality_atom th env a x y) =
      KayoProg.run (do let v ← __kayo_body_equality_atom th env a x y; pure (.ret_equality_atom v)) __r := rfl
abbrev kayo_eval_appIn := kayo_apply_functionIn
abbrev kayo_eval_appOut := kayo_apply_functionOut
abbrev kayo_eval_app_step := kayo_apply_function_step
theorem kayo_eval_app_fuel_mono : FuelMono (runFuel kayo_eval_app_step) := kayo_apply_function_fuel_mono
theorem kayo_eval_app_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) :
    kayo_eval_app_step __r (.call_eval_app th fuel t f ss args read) =
      KayoProg.run (do let v ← __kayo_body_eval_app th fuel t f ss args read; pure (.ret_eval_app v)) __r := rfl
abbrev kayo_existence_atomIn := kayo_apply_functionIn
abbrev kayo_existence_atomOut := kayo_apply_functionOut
abbrev kayo_existence_atom_step := kayo_apply_function_step
theorem kayo_existence_atom_fuel_mono : FuelMono (runFuel kayo_existence_atom_step) := kayo_apply_function_fuel_mono
theorem kayo_existence_atom_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) :
    kayo_existence_atom_step __r (.call_existence_atom th env v body) =
      KayoProg.run (do let v ← __kayo_body_existence_atom th env v body; pure (.ret_existence_atom v)) __r := rfl
abbrev kayo_gives_valueIn := kayo_apply_functionIn
abbrev kayo_gives_valueOut := kayo_apply_functionOut
abbrev kayo_gives_value_step := kayo_apply_function_step
theorem kayo_gives_value_fuel_mono : FuelMono (runFuel kayo_gives_value_step) := kayo_apply_function_fuel_mono
theorem kayo_gives_value_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (p : KorePattern) :
    kayo_gives_value_step __r (.call_gives_value th fuel p) =
      KayoProg.run (do let v ← __kayo_body_gives_value th fuel p; pure (.ret_gives_value v)) __r := rfl
abbrev kayo_held_equatedIn := kayo_apply_functionIn
abbrev kayo_held_equatedOut := kayo_apply_functionOut
abbrev kayo_held_equated_step := kayo_apply_function_step
theorem kayo_held_equated_fuel_mono : FuelMono (runFuel kayo_held_equated_step) := kayo_apply_function_fuel_mono
theorem kayo_held_equated_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) :
    kayo_held_equated_step __r (.call_held_equated th fuel f app) =
      KayoProg.run (do let v ← __kayo_body_held_equated th fuel f app; pure (.ret_held_equated v)) __r := rfl
abbrev kayo_held_looseIn := kayo_apply_functionIn
abbrev kayo_held_looseOut := kayo_apply_functionOut
abbrev kayo_held_loose_step := kayo_apply_function_step
theorem kayo_held_loose_fuel_mono : FuelMono (runFuel kayo_held_loose_step) := kayo_apply_function_fuel_mono
theorem kayo_held_loose_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    kayo_held_loose_step __r (.call_held_loose th fuel xs) =
      KayoProg.run (do let v ← __kayo_body_held_loose th fuel xs; pure (.ret_held_loose v)) __r := rfl
abbrev kayo_holdsIn := kayo_apply_functionIn
abbrev kayo_holdsOut := kayo_apply_functionOut
abbrev kayo_holds_step := kayo_apply_function_step
theorem kayo_holds_fuel_mono : FuelMono (runFuel kayo_holds_step) := kayo_apply_function_fuel_mono
theorem kayo_holds_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    kayo_holds_step __r (.call_holds th fuel env c) =
      KayoProg.run (do let v ← __kayo_body_holds th fuel env c; pure (.ret_holds v)) __r := rfl
abbrev kayo_holds_allIn := kayo_apply_functionIn
abbrev kayo_holds_allOut := kayo_apply_functionOut
abbrev kayo_holds_all_step := kayo_apply_function_step
theorem kayo_holds_all_fuel_mono : FuelMono (runFuel kayo_holds_all_step) := kayo_apply_function_fuel_mono
theorem kayo_holds_all_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    kayo_holds_all_step __r (.call_holds_all th fuel env conds) =
      KayoProg.run (do let v ← __kayo_body_holds_all th fuel env conds; pure (.ret_holds_all v)) __r := rfl
abbrev kayo_holds_anyIn := kayo_apply_functionIn
abbrev kayo_holds_anyOut := kayo_apply_functionOut
abbrev kayo_holds_any_step := kayo_apply_function_step
theorem kayo_holds_any_fuel_mono : FuelMono (runFuel kayo_holds_any_step) := kayo_apply_function_fuel_mono
theorem kayo_holds_any_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) :
    kayo_holds_any_step __r (.call_holds_any th fuel env xs) =
      KayoProg.run (do let v ← __kayo_body_holds_any th fuel env xs; pure (.ret_holds_any v)) __r := rfl
abbrev kayo_holds_as_trueIn := kayo_apply_functionIn
abbrev kayo_holds_as_trueOut := kayo_apply_functionOut
abbrev kayo_holds_as_true_step := kayo_apply_function_step
theorem kayo_holds_as_true_fuel_mono : FuelMono (runFuel kayo_holds_as_true_step) := kayo_apply_function_fuel_mono
theorem kayo_holds_as_true_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    kayo_holds_as_true_step __r (.call_holds_as_true th fuel env p) =
      KayoProg.run (do let v ← __kayo_body_holds_as_true th fuel env p; pure (.ret_holds_as_true v)) __r := rfl
abbrev kayo_holds_plainIn := kayo_apply_functionIn
abbrev kayo_holds_plainOut := kayo_apply_functionOut
abbrev kayo_holds_plain_step := kayo_apply_function_step
theorem kayo_holds_plain_fuel_mono : FuelMono (runFuel kayo_holds_plain_step) := kayo_apply_function_fuel_mono
theorem kayo_holds_plain_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) :
    kayo_holds_plain_step __r (.call_holds_plain th fuel env c) =
      KayoProg.run (do let v ← __kayo_body_holds_plain th fuel env c; pure (.ret_holds_plain v)) __r := rfl
abbrev kayo_lazy_iteIn := kayo_apply_functionIn
abbrev kayo_lazy_iteOut := kayo_apply_functionOut
abbrev kayo_lazy_ite_step := kayo_apply_function_step
theorem kayo_lazy_ite_fuel_mono : FuelMono (runFuel kayo_lazy_ite_step) := kayo_apply_function_fuel_mono
theorem kayo_lazy_ite_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) :
    kayo_lazy_ite_step __r (.call_lazy_ite th fuel t f ss args) =
      KayoProg.run (do let v ← __kayo_body_lazy_ite th fuel t f ss args; pure (.ret_lazy_ite v)) __r := rfl
abbrev kayo_may_be_emptyIn := kayo_apply_functionIn
abbrev kayo_may_be_emptyOut := kayo_apply_functionOut
abbrev kayo_may_be_empty_step := kayo_apply_function_step
theorem kayo_may_be_empty_fuel_mono : FuelMono (runFuel kayo_may_be_empty_step) := kayo_apply_function_fuel_mono
theorem kayo_may_be_empty_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) :
    kayo_may_be_empty_step __r (.call_may_be_empty th fuel env p) =
      KayoProg.run (do let v ← __kayo_body_may_be_empty th fuel env p; pure (.ret_may_be_empty v)) __r := rfl
abbrev kayo_may_missIn := kayo_apply_functionIn
abbrev kayo_may_missOut := kayo_apply_functionOut
abbrev kayo_may_miss_step := kayo_apply_function_step
theorem kayo_may_miss_fuel_mono : FuelMono (runFuel kayo_may_miss_step) := kayo_apply_function_fuel_mono
theorem kayo_may_miss_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) :
    kayo_may_miss_step __r (.call_may_miss th p acc) =
      KayoProg.run (do let v ← __kayo_body_may_miss th p acc; pure (.ret_may_miss v)) __r := rfl
abbrev kayo_member_sideIn := kayo_apply_functionIn
abbrev kayo_member_sideOut := kayo_apply_functionOut
abbrev kayo_member_side_step := kayo_apply_function_step
theorem kayo_member_side_fuel_mono : FuelMono (runFuel kayo_member_side_step) := kayo_apply_function_fuel_mono
theorem kayo_member_side_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) :
    kayo_member_side_step __r (.call_member_side th env x t) =
      KayoProg.run (do let v ← __kayo_body_member_side th env x t; pure (.ret_member_side v)) __r := rfl
abbrev kayo_missed_insideIn := kayo_apply_functionIn
abbrev kayo_missed_insideOut := kayo_apply_functionOut
abbrev kayo_missed_inside_step := kayo_apply_function_step
theorem kayo_missed_inside_fuel_mono : FuelMono (runFuel kayo_missed_inside_step) := kayo_apply_function_fuel_mono
theorem kayo_missed_inside_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) :
    kayo_missed_inside_step __r (.call_missed_inside th p inside acc) =
      KayoProg.run (do let v ← __kayo_body_missed_inside th p inside acc; pure (.ret_missed_inside v)) __r := rfl
abbrev kayo_normIn := kayo_apply_functionIn
abbrev kayo_normOut := kayo_apply_functionOut
abbrev kayo_norm_step := kayo_apply_function_step
theorem kayo_norm_fuel_mono : FuelMono (runFuel kayo_norm_step) := kayo_apply_function_fuel_mono
theorem kayo_norm_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (t : KorePattern) :
    kayo_norm_step __r (.call_norm th fuel t) =
      KayoProg.run (do let v ← __kayo_body_norm th fuel t; pure (.ret_norm v)) __r := rfl
abbrev kayo_norm_listIn := kayo_apply_functionIn
abbrev kayo_norm_listOut := kayo_apply_functionOut
abbrev kayo_norm_list_step := kayo_apply_function_step
theorem kayo_norm_list_fuel_mono : FuelMono (runFuel kayo_norm_list_step) := kayo_apply_function_fuel_mono
theorem kayo_norm_list_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (xs : (List KorePattern)) :
    kayo_norm_list_step __r (.call_norm_list th fuel xs) =
      KayoProg.run (do let v ← __kayo_body_norm_list th fuel xs; pure (.ret_norm_list v)) __r := rfl
abbrev kayo_normal_groundIn := kayo_apply_functionIn
abbrev kayo_normal_groundOut := kayo_apply_functionOut
abbrev kayo_normal_ground_step := kayo_apply_function_step
theorem kayo_normal_ground_fuel_mono : FuelMono (runFuel kayo_normal_ground_step) := kayo_apply_function_fuel_mono
theorem kayo_normal_ground_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (p : KorePattern) :
    kayo_normal_ground_step __r (.call_normal_ground th env p) =
      KayoProg.run (do let v ← __kayo_body_normal_ground th env p; pure (.ret_normal_ground v)) __r := rfl
abbrev kayo_one_memberIn := kayo_apply_functionIn
abbrev kayo_one_memberOut := kayo_apply_functionOut
abbrev kayo_one_member_step := kayo_apply_function_step
theorem kayo_one_member_fuel_mono : FuelMono (runFuel kayo_one_member_step) := kayo_apply_function_fuel_mono
theorem kayo_one_member_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (c : KorePattern) :
    kayo_one_member_step __r (.call_one_member th env c) =
      KayoProg.run (do let v ← __kayo_body_one_member th env c; pure (.ret_one_member v)) __r := rfl
abbrev kayo_premise_atomIn := kayo_apply_functionIn
abbrev kayo_premise_atomOut := kayo_apply_functionOut
abbrev kayo_premise_atom_step := kayo_apply_function_step
theorem kayo_premise_atom_fuel_mono : FuelMono (runFuel kayo_premise_atom_step) := kayo_apply_function_fuel_mono
theorem kayo_premise_atom_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (c : KorePattern) :
    kayo_premise_atom_step __r (.call_premise_atom th env c) =
      KayoProg.run (do let v ← __kayo_body_premise_atom th env c; pure (.ret_premise_atom v)) __r := rfl
abbrev kayo_premise_deniedIn := kayo_apply_functionIn
abbrev kayo_premise_deniedOut := kayo_apply_functionOut
abbrev kayo_premise_denied_step := kayo_apply_function_step
theorem kayo_premise_denied_fuel_mono : FuelMono (runFuel kayo_premise_denied_step) := kayo_apply_function_fuel_mono
theorem kayo_premise_denied_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    kayo_premise_denied_step __r (.call_premise_denied th env cs) =
      KayoProg.run (do let v ← __kayo_body_premise_denied th env cs; pure (.ret_premise_denied v)) __r := rfl
abbrev kayo_premise_ofIn := kayo_apply_functionIn
abbrev kayo_premise_ofOut := kayo_apply_functionOut
abbrev kayo_premise_of_step := kayo_apply_function_step
theorem kayo_premise_of_fuel_mono : FuelMono (runFuel kayo_premise_of_step) := kayo_apply_function_fuel_mono
theorem kayo_premise_of_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    kayo_premise_of_step __r (.call_premise_of th env cs) =
      KayoProg.run (do let v ← __kayo_body_premise_of th env cs; pure (.ret_premise_of v)) __r := rfl
abbrev kayo_refutedIn := kayo_apply_functionIn
abbrev kayo_refutedOut := kayo_apply_functionOut
abbrev kayo_refuted_step := kayo_apply_function_step
theorem kayo_refuted_fuel_mono : FuelMono (runFuel kayo_refuted_step) := kayo_apply_function_fuel_mono
theorem kayo_refuted_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) :
    kayo_refuted_step __r (.call_refuted th fuel env conds) =
      KayoProg.run (do let v ← __kayo_body_refuted th fuel env conds; pure (.ret_refuted v)) __r := rfl
abbrev kayo_settled_besideIn := kayo_apply_functionIn
abbrev kayo_settled_besideOut := kayo_apply_functionOut
abbrev kayo_settled_beside_step := kayo_apply_function_step
theorem kayo_settled_beside_fuel_mono : FuelMono (runFuel kayo_settled_beside_step) := kayo_apply_function_fuel_mono
theorem kayo_settled_beside_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) :
    kayo_settled_beside_step __r (.call_settled_beside th fuel eqs app e) =
      KayoProg.run (do let v ← __kayo_body_settled_beside th fuel eqs app e; pure (.ret_settled_beside v)) __r := rfl
abbrev kayo_solveIn := kayo_apply_functionIn
abbrev kayo_solveOut := kayo_apply_functionOut
abbrev kayo_solve_step := kayo_apply_function_step
theorem kayo_solve_fuel_mono : FuelMono (runFuel kayo_solve_step) := kayo_apply_function_fuel_mono
theorem kayo_solve_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    kayo_solve_step __r (.call_solve th fuel env keys cs) =
      KayoProg.run (do let v ← __kayo_body_solve th fuel env keys cs; pure (.ret_solve v)) __r := rfl
abbrev kayo_solve_splitIn := kayo_apply_functionIn
abbrev kayo_solve_splitOut := kayo_apply_functionOut
abbrev kayo_solve_split_step := kayo_apply_function_step
theorem kayo_solve_split_fuel_mono : FuelMono (runFuel kayo_solve_split_step) := kayo_apply_function_fuel_mono
theorem kayo_solve_split_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    kayo_solve_split_step __r (.call_solve_split th fuel env keys cs) =
      KayoProg.run (do let v ← __kayo_body_solve_split th fuel env keys cs; pure (.ret_solve_split v)) __r := rfl
abbrev kayo_solve_witnessIn := kayo_apply_functionIn
abbrev kayo_solve_witnessOut := kayo_apply_functionOut
abbrev kayo_solve_witness_step := kayo_apply_function_step
theorem kayo_solve_witness_fuel_mono : FuelMono (runFuel kayo_solve_witness_step) := kayo_apply_function_fuel_mono
theorem kayo_solve_witness_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) :
    kayo_solve_witness_step __r (.call_solve_witness th fuel env keys cs) =
      KayoProg.run (do let v ← __kayo_body_solve_witness th fuel env keys cs; pure (.ret_solve_witness v)) __r := rfl
abbrev kayo_told_by_assumptionIn := kayo_apply_functionIn
abbrev kayo_told_by_assumptionOut := kayo_apply_functionOut
abbrev kayo_told_by_assumption_step := kayo_apply_function_step
theorem kayo_told_by_assumption_fuel_mono : FuelMono (runFuel kayo_told_by_assumption_step) := kayo_apply_function_fuel_mono
theorem kayo_told_by_assumption_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (c : KorePattern) :
    kayo_told_by_assumption_step __r (.call_told_by_assumption th env c) =
      KayoProg.run (do let v ← __kayo_body_told_by_assumption th env c; pure (.ret_told_by_assumption v)) __r := rfl
abbrev kayo_tried_eqnIn := kayo_apply_functionIn
abbrev kayo_tried_eqnOut := kayo_apply_functionOut
abbrev kayo_tried_eqn_step := kayo_apply_function_step
theorem kayo_tried_eqn_fuel_mono : FuelMono (runFuel kayo_tried_eqn_step) := kayo_apply_function_fuel_mono
theorem kayo_tried_eqn_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    kayo_tried_eqn_step __r (.call_tried_eqn th fuel app e) =
      KayoProg.run (do let v ← __kayo_body_tried_eqn th fuel app e; pure (.ret_tried_eqn v)) __r := rfl
abbrev kayo_try_eqnIn := kayo_apply_functionIn
abbrev kayo_try_eqnOut := kayo_apply_functionOut
abbrev kayo_try_eqn_step := kayo_apply_function_step
theorem kayo_try_eqn_fuel_mono : FuelMono (runFuel kayo_try_eqn_step) := kayo_apply_function_fuel_mono
theorem kayo_try_eqn_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    kayo_try_eqn_step __r (.call_try_eqn th fuel app e) =
      KayoProg.run (do let v ← __kayo_body_try_eqn th fuel app e; pure (.ret_try_eqn v)) __r := rfl
abbrev kayo_turned_eqnIn := kayo_apply_functionIn
abbrev kayo_turned_eqnOut := kayo_apply_functionOut
abbrev kayo_turned_eqn_step := kayo_apply_function_step
theorem kayo_turned_eqn_fuel_mono : FuelMono (runFuel kayo_turned_eqn_step) := kayo_apply_function_fuel_mono
theorem kayo_turned_eqn_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) :
    kayo_turned_eqn_step __r (.call_turned_eqn th fuel app e) =
      KayoProg.run (do let v ← __kayo_body_turned_eqn th fuel app e; pure (.ret_turned_eqn v)) __r := rfl
abbrev kayo_undecided_condsIn := kayo_apply_functionIn
abbrev kayo_undecided_condsOut := kayo_apply_functionOut
abbrev kayo_undecided_conds_step := kayo_apply_function_step
theorem kayo_undecided_conds_fuel_mono : FuelMono (runFuel kayo_undecided_conds_step) := kayo_apply_function_fuel_mono
theorem kayo_undecided_conds_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    kayo_undecided_conds_step __r (.call_undecided_conds th env cs) =
      KayoProg.run (do let v ← __kayo_body_undecided_conds th env cs; pure (.ret_undecided_conds v)) __r := rfl
abbrev kayo_valued_by_equationIn := kayo_apply_functionIn
abbrev kayo_valued_by_equationOut := kayo_apply_functionOut
abbrev kayo_valued_by_equation_step := kayo_apply_function_step
theorem kayo_valued_by_equation_fuel_mono : FuelMono (runFuel kayo_valued_by_equation_step) := kayo_apply_function_fuel_mono
theorem kayo_valued_by_equation_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (p : KorePattern) :
    kayo_valued_by_equation_step __r (.call_valued_by_equation th p) =
      KayoProg.run (do let v ← __kayo_body_valued_by_equation th p; pure (.ret_valued_by_equation v)) __r := rfl
abbrev kayo_with_membersIn := kayo_apply_functionIn
abbrev kayo_with_membersOut := kayo_apply_functionOut
abbrev kayo_with_members_step := kayo_apply_function_step
theorem kayo_with_members_fuel_mono : FuelMono (runFuel kayo_with_members_step) := kayo_apply_function_fuel_mono
theorem kayo_with_members_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (env : Env) (cs : (List KorePattern)) :
    kayo_with_members_step __r (.call_with_members th env cs) =
      KayoProg.run (do let v ← __kayo_body_with_members th env cs; pure (.ret_with_members v)) __r := rfl
abbrev kayo_written_agreesIn := kayo_apply_functionIn
abbrev kayo_written_agreesOut := kayo_apply_functionOut
abbrev kayo_written_agrees_step := kayo_apply_function_step
theorem kayo_written_agrees_fuel_mono : FuelMono (runFuel kayo_written_agrees_step) := kayo_apply_function_fuel_mono
theorem kayo_written_agrees_step_eq (__r : kayo_apply_functionIn → Outcome kayo_apply_functionOut) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) :
    kayo_written_agrees_step __r (.call_written_agrees th fuel f app v) =
      KayoProg.run (do let v ← __kayo_body_written_agrees th fuel f app v; pure (.ret_written_agrees v)) __r := rfl
def __kayo_fn_apply_function_fuel (fuel' : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_apply_function th eqs fuel f app) with
  | .ret_apply_function v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_apply_function := @__kayo_fn_apply_function_fuel
def __kayo_fn_apply_function (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := __kayo_fn_apply_function_fuel defaultFuel th eqs fuel f app
def __kayo_fn_apply_written_fuel (fuel' : Nat) (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_apply_written th eqs fuel f app) with
  | .ret_apply_written v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_apply_written := @__kayo_fn_apply_written_fuel
def __kayo_fn_apply_written (th : Theory) (eqs : (List Eqn)) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := __kayo_fn_apply_written_fuel defaultFuel th eqs fuel f app
def __kayo_fn_compare_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_compare th fuel env a b) with
  | .ret_compare v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_compare := @__kayo_fn_compare_fuel
def __kayo_fn_compare (th : Theory) (fuel : Int) (env : Env) (a : KorePattern) (b : KorePattern) : Outcome (Truth × Int) := __kayo_fn_compare_fuel defaultFuel th fuel env a b
def __kayo_fn_doubted_eqn_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) : Outcome (Fire × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_doubted_eqn th fuel app e es) with
  | .ret_doubted_eqn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_doubted_eqn := @__kayo_fn_doubted_eqn_fuel
def __kayo_fn_doubted_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) (es : (List Env)) : Outcome (Fire × Int) := __kayo_fn_doubted_eqn_fuel defaultFuel th fuel app e es
def __kayo_fn_dropped_calls_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : Outcome (Evs × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_dropped_calls th fuel raw v) with
  | .ret_dropped_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_dropped_calls := @__kayo_fn_dropped_calls_fuel
def __kayo_fn_dropped_calls (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : Outcome (Evs × Int) := __kayo_fn_dropped_calls_fuel defaultFuel th fuel raw v
def __kayo_fn_drops_call_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apply_function_step fuel' (.call_drops_call th fuel raw v) with
  | .ret_drops_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_drops_call := @__kayo_fn_drops_call_fuel
def __kayo_fn_drops_call (th : Theory) (fuel : Int) (raw : KorePattern) (v : KorePattern) : Outcome Bool := __kayo_fn_drops_call_fuel defaultFuel th fuel raw v
def __kayo_fn_either_side_fuel (fuel : Nat) (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) : Outcome (Option (String × KorePattern)) := do
  match ← runFuel kayo_apply_function_step fuel (.call_either_side th env x y) with
  | .ret_either_side v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_either_side := @__kayo_fn_either_side_fuel
def __kayo_fn_either_side (th : Theory) (env : Env) (x : KorePattern) (y : KorePattern) : Outcome (Option (String × KorePattern)) := __kayo_fn_either_side_fuel defaultFuel th env x y
def __kayo_fn_eqn_at_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) : Outcome (Fire × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_eqn_at th fuel app p lhs matched conds rhs posts) with
  | .ret_eqn_at v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eqn_at := @__kayo_fn_eqn_at_fuel
def __kayo_fn_eqn_at (th : Theory) (fuel : Int) (app : KorePattern) (p : Prio) (lhs : KorePattern) (matched : Env) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) : Outcome (Fire × Int) := __kayo_fn_eqn_at_fuel defaultFuel th fuel app p lhs matched conds rhs posts
def __kayo_fn_equality_atom_fuel (fuel : Nat) (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_equality_atom th env a x y) with
  | .ret_equality_atom v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_equality_atom := @__kayo_fn_equality_atom_fuel
def __kayo_fn_equality_atom (th : Theory) (env : Env) (a : KoreSort) (x : KorePattern) (y : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_equality_atom_fuel defaultFuel th env a x y
def __kayo_fn_eval_app_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_eval_app th fuel t f ss args read) with
  | .ret_eval_app v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_app := @__kayo_fn_eval_app_fuel
def __kayo_fn_eval_app (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) (read : Bool) : Outcome (Ev × Int) := __kayo_fn_eval_app_fuel defaultFuel th fuel t f ss args read
def __kayo_fn_existence_atom_fuel (fuel : Nat) (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_existence_atom th env v body) with
  | .ret_existence_atom v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_existence_atom := @__kayo_fn_existence_atom_fuel
def __kayo_fn_existence_atom (th : Theory) (env : Env) (v : KoreElemVar) (body : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_existence_atom_fuel defaultFuel th env v body
def __kayo_fn_gives_value_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apply_function_step fuel' (.call_gives_value th fuel p) with
  | .ret_gives_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_gives_value := @__kayo_fn_gives_value_fuel
def __kayo_fn_gives_value (th : Theory) (fuel : Int) (p : KorePattern) : Outcome Bool := __kayo_fn_gives_value_fuel defaultFuel th fuel p
def __kayo_fn_held_equated_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_held_equated th fuel f app) with
  | .ret_held_equated v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_equated := @__kayo_fn_held_equated_fuel
def __kayo_fn_held_equated (th : Theory) (fuel : Int) (f : String) (app : KorePattern) : Outcome (Ev × Int) := __kayo_fn_held_equated_fuel defaultFuel th fuel f app
def __kayo_fn_held_loose_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) : Outcome (Bool × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_held_loose th fuel xs) with
  | .ret_held_loose v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_held_loose := @__kayo_fn_held_loose_fuel
def __kayo_fn_held_loose (th : Theory) (fuel : Int) (xs : (List KorePattern)) : Outcome (Bool × Int) := __kayo_fn_held_loose_fuel defaultFuel th fuel xs
def __kayo_fn_holds_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_holds th fuel env c) with
  | .ret_holds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds := @__kayo_fn_holds_fuel
def __kayo_fn_holds (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : Outcome (Truth × Int) := __kayo_fn_holds_fuel defaultFuel th fuel env c
def __kayo_fn_holds_all_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_holds_all th fuel env conds) with
  | .ret_holds_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_all := @__kayo_fn_holds_all_fuel
def __kayo_fn_holds_all (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : Outcome (Truth × Int) := __kayo_fn_holds_all_fuel defaultFuel th fuel env conds
def __kayo_fn_holds_any_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_holds_any th fuel env xs) with
  | .ret_holds_any v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_any := @__kayo_fn_holds_any_fuel
def __kayo_fn_holds_any (th : Theory) (fuel : Int) (env : Env) (xs : (List KorePattern)) : Outcome (Truth × Int) := __kayo_fn_holds_any_fuel defaultFuel th fuel env xs
def __kayo_fn_holds_as_true_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_holds_as_true th fuel env p) with
  | .ret_holds_as_true v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_as_true := @__kayo_fn_holds_as_true_fuel
def __kayo_fn_holds_as_true (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : Outcome (Truth × Int) := __kayo_fn_holds_as_true_fuel defaultFuel th fuel env p
def __kayo_fn_holds_plain_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_holds_plain th fuel env c) with
  | .ret_holds_plain v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_plain := @__kayo_fn_holds_plain_fuel
def __kayo_fn_holds_plain (th : Theory) (fuel : Int) (env : Env) (c : KorePattern) : Outcome (Truth × Int) := __kayo_fn_holds_plain_fuel defaultFuel th fuel env c
def __kayo_fn_lazy_ite_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_lazy_ite th fuel t f ss args) with
  | .ret_lazy_ite v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_lazy_ite := @__kayo_fn_lazy_ite_fuel
def __kayo_fn_lazy_ite (th : Theory) (fuel : Int) (t : KorePattern) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome (Ev × Int) := __kayo_fn_lazy_ite_fuel defaultFuel th fuel t f ss args
def __kayo_fn_may_be_empty_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apply_function_step fuel' (.call_may_be_empty th fuel env p) with
  | .ret_may_be_empty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_may_be_empty := @__kayo_fn_may_be_empty_fuel
def __kayo_fn_may_be_empty (th : Theory) (fuel : Int) (env : Env) (p : KorePattern) : Outcome Bool := __kayo_fn_may_be_empty_fuel defaultFuel th fuel env p
def __kayo_fn_may_miss_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_may_miss th p acc) with
  | .ret_may_miss v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_may_miss := @__kayo_fn_may_miss_fuel
def __kayo_fn_may_miss (th : Theory) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_may_miss_fuel defaultFuel th p acc
def __kayo_fn_member_side_fuel (fuel : Nat) (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) : Outcome (Option (String × KorePattern)) := do
  match ← runFuel kayo_apply_function_step fuel (.call_member_side th env x t) with
  | .ret_member_side v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_member_side := @__kayo_fn_member_side_fuel
def __kayo_fn_member_side (th : Theory) (env : Env) (x : KorePattern) (t : KorePattern) : Outcome (Option (String × KorePattern)) := __kayo_fn_member_side_fuel defaultFuel th env x t
def __kayo_fn_missed_inside_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_missed_inside th p inside acc) with
  | .ret_missed_inside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_missed_inside := @__kayo_fn_missed_inside_fuel
def __kayo_fn_missed_inside (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_missed_inside_fuel defaultFuel th p inside acc
def __kayo_fn_norm_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (t : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_norm th fuel t) with
  | .ret_norm v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm := @__kayo_fn_norm_fuel
def __kayo_fn_norm (th : Theory) (fuel : Int) (t : KorePattern) : Outcome (Ev × Int) := __kayo_fn_norm_fuel defaultFuel th fuel t
def __kayo_fn_norm_list_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (xs : (List KorePattern)) : Outcome (Evs × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_norm_list th fuel xs) with
  | .ret_norm_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm_list := @__kayo_fn_norm_list_fuel
def __kayo_fn_norm_list (th : Theory) (fuel : Int) (xs : (List KorePattern)) : Outcome (Evs × Int) := __kayo_fn_norm_list_fuel defaultFuel th fuel xs
def __kayo_fn_normal_ground_fuel (fuel : Nat) (th : Theory) (env : Env) (p : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_normal_ground th env p) with
  | .ret_normal_ground v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_normal_ground := @__kayo_fn_normal_ground_fuel
def __kayo_fn_normal_ground (th : Theory) (env : Env) (p : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_normal_ground_fuel defaultFuel th env p
def __kayo_fn_one_member_fuel (fuel : Nat) (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option (String × KorePattern)) := do
  match ← runFuel kayo_apply_function_step fuel (.call_one_member th env c) with
  | .ret_one_member v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_one_member := @__kayo_fn_one_member_fuel
def __kayo_fn_one_member (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option (String × KorePattern)) := __kayo_fn_one_member_fuel defaultFuel th env c
def __kayo_fn_premise_atom_fuel (fuel : Nat) (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_premise_atom th env c) with
  | .ret_premise_atom v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_atom := @__kayo_fn_premise_atom_fuel
def __kayo_fn_premise_atom (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_premise_atom_fuel defaultFuel th env c
def __kayo_fn_premise_denied_fuel (fuel : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_apply_function_step fuel (.call_premise_denied th env cs) with
  | .ret_premise_denied v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_denied := @__kayo_fn_premise_denied_fuel
def __kayo_fn_premise_denied (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome Bool := __kayo_fn_premise_denied_fuel defaultFuel th env cs
def __kayo_fn_premise_of_fuel (fuel : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_premise_of th env cs) with
  | .ret_premise_of v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_premise_of := @__kayo_fn_premise_of_fuel
def __kayo_fn_premise_of (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome (Option KorePattern) := __kayo_fn_premise_of_fuel defaultFuel th env cs
def __kayo_fn_refuted_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : Outcome (Bool × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_refuted th fuel env conds) with
  | .ret_refuted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_refuted := @__kayo_fn_refuted_fuel
def __kayo_fn_refuted (th : Theory) (fuel : Int) (env : Env) (conds : (List KorePattern)) : Outcome (Bool × Int) := __kayo_fn_refuted_fuel defaultFuel th fuel env conds
def __kayo_fn_settled_beside_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_settled_beside th fuel eqs app e) with
  | .ret_settled_beside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settled_beside := @__kayo_fn_settled_beside_fuel
def __kayo_fn_settled_beside (th : Theory) (fuel : Int) (eqs : (List Eqn)) (app : KorePattern) (e : Eqn) : Outcome (Option KorePattern) := __kayo_fn_settled_beside_fuel defaultFuel th fuel eqs app e
def __kayo_fn_solve_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_solve th fuel env keys cs) with
  | .ret_solve v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_solve := @__kayo_fn_solve_fuel
def __kayo_fn_solve (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := __kayo_fn_solve_fuel defaultFuel th fuel env keys cs
def __kayo_fn_solve_split_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_solve_split th fuel env keys cs) with
  | .ret_solve_split v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_solve_split := @__kayo_fn_solve_split_fuel
def __kayo_fn_solve_split (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := __kayo_fn_solve_split_fuel defaultFuel th fuel env keys cs
def __kayo_fn_solve_witness_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_solve_witness th fuel env keys cs) with
  | .ret_solve_witness v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_solve_witness := @__kayo_fn_solve_witness_fuel
def __kayo_fn_solve_witness (th : Theory) (fuel : Int) (env : Env) (keys : (List String)) (cs : (List KorePattern)) : Outcome (Truth × Int) := __kayo_fn_solve_witness_fuel defaultFuel th fuel env keys cs
def __kayo_fn_told_by_assumption_fuel (fuel : Nat) (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_apply_function_step fuel (.call_told_by_assumption th env c) with
  | .ret_told_by_assumption v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_told_by_assumption := @__kayo_fn_told_by_assumption_fuel
def __kayo_fn_told_by_assumption (th : Theory) (env : Env) (c : KorePattern) : Outcome (Option Bool) := __kayo_fn_told_by_assumption_fuel defaultFuel th env c
def __kayo_fn_tried_eqn_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_tried_eqn th fuel app e) with
  | .ret_tried_eqn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_tried_eqn := @__kayo_fn_tried_eqn_fuel
def __kayo_fn_tried_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := __kayo_fn_tried_eqn_fuel defaultFuel th fuel app e
def __kayo_fn_try_eqn_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_try_eqn th fuel app e) with
  | .ret_try_eqn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_eqn := @__kayo_fn_try_eqn_fuel
def __kayo_fn_try_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := __kayo_fn_try_eqn_fuel defaultFuel th fuel app e
def __kayo_fn_turned_eqn_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_turned_eqn th fuel app e) with
  | .ret_turned_eqn v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_turned_eqn := @__kayo_fn_turned_eqn_fuel
def __kayo_fn_turned_eqn (th : Theory) (fuel : Int) (app : KorePattern) (e : Eqn) : Outcome (Fire × Int) := __kayo_fn_turned_eqn_fuel defaultFuel th fuel app e
def __kayo_fn_undecided_conds_fuel (fuel : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_apply_function_step fuel (.call_undecided_conds th env cs) with
  | .ret_undecided_conds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_undecided_conds := @__kayo_fn_undecided_conds_fuel
def __kayo_fn_undecided_conds (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_undecided_conds_fuel defaultFuel th env cs
def __kayo_fn_valued_by_equation_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_apply_function_step fuel (.call_valued_by_equation th p) with
  | .ret_valued_by_equation v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_valued_by_equation := @__kayo_fn_valued_by_equation_fuel
def __kayo_fn_valued_by_equation (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_valued_by_equation_fuel defaultFuel th p
def __kayo_fn_with_members_fuel (fuel : Nat) (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome Env := do
  match ← runFuel kayo_apply_function_step fuel (.call_with_members th env cs) with
  | .ret_with_members v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_with_members := @__kayo_fn_with_members_fuel
def __kayo_fn_with_members (th : Theory) (env : Env) (cs : (List KorePattern)) : Outcome Env := __kayo_fn_with_members_fuel defaultFuel th env cs
def __kayo_fn_written_agrees_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_apply_function_step fuel' (.call_written_agrees th fuel f app v) with
  | .ret_written_agrees v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_written_agrees := @__kayo_fn_written_agrees_fuel
def __kayo_fn_written_agrees (th : Theory) (fuel : Int) (f : String) (app : KorePattern) (v : KorePattern) : Outcome (Ev × Int) := __kayo_fn_written_agrees_fuel defaultFuel th fuel f app v
end
def __kayo_fn_guarded_off (hits : (List (Prio × ((Option KorePattern) × Bool)))) (r : Rule) : Bool :=
  Id.run ((let __k_scrut_0 := (__kayo_fn_rule_prio r); (match __k_scrut_0 with | (Prio.Unknown _) => (pure false) | (Prio.Known n) => (do let __k_sc_10 ← (do let __k_fl_1 ← (pure hits); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_4).1; let __k_p2_7 := (__k_lv_4).2; (let p := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let s := __k_p1_8; (let dead := __k_p2_9; (if acc then pure true else (let __k_scrut_5 := (p, s); (match __k_scrut_5 with | ((Prio.Known m), (Option.some _)) => (pure (decide (m < n))) | ((Prio.Known m), Option.none) => (if dead then (pure (decide (m < n))) else pure false) | _ => (pure false)))))))))))) __k_fi_2); if __k_sc_10 then (do let __k_nb_19 ← (do let __k_fl_11 ← (pure hits); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let p := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (if acc then pure true else (match p with | (Prio.Unknown _) => (pure true) | (Prio.Known _) => (pure false))))))))) __k_fi_12); pure (!__k_nb_19)) else pure false))) : Id Bool)
@[expose] section
inductive kayo_all_topIn where
  | call_all_top (p : KorePattern)
inductive kayo_all_topOut where
  | ret_all_top : Bool → kayo_all_topOut
abbrev __kayo_req_all_top {ε : Type} (p : KorePattern) : KayoBody kayo_all_topIn kayo_all_topOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_all_top p)) fun
    | .ret_all_top v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_all_top (p : KorePattern) : KayoBody kayo_all_topIn kayo_all_topOut Empty Bool :=
  (match p with | (KorePattern.Top _) => (pure true) | (KorePattern.And _ xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then ((__kayo_req_all_top x)) else pure false)) __k_fi_1) | _ => (pure false))
def kayo_all_top_body : kayo_all_topIn → KayoBody kayo_all_topIn kayo_all_topOut Empty kayo_all_topOut
  | .call_all_top p => do let v ← __kayo_body_all_top p; pure (.ret_all_top v)
def kayo_all_top_step (r : kayo_all_topIn → Outcome kayo_all_topOut) (s : kayo_all_topIn) := (kayo_all_top_body s).run r
theorem kayo_all_top_fuel_mono : FuelMono (runFuel kayo_all_top_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_all_top_body)
def __kayo_fn_all_top_fuel (fuel : Nat) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_all_top_step fuel (.call_all_top p) with
  | .ret_all_top v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_all_top := @__kayo_fn_all_top_fuel
def __kayo_fn_all_top (p : KorePattern) : Outcome Bool := __kayo_fn_all_top_fuel defaultFuel p
end
def __kayo_fn_no_step (th : Theory) (state : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Not s (KorePattern.Next _ p)) _) => (do let __k_sc_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_all_top p)); if __k_sc_2 then pure true else (match p with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false))); if __k_sc_3 then (do let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_result_in (th).syms state)); pure (__k_cmp_4 == (Option.some s))) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_least (hits : (List (Prio × ((Option KorePattern) × Bool)))) : Int :=
  Id.run ((do let __k_fl_0 ← (pure hits); let __k_fi_1 ← (pure (((0 : Int) : Int) - (1 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let p := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let n := (__kayo_fn_prio_value p); (do let __k_if_5 ← (if (decide (acc < (0 : Int))) then pure true else (pure (decide (n < acc)))); if __k_if_5 then (pure n) else (pure acc))))))))) __k_fi_1) : Id Int)
def __kayo_checked_least (hits : (List (Prio × ((Option KorePattern) × Bool)))) : KayoRes Int :=
  (do let __k_fl_0 ← (pure hits); let __k_fi_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let p := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (do let __k_lv_4 ← (KayoLift.kLift (__kayo_checked_prio_value p)); (let n := __k_lv_4; (do let __k_if_5 ← (if (decide (acc < (0 : Int))) then pure true else (pure (decide (n < acc)))); if __k_if_5 then (pure n) else (pure acc)))))))))) __k_fi_1)
def __kayo_fn_one_result (hits : (List (Prio × ((Option KorePattern) × Bool)))) : KayoRes Bool :=
  (match hits with | ((_, (s, d)) :: rest) => (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_3).1; let __k_p2_6 := (__k_lv_3).2; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let t := __k_p1_7; (let e := __k_p2_8; (do let __k_sc_4 ← (if acc then (pure (s == t)) else pure false); if __k_sc_4 then (pure (d == e)) else pure false)))))))) __k_fi_1) | [] => (pure true))
def __kayo_fn_open_priority (hits : (List (Prio × ((Option KorePattern) × Bool)))) : KayoRes (Option String) :=
  (do let __k_if_0 ← (if (decide ((UInt64.ofNat (hits).length) < (2 : UInt64))) then pure true else (KayoLift.kLift (__kayo_fn_one_result hits))); if __k_if_0 then (pure Option.none) else (do let __k_fl_1 ← (pure hits); let __k_fi_2 ← (pure Option.none); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let p := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (match acc with | (Option.some _) => (pure acc) | Option.none => (match p with | (Prio.Unknown id) => (pure (Option.some id)) | (Prio.Known _) => (pure Option.none))))))))) __k_fi_2))
def __kayo_fn_outcome (hits : (List (Prio × ((Option KorePattern) × Bool)))) (blocks : Bool) : KayoRes StepOut :=
  (do let __k_lv_8 ← (if blocks then (pure hits) else (do let __k_fl_0 ← (pure hits); kayoFilterMapGather (β := (Prio × ((Option KorePattern) × Bool))) __k_fl_0 (fun __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let s := __k_p1_6; (let dead := __k_p2_7; (do let __k_keep_3 ← (if dead then pure true else (pure (s != Option.none))); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none)))))))))); (let live := __k_lv_8; (match live with | [] => (pure StepOut.Final) | _ => (do let __k_scrut_9 ← (KayoLift.kLift (__kayo_fn_open_priority live)); (match __k_scrut_9 with | (Option.some id) => (pure (StepOut.Halt (KoreEnd.Open [id]))) | Option.none => (do let __k_lv_10 ← (KayoLift.kLift (__kayo_checked_least live)); (let low := __k_lv_10; (do let __k_ca_25 ← (do let __k_fl_11 ← (pure live); let __k_fi_12 ← (pure ([] : List KorePattern)); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (let __k_p1_21 := (__k_lv_14).1; let __k_p2_22 := (__k_lv_14).2; (let p := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let s := __k_p1_23; (match s with | (Option.some v) => (do let __k_if_20 ← (do let __k_sc_16 ← (do let __k_cmp_15 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (__k_cmp_15 == low)); if __k_sc_16 then (do let __k_nb_19 ← (do let __k_fl_17 ← (pure acc); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun a w => (if a then pure true else (pure (w == v)))) __k_fi_18); pure (!__k_nb_19)) else pure false); if __k_if_20 then (pure (acc ++ [v])) else (pure acc)) | Option.none => (pure acc))))))))) __k_fi_12); pure (StepOut.Succ __k_ca_25)))))))))
def __kayo_fn_reads_loose (env : Env) (p : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_var_keys p ([] : List String))); (let kept := __k_lv_0; (do let __k_fl_1 ← (pure (env).loose); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc k => (if acc then pure true else (do let __k_fl_3 ← (pure kept); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun b x => (if b then pure true else (pure (x == k)))) __k_fi_4))) __k_fi_2))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_asking (th : Theory) : Theory :=
  Id.run ((pure ({ th with readings := (KayoMap.insert (th).readings KEYS_ASKED "on") } : Theory)) : Id Theory)
def __kayo_fn_one_valued_call (th : Theory) (p : KorePattern) : Outcome Bool :=
  ((match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (KayoSet.contains (th).total f)) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_is_value th x)) else pure false)) __k_fi_3) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_norm_or_holdIn where
  | call_norm_or_hold (th : Theory) (fuel : Int) (p : KorePattern)
inductive kayo_norm_or_holdOut where
  | ret_norm_or_hold : (Ev × Int) → kayo_norm_or_holdOut
abbrev __kayo_req_norm_or_hold {ε : Type} (th : Theory) (fuel : Int) (p : KorePattern) : KayoBody kayo_norm_or_holdIn kayo_norm_or_holdOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_norm_or_hold th fuel p)) fun
    | .ret_norm_or_hold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_norm_or_hold (th : Theory) (fuel : Int) (p : KorePattern) : KayoBody kayo_norm_or_holdIn kayo_norm_or_holdOut Empty (Ev × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm th fuel p)); (match __k_scrut_0 with | ((Ev.Stop (KoreEnd.Unsupported "budget")), spare) => (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_if_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).funcs f) then pure true else (pure (KayoMap.contains (th).eqns f))); if __k_sc_1 then pure true else (pure (KayoMap.contains (th).hooks f))); if __k_if_2 then (pure ((Ev.Stop (__kayo_fn_unsupported "budget")), spare)) else (do let __k_scrut_7 ← (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure (Option.some ([] : List KorePattern))); __k_fl_3.foldlM (fun acc x => (match acc with | Option.none => (pure acc) | (Option.some done) => (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_norm th fuel x)); (match __k_scrut_5 with | ((Ev.Val v), _) => (pure (Option.some (done ++ [v]))) | ((Ev.Stop _), _) => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_one_valued_call th x)); if __k_if_6 then (pure (Option.some (done ++ [x]))) else (pure Option.none)))))) __k_fi_4); (match __k_scrut_7 with | (Option.some vs) => (pure ((Ev.Val (KorePattern.App (KoreApp.App f ss vs))), fuel)) | Option.none => (pure ((Ev.Stop (__kayo_fn_unsupported "budget")), spare))))) | _ => (pure ((Ev.Stop (__kayo_fn_unsupported "budget")), spare))) | other => (pure other)))
def kayo_norm_or_hold_body : kayo_norm_or_holdIn → KayoBody kayo_norm_or_holdIn kayo_norm_or_holdOut Empty kayo_norm_or_holdOut
  | .call_norm_or_hold th fuel p => do let v ← __kayo_body_norm_or_hold th fuel p; pure (.ret_norm_or_hold v)
def kayo_norm_or_hold_step (r : kayo_norm_or_holdIn → Outcome kayo_norm_or_holdOut) (s : kayo_norm_or_holdIn) := (kayo_norm_or_hold_body s).run r
theorem kayo_norm_or_hold_fuel_mono : FuelMono (runFuel kayo_norm_or_hold_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_norm_or_hold_body)
def __kayo_fn_norm_or_hold_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (p : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_norm_or_hold_step fuel' (.call_norm_or_hold th fuel p) with
  | .ret_norm_or_hold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_norm_or_hold := @__kayo_fn_norm_or_hold_fuel
def __kayo_fn_norm_or_hold (th : Theory) (fuel : Int) (p : KorePattern) : Outcome (Ev × Int) := __kayo_fn_norm_or_hold_fuel defaultFuel th fuel p
end
@[expose] section
inductive kayo_kept_resultIn where
  | call_kept_result (th : Theory) (fuel : Int) (raw : KorePattern)
inductive kayo_kept_resultOut where
  | ret_kept_result : (Ev × Int) → kayo_kept_resultOut
abbrev __kayo_req_kept_result {ε : Type} (th : Theory) (fuel : Int) (raw : KorePattern) : KayoBody kayo_kept_resultIn kayo_kept_resultOut ε (Ev × Int) :=
  KayoBody.bind (KayoBody.request (.call_kept_result th fuel raw)) fun
    | .ret_kept_result v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_kept_result (th : Theory) (fuel : Int) (raw : KorePattern) : KayoBody kayo_kept_resultIn kayo_kept_resultOut Empty (Ev × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm_or_hold th fuel raw)); (match __k_scrut_0 with | ((Ev.Val v), fl) => (do let __k_if_1 ← (if (__kayo_fn_is_bottom v) then pure true else (pure (KayoMap.contains (th).readings UNNAMED))); if __k_if_1 then (pure ((Ev.Val v), fl)) else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_dropped_calls th fl raw v)); (match __k_scrut_2 with | ((Evs.Halt e), more) => (pure ((Ev.Stop e), more)) | ((Evs.Vals ds), more) => (do let __k_scrut_6 ← (do let __k_fl_3 ← (pure ds); kayoFilterMapGather (β := KorePattern) __k_fl_3 (fun __fold_el_1 => (let d := __fold_el_1; (pure (if (__kayo_fn_is_bottom d) then Option.some __fold_el_1 else Option.none))))); (match __k_scrut_6 with | (_ :: _) => (pure ((Ev.Val (KorePattern.Bottom (__kayo_fn_x_sort raw))), more)) | [] => (do let __k_lv_7 ← (pure (__kayo_fn_unneeding v)); (let __k_p1_13 := (__k_lv_7).1; let __k_p2_14 := (__k_lv_7).2; (let w := __k_p1_13; (let ns := __k_p2_14; (do let __k_t1_12 ← (do let __k_ca_11 ← (do let __k_arg_10 ← (do let __k_b_9 ← (do let __k_a_8 ← (KayoBody.lift (__kayo_fn_dropped_literals th raw w)); pure (__k_a_8 ++ ds)); pure (ns ++ __k_b_9)); pure (__kayo_fn_needing w __k_arg_10)); pure (Ev.Val __k_ca_11)); pure (__k_t1_12, more))))))))))) | other => (pure other)))
def kayo_kept_result_body : kayo_kept_resultIn → KayoBody kayo_kept_resultIn kayo_kept_resultOut Empty kayo_kept_resultOut
  | .call_kept_result th fuel raw => do let v ← __kayo_body_kept_result th fuel raw; pure (.ret_kept_result v)
def kayo_kept_result_step (r : kayo_kept_resultIn → Outcome kayo_kept_resultOut) (s : kayo_kept_resultIn) := (kayo_kept_result_body s).run r
theorem kayo_kept_result_fuel_mono : FuelMono (runFuel kayo_kept_result_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_kept_result_body)
def __kayo_fn_kept_result_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (raw : KorePattern) : Outcome (Ev × Int) := do
  match ← runFuel kayo_kept_result_step fuel' (.call_kept_result th fuel raw) with
  | .ret_kept_result v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_kept_result := @__kayo_fn_kept_result_fuel
def __kayo_fn_kept_result (th : Theory) (fuel : Int) (raw : KorePattern) : Outcome (Ev × Int) := __kayo_fn_kept_result_fuel defaultFuel th fuel raw
end
def __kayo_fn_key_unread (v : Ev) : Bool :=
  (match v with | (Ev.Stop (KoreEnd.Unsupported t)) => (t == "coll-key") | _ => false)
@[expose] section
inductive kayo_rule_atIn where
  | call_rule_at (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool)
inductive kayo_rule_atOut where
  | ret_rule_at : (Fire × Int) → kayo_rule_atOut
abbrev __kayo_req_rule_at {ε : Type} (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) : KayoBody kayo_rule_atIn kayo_rule_atOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_rule_at th fuel env p conds rhs posts written)) fun
    | .ret_rule_at v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rule_at (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) : KayoBody kayo_rule_atIn kayo_rule_atOut Empty (Fire × Int) :=
  (do let __k_if_3 ← (do let __k_fl_0 ← (pure (conds ++ posts)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_instantiate env c)); KayoBody.lift (__kayo_fn_has_marked __k_arg_2)))) __k_fi_1); if __k_if_3 then (pure ((Fire.Halt (__kayo_fn_unsupported "symbolic")), fuel)) else (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_holds_all th fuel env conds)); (match __k_scrut_4 with | ((Truth.Fails ), fl) => (pure (Fire.Skip, fl)) | ((Truth.Undecided x), fl) => (do let __k_if_5 ← (KayoBody.lift (__kayo_fn_premise_denied th env conds)); if __k_if_5 then (pure (Fire.Skip, fl)) else (pure ((Fire.Halt x), fl))) | ((Truth.Holds ), fl) => (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_holds_all th fl env posts)); (match __k_scrut_6 with | (verdict, rest) => (do let __k_scrut_17 ← (do let __k_lv_13 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_instantiate env rhs)); let __k_arg_12 ← (do let __k_fl_8 ← (pure (conds ++ posts)); kayoFilterMapGather (β := KorePattern) __k_fl_8 (fun __fold_el_1 => (let c := __fold_el_1; (do let __k_item_11 ← (KayoBody.lift (__kayo_fn_instantiate env c)); pure (Option.some __k_item_11))))); KayoBody.lift (__kayo_fn_with_fresh __k_arg_7 __k_arg_12)); (let made := __k_lv_13; (do let __k_lv_14 ← (KayoBody.lift (__kayo_fn_kept_result th rest made)); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let v := __k_p1_15; (let more := __k_p2_16; (if (__kayo_fn_key_unread v) then (KayoBody.lift (__kayo_fn_kept_result (__kayo_fn_asking th) more made)) else (pure (v, more))))))))); (match __k_scrut_17 with | ((Ev.Stop x), more) => (pure ((Fire.Halt x), more)) | ((Ev.Val v), more) => (if (__kayo_fn_is_bottom v) then (pure ((Fire.Hit p Option.none), more)) else (match verdict with | (Truth.Holds ) => (pure ((Fire.Hit p (Option.some v)), more)) | (Truth.Fails ) => (if written then (pure ((Fire.Dead p), more)) else (pure ((Fire.Hit p Option.none), more))) | (Truth.Undecided x) => (pure ((Fire.Halt x), more)))))))))))
def kayo_rule_at_body : kayo_rule_atIn → KayoBody kayo_rule_atIn kayo_rule_atOut Empty kayo_rule_atOut
  | .call_rule_at th fuel env p conds rhs posts written => do let v ← __kayo_body_rule_at th fuel env p conds rhs posts written; pure (.ret_rule_at v)
def kayo_rule_at_step (r : kayo_rule_atIn → Outcome kayo_rule_atOut) (s : kayo_rule_atIn) := (kayo_rule_at_body s).run r
theorem kayo_rule_at_fuel_mono : FuelMono (runFuel kayo_rule_at_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rule_at_body)
def __kayo_fn_rule_at_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) : Outcome (Fire × Int) := do
  match ← runFuel kayo_rule_at_step fuel' (.call_rule_at th fuel env p conds rhs posts written) with
  | .ret_rule_at v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rule_at := @__kayo_fn_rule_at_fuel
def __kayo_fn_rule_at (th : Theory) (fuel : Int) (env : Env) (p : Prio) (conds : (List KorePattern)) (rhs : KorePattern) (posts : (List KorePattern)) (written : Bool) : Outcome (Fire × Int) := __kayo_fn_rule_at_fuel defaultFuel th fuel env p conds rhs posts written
end
def __kayo_fn_var_off_sort (th : Theory) (lhs : KorePattern) (state : KorePattern) : Outcome Bool :=
  ((let __k_scrut_0 := (lhs, state); (match __k_scrut_0 with | ((KorePattern.ElemVar (KoreElemVar.ElemVar _ s)), _) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_result_in (th).syms state)); (match __k_scrut_1 with | (Option.some t) => (pure (t != s)) | Option.none => (pure false))) | ((KorePattern.App (KoreApp.App f _ _)), (KorePattern.App (KoreApp.App g _ _))) => (if (f != g) then (do let __k_scrut_4 ← (do let __k_t1_2 ← (KayoBody.lift (__kayo_fn_result_in (th).syms lhs)); let __k_t2_3 ← (KayoBody.lift (__kayo_fn_result_in (th).syms state)); pure (__k_t1_2, __k_t2_3)); (match __k_scrut_4 with | ((Option.some s), (Option.some t)) => (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_bind_sort (KayoMap.empty : KayoMap String KoreSort) s t)); pure (__k_cmp_5 == Option.none)) | _ => (pure false))) else pure false) | ((KorePattern.Dv s _), (KorePattern.App _)) => (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_result_in (th).syms state)); (match __k_scrut_6 with | (Option.some t) => (do let __k_cmp_7 ← (KayoBody.lift (__kayo_fn_bind_sort (KayoMap.empty : KayoMap String KoreSort) s t)); pure (__k_cmp_7 == Option.none)) | Option.none => (pure false))) | ((KorePattern.App _), (KorePattern.Dv t _)) => (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_result_in (th).syms lhs)); (match __k_scrut_8 with | (Option.some s) => (do let __k_cmp_9 ← (KayoBody.lift (__kayo_fn_bind_sort (KayoMap.empty : KayoMap String KoreSort) s t)); pure (__k_cmp_9 == Option.none)) | Option.none => (pure false))) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_try_ruleIn where
  | call_try_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule)
inductive kayo_try_ruleOut where
  | ret_try_rule : (Fire × Int) → kayo_try_ruleOut
abbrev __kayo_req_try_rule {ε : Type} (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : KayoBody kayo_try_ruleIn kayo_try_ruleOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_try_rule th fuel state r)) fun
    | .ret_try_rule v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_try_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : KayoBody kayo_try_ruleIn kayo_try_ruleOut Empty (Fire × Int) :=
  (match r with | (Rule.Rule p lhs conds rhs posts written) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_var_off_sort th lhs state)); if __k_if_0 then (pure (Fire.Skip, fuel)) else (do let __k_if_1 ← (if (th).jw_on then (KayoBody.lift (__kayo_fn_meets_standing th lhs state)) else pure false); if __k_if_1 then (pure ((Fire.Halt (__kayo_fn_unsupported "standing-match")), fuel)) else (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_held_unread th lhs state)); if __k_if_2 then (pure ((Fire.Halt (__kayo_fn_unsupported "held-dv")), fuel)) else (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_match_in th (__kayo_fn_empty_env ) lhs state)); (match __k_scrut_3 with | (Matches.Unsure ) => (pure ((Fire.Halt (__kayo_fn_unsupported (__kayo_fn_unsure_ticket th))), fuel)) | (Matches.Maybe ) => (do let __k_t1_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_undecided_match th state)); pure (Fire.Halt __k_ca_4)); pure (__k_t1_5, fuel)) | (Matches.Envs []) => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_equated_gap th lhs state)); if __k_if_6 then (pure ((Fire.Halt (__kayo_fn_unsupported "equated-constructor")), fuel)) else (pure (Fire.Skip, fuel))) | (Matches.Envs es) => (do let __k_fl_7 ← (do let __k_fl_9 ← (pure es); kayoFilterMapGather (β := Env) __k_fl_9 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_12 ← (KayoBody.lift (__kayo_fn_firmed th [lhs] x)); pure (Option.some __k_item_12))))); let __k_fi_8 ← (pure ((Fire.Many ([] : List (Prio × ((Option KorePattern) × Bool)))), fuel)); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_13 ← (pure __fold_acc); (let __k_p1_26 := (__k_lv_13).1; let __k_p2_27 := (__k_lv_13).2; (let acc := __k_p1_26; (let fl := __k_p2_27; (let env := __fold_elem; (match acc with | (Fire.Many hs) => (if (env).doubt then (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_refuted th fl (__kayo_fn_without_loose env) conds)); (match __k_scrut_15 with | (true, rest) => (pure (acc, rest)) | (_, rest) => (do let __k_t1_17 ← (do let __k_ca_16 ← (KayoBody.lift (__kayo_fn_undecided_match th state)); pure (Fire.Halt __k_ca_16)); pure (__k_t1_17, rest)))) else (do let __k_if_18 ← (KayoBody.lift (__kayo_fn_reads_loose env rhs)); if __k_if_18 then (do let __k_t1_20 ← (do let __k_ca_19 ← (KayoBody.lift (__kayo_fn_undecided_match th state)); pure (Fire.Halt __k_ca_19)); pure (__k_t1_20, fl)) else (do let __k_if_21 ← (KayoBody.lift (__kayo_fn_drops_residual th env rhs)); if __k_if_21 then (pure ((Fire.Halt (__kayo_fn_unsupported "residual-dropped")), fl)) else (do let __k_scrut_22 ← (KayoBody.lift (__kayo_fn_rule_at th fl env p conds rhs posts written)); (match __k_scrut_22 with | ((Fire.Skip ), rest) => (if ((env).loose == ([] : List String)) then (pure (acc, rest)) else (do let __k_scrut_23 ← (KayoBody.lift (__kayo_fn_refuted th rest (__kayo_fn_without_loose env) conds)); (match __k_scrut_23 with | (true, more) => (pure (acc, more)) | (_, more) => (do let __k_t1_25 ← (do let __k_ca_24 ← (KayoBody.lift (__kayo_fn_undecided_match th state)); pure (Fire.Halt __k_ca_24)); pure (__k_t1_25, more))))) | ((Fire.Hit q s), rest) => (pure ((Fire.Many (hs ++ [(q, (s, false))])), rest)) | ((Fire.Dead q), rest) => (pure ((Fire.Many (hs ++ [(q, (Option.none, true))])), rest)) | (other, rest) => (pure (other, rest))))))) | _ => (pure (acc, fl))))))))) __k_fi_8)))))))
def kayo_try_rule_body : kayo_try_ruleIn → KayoBody kayo_try_ruleIn kayo_try_ruleOut Empty kayo_try_ruleOut
  | .call_try_rule th fuel state r => do let v ← __kayo_body_try_rule th fuel state r; pure (.ret_try_rule v)
def kayo_try_rule_step (r : kayo_try_ruleIn → Outcome kayo_try_ruleOut) (s : kayo_try_ruleIn) := (kayo_try_rule_body s).run r
theorem kayo_try_rule_fuel_mono : FuelMono (runFuel kayo_try_rule_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_try_rule_body)
def __kayo_fn_try_rule_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : Outcome (Fire × Int) := do
  match ← runFuel kayo_try_rule_step fuel' (.call_try_rule th fuel state r) with
  | .ret_try_rule v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_rule := @__kayo_fn_try_rule_fuel
def __kayo_fn_try_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : Outcome (Fire × Int) := __kayo_fn_try_rule_fuel defaultFuel th fuel state r
end
@[expose] section
inductive kayo_turned_ruleIn where
  | call_turned_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule)
inductive kayo_turned_ruleOut where
  | ret_turned_rule : (Fire × Int) → kayo_turned_ruleOut
abbrev __kayo_req_turned_rule {ε : Type} (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : KayoBody kayo_turned_ruleIn kayo_turned_ruleOut ε (Fire × Int) :=
  KayoBody.bind (KayoBody.request (.call_turned_rule th fuel state r)) fun
    | .ret_turned_rule v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_turned_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : KayoBody kayo_turned_ruleIn kayo_turned_ruleOut Empty (Fire × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_try_rule th fuel state r)); (match __k_scrut_0 with | ((Fire.Halt x), rest) => (do let __k_scrut_9 ← (do let __k_arg_8 ← (do let __k_fl_1 ← (KayoBody.lift (__kayo_fn_turned_inside th state)); kayoFilterMapGather (β := Fire) __k_fl_1 (fun __fold_el_1 => (let q := __fold_el_1; (do let __k_item_7 ← (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_try_rule th fuel q r)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let f := __k_p1_5; (pure f)))); pure (Option.some __k_item_7))))); pure (__kayo_fn_first_hit __k_arg_8)); (match __k_scrut_9 with | (Option.some f) => (pure (f, rest)) | Option.none => (pure ((Fire.Halt x), rest)))) | got => (pure got)))
def kayo_turned_rule_body : kayo_turned_ruleIn → KayoBody kayo_turned_ruleIn kayo_turned_ruleOut Empty kayo_turned_ruleOut
  | .call_turned_rule th fuel state r => do let v ← __kayo_body_turned_rule th fuel state r; pure (.ret_turned_rule v)
def kayo_turned_rule_step (r : kayo_turned_ruleIn → Outcome kayo_turned_ruleOut) (s : kayo_turned_ruleIn) := (kayo_turned_rule_body s).run r
theorem kayo_turned_rule_fuel_mono : FuelMono (runFuel kayo_turned_rule_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_turned_rule_body)
def __kayo_fn_turned_rule_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : Outcome (Fire × Int) := do
  match ← runFuel kayo_turned_rule_step fuel' (.call_turned_rule th fuel state r) with
  | .ret_turned_rule v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_turned_rule := @__kayo_fn_turned_rule_fuel
def __kayo_fn_turned_rule (th : Theory) (fuel : Int) (state : KorePattern) (r : Rule) : Outcome (Fire × Int) := __kayo_fn_turned_rule_fuel defaultFuel th fuel state r
end
@[expose] section
inductive kayo_step_needingIn where
  | call_step_needing (th : Theory) (fuel : Int) (state : KorePattern)
inductive kayo_step_needingOut where
  | ret_step_needing : (StepOut × Int) → kayo_step_needingOut
abbrev __kayo_req_step_needing {ε : Type} (th : Theory) (fuel : Int) (state : KorePattern) : KayoBody kayo_step_needingIn kayo_step_needingOut ε (StepOut × Int) :=
  KayoBody.bind (KayoBody.request (.call_step_needing th fuel state)) fun
    | .ret_step_needing v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_step_needing (th : Theory) (fuel : Int) (state : KorePattern) : KayoBody kayo_step_needingIn kayo_step_needingOut Empty (StepOut × Int) :=
  (do let __k_lv_9 ← (do let __k_fl_0 ← (pure (th).rules); let __k_fi_1 ← (pure (([] : List (Prio × ((Option KorePattern) × Bool))), (Option.none, fuel))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let hs := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let stop := __k_p1_7; (let fu := __k_p2_8; (let r := __fold_elem; (match stop with | (Option.some _) => (pure (hs, (stop, fu))) | Option.none => (if (__kayo_fn_guarded_off hs r) then (pure (hs, (stop, fu))) else (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_turned_rule th fu state r)); (match __k_scrut_4 with | ((Fire.Skip ), rest) => (pure (hs, (stop, rest))) | ((Fire.Hit p s), rest) => (pure ((hs ++ [(p, (s, false))]), (stop, rest))) | ((Fire.Dead p), rest) => (pure ((hs ++ [(p, (Option.none, true))]), (stop, rest))) | ((Fire.Many xs), rest) => (pure ((hs ++ xs), (stop, rest))) | ((Fire.Halt e), rest) => (pure (hs, ((Option.some e), rest))))))))))))))) __k_fi_1); (let __k_p1_26 := (__k_lv_9).1; let __k_p2_27 := (__k_lv_9).2; (let hits := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let halted := __k_p1_28; (let fl := __k_p2_29; (do let __k_lv_19 ← (do let __k_if_11 ← (do let __k_sc_10 ← (if (hits != ([] : List (Prio × ((Option KorePattern) × Bool)))) then (pure (halted == Option.none)) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_no_step th state)) else pure false); if __k_if_11 then (do let __k_fl_12 ← (pure hits); kayoFilterMapGather (β := (Prio × ((Option KorePattern) × Bool))) __k_fl_12 (fun __fold_el_1 => (do let __k_lv_14 ← (pure __fold_el_1); (let __k_p1_15 := (__k_lv_14).1; let __k_p2_16 := (__k_lv_14).2; (let p := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let dead := __k_p2_18; (pure (Option.some (p, (Option.none, dead))))))))))) else (pure hits)); (let hits := __k_lv_19; (match halted with | (Option.some e) => (pure ((StepOut.Halt e), fl)) | Option.none => (let blocking := (__kayo_fn_reading th "rule-blocks-with-undefined-result"); (if (blocking == (Option.some "applied-blocks")) then (do let __k_t1_21 ← (KayoLift.kLift (__kayo_fn_outcome hits true)); pure (__k_t1_21, fl)) else (if (blocking == (Option.some "undefined-rhs-does-not-block")) then (do let __k_t1_22 ← (KayoLift.kLift (__kayo_fn_outcome hits false)); pure (__k_t1_22, fl)) else (do let __k_lv_23 ← (KayoLift.kLift (__kayo_fn_outcome hits true)); (let a := __k_lv_23; (do let __k_if_25 ← (do let __k_cmp_24 ← (KayoLift.kLift (__kayo_fn_outcome hits false)); pure (a == __k_cmp_24)); if __k_if_25 then (pure (a, fl)) else (pure ((StepOut.Halt (KoreEnd.Open [T03])), fl)))))))))))))))))
def kayo_step_needing_body : kayo_step_needingIn → KayoBody kayo_step_needingIn kayo_step_needingOut Empty kayo_step_needingOut
  | .call_step_needing th fuel state => do let v ← __kayo_body_step_needing th fuel state; pure (.ret_step_needing v)
def kayo_step_needing_step (r : kayo_step_needingIn → Outcome kayo_step_needingOut) (s : kayo_step_needingIn) := (kayo_step_needing_body s).run r
theorem kayo_step_needing_fuel_mono : FuelMono (runFuel kayo_step_needing_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_step_needing_body)
def __kayo_fn_step_needing_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (state : KorePattern) : Outcome (StepOut × Int) := do
  match ← runFuel kayo_step_needing_step fuel' (.call_step_needing th fuel state) with
  | .ret_step_needing v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_step_needing := @__kayo_fn_step_needing_fuel
def __kayo_fn_step_needing (th : Theory) (fuel : Int) (state : KorePattern) : Outcome (StepOut × Int) := __kayo_fn_step_needing_fuel defaultFuel th fuel state
end
@[expose] section
inductive kayo_stepIn where
  | call_step (th : Theory) (fuel : Int) (state : KorePattern)
inductive kayo_stepOut where
  | ret_step : (StepOut × Int) → kayo_stepOut
abbrev __kayo_req_step {ε : Type} (th : Theory) (fuel : Int) (state : KorePattern) : KayoBody kayo_stepIn kayo_stepOut ε (StepOut × Int) :=
  KayoBody.bind (KayoBody.request (.call_step th fuel state)) fun
    | .ret_step v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_step (th : Theory) (fuel : Int) (state : KorePattern) : KayoBody kayo_stepIn kayo_stepOut Empty (StepOut × Int) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_step_needing th fuel state)); (match __k_scrut_0 with | ((StepOut.Succ xs), fl) => (do let __k_if_10 ← (do let __k_sc_3 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (pure ((__kayo_fn_unneeding x) != (x, ([] : List KorePattern)))))) __k_fi_2); if __k_sc_3 then pure true else (do let __k_sc_4 ← (KayoBody.lift (__kayo_fn_held th state)); if __k_sc_4 then (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else (do let __k_cmp_9 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_absent_parts th state ([] : List KorePattern))); let __k_arg_8 ← (KayoBody.lift (__kayo_fn_absent_parts th x ([] : List KorePattern))); KayoBody.lift (__kayo_fn_lost_parts __k_arg_7 __k_arg_8)); pure (__k_cmp_9 != ([] : List KorePattern))))) __k_fi_6) else pure false)); if __k_if_10 then (pure ((StepOut.Halt (__kayo_fn_unsupported "held-dv")), fl)) else (pure ((StepOut.Succ xs), fl))) | other => (pure other)))
def kayo_step_body : kayo_stepIn → KayoBody kayo_stepIn kayo_stepOut Empty kayo_stepOut
  | .call_step th fuel state => do let v ← __kayo_body_step th fuel state; pure (.ret_step v)
def kayo_step_step (r : kayo_stepIn → Outcome kayo_stepOut) (s : kayo_stepIn) := (kayo_step_body s).run r
theorem kayo_step_fuel_mono : FuelMono (runFuel kayo_step_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_step_body)
def __kayo_fn_step_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (state : KorePattern) : Outcome (StepOut × Int) := do
  match ← runFuel kayo_step_step fuel' (.call_step th fuel state) with
  | .ret_step v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_step := @__kayo_fn_step_fuel
def __kayo_fn_step (th : Theory) (fuel : Int) (state : KorePattern) : Outcome (StepOut × Int) := __kayo_fn_step_fuel defaultFuel th fuel state
end
@[expose] section
inductive kayo_calls_function_m4evalIn where
  | call_calls_function_m4eval (th : Theory) (p : KorePattern)
inductive kayo_calls_function_m4evalOut where
  | ret_calls_function_m4eval : Bool → kayo_calls_function_m4evalOut
abbrev __kayo_req_calls_function_m4eval {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_calls_function_m4evalIn kayo_calls_function_m4evalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_calls_function_m4eval th p)) fun
    | .ret_calls_function_m4eval v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_function_m4eval (th : Theory) (p : KorePattern) : KayoBody kayo_calls_function_m4evalIn kayo_calls_function_m4evalOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_function_m4eval th x)))) __k_fi_2)) | (KorePattern.And _ xs) => (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_calls_function_m4eval th x)))) __k_fi_4) | _ => (pure false))
def kayo_calls_function_m4eval_body : kayo_calls_function_m4evalIn → KayoBody kayo_calls_function_m4evalIn kayo_calls_function_m4evalOut Empty kayo_calls_function_m4evalOut
  | .call_calls_function_m4eval th p => do let v ← __kayo_body_calls_function_m4eval th p; pure (.ret_calls_function_m4eval v)
def kayo_calls_function_m4eval_step (r : kayo_calls_function_m4evalIn → Outcome kayo_calls_function_m4evalOut) (s : kayo_calls_function_m4evalIn) := (kayo_calls_function_m4eval_body s).run r
theorem kayo_calls_function_m4eval_fuel_mono : FuelMono (runFuel kayo_calls_function_m4eval_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_function_m4eval_body)
def __kayo_fn_calls_function_m4eval_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_calls_function_m4eval_step fuel (.call_calls_function_m4eval th p) with
  | .ret_calls_function_m4eval v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_function_m4eval := @__kayo_fn_calls_function_m4eval_fuel
def __kayo_fn_calls_function_m4eval (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_calls_function_m4eval_fuel defaultFuel th p
end
@[expose] section
inductive kayo_varied_callIn where
  | call_varied_call (th : Theory) (p : KorePattern)
inductive kayo_varied_callOut where
  | ret_varied_call : Bool → kayo_varied_callOut
abbrev __kayo_req_varied_call {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_varied_callIn kayo_varied_callOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_varied_call th p)) fun
    | .ret_varied_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_varied_call (th : Theory) (p : KorePattern) : KayoBody kayo_varied_callIn kayo_varied_callOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then pure true else (pure (KayoMap.contains (th).hooks f))); if __k_sc_0 then (KayoBody.lift (__kayo_fn_has_marked p)) else pure false); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_varied_call th x)))) __k_fi_3)) | _ => (pure false))
def kayo_varied_call_body : kayo_varied_callIn → KayoBody kayo_varied_callIn kayo_varied_callOut Empty kayo_varied_callOut
  | .call_varied_call th p => do let v ← __kayo_body_varied_call th p; pure (.ret_varied_call v)
def kayo_varied_call_step (r : kayo_varied_callIn → Outcome kayo_varied_callOut) (s : kayo_varied_callIn) := (kayo_varied_call_body s).run r
theorem kayo_varied_call_fuel_mono : FuelMono (runFuel kayo_varied_call_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_varied_call_body)
def __kayo_fn_varied_call_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_varied_call_step fuel (.call_varied_call th p) with
  | .ret_varied_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_varied_call := @__kayo_fn_varied_call_fuel
def __kayo_fn_varied_call (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_varied_call_fuel defaultFuel th p
end
@[expose] def __kayo_fn_open_start (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_lv_0 ← (match start with | (KorePattern.And _ (x :: [(KorePattern.Top _)])) => (pure x) | (KorePattern.And _ ((KorePattern.Top _) :: [x])) => (pure x) | _ => (pure start)); (let bare_start := __k_lv_0; (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_only_marked start)); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_varied_call th start)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (pure (!(th).jw_on)) else pure false); if __k_sc_4 then (pure (!(th).range_on)) else pure false); if __k_sc_5 then pure true else (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (if ((th).rules == ([] : List Rule)) then (pure ((th).stop == Option.none)) else pure false); if __k_sc_6 then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_calls_function_m4eval th bare_start)); pure (!__k_nb_7)) else pure false); if __k_sc_8 then (pure (!(th).jw_on)) else pure false); if __k_sc_9 then (pure (!(th).range_on)) else pure false); if __k_sc_10 then (match bare_start with | (KorePattern.App _) => (do let __k_cmp_11 ← (KayoBody.lift (__kayo_fn_set_names bare_start ([] : List KoreSetVar))); pure (__k_cmp_11 == ([] : List KoreSetVar))) | _ => (pure false)) else pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_entry_default (id : String) : KayoRes (Option (String × String)) :=
  (let __k_scrut_0 := (__kayo_fn_find_entry id); (match __k_scrut_0 with | (Option.some p) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_param_default p)); (match __k_scrut_1 with | (Option.some v) => (pure (Option.some ((__kayo_fn_param_key p), v))) | Option.none => (pure Option.none))) | Option.none => (pure Option.none)))
def __kayo_fn_assume (th : Theory) (ids : (List String)) : KayoRes (Theory × Bool) :=
  (do let __k_fl_0 ← (pure ids); let __k_fi_1 ← (pure (th, false)); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let t := __k_p1_5; (let moved := __k_p2_6; (let id := __fold_elem; (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_entry_default id)); (match __k_scrut_4 with | (Option.some (k, v)) => (if (KayoMap.contains (t).readings k) then (pure (t, moved)) else (pure (({ t with readings := (KayoMap.insert (t).readings k v) } : Theory), true))) | Option.none => (pure (t, moved)))))))))) __k_fi_1)
@[expose] section
inductive kayo_is_ctor_patIn where
  | call_is_ctor_pat (th : Theory) (p : KorePattern)
inductive kayo_is_ctor_patOut where
  | ret_is_ctor_pat : Bool → kayo_is_ctor_patOut
abbrev __kayo_req_is_ctor_pat {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_is_ctor_patIn kayo_is_ctor_patOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_is_ctor_pat th p)) fun
    | .ret_is_ctor_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_is_ctor_pat (th : Theory) (p : KorePattern) : KayoBody kayo_is_ctor_patIn kayo_is_ctor_patOut Empty Bool :=
  (match p with | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f [] ps)) => (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).ctors f) then (pure (!(KayoSet.contains (th).funcs f))) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_is_ctor_pat th x)) else pure false)) __k_fi_3) else pure false) | _ => (pure false))
def kayo_is_ctor_pat_body : kayo_is_ctor_patIn → KayoBody kayo_is_ctor_patIn kayo_is_ctor_patOut Empty kayo_is_ctor_patOut
  | .call_is_ctor_pat th p => do let v ← __kayo_body_is_ctor_pat th p; pure (.ret_is_ctor_pat v)
def kayo_is_ctor_pat_step (r : kayo_is_ctor_patIn → Outcome kayo_is_ctor_patOut) (s : kayo_is_ctor_patIn) := (kayo_is_ctor_pat_body s).run r
theorem kayo_is_ctor_pat_fuel_mono : FuelMono (runFuel kayo_is_ctor_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_is_ctor_pat_body)
def __kayo_fn_is_ctor_pat_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_is_ctor_pat_step fuel (.call_is_ctor_pat th p) with
  | .ret_is_ctor_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_is_ctor_pat := @__kayo_fn_is_ctor_pat_fuel
def __kayo_fn_is_ctor_pat (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_is_ctor_pat_fuel defaultFuel th p
end
@[expose] section
inductive kayo_ctor_ctx_callsIn where
  | call_ctor_ctx_calls (th : Theory) (f : String) (p : KorePattern)
inductive kayo_ctor_ctx_callsOut where
  | ret_ctor_ctx_calls : (Option (List KorePattern)) → kayo_ctor_ctx_callsOut
abbrev __kayo_req_ctor_ctx_calls {ε : Type} (th : Theory) (f : String) (p : KorePattern) : KayoBody kayo_ctor_ctx_callsIn kayo_ctor_ctx_callsOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_ctor_ctx_calls th f p)) fun
    | .ret_ctor_ctx_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctor_ctx_calls (th : Theory) (f : String) (p : KorePattern) : KayoBody kayo_ctor_ctx_callsIn kayo_ctor_ctx_callsOut Empty (Option (List KorePattern)) :=
  (match p with | (KorePattern.ElemVar _) => (pure (Option.some ([] : List KorePattern))) | (KorePattern.App (KoreApp.App g [] ps)) => (if (g == f) then (do let __k_if_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_is_ctor_pat th x)) else pure false)) __k_fi_1); if __k_if_2 then (pure (Option.some [p])) else (pure Option.none)) else (do let __k_if_4 ← (do let __k_sc_3 ← (if (KayoSet.contains (th).ctors g) then (pure (!(KayoSet.contains (th).funcs g))) else pure false); if __k_sc_3 then (pure (!(KayoMap.contains (th).hooks g))) else pure false); if __k_if_4 then (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure (Option.some ([] : List KorePattern))); __k_fl_5.foldlM (fun acc x => (do let __k_scrut_8 ← (do let __k_t2_7 ← ((__kayo_req_ctor_ctx_calls th f x)); pure (acc, __k_t2_7)); (match __k_scrut_8 with | ((Option.some xs), (Option.some ys)) => (pure (Option.some (xs ++ ys))) | _ => (pure Option.none)))) __k_fi_6) else (pure Option.none))) | _ => (pure Option.none))
def kayo_ctor_ctx_calls_body : kayo_ctor_ctx_callsIn → KayoBody kayo_ctor_ctx_callsIn kayo_ctor_ctx_callsOut Empty kayo_ctor_ctx_callsOut
  | .call_ctor_ctx_calls th f p => do let v ← __kayo_body_ctor_ctx_calls th f p; pure (.ret_ctor_ctx_calls v)
def kayo_ctor_ctx_calls_step (r : kayo_ctor_ctx_callsIn → Outcome kayo_ctor_ctx_callsOut) (s : kayo_ctor_ctx_callsIn) := (kayo_ctor_ctx_calls_body s).run r
theorem kayo_ctor_ctx_calls_fuel_mono : FuelMono (runFuel kayo_ctor_ctx_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctor_ctx_calls_body)
def __kayo_fn_ctor_ctx_calls_fuel (fuel : Nat) (th : Theory) (f : String) (p : KorePattern) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_ctor_ctx_calls_step fuel (.call_ctor_ctx_calls th f p) with
  | .ret_ctor_ctx_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctor_ctx_calls := @__kayo_fn_ctor_ctx_calls_fuel
def __kayo_fn_ctor_ctx_calls (th : Theory) (f : String) (p : KorePattern) : Outcome (Option (List KorePattern)) := __kayo_fn_ctor_ctx_calls_fuel defaultFuel th f p
end
@[expose] section
inductive kayo_ctors_apart_listIn where
  | call_ctors_apart_list (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern))
  | call_ctors_apart_pat (th : Theory) (a : KorePattern) (b : KorePattern)
inductive kayo_ctors_apart_listOut where
  | ret_ctors_apart_list : Bool → kayo_ctors_apart_listOut
  | ret_ctors_apart_pat : Bool → kayo_ctors_apart_listOut
abbrev __kayo_req_ctors_apart_list {ε : Type} (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_ctors_apart_listIn kayo_ctors_apart_listOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ctors_apart_list th ps qs)) fun
    | .ret_ctors_apart_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_ctors_apart_pat {ε : Type} (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_ctors_apart_listIn kayo_ctors_apart_listOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ctors_apart_pat th a b)) fun
    | .ret_ctors_apart_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctors_apart_list (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_ctors_apart_listIn kayo_ctors_apart_listOut Empty Bool :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ((a :: ra), (b :: rb)) => (do let __k_sc_1 ← ((__kayo_req_ctors_apart_pat th a b)); if __k_sc_1 then pure true else ((__kayo_req_ctors_apart_list th ra rb))) | _ => (pure false)))
def __kayo_body_ctors_apart_pat (th : Theory) (a : KorePattern) (b : KorePattern) : KayoBody kayo_ctors_apart_listIn kayo_ctors_apart_listOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KorePattern.App (KoreApp.App f [] ps)), (KorePattern.App (KoreApp.App g [] qs))) => (if (f != g) then (if (KayoSet.contains (th).ctors f) then (pure (KayoSet.contains (th).ctors g)) else pure false) else (if ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length)) then ((__kayo_req_ctors_apart_list th ps qs)) else (pure false))) | _ => (pure false)))
def kayo_ctors_apart_list_body : kayo_ctors_apart_listIn → KayoBody kayo_ctors_apart_listIn kayo_ctors_apart_listOut Empty kayo_ctors_apart_listOut
  | .call_ctors_apart_list th ps qs => do let v ← __kayo_body_ctors_apart_list th ps qs; pure (.ret_ctors_apart_list v)
  | .call_ctors_apart_pat th a b => do let v ← __kayo_body_ctors_apart_pat th a b; pure (.ret_ctors_apart_pat v)
def kayo_ctors_apart_list_step (r : kayo_ctors_apart_listIn → Outcome kayo_ctors_apart_listOut) (s : kayo_ctors_apart_listIn) := (kayo_ctors_apart_list_body s).run r
theorem kayo_ctors_apart_list_fuel_mono : FuelMono (runFuel kayo_ctors_apart_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctors_apart_list_body)
theorem kayo_ctors_apart_list_step_eq (__r : kayo_ctors_apart_listIn → Outcome kayo_ctors_apart_listOut) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_ctors_apart_list_step __r (.call_ctors_apart_list th ps qs) =
      KayoProg.run (do let v ← __kayo_body_ctors_apart_list th ps qs; pure (.ret_ctors_apart_list v)) __r := rfl
abbrev kayo_ctors_apart_patIn := kayo_ctors_apart_listIn
abbrev kayo_ctors_apart_patOut := kayo_ctors_apart_listOut
abbrev kayo_ctors_apart_pat_step := kayo_ctors_apart_list_step
theorem kayo_ctors_apart_pat_fuel_mono : FuelMono (runFuel kayo_ctors_apart_pat_step) := kayo_ctors_apart_list_fuel_mono
theorem kayo_ctors_apart_pat_step_eq (__r : kayo_ctors_apart_listIn → Outcome kayo_ctors_apart_listOut) (th : Theory) (a : KorePattern) (b : KorePattern) :
    kayo_ctors_apart_pat_step __r (.call_ctors_apart_pat th a b) =
      KayoProg.run (do let v ← __kayo_body_ctors_apart_pat th a b; pure (.ret_ctors_apart_pat v)) __r := rfl
def __kayo_fn_ctors_apart_list_fuel (fuel : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_ctors_apart_list_step fuel (.call_ctors_apart_list th ps qs) with
  | .ret_ctors_apart_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctors_apart_list := @__kayo_fn_ctors_apart_list_fuel
def __kayo_fn_ctors_apart_list (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := __kayo_fn_ctors_apart_list_fuel defaultFuel th ps qs
def __kayo_fn_ctors_apart_pat_fuel (fuel : Nat) (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_ctors_apart_list_step fuel (.call_ctors_apart_pat th a b) with
  | .ret_ctors_apart_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctors_apart_pat := @__kayo_fn_ctors_apart_pat_fuel
def __kayo_fn_ctors_apart_pat (th : Theory) (a : KorePattern) (b : KorePattern) : Outcome Bool := __kayo_fn_ctors_apart_pat_fuel defaultFuel th a b
end
def __kayo_fn_known_rule_prio (p : Prio) : Bool :=
  (match p with | (Prio.Known _) => true | (Prio.Unknown _) => false)
def __kayo_fn_closed_loop_eqn (th : Theory) (f : String) (eqs : (List Eqn)) (e : Eqn) : Outcome (Option (List KorePattern)) :=
  ((match e with | (Eqn.Eqn p lhs [] rhs []) => (do let __k_if_1 ← (if (!(__kayo_fn_known_rule_prio p)) then pure true else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_var_keys lhs ([] : List String))); pure (__kayo_fn_repeats __k_arg_0))); if __k_if_1 then (pure Option.none) else (match lhs with | (KorePattern.App (KoreApp.App g [] ps)) => (do let __k_if_5 ← (if (g != f) then pure true else (do let __k_nb_4 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_is_ctor_pat th x)) else pure false)) __k_fi_3); pure (!__k_nb_4))); if __k_if_5 then (pure Option.none) else (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_ctor_ctx_calls th f rhs)); (match __k_scrut_6 with | (Option.some calls) => (if (calls == ([] : List KorePattern)) then (pure Option.none) else (do let __k_lv_10 ← (do let __k_fl_7 ← (pure calls); let __k_fi_8 ← (pure true); __k_fl_7.foldlM (fun acc c => (if acc then (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_match_call th (__kayo_fn_empty_env ) lhs c)); (match __k_scrut_9 with | (Matches.Envs [env]) => (if (!(env).doubt) then (pure ((env).loose == ([] : List String))) else pure false) | _ => (pure false))) else pure false)) __k_fi_8); (let all_self := __k_lv_10; (do let __k_lv_18 ← (do let __k_fl_11 ← (pure eqs); let __k_fi_12 ← (pure true); __k_fl_11.foldlM (fun acc o => (if acc then (if (o == e) then (pure true) else (match o with | (Eqn.Eqn q olhs _ _ _) => (do let __k_if_15 ← (if (__kayo_fn_known_rule_prio q) then (do let __k_cmp_13 ← (KayoLift.kLift (__kayo_checked_prio_value q)); let __k_cmp_14 ← (KayoLift.kLift (__kayo_checked_prio_value p)); pure (decide (__k_cmp_13 > __k_cmp_14))) else pure false); if __k_if_15 then (pure true) else (match olhs with | (KorePattern.App (KoreApp.App og [] ops)) => (if (og == f) then (do let __k_fl_16 ← (pure calls); let __k_fi_17 ← (pure true); __k_fl_16.foldlM (fun b c => (if b then (match c with | (KorePattern.App (KoreApp.App _ [] cps)) => (KayoBody.lift (__kayo_fn_ctors_apart_list th ops cps)) | _ => (pure false)) else pure false)) __k_fi_17) else pure false) | _ => (pure false))))) else pure false)) __k_fi_12); (let no_other := __k_lv_18; (do let __k_if_19 ← (if all_self then (pure no_other) else pure false); if __k_if_19 then (pure (Option.some calls)) else (pure Option.none))))))) | Option.none => (pure Option.none)))) | _ => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
def __kayo_fn_winning_eqn (th : Theory) (eqs : (List Eqn)) (app : KorePattern) : Outcome (Option (Eqn × KorePattern)) :=
  ((do let __k_lv_10 ← (do let __k_fl_0 ← (pure eqs); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc e => (match acc with | (Option.some pair) => (do let __k_lv_2 ← (pure pair); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let best_p := __k_p1_7; (let hits := __k_p2_8; (do let __k_if_5 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_prio_value (__kayo_fn_eqn_prio e))); let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_prio_value best_p)); pure (__k_cmp_3 == __k_cmp_4)); if __k_if_5 then (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_try_eqn th MAX_FUEL app e)); (match __k_scrut_6 with | ((Fire.Hit _ (Option.some r)), _) => (pure (Option.some (best_p, (hits ++ [(e, r)])))) | _ => (pure acc))) else (pure acc)))))) | Option.none => (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_try_eqn th MAX_FUEL app e)); (match __k_scrut_9 with | ((Fire.Hit p (Option.some r)), _) => (if (__kayo_fn_known_rule_prio p) then (pure (Option.some (p, [(e, r)]))) else (pure Option.none)) | _ => (pure Option.none))))) __k_fi_1); (let found := __k_lv_10; (match found with | (Option.some (_, [pair])) => (pure (Option.some pair)) | _ => (pure Option.none)))) : KayoBody Unit Unit Empty (Option (Eqn × KorePattern))).run (fun _ => .timeout)
@[expose] section
inductive kayo_trace_divergeIn where
  | call_trace_diverge (th : Theory) (f : String) (eqs : (List Eqn)) (app : KorePattern) (steps : Int)
inductive kayo_trace_divergeOut where
  | ret_trace_diverge : Bool → kayo_trace_divergeOut
abbrev __kayo_req_trace_diverge {ε : Type} (th : Theory) (f : String) (eqs : (List Eqn)) (app : KorePattern) (steps : Int) : KayoBody kayo_trace_divergeIn kayo_trace_divergeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_trace_diverge th f eqs app steps)) fun
    | .ret_trace_diverge v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_trace_diverge (th : Theory) (f : String) (eqs : (List Eqn)) (app : KorePattern) (steps : Int) : KayoBody kayo_trace_divergeIn kayo_trace_divergeOut Empty Bool :=
  (if (decide (steps <= (0 : Int))) then (pure false) else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_winning_eqn th eqs app)); (match __k_scrut_0 with | Option.none => (pure false) | (Option.some (e, rhs)) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_closed_loop_eqn th f eqs e)); (match __k_scrut_1 with | (Option.some _) => (pure true) | Option.none => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_ctor_ctx_calls th f rhs)); (match __k_scrut_2 with | (Option.some (next :: _)) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); (__kayo_req_trace_diverge th f eqs next __k_arg_3)) | _ => (pure false))))))))
def kayo_trace_diverge_body : kayo_trace_divergeIn → KayoBody kayo_trace_divergeIn kayo_trace_divergeOut Empty kayo_trace_divergeOut
  | .call_trace_diverge th f eqs app steps => do let v ← __kayo_body_trace_diverge th f eqs app steps; pure (.ret_trace_diverge v)
def kayo_trace_diverge_step (r : kayo_trace_divergeIn → Outcome kayo_trace_divergeOut) (s : kayo_trace_divergeIn) := (kayo_trace_diverge_body s).run r
theorem kayo_trace_diverge_fuel_mono : FuelMono (runFuel kayo_trace_diverge_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_trace_diverge_body)
def __kayo_fn_trace_diverge_fuel (fuel : Nat) (th : Theory) (f : String) (eqs : (List Eqn)) (app : KorePattern) (steps : Int) : Outcome Bool := do
  match ← runFuel kayo_trace_diverge_step fuel (.call_trace_diverge th f eqs app steps) with
  | .ret_trace_diverge v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_trace_diverge := @__kayo_fn_trace_diverge_fuel
def __kayo_fn_trace_diverge (th : Theory) (f : String) (eqs : (List Eqn)) (app : KorePattern) (steps : Int) : Outcome Bool := __kayo_fn_trace_diverge_fuel defaultFuel th f eqs app steps
end
def __kayo_fn_diverges_ruleless (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((match start with | (KorePattern.App (KoreApp.App f [] ps)) => (do let __k_if_4 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_0 then (pure ((__kayo_fn_hook_of th f) == Option.none)) else pure false); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then (KayoBody.lift (__kayo_fn_is_ctor_pat th x)) else pure false)) __k_fi_3) else pure false); if __k_if_4 then (let rigid := ({ th with manifold := (KayoSet.empty : KayoSet String), readings := (KayoMap.insert (KayoMap.insert (th).readings "constructor-attribute-meaning" "no-confusion-and-no-junk") "functional-attribute-meaning" "functional-axiom") } : Theory); (KayoBody.lift (__kayo_fn_trace_diverge rigid f (KayoMap.getOr (rigid).eqns f ([] : List Eqn)) start (12 : Int)))) else (pure false)) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_head_stated (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc s => (if acc then pure true else (match s with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w (KorePattern.App (KoreApp.App g _ _)))) _) => (if (g == (__kayo_fn_app_head p)) then (pure (w == (KorePattern.ElemVar v))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
@[expose] section
inductive kayo_loose_raw_termsIn where
  | call_loose_raw_terms (th : Theory) (allow_held : Bool) (p : KorePattern) (acc : (List KorePattern))
inductive kayo_loose_raw_termsOut where
  | ret_loose_raw_terms : (List KorePattern) → kayo_loose_raw_termsOut
abbrev __kayo_req_loose_raw_terms {ε : Type} (th : Theory) (allow_held : Bool) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_loose_raw_termsIn kayo_loose_raw_termsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_loose_raw_terms th allow_held p acc)) fun
    | .ret_loose_raw_terms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_loose_raw_terms (th : Theory) (allow_held : Bool) (p : KorePattern) (acc : (List KorePattern)) : KayoBody kayo_loose_raw_termsIn kayo_loose_raw_termsOut Empty (List KorePattern) :=
  (do let __k_if_0 ← (if (!(KayoMap.contains (th).readings UNNAMED)) then pure true else (if (!allow_held) then (pure (KayoMap.contains (th).readings HELD)) else pure false)); if __k_if_0 then (pure acc) else (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_lv_3 ← (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure acc); __k_fl_1.foldlM (fun a x => ((__kayo_req_loose_raw_terms th allow_held x a))) __k_fi_2); (let below := __k_lv_3; (do let __k_lv_5 ← (if (!(KayoSet.contains (th).total f)) then (let __k_scrut_4 := (__kayo_fn_hook_of th f); (match __k_scrut_4 with | (Option.some key) => (KayoBody.lift (__kayo_fn_held_app th key f ss ps)) | Option.none => (pure false))) else pure false); (let raw := __k_lv_5; (if raw then (pure (__kayo_fn_noted p below)) else (pure below)))))) | _ => (pure acc)))
def kayo_loose_raw_terms_body : kayo_loose_raw_termsIn → KayoBody kayo_loose_raw_termsIn kayo_loose_raw_termsOut Empty kayo_loose_raw_termsOut
  | .call_loose_raw_terms th allow_held p acc => do let v ← __kayo_body_loose_raw_terms th allow_held p acc; pure (.ret_loose_raw_terms v)
def kayo_loose_raw_terms_step (r : kayo_loose_raw_termsIn → Outcome kayo_loose_raw_termsOut) (s : kayo_loose_raw_termsIn) := (kayo_loose_raw_terms_body s).run r
theorem kayo_loose_raw_terms_fuel_mono : FuelMono (runFuel kayo_loose_raw_terms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_loose_raw_terms_body)
def __kayo_fn_loose_raw_terms_fuel (fuel : Nat) (th : Theory) (allow_held : Bool) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_loose_raw_terms_step fuel (.call_loose_raw_terms th allow_held p acc) with
  | .ret_loose_raw_terms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_loose_raw_terms := @__kayo_fn_loose_raw_terms_fuel
def __kayo_fn_loose_raw_terms (th : Theory) (allow_held : Bool) (p : KorePattern) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_loose_raw_terms_fuel defaultFuel th allow_held p acc
end
def __kayo_fn_better_cover (a : Cover) (b : Cover) : Cover :=
  (match (a, b) with | ((Cover.Sure ), _) => (Cover.Sure ) | (_, (Cover.Sure )) => (Cover.Sure ) | ((Cover.Needs xs), _) => (Cover.Needs xs) | (_, (Cover.Needs ys)) => (Cover.Needs ys) | _ => (Cover.None ))
def __kayo_fn_combine_cover (a : Cover) (b : Cover) : Outcome Cover :=
  ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((Cover.None ), _) => (pure Cover.None) | (_, (Cover.None )) => (pure Cover.None) | ((Cover.Sure ), x) => (pure x) | (x, (Cover.Sure )) => (pure x) | ((Cover.Needs xs), (Cover.Needs ys)) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_cite xs ys)); pure (Cover.Needs __k_ca_1)))) : KayoBody Unit Unit Empty Cover).run (fun _ => .timeout)
def __kayo_fn_posts_always_hold (th : Theory) (posts : (List KorePattern)) : Outcome Bool :=
  ((if (posts == ([] : List KorePattern)) then pure true else (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_holds_all th MAX_FUEL (__kayo_fn_empty_env ) posts)); (match __k_scrut_0 with | ((Truth.Holds ), _) => (pure true) | _ => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stated_valued_sym (th : Theory) (f : String) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w (KorePattern.App (KoreApp.App g _ qs)))) attrs) => (do let __k_sc_6 ← (do let __k_sc_2 ← (if (g == f) then (pure (w == (KorePattern.ElemVar v))) else pure false); if __k_sc_2 then (do let __k_fl_3 ← (pure qs); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun b q => (do let __k_sc_5 ← (if b then (pure (__kayo_fn_is_elem_var q)) else pure false); if __k_sc_5 then (pure (q != w)) else pure false)) __k_fi_4) else pure false); if __k_sc_6 then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_7)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_rhs_always_nonemptyIn where
  | call_rhs_always_nonempty (th : Theory) (p : KorePattern)
inductive kayo_rhs_always_nonemptyOut where
  | ret_rhs_always_nonempty : Bool → kayo_rhs_always_nonemptyOut
abbrev __kayo_req_rhs_always_nonempty {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_rhs_always_nonemptyIn kayo_rhs_always_nonemptyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_rhs_always_nonempty th p)) fun
    | .ret_rhs_always_nonempty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rhs_always_nonempty (th : Theory) (p : KorePattern) : KayoBody kayo_rhs_always_nonemptyIn kayo_rhs_always_nonemptyOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_0)) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); if __k_sc_1 then pure true else (pure (KayoSet.contains (th).ctors f))); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_stated_valued_sym th f))); if __k_sc_3 then (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc x => (if acc then ((__kayo_req_rhs_always_nonempty th x)) else pure false)) __k_fi_5) else pure false) | _ => (pure false))
def kayo_rhs_always_nonempty_body : kayo_rhs_always_nonemptyIn → KayoBody kayo_rhs_always_nonemptyIn kayo_rhs_always_nonemptyOut Empty kayo_rhs_always_nonemptyOut
  | .call_rhs_always_nonempty th p => do let v ← __kayo_body_rhs_always_nonempty th p; pure (.ret_rhs_always_nonempty v)
def kayo_rhs_always_nonempty_step (r : kayo_rhs_always_nonemptyIn → Outcome kayo_rhs_always_nonemptyOut) (s : kayo_rhs_always_nonemptyIn) := (kayo_rhs_always_nonempty_body s).run r
theorem kayo_rhs_always_nonempty_fuel_mono : FuelMono (runFuel kayo_rhs_always_nonempty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rhs_always_nonempty_body)
def __kayo_fn_rhs_always_nonempty_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_rhs_always_nonempty_step fuel (.call_rhs_always_nonempty th p) with
  | .ret_rhs_always_nonempty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rhs_always_nonempty := @__kayo_fn_rhs_always_nonempty_fuel
def __kayo_fn_rhs_always_nonempty (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_rhs_always_nonempty_fuel defaultFuel th p
end
@[expose] section
inductive kayo_rhs_nonemptyIn where
  | call_rhs_nonempty (th : Theory) (p : KorePattern)
inductive kayo_rhs_nonemptyOut where
  | ret_rhs_nonempty : Bool → kayo_rhs_nonemptyOut
abbrev __kayo_req_rhs_nonempty {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_rhs_nonemptyIn kayo_rhs_nonemptyOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_rhs_nonempty th p)) fun
    | .ret_rhs_nonempty v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rhs_nonempty (th : Theory) (p : KorePattern) : KayoBody kayo_rhs_nonemptyIn kayo_rhs_nonemptyOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_0)) | (KorePattern.ElemVar _) => (pure true) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (KayoSet.contains (th).total f) then pure true else (KayoBody.lift (__kayo_fn_linked_cast th f fs))); if __k_sc_1 then pure true else (pure (KayoSet.contains (th).ctors f))); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_stated_valued_sym th f))); if __k_sc_3 then (do let __k_fl_4 ← (pure ps); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun acc x => (if acc then ((__kayo_req_rhs_nonempty th x)) else pure false)) __k_fi_5) else pure false) | _ => (pure false))
def kayo_rhs_nonempty_body : kayo_rhs_nonemptyIn → KayoBody kayo_rhs_nonemptyIn kayo_rhs_nonemptyOut Empty kayo_rhs_nonemptyOut
  | .call_rhs_nonempty th p => do let v ← __kayo_body_rhs_nonempty th p; pure (.ret_rhs_nonempty v)
def kayo_rhs_nonempty_step (r : kayo_rhs_nonemptyIn → Outcome kayo_rhs_nonemptyOut) (s : kayo_rhs_nonemptyIn) := (kayo_rhs_nonempty_body s).run r
theorem kayo_rhs_nonempty_fuel_mono : FuelMono (runFuel kayo_rhs_nonempty_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rhs_nonempty_body)
def __kayo_fn_rhs_nonempty_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_rhs_nonempty_step fuel (.call_rhs_nonempty th p) with
  | .ret_rhs_nonempty v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rhs_nonempty := @__kayo_fn_rhs_nonempty_fuel
def __kayo_fn_rhs_nonempty (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_rhs_nonempty_fuel defaultFuel th p
end
def __kayo_fn_rule_cover (th : Theory) (rhs : KorePattern) : Outcome Cover :=
  ((let blocks := ((__kayo_fn_reading th "rule-blocks-with-undefined-result") == (Option.some "applied-blocks")); (do let __k_lv_1 ← (if (th).explicit then (pure (!(KayoMap.contains (th).readings "rule-blocks-with-undefined-result"))) else pure false); (let blocks_open := __k_lv_1; (do let __k_if_3 ← (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_rhs_always_nonempty th rhs)); if __k_sc_2 then pure true else (pure blocks)); if __k_if_3 then (pure Cover.Sure) else (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_rhs_nonempty th rhs)); if __k_if_4 then (do let __k_if_5 ← (if blocks_open then (pure (!(KayoMap.contains (th).readings "functional-attribute-meaning"))) else pure false); if __k_if_5 then (pure (Cover.Needs [T03, T397_ID])) else (if (!blocks_open) then (pure Cover.Sure) else (pure Cover.None))) else (pure Cover.None)))))) : KayoBody Unit Unit Empty Cover).run (fun _ => .timeout)
def __kayo_fn_rule_hits_head (th : Theory) (r : Rule) (h : String) (hs : (Option KoreSort)) : Bool :=
  (match r with | (Rule.Rule _ lhs _ _ _ _) => (match lhs with | (KorePattern.App (KoreApp.App f _ _)) => (f == h) | (KorePattern.ElemVar (KoreElemVar.ElemVar _ t)) => (hs == (Option.some t)) | _ => true))
def __kayo_fn_sym_result_sort (th : Theory) (h : String) : (Option KoreSort) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (th).syms h); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] _ r)) => (pure (Option.some r)) | _ => (pure Option.none))) : Id (Option KoreSort))
def __kayo_fn_universal_head_lhs (lhs : KorePattern) (h : String) : Outcome Bool :=
  ((match lhs with | (KorePattern.App (KoreApp.App f [] ps)) => (do let __k_sc_2 ← (if (f == h) then (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc x => (if acc then (pure (__kayo_fn_is_elem_var x)) else pure false)) __k_fi_1) else pure false); if __k_sc_2 then (do let __k_nb_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_var_keys lhs ([] : List String))); pure (__kayo_fn_repeats __k_arg_3)); pure (!__k_nb_4)) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_close_headsIn where
  | call_close_heads (th : Theory) (frontier : (List String)) (visited : (KayoSet String)) (acc : Cover) (steps : Int)
inductive kayo_close_headsOut where
  | ret_close_heads : Cover → kayo_close_headsOut
abbrev __kayo_req_close_heads {ε : Type} (th : Theory) (frontier : (List String)) (visited : (KayoSet String)) (acc : Cover) (steps : Int) : KayoBody kayo_close_headsIn kayo_close_headsOut ε Cover :=
  KayoBody.bind (KayoBody.request (.call_close_heads th frontier visited acc steps)) fun
    | .ret_close_heads v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_close_heads (th : Theory) (frontier : (List String)) (visited : (KayoSet String)) (acc : Cover) (steps : Int) : KayoBody kayo_close_headsIn kayo_close_headsOut Empty Cover :=
  (if (acc == Cover.None) then (pure Cover.None) else (match frontier with | [] => (pure acc) | (h :: rest) => (if (KayoSet.contains visited h) then ((__kayo_req_close_heads th rest visited acc steps)) else (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (steps <= (0 : Int))) then pure true else (pure (KayoSet.contains (th).funcs h))); if __k_sc_0 then pure true else (pure (KayoMap.contains (th).hooks h))); if __k_sc_1 then pure true else (pure (KayoMap.contains (th).coll_syms h))); if __k_if_2 then (pure Cover.None) else (let hs := (__kayo_fn_sym_result_sort th h); (do let __k_lv_7 ← (do let __k_fl_4 ← (pure (th).rules); kayoFilterMapGather (β := Rule) __k_fl_4 (fun __fold_el_1 => (let r := __fold_el_1; (pure (if (__kayo_fn_rule_hits_head th r h hs) then Option.some __fold_el_1 else Option.none))))); (let matching := __k_lv_7; (do let __k_lv_24 ← (do let __k_fl_8 ← (pure matching); let __k_fi_9 ← (pure (true, (Cover.None, ([] : List String)))); __k_fl_8.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_10 ← (pure __fold_acc); (let __k_p1_20 := (__k_lv_10).1; let __k_p2_21 := (__k_lv_10).2; (let good := __k_p1_20; (let __k_p1_22 := (__k_p2_21).1; let __k_p2_23 := (__k_p2_21).2; (let cov := __k_p1_22; (let ns := __k_p2_23; (let r := __fold_elem; (match r with | (Rule.Rule p lhs conds rhs posts _) => (do let __k_if_15 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (if (!good) then pure true else (pure (!(__kayo_fn_known_rule_prio p)))); if __k_sc_12 then pure true else (pure (conds != ([] : List KorePattern)))); if __k_sc_13 then pure true else (do let __k_nb_14 ← (KayoBody.lift (__kayo_fn_posts_always_hold th posts)); pure (!__k_nb_14))); if __k_if_15 then (pure (false, (Cover.None, ns))) else (match rhs with | (KorePattern.App (KoreApp.App rh [] _)) => (do let __k_lv_17 ← (do let __k_sc_16 ← (KayoBody.lift (__kayo_fn_universal_head_lhs lhs h)); if __k_sc_16 then pure true else (match lhs with | (KorePattern.ElemVar _) => (pure true) | _ => (pure false))); (let is_univ := __k_lv_17; (do let __k_lv_19 ← (if is_univ then (do let __k_arg_18 ← (KayoBody.lift (__kayo_fn_rule_cover th rhs)); pure (__kayo_fn_better_cover cov __k_arg_18)) else (pure cov)); (let cov2 := __k_lv_19; (pure (true, (cov2, (ns ++ [rh])))))))) | _ => (pure (false, (Cover.None, ns)))))))))))))) __k_fi_9); (let __k_p1_28 := (__k_lv_24).1; let __k_p2_29 := (__k_lv_24).2; (let ok := __k_p1_28; (let __k_p1_30 := (__k_p2_29).1; let __k_p2_31 := (__k_p2_29).2; (let best := __k_p1_30; (let nexts := __k_p2_31; (do let __k_if_25 ← (if (!ok) then pure true else (pure (best == Cover.None))); if __k_if_25 then (pure Cover.None) else (do let __k_arg_26 ← (KayoBody.lift (__kayo_fn_combine_cover acc best)); let __k_arg_27 ← (KayoLift.kLift (KayoInt.kSub steps (1 : Int))); (__kayo_req_close_heads th (rest ++ nexts) (KayoSet.insert visited h) __k_arg_26 __k_arg_27))))))))))))))))
def kayo_close_heads_body : kayo_close_headsIn → KayoBody kayo_close_headsIn kayo_close_headsOut Empty kayo_close_headsOut
  | .call_close_heads th frontier visited acc steps => do let v ← __kayo_body_close_heads th frontier visited acc steps; pure (.ret_close_heads v)
def kayo_close_heads_step (r : kayo_close_headsIn → Outcome kayo_close_headsOut) (s : kayo_close_headsIn) := (kayo_close_heads_body s).run r
theorem kayo_close_heads_fuel_mono : FuelMono (runFuel kayo_close_heads_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_close_heads_body)
def __kayo_fn_close_heads_fuel (fuel : Nat) (th : Theory) (frontier : (List String)) (visited : (KayoSet String)) (acc : Cover) (steps : Int) : Outcome Cover := do
  match ← runFuel kayo_close_heads_step fuel (.call_close_heads th frontier visited acc steps) with
  | .ret_close_heads v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_close_heads := @__kayo_fn_close_heads_fuel
def __kayo_fn_close_heads (th : Theory) (frontier : (List String)) (visited : (KayoSet String)) (acc : Cover) (steps : Int) : Outcome Cover := __kayo_fn_close_heads_fuel defaultFuel th frontier visited acc steps
end
def __kayo_fn_rule_sort_matches (th : Theory) (r : Rule) (s : KoreSort) : Outcome Bool :=
  ((match r with | (Rule.Rule _ lhs _ _ _ _) => (match lhs with | (KorePattern.ElemVar (KoreElemVar.ElemVar _ t)) => (pure (t == s)) | _ => (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms lhs)); pure (__k_cmp_0 == (Option.some s))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_universal_var_cover (th : Theory) (s : KoreSort) : Outcome Cover :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (pure (th).rules); kayoFilterMapGather (β := Rule) __k_fl_0 (fun __fold_el_1 => (let r := __fold_el_1; (do let __k_keep_3 ← (KayoBody.lift (__kayo_fn_rule_sort_matches th r s)); pure (if __k_keep_3 then Option.some __fold_el_1 else Option.none))))); (let relevant := __k_lv_4; (do let __k_lv_8 ← (do let __k_fl_5 ← (pure relevant); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc r => (if acc then (match r with | (Rule.Rule p _ conds _ posts _) => (do let __k_sc_7 ← (if (__kayo_fn_known_rule_prio p) then (pure (conds == ([] : List KorePattern))) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_posts_always_hold th posts)) else pure false)) else pure false)) __k_fi_6); (let clean := __k_lv_8; (if (!clean) then (pure Cover.None) else (do let __k_fl_9 ← (pure relevant); let __k_fi_10 ← (pure Cover.None); __k_fl_9.foldlM (fun acc r => (match r with | (Rule.Rule _ (KorePattern.ElemVar (KoreElemVar.ElemVar _ t)) [] rhs _ _) => (if (t == s) then (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_rule_cover th rhs)); pure (__kayo_fn_better_cover acc __k_arg_11)) else (pure acc)) | _ => (pure acc))) __k_fi_10)))))) : KayoBody Unit Unit Empty Cover).run (fun _ => .timeout)
def __kayo_fn_never_final_cover (th : Theory) (s : KorePattern) : Outcome Cover :=
  ((do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((th).rules == ([] : List Rule)) then pure true else (pure (th).equated_on)); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_no_step th s))); if __k_sc_1 then pure true else (KayoBody.lift (__kayo_fn_held th s))); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_holds_unwritten th s))); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_range_step_open th s))); if __k_if_4 then (pure Cover.None) else (do let __k_lv_6 ← (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_result_in (th).syms s)); (match __k_scrut_5 with | (Option.some so) => (KayoBody.lift (__kayo_fn_universal_var_cover th so)) | Option.none => (pure Cover.None))); (let by_var := __k_lv_6; (if (by_var != Cover.None) then (pure by_var) else (match s with | (KorePattern.App (KoreApp.App h [] _)) => (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd (Int.ofNat (UInt64.ofNat ((th).rules).length).toNat) (4 : Int))); KayoBody.lift (__kayo_fn_close_heads th [h] (KayoSet.empty : KayoSet String) Cover.Sure __k_arg_7)) | _ => (pure Cover.None)))))) : KayoBody Unit Unit Empty Cover).run (fun _ => .timeout)
@[expose] def __kayo_fn_sorted_prints (ps : (List KorePattern)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc p => (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_print_pat p)); KayoBody.lift (__kayo_fn_insert_sorted_uniq __k_arg_2 acc))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_reached_key (r : Reached) : Outcome String :=
  ((do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_sorted_prints (r).needs)); let __k_fi_1 ← (KayoBody.lift (__kayo_fn_print_pat (r).term)); __k_fl_0.foldlM (fun acc x => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc " ") x))) __k_fi_1) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_float_call (th : Theory) (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure (kayoStrStartsWith (KayoMap.getOr (th).hooks f "") "FLOAT.")) | _ => (pure false)) : Id Bool)
@[expose] section
inductive kayo_open_equalityIn where
  | call_open_equality (th : Theory) (p : KorePattern)
inductive kayo_open_equalityOut where
  | ret_open_equality : (Option KorePattern) → kayo_open_equalityOut
abbrev __kayo_req_open_equality {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_open_equalityIn kayo_open_equalityOut ε (Option KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_open_equality th p)) fun
    | .ret_open_equality v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_open_equality (th : Theory) (p : KorePattern) : KayoBody kayo_open_equalityIn kayo_open_equalityOut Empty (Option KorePattern) :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_scrut_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc x => (if (acc == Option.none) then ((__kayo_req_open_equality th x)) else (pure acc))) __k_fi_1); (match __k_scrut_2 with | (Option.some q) => (pure (Option.some q)) | Option.none => (let __k_scrut_3 := ((__kayo_fn_hook_of th f), ps); (match __k_scrut_3 with | ((Option.some key), (_ :: [_])) => (do let __k_if_6 ← (do let __k_sc_4 ← (if (key == "KEQUAL.eq") then pure true else (pure (key == "KEQUAL.ne"))); if __k_sc_4 then (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_dispatch th key f ss ps)); pure (__k_cmp_5 == HookOut.Unknown)) else pure false); if __k_if_6 then (pure (Option.some p)) else (pure Option.none)) | _ => (pure Option.none))))) | _ => (pure Option.none))
def kayo_open_equality_body : kayo_open_equalityIn → KayoBody kayo_open_equalityIn kayo_open_equalityOut Empty kayo_open_equalityOut
  | .call_open_equality th p => do let v ← __kayo_body_open_equality th p; pure (.ret_open_equality v)
def kayo_open_equality_step (r : kayo_open_equalityIn → Outcome kayo_open_equalityOut) (s : kayo_open_equalityIn) := (kayo_open_equality_body s).run r
theorem kayo_open_equality_fuel_mono : FuelMono (runFuel kayo_open_equality_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_open_equality_body)
def __kayo_fn_open_equality_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) := do
  match ← runFuel kayo_open_equality_step fuel (.call_open_equality th p) with
  | .ret_open_equality v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_open_equality := @__kayo_fn_open_equality_fuel
def __kayo_fn_open_equality (th : Theory) (p : KorePattern) : Outcome (Option KorePattern) := __kayo_fn_open_equality_fuel defaultFuel th p
end
@[expose] section
inductive kayo_replacedIn where
  | call_replaced (p : KorePattern) (x : KorePattern) (y : KorePattern)
inductive kayo_replacedOut where
  | ret_replaced : KorePattern → kayo_replacedOut
abbrev __kayo_req_replaced {ε : Type} (p : KorePattern) (x : KorePattern) (y : KorePattern) : KayoBody kayo_replacedIn kayo_replacedOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_replaced p x y)) fun
    | .ret_replaced v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_replaced (p : KorePattern) (x : KorePattern) (y : KorePattern) : KayoBody kayo_replacedIn kayo_replacedOut Empty KorePattern :=
  (if (p == x) then (pure y) else (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (do let __k_ca_5 ← (do let __k_ca_4 ← (do let __k_fl_0 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let q := __fold_el_1; (do let __k_item_3 ← ((__kayo_req_replaced q x y)); pure (Option.some __k_item_3))))); pure (KoreApp.App f ss __k_ca_4)); pure (KorePattern.App __k_ca_5)) | _ => (pure p)))
def kayo_replaced_body : kayo_replacedIn → KayoBody kayo_replacedIn kayo_replacedOut Empty kayo_replacedOut
  | .call_replaced p x y => do let v ← __kayo_body_replaced p x y; pure (.ret_replaced v)
def kayo_replaced_step (r : kayo_replacedIn → Outcome kayo_replacedOut) (s : kayo_replacedIn) := (kayo_replaced_body s).run r
theorem kayo_replaced_fuel_mono : FuelMono (runFuel kayo_replaced_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_replaced_body)
def __kayo_fn_replaced_fuel (fuel : Nat) (p : KorePattern) (x : KorePattern) (y : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_replaced_step fuel (.call_replaced p x y) with
  | .ret_replaced v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_replaced := @__kayo_fn_replaced_fuel
def __kayo_fn_replaced (p : KorePattern) (x : KorePattern) (y : KorePattern) : Outcome KorePattern := __kayo_fn_replaced_fuel defaultFuel p x y
end
@[expose] section
inductive kayo_split_equalityIn where
  | call_split_equality (th : Theory) (fuel : Int) (y : KorePattern)
inductive kayo_split_equalityOut where
  | ret_split_equality : (Option (List KorePattern)) → kayo_split_equalityOut
abbrev __kayo_req_split_equality {ε : Type} (th : Theory) (fuel : Int) (y : KorePattern) : KayoBody kayo_split_equalityIn kayo_split_equalityOut ε (Option (List KorePattern)) :=
  KayoBody.bind (KayoBody.request (.call_split_equality th fuel y)) fun
    | .ret_split_equality v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_split_equality (th : Theory) (fuel : Int) (y : KorePattern) : KayoBody kayo_split_equalityIn kayo_split_equalityOut Empty (Option (List KorePattern)) :=
  (do let __k_lv_0 ← (pure (__kayo_fn_unneeding y)); (let __k_p1_32 := (__k_lv_0).1; let __k_p2_33 := (__k_lv_0).2; (let x := __k_p1_32; (let ns := __k_p2_33; (do let __k_scrut_3 ← (do let __k_t1_1 ← (if (KayoMap.contains (th).readings UNNAMED) then (pure Option.none) else (KayoBody.lift (__kayo_fn_open_equality th x))); let __k_t2_2 ← (KayoBody.lift (__kayo_fn_result_in (th).syms x)); pure (__k_t1_1, __k_t2_2)); (match __k_scrut_3 with | ((Option.some (KorePattern.App (KoreApp.App f fs (a :: [b])))), (Option.some s)) => (let app := (KorePattern.App (KoreApp.App f fs [a, b])); (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_peeled th a b)); (let __k_p1_30 := (__k_lv_5).1; let __k_p2_31 := (__k_lv_5).2; (let l := __k_p1_30; (let r := __k_p2_31; (do let __k_if_6 ← (if (__kayo_fn_float_call th l) then pure true else (pure (__kayo_fn_float_call th r))); if __k_if_6 then (pure (Option.some [y])) else (do let __k_scrut_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_result_in (th).syms l)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_result_in (th).syms app)); pure (__k_t1_7, __k_t2_8)); (match __k_scrut_9 with | ((Option.some d), (Option.some bs)) => (let shared := (KorePattern.Ceil d s (KorePattern.And d [l, r])); (let same := ((__kayo_fn_hook_of th f) == (Option.some "KEQUAL.eq")); (do let __k_lv_16 ← (do let __k_el_13 ← (do let __k_t1_12 ← (KayoLift.kLift (__kayo_fn_encode bs (HVal.B (!same)))); pure (__k_t1_12, (KorePattern.Not s shared))); let __k_el_15 ← (do let __k_t1_14 ← (KayoLift.kLift (__kayo_fn_encode bs (HVal.B same))); pure (__k_t1_14, shared)); pure [__k_el_13, __k_el_15]); (let sides := __k_lv_16; (do let __k_fl_17 ← (pure sides); let __k_fi_18 ← (pure (Option.some ([] : List KorePattern))); __k_fl_17.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_20 ← (pure __fold_elem); (let __k_p1_28 := (__k_lv_20).1; let __k_p2_29 := (__k_lv_20).2; (let v := __k_p1_28; (let fact := __k_p2_29; (match acc with | Option.none => (pure acc) | (Option.some done) => (do let __k_scrut_22 ← (do let __k_arg_21 ← (KayoBody.lift (__kayo_fn_replaced x app v)); KayoBody.lift (__kayo_fn_norm th fuel __k_arg_21)); (match __k_scrut_22 with | ((Ev.Val z), _) => (if (__kayo_fn_is_bottom z) then (pure acc) else (do let __k_scrut_27 ← (do let __k_arg_26 ← (do let __k_arg_25 ← (do let __k_b_24 ← (do let __k_b_23 ← (KayoBody.lift (__kayo_fn_may_miss th app ([] : List KorePattern))); pure ([fact] ++ __k_b_23)); pure (ns ++ __k_b_24)); pure (__kayo_fn_needing z __k_arg_25)); (__kayo_req_split_equality th fuel __k_arg_26)); (match __k_scrut_27 with | (Option.some more) => (pure (Option.some (done ++ more))) | Option.none => (pure Option.none)))) | _ => (pure Option.none)))))))))) __k_fi_18))))) | _ => (pure Option.none))))))))) | _ => (pure (Option.some [y]))))))))
def kayo_split_equality_body : kayo_split_equalityIn → KayoBody kayo_split_equalityIn kayo_split_equalityOut Empty kayo_split_equalityOut
  | .call_split_equality th fuel y => do let v ← __kayo_body_split_equality th fuel y; pure (.ret_split_equality v)
def kayo_split_equality_step (r : kayo_split_equalityIn → Outcome kayo_split_equalityOut) (s : kayo_split_equalityIn) := (kayo_split_equality_body s).run r
theorem kayo_split_equality_fuel_mono : FuelMono (runFuel kayo_split_equality_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_split_equality_body)
def __kayo_fn_split_equality_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (y : KorePattern) : Outcome (Option (List KorePattern)) := do
  match ← runFuel kayo_split_equality_step fuel' (.call_split_equality th fuel y) with
  | .ret_split_equality v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_split_equality := @__kayo_fn_split_equality_fuel
def __kayo_fn_split_equality (th : Theory) (fuel : Int) (y : KorePattern) : Outcome (Option (List KorePattern)) := __kayo_fn_split_equality_fuel defaultFuel th fuel y
end
def __kayo_fn_split_all (th : Theory) (fuel : Int) (ys : (List KorePattern)) : Outcome (Option (List KorePattern)) :=
  ((do let __k_fl_0 ← (pure ys); let __k_fi_1 ← (pure (Option.some ([] : List KorePattern))); __k_fl_0.foldlM (fun acc y => (do let __k_scrut_3 ← (do let __k_t2_2 ← (KayoBody.lift (__kayo_fn_split_equality th fuel y)); pure (acc, __k_t2_2)); (match __k_scrut_3 with | ((Option.some done), (Option.some more)) => (pure (Option.some (done ++ more))) | _ => (pure Option.none)))) __k_fi_1) : KayoBody Unit Unit Empty (Option (List KorePattern))).run (fun _ => .timeout)
@[expose] def __kayo_fn_definedness (th : Theory) (of : KorePattern) (ts : (List KorePattern)) : Outcome (List KorePattern) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_result_in (th).syms of)); (match __k_scrut_0 with | Option.none => (pure ([] : List KorePattern)) | (Option.some s) => (do let __k_fl_1 ← (pure ts); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let t := __fold_el_1; (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_result_in (th).syms t)); (match __k_scrut_4 with | (Option.some d) => (do let __k_arg_6 ← (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_respell_floats th t)); pure (KorePattern.Ceil d s __k_ca_5)); pure (Option.some __k_arg_6)) | Option.none => (pure Option.none)))))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
@[expose] section
inductive kayo_resortedIn where
  | call_resorted (s : KoreSort) (c : KorePattern)
inductive kayo_resortedOut where
  | ret_resorted : KorePattern → kayo_resortedOut
abbrev __kayo_req_resorted {ε : Type} (s : KoreSort) (c : KorePattern) : KayoBody kayo_resortedIn kayo_resortedOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_resorted s c)) fun
    | .ret_resorted v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resorted (s : KoreSort) (c : KorePattern) : KayoBody kayo_resortedIn kayo_resortedOut Empty KorePattern :=
  (match c with | (KorePattern.Not _ x) => (do let __k_ca_0 ← ((__kayo_req_resorted s x)); pure (KorePattern.Not s __k_ca_0)) | (KorePattern.Ceil a _ x) => (pure (KorePattern.Ceil a s x)) | _ => (pure c))
def kayo_resorted_body : kayo_resortedIn → KayoBody kayo_resortedIn kayo_resortedOut Empty kayo_resortedOut
  | .call_resorted s c => do let v ← __kayo_body_resorted s c; pure (.ret_resorted v)
def kayo_resorted_step (r : kayo_resortedIn → Outcome kayo_resortedOut) (s : kayo_resortedIn) := (kayo_resorted_body s).run r
theorem kayo_resorted_fuel_mono : FuelMono (runFuel kayo_resorted_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resorted_body)
def __kayo_fn_resorted_fuel (fuel : Nat) (s : KoreSort) (c : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_resorted_step fuel (.call_resorted s c) with
  | .ret_resorted v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resorted := @__kayo_fn_resorted_fuel
def __kayo_fn_resorted (s : KoreSort) (c : KorePattern) : Outcome KorePattern := __kayo_fn_resorted_fuel defaultFuel s c
end
def __kayo_fn_stated_need (p : KorePattern) : Bool :=
  (match p with | (KorePattern.App _) => false | (KorePattern.Dv _ _) => false | _ => true)
def __kayo_fn_unmet_need (s : KoreSort) (c : KorePattern) : Outcome KorePattern :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_resorted s c)); (match __k_scrut_0 with | (KorePattern.Not _ x) => (pure x) | x => (pure (KorePattern.Not s x)))) : KayoBody Unit Unit Empty KorePattern).run (fun _ => .timeout)
def __kayo_fn_split_final (th : Theory) (r : Reached) (xs : (List KorePattern)) : Outcome (List Reached) :=
  ((do let __k_lv_2 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_may_miss th (r).term ([] : List KorePattern))); let __k_b_1 ← (if (KayoMap.contains (th).readings UNNAMED) then (pure ([] : List KorePattern)) else (KayoBody.lift (__kayo_fn_absent_parts th (r).term ([] : List KorePattern)))); pure (__k_a_0 ++ __k_b_1)); (let had := __k_lv_2; (do let __k_lv_19 ← (do let __k_fl_3 ← (pure xs); kayoFilterMapGather (β := (List KorePattern)) __k_fl_3 (fun __fold_el_1 => (let y := __fold_el_1; (do let __k_item_18 ← (do let __k_lv_6 ← (pure (__kayo_fn_unneeding y)); (let __k_p1_16 := (__k_lv_6).1; let __k_p2_17 := (__k_lv_6).2; (let x := __k_p1_16; (let ns := __k_p2_17; (do let __k_lv_8 ← (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_may_miss th x ([] : List KorePattern))); pure (ns ++ __k_b_7)); (let seen := __k_lv_8; (do let __k_lv_10 ← (if (KayoMap.contains (th).readings UNNAMED) then (pure seen) else (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_absent_parts th x ([] : List KorePattern))); pure (seen ++ __k_b_9))); (let all := __k_lv_10; (do let __k_fl_11 ← (pure all); kayoFilterMapGather (β := KorePattern) __k_fl_11 (fun __fold_el_3 => (let t := __fold_el_3; (do let __k_keep_15 ← (do let __k_nb_14 ← (KayoBody.lift (__kayo_fn_has_absent had t)); pure (!__k_nb_14)); pure (if __k_keep_15 then Option.some __fold_el_3 else Option.none))))))))))))); pure (Option.some __k_item_18))))); (let news := __k_lv_19; (do let __k_scrut_20 ← (KayoBody.lift (__kayo_fn_result_in (th).syms (r).term)); (match __k_scrut_20 with | (Option.some s) => (do let __k_if_23 ← (if ((__kayo_fn_reading th "rule-blocks-with-undefined-result") == (Option.some "undefined-rhs-does-not-block")) then (do let __k_fl_21 ← (pure news); let __k_fi_22 ← (pure (xs != ([] : List KorePattern))); __k_fl_21.foldlM (fun acc ts => (if acc then (pure (ts != ([] : List KorePattern))) else pure false)) __k_fi_22) else pure false); if __k_if_23 then (do let __k_lv_42 ← (do let __k_fl_24 ← (pure news); kayoFilterMapGather (β := KorePattern) __k_fl_24 (fun __fold_el_5 => (let ts := __fold_el_5; (do let __k_item_41 ← (do let __k_scrut_40 ← (do let __k_a_31 ← (do let __k_arg_30 ← (do let __k_fl_27 ← (pure ts); kayoFilterMapGather (β := KorePattern) __k_fl_27 (fun __fold_el_7 => (let c := __fold_el_7; (pure (if (!(__kayo_fn_stated_need c)) then Option.some __fold_el_7 else Option.none))))); KayoBody.lift (__kayo_fn_definedness th (r).term __k_arg_30)); let __k_b_39 ← (do let __k_fl_32 ← (do let __k_fl_34 ← (pure ts); kayoFilterMapGather (β := KorePattern) __k_fl_34 (fun __fold_el_9 => (let c := __fold_el_9; (pure (if (__kayo_fn_stated_need c) then Option.some __fold_el_9 else Option.none))))); kayoFilterMapGather (β := KorePattern) __k_fl_32 (fun __fold_el_11 => (let c := __fold_el_11; (do let __k_item_38 ← (KayoBody.lift (__kayo_fn_resorted s c)); pure (Option.some __k_item_38))))); pure (__k_a_31 ++ __k_b_39)); (match __k_scrut_40 with | [c] => (KayoBody.lift (__kayo_fn_unmet_need s c)) | cs => (pure (KorePattern.Not s (KorePattern.And s cs))))); pure (Option.some __k_item_41))))); (let held_off := __k_lv_42; (do let __k_if_45 ← (do let __k_fl_43 ← (pure held_off); let __k_fi_44 ← (pure false); __k_fl_43.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_has_pat held_off (KorePattern.Not s x))))) __k_fi_44); if __k_if_45 then (pure ([] : List Reached)) else (pure [({ term := (r).term, needs := ((r).needs ++ held_off) } : Reached)])))) else (pure ([] : List Reached))) | Option.none => (pure ([] : List Reached)))))))) : KayoBody Unit Unit Empty (List Reached)).run (fun _ => .timeout)
def __kayo_fn_splits_raw (th : Theory) (xs : (List KorePattern)) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (KayoMap.contains (th).readings UNNAMED) then (pure ((__kayo_fn_reading th "rule-blocks-with-undefined-result") == (Option.some "undefined-rhs-does-not-block"))) else pure false); if __k_sc_0 then (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_loose_raw_terms th true x ([] : List KorePattern))); pure (__k_cmp_3 != ([] : List KorePattern))))) __k_fi_2) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unwritten_ticket (th : Theory) (xs : (List KorePattern)) (one : String) : Outcome String :=
  ((do let __k_if_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (do let __k_cmp_3 ← (do let __k_l_2 ← (KayoBody.lift (__kayo_fn_unwritten_sorts th x ([] : List KoreSort))); pure (UInt64.ofNat (__k_l_2).length)); pure (decide (__k_cmp_3 >= (2 : UInt64)))))) __k_fi_1); if __k_if_4 then (pure "coll-unwritten") else (pure one)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_exploreIn where
  | call_explore (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int)
inductive kayo_exploreOut where
  | ret_explore : Explored → kayo_exploreOut
abbrev __kayo_req_explore {ε : Type} (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) : KayoBody kayo_exploreIn kayo_exploreOut ε Explored :=
  KayoBody.bind (KayoBody.request (.call_explore th fuel queue seen finals budget)) fun
    | .ret_explore v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_explore (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) : KayoBody kayo_exploreIn kayo_exploreOut Empty Explored :=
  (match queue with | [] => (pure (Explored.Done finals)) | (here :: rest) => (let s := (here).term; (if (decide (budget <= (0 : Int))) then (pure (Explored.Halt (__kayo_fn_unsupported "budget"))) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_never_final_cover th s)); (match __k_scrut_1 with | (Cover.Sure ) => ((__kayo_req_explore th fuel rest seen finals budget)) | (Cover.Needs ids) => (pure (Explored.Halt (KoreEnd.Open ids))) | (Cover.None ) => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_step_needing th fuel s)); (match __k_scrut_2 with | ((StepOut.Halt e), _) => (pure (Explored.Halt e)) | ((StepOut.Final ), fl) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_explore th fl rest seen (finals ++ [here]) __k_arg_3)) | ((StepOut.Succ ys0), fl) => (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_split_all th fl ys0)); (let parted := __k_lv_4; (do let __k_lv_5 ← (match parted with | (Option.some zs) => (pure zs) | Option.none => (pure ([] : List KorePattern))); (let ys := __k_lv_5; (do let __k_lv_13 ← (do let __k_fl_6 ← (pure ys); kayoFilterMapGather (β := KorePattern) __k_fl_6 (fun __fold_el_1 => (let y := __fold_el_1; (do let __k_item_12 ← (do let __k_lv_9 ← (pure (__kayo_fn_unneeding y)); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let x := __k_p1_10; (pure x)))); pure (Option.some __k_item_12))))); (let xs := __k_lv_13; (if (parted == Option.none) then (pure (Explored.Halt (__kayo_fn_unsupported "undecided-condition"))) else (do let __k_if_14 ← (KayoBody.lift (__kayo_fn_splits_raw th xs)); if __k_if_14 then (pure (Explored.Halt (__kayo_fn_unsupported "residual-dropped"))) else (do let __k_if_19 ← (do let __k_sc_16 ← (do let __k_sc_15 ← (if (th).explicit then (KayoBody.lift (__kayo_fn_holds_unwritten th s)) else pure false); if __k_sc_15 then (pure (__kayo_fn_head_stated th s)) else pure false); if __k_sc_16 then pure true else (do let __k_fl_17 ← (pure xs); let __k_fi_18 ← (pure false); __k_fl_17.foldlM (fun acc x => (if acc then pure true else (KayoBody.lift (__kayo_fn_range_step_open th x)))) __k_fi_18)); if __k_if_19 then (do let __k_ca_21 ← (do let __k_arg_20 ← (KayoBody.lift (__kayo_fn_unwritten_ticket th (xs ++ [s]) "unwritten-step")); pure (__kayo_fn_unsupported __k_arg_20)); pure (Explored.Halt __k_ca_21)) else (do let __k_lv_24 ← (do let __k_fl_22 ← (KayoBody.lift (__kayo_fn_may_miss th s ([] : List KorePattern))); let __k_fi_23 ← (pure (here).needs); __k_fl_22.foldlM (fun acc t => (pure (__kayo_fn_noted t acc))) __k_fi_23); (let needs := __k_lv_24; (do let __k_lv_25 ← (if (KayoMap.contains (th).readings UNNAMED) then (KayoBody.lift (__kayo_fn_loose_raw_terms th false s ([] : List KorePattern))) else (KayoBody.lift (__kayo_fn_absent_parts th s ([] : List KorePattern)))); (let gone := __k_lv_25; (do let __k_lv_44 ← (do let __k_fl_26 ← (pure ys); let __k_fi_27 ← (pure (([] : List Reached), seen)); __k_fl_26.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_28 ← (pure __fold_acc); (let __k_p1_42 := (__k_lv_28).1; let __k_p2_43 := (__k_lv_28).2; (let acc := __k_p1_42; (let sn := __k_p2_43; (let y := __fold_elem; (do let __k_lv_30 ← (pure (__kayo_fn_unneeding y)); (let __k_p1_40 := (__k_lv_30).1; let __k_p2_41 := (__k_lv_30).2; (let x := __k_p1_40; (let ns := __k_p2_41; (do let __k_lv_33 ← (if (gone == ([] : List KorePattern)) then (pure ns) else (do let __k_b_32 ← (do let __k_arg_31 ← (if (KayoMap.contains (th).readings UNNAMED) then (KayoBody.lift (__kayo_fn_loose_raw_terms th false x ([] : List KorePattern))) else (KayoBody.lift (__kayo_fn_absent_parts th x ([] : List KorePattern)))); KayoBody.lift (__kayo_fn_lost_parts gone __k_arg_31)); pure (ns ++ __k_b_32))); (let lost := __k_lv_33; (do let __k_lv_38 ← (do let __k_sf_37 ← (do let __k_fl_34 ← (pure lost); let __k_fi_35 ← (pure needs); __k_fl_34.foldlM (fun a t => (do let __k_if_36 ← (KayoBody.lift (__kayo_fn_has_absent a t)); if __k_if_36 then (pure a) else (pure (a ++ [t])))) __k_fi_35); pure ({ term := x, needs := __k_sf_37 } : Reached)); (let next := __k_lv_38; (do let __k_lv_39 ← (KayoBody.lift (__kayo_fn_reached_key next)); (let key := __k_lv_39; (if (KayoSet.contains sn key) then (pure (acc, sn)) else (pure ((acc ++ [next]), (KayoSet.insert sn key)))))))))))))))))))) __k_fi_27); (let __k_p1_48 := (__k_lv_44).1; let __k_p2_49 := (__k_lv_44).2; (let fresh := __k_p1_48; (let seen2 := __k_p2_49; (do let __k_arg_46 ← (do let __k_b_45 ← (KayoBody.lift (__kayo_fn_split_final th here ys)); pure (finals ++ __k_b_45)); let __k_arg_47 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_explore th fl (rest ++ fresh) seen2 __k_arg_46 __k_arg_47))))))))))))))))))))))))))
def kayo_explore_body : kayo_exploreIn → KayoBody kayo_exploreIn kayo_exploreOut Empty kayo_exploreOut
  | .call_explore th fuel queue seen finals budget => do let v ← __kayo_body_explore th fuel queue seen finals budget; pure (.ret_explore v)
def kayo_explore_step (r : kayo_exploreIn → Outcome kayo_exploreOut) (s : kayo_exploreIn) := (kayo_explore_body s).run r
theorem kayo_explore_fuel_mono : FuelMono (runFuel kayo_explore_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_explore_body)
def __kayo_fn_explore_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) : Outcome Explored := do
  match ← runFuel kayo_explore_step fuel' (.call_explore th fuel queue seen finals budget) with
  | .ret_explore v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_explore := @__kayo_fn_explore_fuel
def __kayo_fn_explore (th : Theory) (fuel : Int) (queue : (List Reached)) (seen : (KayoSet String)) (finals : (List Reached)) (budget : Int) : Outcome Explored := __kayo_fn_explore_fuel defaultFuel th fuel queue seen finals budget
end
@[expose] section
inductive kayo_facts_holdIn where
  | call_facts_hold (th : Theory) (fuel : Int) (facts : (List KorePattern))
inductive kayo_facts_holdOut where
  | ret_facts_hold : Bool → kayo_facts_holdOut
abbrev __kayo_req_facts_hold {ε : Type} (th : Theory) (fuel : Int) (facts : (List KorePattern)) : KayoBody kayo_facts_holdIn kayo_facts_holdOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_facts_hold th fuel facts)) fun
    | .ret_facts_hold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_facts_hold (th : Theory) (fuel : Int) (facts : (List KorePattern)) : KayoBody kayo_facts_holdIn kayo_facts_holdOut Empty Bool :=
  (match facts with | [] => (pure true) | (p :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm th fuel p)); (match __k_scrut_0 with | ((Ev.Val _), fl) => ((__kayo_req_facts_hold th fl rest)) | ((Ev.Stop e), fl) => (match p with | (KorePattern.App (KoreApp.App f _ (x :: [y]))) => (do let __k_if_2 ← (if ((__kayo_fn_hook_of th f) == (Option.some "KEQUAL.eq")) then (do let __k_sc_1 ← (if (e == (__kayo_fn_unsupported "hook:KEQUAL.eq")) then pure true else (pure (e == (__kayo_fn_unsupported UNDECIDED_MATCH)))); if __k_sc_1 then pure true else (pure (e == (KoreEnd.Open [T13])))) else pure false); if __k_if_2 then (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_norm th fl x)); (match __k_scrut_3 with | ((Ev.Stop (KoreEnd.Open [id])), fl1) => (if (id == T13) then ((__kayo_req_facts_hold th fl1 rest)) else pure false) | ((Ev.Val vx), fl1) => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_norm th fl1 y)); (match __k_scrut_4 with | ((Ev.Stop (KoreEnd.Open [id])), fl2) => (if (id == T13) then ((__kayo_req_facts_hold th fl2 rest)) else pure false) | ((Ev.Val vy), fl2) => (do let __k_sc_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_same_value th vx vy)); pure (__k_cmp_5 != (Option.some false))); if __k_sc_6 then ((__kayo_req_facts_hold th fl2 rest)) else pure false) | _ => (pure false))) | _ => (pure false))) else (pure false)) | _ => (pure false)))))
def kayo_facts_hold_body : kayo_facts_holdIn → KayoBody kayo_facts_holdIn kayo_facts_holdOut Empty kayo_facts_holdOut
  | .call_facts_hold th fuel facts => do let v ← __kayo_body_facts_hold th fuel facts; pure (.ret_facts_hold v)
def kayo_facts_hold_step (r : kayo_facts_holdIn → Outcome kayo_facts_holdOut) (s : kayo_facts_holdIn) := (kayo_facts_hold_body s).run r
theorem kayo_facts_hold_fuel_mono : FuelMono (runFuel kayo_facts_hold_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_facts_hold_body)
def __kayo_fn_facts_hold_fuel (fuel' : Nat) (th : Theory) (fuel : Int) (facts : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_facts_hold_step fuel' (.call_facts_hold th fuel facts) with
  | .ret_facts_hold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_facts_hold := @__kayo_fn_facts_hold_fuel
def __kayo_fn_facts_hold (th : Theory) (fuel : Int) (facts : (List KorePattern)) : Outcome Bool := __kayo_fn_facts_hold_fuel defaultFuel th fuel facts
end
@[expose] section
inductive kayo_unread_callsIn where
  | call_unread_calls (th : Theory) (p : KorePattern) (acc : (List String))
inductive kayo_unread_callsOut where
  | ret_unread_calls : (List String) → kayo_unread_callsOut
abbrev __kayo_req_unread_calls {ε : Type} (th : Theory) (p : KorePattern) (acc : (List String)) : KayoBody kayo_unread_callsIn kayo_unread_callsOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_unread_calls th p acc)) fun
    | .ret_unread_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unread_calls (th : Theory) (p : KorePattern) (acc : (List String)) : KayoBody kayo_unread_callsIn kayo_unread_callsOut Empty (List String) :=
  (match p with | (KorePattern.App (KoreApp.App f ss ps)) => (let __k_scrut_0 := (__kayo_fn_hook_of th f); (match __k_scrut_0 with | (Option.some key) => (do let __k_if_7 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (if (!(__kayo_fn_is_coll_ctor key)) then (pure (!(KayoSet.contains (th).total f))) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_range_kept th p)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_dispatch th key f ss ps)); pure (__kayo_fn_stands_out th key __k_arg_6)) else pure false); if __k_if_7 then (KayoBody.lift (__kayo_fn_cite [T03] acc)) else (do let __k_fl_8 ← (pure ps); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a x => ((__kayo_req_unread_calls th x a))) __k_fi_9)) | Option.none => (do let __k_fl_10 ← (pure ps); let __k_fi_11 ← (pure acc); __k_fl_10.foldlM (fun a x => ((__kayo_req_unread_calls th x a))) __k_fi_11))) | _ => (pure acc))
def kayo_unread_calls_body : kayo_unread_callsIn → KayoBody kayo_unread_callsIn kayo_unread_callsOut Empty kayo_unread_callsOut
  | .call_unread_calls th p acc => do let v ← __kayo_body_unread_calls th p acc; pure (.ret_unread_calls v)
def kayo_unread_calls_step (r : kayo_unread_callsIn → Outcome kayo_unread_callsOut) (s : kayo_unread_callsIn) := (kayo_unread_calls_body s).run r
theorem kayo_unread_calls_fuel_mono : FuelMono (runFuel kayo_unread_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unread_calls_body)
def __kayo_fn_unread_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (acc : (List String)) : Outcome (List String) := do
  match ← runFuel kayo_unread_calls_step fuel (.call_unread_calls th p acc) with
  | .ret_unread_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unread_calls := @__kayo_fn_unread_calls_fuel
def __kayo_fn_unread_calls (th : Theory) (p : KorePattern) (acc : (List String)) : Outcome (List String) := __kayo_fn_unread_calls_fuel defaultFuel th p acc
end
def __kayo_fn_world_points (th : Theory) (start : KorePattern) (r : Reached) (acc : (List String)) : Outcome (List String) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_may_miss th start ([] : List KorePattern))); (let had := __k_lv_0; (do let __k_lv_6 ← (do let __k_fl_1 ← (pure (r).needs); kayoFilterMapGather (β := KorePattern) __k_fl_1 (fun __fold_el_1 => (let q := __fold_el_1; (do let __k_keep_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_held_within had q)); pure (!__k_nb_4)); pure (if __k_keep_5 then Option.some __fold_el_1 else Option.none))))); (let made := __k_lv_6; (let blocks := (!(KayoMap.contains (th).readings "rule-blocks-with-undefined-result")); (do let __k_lv_13 ← (do let __k_fl_8 ← (pure made); let __k_fi_9 ← (pure acc); __k_fl_8.foldlM (fun a q => (do let __k_arg_12 ← (do let __k_if_11 ← (if blocks then (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_may_miss th q ([] : List KorePattern))); pure (__k_cmp_10 == [q])) else pure false); if __k_if_11 then (KayoBody.lift (__kayo_fn_cite [T03, T13] a)) else (pure a)); KayoBody.lift (__kayo_fn_unread_calls th q __k_arg_12))) __k_fi_9); (let gone := __k_lv_13; (if ((r).term == start) then (pure gone) else (KayoBody.lift (__kayo_fn_unread_calls th (r).term gone)))))))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
def __kayo_fn_open_world (th : Theory) (start : KorePattern) (rs : (List Reached)) : Outcome (List String) :=
  ((do let __k_if_0 ← (if (th).explicit then (pure (!(KayoMap.contains (th).readings UNNAMED))) else pure false); if __k_if_0 then (do let __k_fl_1 ← (pure rs); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun acc r => (KayoBody.lift (__kayo_fn_world_points th start r acc))) __k_fi_2) else (pure ([] : List String))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] section
inductive kayo_settlesIn where
  | call_settles (th : Theory) (p : KorePattern)
inductive kayo_settlesOut where
  | ret_settles : Bool → kayo_settlesOut
abbrev __kayo_req_settles {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_settlesIn kayo_settlesOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_settles th p)) fun
    | .ret_settles v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settles (th : Theory) (p : KorePattern) : KayoBody kayo_settlesIn kayo_settlesOut Empty Bool :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_0 with | ((Ev.Val u), _) => (do let __k_sc_4 ← (do let __k_sc_2 ← (if (!(__kayo_fn_is_bottom u)) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_may_miss th u ([] : List KorePattern))); pure (__k_cmp_1 == ([] : List KorePattern))) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_held th u)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then (do let __k_sc_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_may_miss th p ([] : List KorePattern))); pure (__k_cmp_5 != ([] : List KorePattern))); if __k_sc_6 then pure true else (if (u != p) then (KayoBody.lift (__kayo_fn_stated_valued th u)) else pure false)) else pure false) | _ => (pure false)))
def kayo_settles_body : kayo_settlesIn → KayoBody kayo_settlesIn kayo_settlesOut Empty kayo_settlesOut
  | .call_settles th p => do let v ← __kayo_body_settles th p; pure (.ret_settles v)
def kayo_settles_step (r : kayo_settlesIn → Outcome kayo_settlesOut) (s : kayo_settlesIn) := (kayo_settles_body s).run r
theorem kayo_settles_fuel_mono : FuelMono (runFuel kayo_settles_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settles_body)
def __kayo_fn_settles_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_settles_step fuel (.call_settles th p) with
  | .ret_settles v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settles := @__kayo_fn_settles_fuel
def __kayo_fn_settles (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_settles_fuel defaultFuel th p
end
def __kayo_fn_self_cast (f : String) (fs : (List KoreSort)) : Bool :=
  Id.run ((if (f == "inj") then (match fs with | (a :: [b]) => (pure (a == b)) | _ => (pure false)) else pure false) : Id Bool)
@[expose] section
inductive kayo_unsure_partsIn where
  | call_unsure_parts (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern))
inductive kayo_unsure_partsOut where
  | ret_unsure_parts : (List KorePattern) → kayo_unsure_partsOut
abbrev __kayo_req_unsure_parts {ε : Type} (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : KayoBody kayo_unsure_partsIn kayo_unsure_partsOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_unsure_parts th p inside acc)) fun
    | .ret_unsure_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_unsure_parts (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : KayoBody kayo_unsure_partsIn kayo_unsure_partsOut Empty (List KorePattern) :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_if_4 ← (if inside then (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_held th p)); if __k_sc_0 then pure true else (do let __k_sc_2 ← (if (__kayo_fn_float_sort th s) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_literal_datum th raw)); pure (__k_cmp_1 == Option.none)) else pure false); if __k_sc_2 then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_nan_items_same raw raw)); pure (__k_cmp_3 == Option.none)) else pure false)) else pure false); if __k_if_4 then (pure (__kayo_fn_noted p acc)) else (pure acc)) | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_if_14 ← (if inside then (do let __k_sc_7 ← (do let __k_sc_6 ← (do let __k_cmp_5 ← (KayoBody.lift (__kayo_fn_may_miss th p ([] : List KorePattern))); pure (__k_cmp_5 == [p])); if __k_sc_6 then pure true else (pure (__kayo_fn_self_cast f fs))); if __k_sc_7 then pure true else (do let __k_sc_12 ← (do let __k_sc_10 ← (do let __k_sc_8 ← (if (f != "inj") then (pure (KayoSet.contains (th).uncounted_terms f)) else pure false); if __k_sc_8 then (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_linked_cast th f fs)); pure (!__k_nb_9)) else pure false); if __k_sc_10 then (do let __k_nb_11 ← (KayoBody.lift (__kayo_fn_stated_valued th p)); pure (!__k_nb_11)) else pure false); if __k_sc_12 then (do let __k_nb_13 ← (KayoBody.lift (__kayo_fn_one_value th p)); pure (!__k_nb_13)) else pure false)) else pure false); if __k_if_14 then (pure (__kayo_fn_noted p acc)) else (do let __k_lv_16 ← (if inside then pure true else (let __k_scrut_15 := (__kayo_fn_hook_of th f); (match __k_scrut_15 with | (Option.some key) => (pure (!(__kayo_fn_is_coll_ctor key))) | Option.none => (pure false)))); (let below := __k_lv_16; (do let __k_fl_17 ← (pure ps); let __k_fi_18 ← (pure acc); __k_fl_17.foldlM (fun a x => ((__kayo_req_unsure_parts th x below a))) __k_fi_18)))) | _ => (pure acc))
def kayo_unsure_parts_body : kayo_unsure_partsIn → KayoBody kayo_unsure_partsIn kayo_unsure_partsOut Empty kayo_unsure_partsOut
  | .call_unsure_parts th p inside acc => do let v ← __kayo_body_unsure_parts th p inside acc; pure (.ret_unsure_parts v)
def kayo_unsure_parts_step (r : kayo_unsure_partsIn → Outcome kayo_unsure_partsOut) (s : kayo_unsure_partsIn) := (kayo_unsure_parts_body s).run r
theorem kayo_unsure_parts_fuel_mono : FuelMono (runFuel kayo_unsure_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_unsure_parts_body)
def __kayo_fn_unsure_parts_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := do
  match ← runFuel kayo_unsure_parts_step fuel (.call_unsure_parts th p inside acc) with
  | .ret_unsure_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unsure_parts := @__kayo_fn_unsure_parts_fuel
def __kayo_fn_unsure_parts (th : Theory) (p : KorePattern) (inside : Bool) (acc : (List KorePattern)) : Outcome (List KorePattern) := __kayo_fn_unsure_parts_fuel defaultFuel th p inside acc
end
@[expose] section
inductive kayo_parts_lostIn where
  | call_parts_lost (th : Theory) (start : KorePattern) (v : KorePattern)
inductive kayo_parts_lostOut where
  | ret_parts_lost : Bool → kayo_parts_lostOut
abbrev __kayo_req_parts_lost {ε : Type} (th : Theory) (start : KorePattern) (v : KorePattern) : KayoBody kayo_parts_lostIn kayo_parts_lostOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_parts_lost th start v)) fun
    | .ret_parts_lost v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parts_lost (th : Theory) (start : KorePattern) (v : KorePattern) : KayoBody kayo_parts_lostIn kayo_parts_lostOut Empty Bool :=
  (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_unsure_parts th start false ([] : List KorePattern))); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (do let __k_sc_3 ← (do let __k_nb_2 ← (if (v == p) then pure true else (KayoBody.lift (__kayo_fn_strictly_inside p v))); pure (!__k_nb_2)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_settles th p)); pure (!__k_nb_4)) else pure false))) __k_fi_1)
def kayo_parts_lost_body : kayo_parts_lostIn → KayoBody kayo_parts_lostIn kayo_parts_lostOut Empty kayo_parts_lostOut
  | .call_parts_lost th start v => do let v ← __kayo_body_parts_lost th start v; pure (.ret_parts_lost v)
def kayo_parts_lost_step (r : kayo_parts_lostIn → Outcome kayo_parts_lostOut) (s : kayo_parts_lostIn) := (kayo_parts_lost_body s).run r
theorem kayo_parts_lost_fuel_mono : FuelMono (runFuel kayo_parts_lost_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parts_lost_body)
def __kayo_fn_parts_lost_fuel (fuel : Nat) (th : Theory) (start : KorePattern) (v : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_parts_lost_step fuel (.call_parts_lost th start v) with
  | .ret_parts_lost v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parts_lost := @__kayo_fn_parts_lost_fuel
def __kayo_fn_parts_lost (th : Theory) (start : KorePattern) (v : KorePattern) : Outcome Bool := __kayo_fn_parts_lost_fuel defaultFuel th start v
end
def __kayo_fn_closed_finals (th : Theory) (finals : (List KorePattern)) : Outcome KoreEnd :=
  ((do let __k_fl_0 ← (pure finals); let __k_fi_1 ← (pure (KoreEnd.Finals ([] : List KorePattern))); __k_fl_0.foldlM (fun acc f => (do let __k_scrut_3 ← (do let __k_t2_2 ← (KayoBody.lift (__kayo_fn_result_in (th).syms f)); pure (acc, __k_t2_2)); (match __k_scrut_3 with | ((KoreEnd.Finals ps), (Option.some s)) => (do let __k_if_4 ← (KayoBody.lift (__kayo_fn_stuck_function th f)); if __k_if_4 then (pure (__kayo_fn_unsupported "symbolic")) else (do let __k_ca_6 ← (do let __k_e_5 ← (KayoBody.lift (__kayo_fn_closed_final s f)); pure (ps ++ [__k_e_5])); pure (KoreEnd.Finals __k_ca_6))) | _ => (pure (__kayo_fn_unsupported "symbolic"))))) __k_fi_1) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] def __kayo_fn_finals_end (th : Theory) (raw_finals : (List KorePattern)) : Outcome KoreEnd :=
  ((do let __k_lv_6 ← (do let __k_arg_5 ← (do let __k_fl_0 ← (pure raw_finals); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let f := __fold_el_1; (do let __k_item_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_respell_floats th f)); KayoBody.lift (__kayo_fn_canon th __k_arg_3)); pure (Option.some __k_item_4))))); pure (__kayo_fn_unique_pats __k_arg_5)); (let finals := __k_lv_6; (do let __k_if_12 ← (do let __k_fl_7 ← (pure finals); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun acc f => (if acc then pure true else (do let __k_sc_9 ← (KayoBody.lift (__kayo_fn_has_vars f)); if __k_sc_9 then (do let __k_sc_11 ← (do let __k_nb_10 ← (KayoBody.lift (__kayo_fn_only_marked f)); pure (!__k_nb_10)); if __k_sc_11 then pure true else (KayoBody.lift (__kayo_fn_varied_call th f))) else pure false))) __k_fi_8); if __k_if_12 then (pure (__kayo_fn_unsupported "symbolic")) else (do let __k_if_15 ← (do let __k_fl_13 ← (pure finals); let __k_fi_14 ← (pure false); __k_fl_13.foldlM (fun acc f => (if acc then pure true else (KayoBody.lift (__kayo_fn_has_fresh f)))) __k_fi_14); if __k_if_15 then (KayoBody.lift (__kayo_fn_closed_finals th finals)) else (do let __k_if_18 ← (do let __k_fl_16 ← (pure finals); let __k_fi_17 ← (pure false); __k_fl_16.foldlM (fun acc f => (if acc then pure true else (KayoBody.lift (__kayo_fn_stuck_function th f)))) __k_fi_17); if __k_if_18 then (let __k_scrut_19 := (__kayo_fn_reading th "function-application-without-equation"); (match __k_scrut_19 with | (Option.some v) => (if (v == "rest") then (pure (KoreEnd.Finals finals)) else (pure (__kayo_fn_unsupported "fn-no-equation"))) | Option.none => (pure (KoreEnd.Finals finals)))) else (pure (KoreEnd.Finals finals))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_needed_of (th : Theory) (r : Reached) : Outcome (List KorePattern) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure (r).needs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let c := __fold_el_1; (pure (if (!(__kayo_fn_stated_need c)) then Option.some __fold_el_1 else Option.none))))); (let made := __k_lv_3; (do let __k_lv_7 ← (do let __k_fl_4 ← (pure (r).needs); kayoFilterMapGather (β := KorePattern) __k_fl_4 (fun __fold_el_3 => (let c := __fold_el_3; (pure (if (__kayo_fn_stated_need c) then Option.some __fold_el_3 else Option.none))))); (let stated := __k_lv_7; (do let __k_a_8 ← (KayoBody.lift (__kayo_fn_definedness th (r).term made)); let __k_b_14 ← (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_result_in (th).syms (r).term)); (match __k_scrut_9 with | (Option.some s) => (do let __k_fl_10 ← (pure stated); kayoFilterMapGather (β := KorePattern) __k_fl_10 (fun __fold_el_5 => (let c := __fold_el_5; (do let __k_item_13 ← (KayoBody.lift (__kayo_fn_resorted s c)); pure (Option.some __k_item_13))))) | Option.none => (pure stated))); pure (__k_a_8 ++ __k_b_14)))))) : KayoBody Unit Unit Empty (List KorePattern)).run (fun _ => .timeout)
def __kayo_fn_reached_end (th : Theory) (rs : (List Reached)) : Outcome KoreEnd :=
  ((do let __k_scrut_4 ← (do let __k_arg_3 ← (do let __k_fl_0 ← (pure rs); kayoFilterMapGather (β := KorePattern) __k_fl_0 (fun __fold_el_1 => (let r := __fold_el_1; (pure (Option.some (r).term))))); KayoBody.lift (__kayo_fn_finals_end th __k_arg_3)); (match __k_scrut_4 with | (KoreEnd.Finals ts) => (do let __k_if_7 ← (do let __k_fl_5 ← (pure rs); let __k_fi_6 ← (pure true); __k_fl_5.foldlM (fun acc r => (if acc then (pure ((r).needs == ([] : List KorePattern))) else pure false)) __k_fi_6); if __k_if_7 then (pure (KoreEnd.Finals ts)) else (do let __k_if_13 ← (do let __k_fl_8 ← (pure rs); let __k_fi_9 ← (pure false); __k_fl_8.foldlM (fun acc r => (do let __k_sc_10 ← (if acc then pure true else (KayoBody.lift (__kayo_fn_has_fresh (r).term))); if __k_sc_10 then pure true else (do let __k_fl_11 ← (pure (r).needs); let __k_fi_12 ← (pure false); __k_fl_11.foldlM (fun b c => (if b then pure true else (KayoBody.lift (__kayo_fn_has_marked c)))) __k_fi_12))) __k_fi_9); if __k_if_13 then (pure (__kayo_fn_unsupported "symbolic")) else (do let __k_ca_27 ← (do let __k_arg_26 ← (do let __k_fl_14 ← (pure rs); kayoFilterMapGather (β := KorePattern) __k_fl_14 (fun __fold_el_3 => (let r := __fold_el_3; (do let __k_lv_18 ← (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_respell_floats th (r).term)); KayoBody.lift (__kayo_fn_canon th __k_arg_17)); (let t := __k_lv_18; (do let __k_if_21 ← (if ((r).needs != ([] : List KorePattern)) then (do let __k_fl_19 ← (pure rs); let __k_fi_20 ← (pure false); __k_fl_19.foldlM (fun acc q => (if acc then pure true else (if ((q).term == (r).term) then (pure ((q).needs == ([] : List KorePattern))) else pure false))) __k_fi_20) else pure false); if __k_if_21 then (pure Option.none) else (do let __k_scrut_22 ← (KayoBody.lift (__kayo_fn_result_in (th).syms (r).term)); (match __k_scrut_22 with | (Option.some s) => (do let __k_arg_25 ← (do let __k_fl_23 ← (KayoBody.lift (__kayo_fn_needed_of th r)); let __k_fi_24 ← (pure t); __k_fl_23.foldlM (fun acc c => (pure (KorePattern.And s [acc, c]))) __k_fi_24); pure (Option.some __k_arg_25)) | Option.none => (pure (Option.some t)))))))))); pure (__kayo_fn_unique_pats __k_arg_26)); pure (KoreEnd.Finals __k_ca_27)))) | other => (pure other))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_stands_calledIn where
  | call_stands_called (th : Theory) (p : KorePattern)
inductive kayo_stands_calledOut where
  | ret_stands_called : Bool → kayo_stands_calledOut
abbrev __kayo_req_stands_called {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_stands_calledIn kayo_stands_calledOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_stands_called th p)) fun
    | .ret_stands_called v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stands_called (th : Theory) (p : KorePattern) : KayoBody kayo_stands_calledIn kayo_stands_calledOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (if (kayoStrStartsWith (KayoMap.getOr (th).hooks f "") "BYTES.") then pure true else (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_stands_called th x)))) __k_fi_1)) | _ => (pure false))
def kayo_stands_called_body : kayo_stands_calledIn → KayoBody kayo_stands_calledIn kayo_stands_calledOut Empty kayo_stands_calledOut
  | .call_stands_called th p => do let v ← __kayo_body_stands_called th p; pure (.ret_stands_called v)
def kayo_stands_called_step (r : kayo_stands_calledIn → Outcome kayo_stands_calledOut) (s : kayo_stands_calledIn) := (kayo_stands_called_body s).run r
theorem kayo_stands_called_fuel_mono : FuelMono (runFuel kayo_stands_called_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stands_called_body)
def __kayo_fn_stands_called_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_stands_called_step fuel (.call_stands_called th p) with
  | .ret_stands_called v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stands_called := @__kayo_fn_stands_called_fuel
def __kayo_fn_stands_called (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_stands_called_fuel defaultFuel th p
end
def __kayo_fn_one_element_sort (th : Theory) (s : KoreSort) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.ElemVar (KoreElemVar.ElemVar a t)) (KorePattern.ElemVar (KoreElemVar.ElemVar b _))) attrs) => (do let __k_sc_2 ← (if (a != b) then (pure (t == s)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_simplification_attr attrs)); pure (!__k_nb_3)) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_some_valueIn where
  | call_some_value (th : Theory) (p : KorePattern)
inductive kayo_some_valueOut where
  | ret_some_value : Bool → kayo_some_valueOut
abbrev __kayo_req_some_value {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_some_valueIn kayo_some_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_some_value th p)) fun
    | .ret_some_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_some_value (th : Theory) (p : KorePattern) : KayoBody kayo_some_valueIn kayo_some_valueOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (!(KayoSet.contains (th).funcs f)) then pure true else (pure (KayoSet.contains (th).total f))); if __k_sc_0 then (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc x => (if acc then ((__kayo_req_some_value th x)) else pure false)) __k_fi_2) else pure false) | (KorePattern.Dv _ _) => (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_held th p)); pure (!__k_nb_3)) | (KorePattern.ElemVar _) => (pure true) | _ => (pure false))
def kayo_some_value_body : kayo_some_valueIn → KayoBody kayo_some_valueIn kayo_some_valueOut Empty kayo_some_valueOut
  | .call_some_value th p => do let v ← __kayo_body_some_value th p; pure (.ret_some_value v)
def kayo_some_value_step (r : kayo_some_valueIn → Outcome kayo_some_valueOut) (s : kayo_some_valueIn) := (kayo_some_value_body s).run r
theorem kayo_some_value_fuel_mono : FuelMono (runFuel kayo_some_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_some_value_body)
def __kayo_fn_some_value_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_some_value_step fuel (.call_some_value th p) with
  | .ret_some_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_some_value := @__kayo_fn_some_value_fuel
def __kayo_fn_some_value (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_some_value_fuel defaultFuel th p
end
def __kayo_fn_turns_in_place (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_some_value th start)); if __k_sc_0 then (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_result_in (th).syms start)); (match __k_scrut_1 with | (Option.some s) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_one_element_sort th s)); if __k_sc_2 then (do let __k_fl_3 ← (pure (th).rules); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc r => (if acc then pure true else (match r with | (Rule.Rule _ l [] x [] _) => (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_some_value th l)); if __k_sc_5 then (KayoBody.lift (__kayo_fn_some_value th x)) else pure false) | _ => (pure false)))) __k_fi_4) else pure false) | Option.none => (pure false))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_stated_result (th : Theory) (t : KorePattern) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).rules); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc r => (if acc then pure true else (match r with | (Rule.Rule _ _ _ rhs _ _) => (pure (rhs == t))))) __k_fi_1) : Id Bool)
def __kayo_fn_unwritten_end (th : Theory) (s0 : KorePattern) (fs : (List Reached)) : Outcome KoreEnd :=
  ((do let __k_lv_32 ← (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure (([] : List Reached), (([] : List String), true))); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (do let __k_lv_2 ← (pure __fold_acc); (let __k_p1_28 := (__k_lv_2).1; let __k_p2_29 := (__k_lv_2).2; (let acc := __k_p1_28; (let __k_p1_30 := (__k_p2_29).1; let __k_p2_31 := (__k_p2_29).2; (let seen := __k_p1_30; (let ok := __k_p2_31; (let f := __fold_elem; (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_written_out th (f).term)); (let __k_p1_26 := (__k_lv_4).1; let __k_p2_27 := (__k_lv_4).2; (let t := __k_p1_26; (let more := __k_p2_27; (do let __k_lv_5 ← (KayoBody.lift (__kayo_fn_holds_unwritten th t)); (let kept := __k_lv_5; (do let __k_lv_14 ← (do let __k_sc_8 ← (do let __k_sc_6 ← (if (!kept) then pure true else (if ((f).term == s0) then (pure (t == (f).term)) else pure false)); if __k_sc_6 then pure true else (if ((f).needs != ([] : List KorePattern)) then (do let __k_nb_7 ← (KayoBody.lift (__kayo_fn_held th t)); pure (!__k_nb_7)) else pure false)); if __k_sc_8 then pure true else (do let __k_sc_11 ← (do let __k_sc_9 ← (if (t == (f).term) then (pure (__kayo_fn_stated_result th t)) else pure false); if __k_sc_9 then (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_held_literals th t ([] : List KorePattern))); pure (__k_cmp_10 != ([] : List KorePattern))) else pure false); if __k_sc_11 then (do let __k_fl_12 ← (KayoBody.lift (__kayo_fn_held_literals th t ([] : List KorePattern))); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun acc l => (if acc then (KayoBody.lift (__kayo_fn_named_literal th l)) else pure false)) __k_fi_13) else pure false)); (let stands := __k_lv_14; (do let __k_t2_25 ← (do let __k_t1_23 ← (do let __k_b_22 ← (do let __k_fl_15 ← (pure more); kayoFilterMapGather (β := String) __k_fl_15 (fun __fold_el_1 => (let i := __fold_el_1; (do let __k_keep_21 ← (do let __k_nb_20 ← (do let __k_fl_18 ← (pure seen); let __k_fi_19 ← (pure false); __k_fl_18.foldlM (fun hit one_item => (if hit then pure true else (pure (one_item == i)))) __k_fi_19); pure (!__k_nb_20)); pure (if __k_keep_21 then Option.some __fold_el_1 else Option.none))))); pure (seen ++ __k_b_22)); let __k_t2_24 ← (if ok then (pure stands) else pure false); pure (__k_t1_23, __k_t2_24)); pure ((acc ++ [({ term := t, needs := (f).needs } : Reached)]), __k_t2_25)))))))))))))))))) __k_fi_1); (let __k_p1_40 := (__k_lv_32).1; let __k_p2_41 := (__k_lv_32).2; (let gs := __k_p1_40; (let __k_p1_42 := (__k_p2_41).1; let __k_p2_43 := (__k_p2_41).2; (let ids := __k_p1_42; (let all := __k_p2_43; (if (!all) then (do let __k_arg_37 ← (do let __k_arg_36 ← (do let __k_fl_33 ← (pure fs); kayoFilterMapGather (β := KorePattern) __k_fl_33 (fun __fold_el_3 => (let f := __fold_el_3; (pure (Option.some (f).term))))); KayoBody.lift (__kayo_fn_unwritten_ticket th __k_arg_36 "list-unwritten")); pure (__kayo_fn_unsupported __k_arg_37)) else (do let __k_if_38 ← (if (th).explicit then (pure (ids != ([] : List String))) else pure false); if __k_if_38 then (pure (KoreEnd.Open ids)) else (do let __k_scrut_39 ← (KayoBody.lift (__kayo_fn_open_world th s0 gs)); (match __k_scrut_39 with | [] => (KayoBody.lift (__kayo_fn_reached_end th gs)) | pts => (pure (KoreEnd.Open pts)))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_evaluate_once (th : Theory) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_if_0 ← (KayoBody.lift (__kayo_fn_turns_in_place th start)); if __k_if_0 then (pure (KoreEnd.Finals ([] : List KorePattern))) else (do let __k_if_3 ← (do let __k_sc_1 ← (KayoBody.lift (__kayo_fn_has_vars start)); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_open_start th start)); pure (!__k_nb_2)) else pure false); if __k_if_3 then (pure (__kayo_fn_unsupported "symbolic")) else (do let __k_if_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_facts_hold th MAX_FUEL (th).facts)); pure (!__k_nb_4)); if __k_if_5 then (pure (__kayo_fn_unsupported "hook-equated")) else (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL start)); (match __k_scrut_6 with | ((Ev.Stop e), _) => (do let __k_if_14 ← (do let __k_sc_9 ← (do let __k_sc_7 ← (if ((th).rules == ([] : List Rule)) then (pure ((th).stop == Option.none)) else pure false); if __k_sc_7 then (do let __k_nb_8 ← (KayoBody.lift (__kayo_fn_has_vars start)); pure (!__k_nb_8)) else pure false); if __k_sc_9 then (do let __k_sc_11 ← (do let __k_sc_10 ← (if (th).explicit then (pure ((th).idems != (KayoSet.empty : KayoSet String))) else pure false); if __k_sc_10 then (pure (e == (__kayo_fn_unsupported "undecided-condition"))) else pure false); if __k_sc_11 then pure true else (do let __k_sc_13 ← (if (!(th).equated_on) then (do let __k_sc_12 ← (if (e == (__kayo_fn_unsupported "budget")) then pure true else (pure (e == (__kayo_fn_unsupported UNDECIDED_MATCH)))); if __k_sc_12 then pure true else (pure (e == (__kayo_fn_unsupported "undecided-condition")))) else pure false); if __k_sc_13 then (KayoBody.lift (__kayo_fn_diverges_ruleless th start)) else pure false)) else pure false); if __k_if_14 then (do let __k_ca_16 ← (do let __k_el_15 ← (KayoBody.lift (__kayo_fn_canon th start)); pure [__k_el_15]); pure (KoreEnd.Finals __k_ca_16)) else (pure e)) | ((Ev.Val s0), fl) => (if (__kayo_fn_is_bottom s0) then (pure (KoreEnd.Finals ([] : List KorePattern))) else (do let __k_if_21 ← (do let __k_sc_17 ← (if ((th).rules == ([] : List Rule)) then (pure (!(KayoMap.contains (th).readings UNNAMED))) else pure false); if __k_sc_17 then (do let __k_sc_19 ← (do let __k_cmp_18 ← (KayoBody.lift (__kayo_fn_dropped_literals th start s0)); pure (__k_cmp_18 != ([] : List KorePattern))); if __k_sc_19 then pure true else (if (s0 != start) then (do let __k_sc_20 ← (KayoBody.lift (__kayo_fn_parts_lost th start s0)); if __k_sc_20 then pure true else (KayoBody.lift (__kayo_fn_stands_called th s0))) else pure false)) else pure false); if __k_if_21 then (do let __k_ca_23 ← (do let __k_el_22 ← (KayoBody.lift (__kayo_fn_canon th start)); pure [__k_el_22]); pure (KoreEnd.Finals __k_ca_23)) else (do let __k_scrut_35 ← (do let __k_arg_32 ← (do let __k_el_31 ← (do let __k_sf_30 ← (if (KayoMap.contains (th).readings UNNAMED) then (pure ([] : List KorePattern)) else (do let __k_a_24 ← (KayoBody.lift (__kayo_fn_dropped_literals th start s0)); let __k_b_29 ← (do let __k_scrut_25 ← (KayoBody.lift (__kayo_fn_dropped_calls th fl start s0)); (match __k_scrut_25 with | ((Evs.Vals ds), _) => (do let __k_fl_26 ← (pure ds); kayoFilterMapGather (β := KorePattern) __k_fl_26 (fun __fold_el_1 => (let d := __fold_el_1; (pure (if (!(__kayo_fn_is_bottom d)) then Option.some __fold_el_1 else Option.none))))) | _ => (pure ([] : List KorePattern)))); pure (__k_a_24 ++ __k_b_29))); pure ({ term := s0, needs := __k_sf_30 } : Reached)); pure [__k_el_31]); let __k_arg_34 ← (do let __k_e_33 ← (KayoBody.lift (__kayo_fn_print_pat s0)); pure (KayoSet.insert (KayoSet.empty : KayoSet String) __k_e_33)); KayoBody.lift (__kayo_fn_explore th fl __k_arg_32 __k_arg_34 ([] : List Reached) MAX_STATES)); (match __k_scrut_35 with | (Explored.Halt e) => (pure e) | (Explored.Done fs) => (do let __k_if_38 ← (do let __k_fl_36 ← (pure fs); let __k_fi_37 ← (pure false); __k_fl_36.foldlM (fun acc f => (if acc then pure true else (KayoBody.lift (__kayo_fn_holds_unwritten th (f).term)))) __k_fi_37); if __k_if_38 then (KayoBody.lift (__kayo_fn_unwritten_end th s0 fs)) else (do let __k_scrut_39 ← (KayoBody.lift (__kayo_fn_open_world th s0 fs)); (match __k_scrut_39 with | [] => (KayoBody.lift (__kayo_fn_reached_end th fs)) | ids => (pure (KoreEnd.Open ids)))))))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_settle_cited (e : KoreEnd) (cited : (List String)) : Outcome KoreEnd :=
  ((match e with | (KoreEnd.Unsupported _) => (pure e) | (KoreEnd.Open ids) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_cite ids cited)); pure (KoreEnd.Open __k_ca_0)) | _ => (if (cited == ([] : List String)) then (pure e) else (pure (KoreEnd.Open cited)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_unassigned_point (th : Theory) (e : KoreEnd) : KayoRes (Option (String × (String × String))) :=
  (match e with | (KoreEnd.Unsupported t) => (let __k_scrut_0 := (kayoStrStripPrefix t "reading:"); (match __k_scrut_0 with | (Option.some k) => (if (KayoMap.contains (th).readings k) then (pure Option.none) else (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_key_default k)); (match __k_scrut_1 with | (Option.some (id, v)) => (pure (Option.some (k, (id, v)))) | Option.none => (pure Option.none)))) | Option.none => (pure Option.none))) | _ => (pure Option.none))
@[expose] section
inductive kayo_consultIn where
  | call_consult (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int)
inductive kayo_consultOut where
  | ret_consult : KoreEnd → kayo_consultOut
abbrev __kayo_req_consult {ε : Type} (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) : KayoBody kayo_consultIn kayo_consultOut ε KoreEnd :=
  KayoBody.bind (KayoBody.request (.call_consult th start cited rounds)) fun
    | .ret_consult v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_consult (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) : KayoBody kayo_consultIn kayo_consultOut Empty KoreEnd :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_evaluate_once th start)); (let e := __k_lv_0; (if (decide (rounds <= (0 : Int))) then (KayoBody.lift (__kayo_fn_settle_cited e cited)) else (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_unassigned_point th e)); (match __k_scrut_1 with | (Option.some (k, (id, v))) => (do let __k_if_2 ← (if ((__kayo_fn_point_use k) == POINT_LEFT) then pure true else (if ((__kayo_fn_point_use k) == POINT_SILENT) then (pure (__kayo_fn_claims_point th k)) else pure false)); if __k_if_2 then (KayoBody.lift (__kayo_fn_settle_cited e cited)) else (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_cite [id] cited)); let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : Int))); (__kayo_req_consult ({ th with readings := (KayoMap.insert (th).readings k v) } : Theory) start __k_arg_3 __k_arg_4))) | Option.none => (match e with | (KoreEnd.Open ids) => (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_assume th ids)); (match __k_scrut_5 with | (th2, true) => (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_cite ids cited)); let __k_arg_7 ← (KayoLift.kLift (KayoInt.kSub rounds (1 : Int))); (__kayo_req_consult th2 start __k_arg_6 __k_arg_7)) | (_, false) => (KayoBody.lift (__kayo_fn_settle_cited e cited)))) | _ => (KayoBody.lift (__kayo_fn_settle_cited e cited))))))))
def kayo_consult_body : kayo_consultIn → KayoBody kayo_consultIn kayo_consultOut Empty kayo_consultOut
  | .call_consult th start cited rounds => do let v ← __kayo_body_consult th start cited rounds; pure (.ret_consult v)
def kayo_consult_step (r : kayo_consultIn → Outcome kayo_consultOut) (s : kayo_consultIn) := (kayo_consult_body s).run r
theorem kayo_consult_fuel_mono : FuelMono (runFuel kayo_consult_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_consult_body)
def __kayo_fn_consult_fuel (fuel : Nat) (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) : Outcome KoreEnd := do
  match ← runFuel kayo_consult_step fuel (.call_consult th start cited rounds) with
  | .ret_consult v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_consult := @__kayo_fn_consult_fuel
def __kayo_fn_consult (th : Theory) (start : KorePattern) (cited : (List String)) (rounds : Int) : Outcome KoreEnd := __kayo_fn_consult_fuel defaultFuel th start cited rounds
end
def __kayo_fn_literal_equated (th : Theory) (ps : (List KorePattern)) : Outcome Bool :=
  ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List KorePattern)); __k_fl_0.foldlM (fun acc p => (KayoBody.lift (__kayo_fn_held_literals th p acc))) __k_fi_1); (let ls := __k_lv_2; (if (ls != ([] : List KorePattern)) then (do let __k_fl_3 ← (pure (th).sentences); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Equals _ _ (KorePattern.Dv s a) (KorePattern.Dv t b)) _) => (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_has_absent ls (KorePattern.Dv s a))); if __k_sc_5 then pure true else (KayoBody.lift (__kayo_fn_has_absent ls (KorePattern.Dv t b)))) | _ => (pure false)))) __k_fi_4) else pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_varies_on_literalIn where
  | call_varies_on_literal (th : Theory) (p : KorePattern)
inductive kayo_varies_on_literalOut where
  | ret_varies_on_literal : Bool → kayo_varies_on_literalOut
abbrev __kayo_req_varies_on_literal {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_varies_on_literalIn kayo_varies_on_literalOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_varies_on_literal th p)) fun
    | .ret_varies_on_literal v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_varies_on_literal (th : Theory) (p : KorePattern) : KayoBody kayo_varies_on_literalIn kayo_varies_on_literalOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_5 ← (do let __k_sc_4 ← (let __k_scrut_0 := (__kayo_fn_hook_of th f); (match __k_scrut_0 with | (Option.some key) => (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (!(__kayo_fn_is_coll_ctor key)) then (pure (!(kayoStrStartsWith key "LIST."))) else pure false); if __k_sc_1 then (pure (!(kayoStrStartsWith key "SET."))) else pure false); if __k_sc_2 then (pure (!(kayoStrStartsWith key "MAP."))) else pure false); if __k_sc_3 then (pure (!(kayoStrStartsWith key "SUBSTITUTION."))) else pure false) | Option.none => (pure false))); if __k_sc_4 then (KayoBody.lift (__kayo_fn_absent_literal th p)) else pure false); if __k_sc_5 then pure true else (do let __k_fl_6 ← (pure ps); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_varies_on_literal th x)))) __k_fi_7)) | _ => (pure false))
def kayo_varies_on_literal_body : kayo_varies_on_literalIn → KayoBody kayo_varies_on_literalIn kayo_varies_on_literalOut Empty kayo_varies_on_literalOut
  | .call_varies_on_literal th p => do let v ← __kayo_body_varies_on_literal th p; pure (.ret_varies_on_literal v)
def kayo_varies_on_literal_step (r : kayo_varies_on_literalIn → Outcome kayo_varies_on_literalOut) (s : kayo_varies_on_literalIn) := (kayo_varies_on_literal_body s).run r
theorem kayo_varies_on_literal_fuel_mono : FuelMono (runFuel kayo_varies_on_literal_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_varies_on_literal_body)
def __kayo_fn_varies_on_literal_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_varies_on_literal_step fuel (.call_varies_on_literal th p) with
  | .ret_varies_on_literal v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_varies_on_literal := @__kayo_fn_varies_on_literal_fuel
def __kayo_fn_varies_on_literal (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_varies_on_literal_fuel defaultFuel th p
end
def __kayo_fn_held_verdict (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_if_1 ← (do let __k_sc_0 ← (if ((th).rules == ([] : List Rule)) then pure true else (KayoBody.lift (__kayo_fn_held th start))); if __k_sc_0 then pure true else (KayoBody.lift (__kayo_fn_literal_equated th ps))); if __k_if_1 then (pure e) else (do let __k_if_4 ← (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc p => (if acc then pure true else (KayoBody.lift (__kayo_fn_varies_on_literal th p)))) __k_fi_3); if __k_if_4 then (pure (KoreEnd.Undetermined T423)) else (do let __k_if_9 ← (do let __k_fl_5 ← (pure ps); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc p => (if acc then pure true else (do let __k_fl_7 ← (KayoBody.lift (__kayo_fn_held_calls th p ([] : List KorePattern))); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun b c => (if b then pure true else (KayoBody.lift (__kayo_fn_absent_literal th c)))) __k_fi_8))) __k_fi_6); if __k_if_9 then (pure (KoreEnd.Open [T03])) else (pure e)))) | _ => (pure e)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_evaluate_read (th : Theory) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_if_1 ← (do let __k_sc_0 ← (if (th).explicit then (pure (th).ctor_equated) else pure false); if __k_sc_0 then (pure (!(KayoMap.contains (th).readings "constructor-attribute-meaning"))) else pure false); if __k_if_1 then (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_assume th [T396])); (match __k_scrut_2 with | (th2, _) => (KayoBody.lift (__kayo_fn_consult th2 start [T396] (8 : Int))))) else (if (th).explicit then (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_consult th start ([] : List String) (8 : Int))); KayoBody.lift (__kayo_fn_held_verdict th start __k_arg_3)) else (KayoBody.lift (__kayo_fn_evaluate_once th start)))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_no_second_step (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Not s (KorePattern.Next _ (KorePattern.Next _ p))) _) => (do let __k_sc_2 ← (KayoBody.lift (__kayo_fn_all_top p)); if __k_sc_2 then (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_result_in (th).syms start)); pure (__k_cmp_3 == (Option.some s))) else pure false) | _ => (pure false)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_ranked (r : Rule) (n : Int) : Rule :=
  Id.run ((match r with | (Rule.Rule p l cs x ps w) => (do let __k_ca_0 ← (match p with | (Prio.Unknown _) => (pure (Prio.Known n)) | (Prio.Known m) => (pure (Prio.Known (((((2 : Int) : Int) * m) : Int) + (1 : Int))))); pure (Rule.Rule __k_ca_0 l cs x ps w))) : Id Rule)
def __kayo_checked_ranked (r : Rule) (n : Int) : KayoRes Rule :=
  (match r with | (Rule.Rule p l cs x ps w) => (do let __k_ca_2 ← (match p with | (Prio.Unknown _) => (pure (Prio.Known n)) | (Prio.Known m) => (do let __k_ca_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) m)); KayoLift.kLift (KayoInt.kAdd __k_a_0 (1 : Int))); pure (Prio.Known __k_ca_1))); pure (Rule.Rule __k_ca_2 l cs x ps w)))
def __kayo_fn_steps_twice (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_step th MAX_FUEL start)); (match __k_scrut_0 with | ((StepOut.Succ xs), _) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_step th MAX_FUEL x)); (match __k_scrut_3 with | ((StepOut.Succ (_ :: _)), _) => (pure true) | _ => (pure false))))) __k_fi_2) | _ => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_unranked (r : Rule) : Bool :=
  (match (__kayo_fn_rule_prio r) with | (Prio.Unknown id) => (id == T409) | (Prio.Known _) => false)
def __kayo_fn_in_each_order (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_if_5 ← (if (e != (KoreEnd.Open [T409])) then pure true else (do let __k_cmp_4 ← (do let __k_l_3 ← (do let __k_fl_0 ← (pure (th).rules); kayoFilterMapGather (β := Rule) __k_fl_0 (fun __fold_el_1 => (let r := __fold_el_1; (pure (if (__kayo_fn_unranked r) then Option.some __fold_el_1 else Option.none))))); pure (UInt64.ofNat (__k_l_3).length)); pure (__k_cmp_4 != (1 : UInt64)))); if __k_if_5 then (pure e) else (do let __k_lv_14 ← (do let __k_fl_6 ← (pure (th).rules); let __k_fi_7 ← (pure [(0 : Int)]); __k_fl_6.foldlM (fun acc r => (let __k_scrut_8 := (__kayo_fn_rule_prio r); (match __k_scrut_8 with | (Prio.Known n) => (do let __k_l_11 ← (do let __k_e_10 ← (do let __k_a_9 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) n)); KayoLift.kLift (KayoInt.kAdd __k_a_9 (1 : Int))); pure (acc ++ [__k_e_10])); let __k_e_13 ← (do let __k_a_12 ← (KayoLift.kLift (KayoInt.kMul (2 : Int) n)); KayoLift.kLift (KayoInt.kAdd __k_a_12 (2 : Int))); pure (__k_l_11 ++ [__k_e_13])) | (Prio.Unknown _) => (pure acc)))) __k_fi_7); (let places := __k_lv_14; (do let __k_lv_15 ← (KayoBody.lift (__kayo_fn_no_second_step th start)); (let single := __k_lv_15; (do let __k_lv_27 ← (do let __k_fl_16 ← (pure places); kayoFilterMapGather (β := KoreEnd) __k_fl_16 (fun __fold_el_3 => (let n := __fold_el_3; (do let __k_lv_24 ← (do let __k_sf_23 ← (do let __k_fl_19 ← (pure (th).rules); kayoFilterMapGather (β := Rule) __k_fl_19 (fun __fold_el_5 => (let r := __fold_el_5; (do let __k_item_22 ← (KayoLift.kLift (__kayo_checked_ranked r n)); pure (Option.some __k_item_22))))); pure ({ th with rules := __k_sf_23 } : Theory)); (let «at» := __k_lv_24; (do let __k_if_25 ← (if single then (KayoBody.lift (__kayo_fn_steps_twice «at» start)) else pure false); if __k_if_25 then (pure Option.none) else (do let __k_arg_26 ← (KayoBody.lift (__kayo_fn_evaluate_once «at» start)); pure (Option.some __k_arg_26)))))))); (let ends := __k_lv_27; (match ends with | ((KoreEnd.Finals fs) :: more) => (do let __k_if_30 ← (do let __k_fl_28 ← (pure more); let __k_fi_29 ← (pure true); __k_fl_28.foldlM (fun acc x => (if acc then (pure (x == (KoreEnd.Finals fs))) else pure false)) __k_fi_29); if __k_if_30 then (pure (KoreEnd.Finals fs)) else (pure e)) | _ => (pure e))))))))) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] def __kayo_fn_evaluate (th : Theory) (start : KorePattern) : Outcome KoreEnd :=
  ((do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_evaluate_read th start)); KayoBody.lift (__kayo_fn_in_each_order th start __k_arg_0)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
def __kayo_fn_counted_still_stops (th : Theory) (start : KorePattern) : Outcome Bool :=
  ((let counted := ({ th with readings := (KayoMap.insert (th).readings "constructor-term-value-count" "one-value") } : Theory); (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_norm counted MAX_FUEL start)); (match __k_scrut_1 with | ((Ev.Stop _), _) => (pure true) | _ => (pure false)))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_as_written (th : Theory) (start : KorePattern) (e : KoreEnd) : Outcome KoreEnd :=
  ((do let __k_if_6 ← (do let __k_sc_5 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (e == (__kayo_fn_unsupported "equated-constructor")) then (pure ((th).rules == ([] : List Rule))) else pure false); if __k_sc_0 then (pure ((th).stop == Option.none)) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (KayoBody.lift (__kayo_fn_has_vars start)); pure (!__k_nb_2)) else pure false); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_calls_function_m4eval th start)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (KayoBody.lift (__kayo_fn_counted_still_stops th start)) else pure false); if __k_if_6 then (do let __k_ca_8 ← (do let __k_el_7 ← (KayoBody.lift (__kayo_fn_canon th start)); pure [__k_el_7]); pure (KoreEnd.Finals __k_ca_8)) else (pure e)) : KayoBody Unit Unit Empty KoreEnd).run (fun _ => .timeout)
@[expose] section
inductive kayo_tied_valuesIn where
  | call_tied_values (th : Theory) (app : KorePattern)
inductive kayo_tied_valuesOut where
  | ret_tied_values : (List KorePattern) → kayo_tied_valuesOut
abbrev __kayo_req_tied_values {ε : Type} (th : Theory) (app : KorePattern) : KayoBody kayo_tied_valuesIn kayo_tied_valuesOut ε (List KorePattern) :=
  KayoBody.bind (KayoBody.request (.call_tied_values th app)) fun
    | .ret_tied_values v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_tied_values (th : Theory) (app : KorePattern) : KayoBody kayo_tied_valuesIn kayo_tied_valuesOut Empty (List KorePattern) :=
  (let eqs := (KayoMap.getOr (th).eqns (__kayo_fn_app_head app) ([] : List Eqn)); (do let __k_lv_6 ← (do let __k_fl_1 ← (pure eqs); kayoFilterMapGather (β := ((List Prio) × (List KorePattern))) __k_fl_1 (fun __fold_el_1 => (let e := __fold_el_1; (do let __k_item_5 ← (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_try_eqn th MAX_FUEL app e)); (match __k_scrut_4 with | ((Fire.Hit p (Option.some v)), _) => (pure ([p], [v])) | _ => (pure (([] : List Prio), ([] : List KorePattern))))); pure (Option.some __k_item_5))))); (let hits := __k_lv_6; (do let __k_lv_13 ← (do let __k_fl_7 ← (pure hits); let __k_fi_8 ← (pure ([] : List Prio)); __k_fl_7.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_10 ← (pure __fold_elem); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let ps := __k_p1_11; (pure (acc ++ ps))))))) __k_fi_8); (let marks := __k_lv_13; (do let __k_if_16 ← (if (decide ((UInt64.ofNat (marks).length) > (1 : UInt64))) then (do let __k_fl_14 ← (pure marks); let __k_fi_15 ← (pure false); __k_fl_14.foldlM (fun acc p => (if acc then pure true else (match p with | (Prio.Unknown _) => (pure true) | (Prio.Known _) => (pure false)))) __k_fi_15) else pure false); if __k_if_16 then (do let __k_fl_17 ← (pure hits); let __k_fi_18 ← (pure ([] : List KorePattern)); __k_fl_17.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_20 ← (pure __fold_elem); (let __k_p1_21 := (__k_lv_20).1; let __k_p2_22 := (__k_lv_20).2; (let vs := __k_p2_22; (pure (acc ++ vs))))))) __k_fi_18) else (pure ([] : List KorePattern))))))))
def kayo_tied_values_body : kayo_tied_valuesIn → KayoBody kayo_tied_valuesIn kayo_tied_valuesOut Empty kayo_tied_valuesOut
  | .call_tied_values th app => do let v ← __kayo_body_tied_values th app; pure (.ret_tied_values v)
def kayo_tied_values_step (r : kayo_tied_valuesIn → Outcome kayo_tied_valuesOut) (s : kayo_tied_valuesIn) := (kayo_tied_values_body s).run r
theorem kayo_tied_values_fuel_mono : FuelMono (runFuel kayo_tied_values_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_tied_values_body)
def __kayo_fn_tied_values_fuel (fuel : Nat) (th : Theory) (app : KorePattern) : Outcome (List KorePattern) := do
  match ← runFuel kayo_tied_values_step fuel (.call_tied_values th app) with
  | .ret_tied_values v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_tied_values := @__kayo_fn_tied_values_fuel
def __kayo_fn_tied_values (th : Theory) (app : KorePattern) : Outcome (List KorePattern) := __kayo_fn_tied_values_fuel defaultFuel th app
end
@[expose] section
inductive kayo_marked_insideIn where
  | call_marked_inside (th : Theory) (p : KorePattern)
inductive kayo_marked_insideOut where
  | ret_marked_inside : Bool → kayo_marked_insideOut
abbrev __kayo_req_marked_inside {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_marked_insideIn kayo_marked_insideOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_marked_inside th p)) fun
    | .ret_marked_inside v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_marked_inside (th : Theory) (p : KorePattern) : KayoBody kayo_marked_insideIn kayo_marked_insideOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_0 ← (if (KayoMap.contains (th).eqns f) then (pure (__kayo_fn_marked_head th f)) else pure false); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_marked_inside th x)))) __k_fi_2)) | _ => (pure false))
def kayo_marked_inside_body : kayo_marked_insideIn → KayoBody kayo_marked_insideIn kayo_marked_insideOut Empty kayo_marked_insideOut
  | .call_marked_inside th p => do let v ← __kayo_body_marked_inside th p; pure (.ret_marked_inside v)
def kayo_marked_inside_step (r : kayo_marked_insideIn → Outcome kayo_marked_insideOut) (s : kayo_marked_insideIn) := (kayo_marked_inside_body s).run r
theorem kayo_marked_inside_fuel_mono : FuelMono (runFuel kayo_marked_inside_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_marked_inside_body)
def __kayo_fn_marked_inside_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_marked_inside_step fuel (.call_marked_inside th p) with
  | .ret_marked_inside v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_marked_inside := @__kayo_fn_marked_inside_fuel
def __kayo_fn_marked_inside (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_marked_inside_fuel defaultFuel th p
end
@[expose] section
inductive kayo_settled_callsIn where
  | call_settled_calls (th : Theory) (p : KorePattern)
inductive kayo_settled_callsOut where
  | ret_settled_calls : KorePattern → kayo_settled_callsOut
abbrev __kayo_req_settled_calls {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_settled_callsIn kayo_settled_callsOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_settled_calls th p)) fun
    | .ret_settled_calls v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settled_calls (th : Theory) (p : KorePattern) : KayoBody kayo_settled_callsIn kayo_settled_callsOut Empty KorePattern :=
  (do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_calls_function_m4eval th p)); pure (!__k_nb_0)); if __k_if_1 then (pure p) else (match p with | (KorePattern.App (KoreApp.App f fs ps)) => (do let __k_if_4 ← (do let __k_sc_2 ← (if (KayoSet.contains (th).funcs f) then (pure (!(KayoMap.contains (th).hooks f))) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_5 with | ((Ev.Val v), _) => (do let __k_if_6 ← (KayoBody.lift (__kayo_fn_is_value th v)); if __k_if_6 then (pure v) else (pure p)) | ((Ev.Stop _), _) => (pure p))) else (do let __k_ca_12 ← (do let __k_ca_11 ← (do let __k_fl_7 ← (pure ps); kayoFilterMapGather (β := KorePattern) __k_fl_7 (fun __fold_el_1 => (let x := __fold_el_1; (do let __k_item_10 ← ((__kayo_req_settled_calls th x)); pure (Option.some __k_item_10))))); pure (KoreApp.App f fs __k_ca_11)); pure (KorePattern.App __k_ca_12))) | (KorePattern.And s xs) => (do let __k_ca_17 ← (do let __k_fl_13 ← (pure xs); kayoFilterMapGather (β := KorePattern) __k_fl_13 (fun __fold_el_3 => (let x := __fold_el_3; (do let __k_item_16 ← ((__kayo_req_settled_calls th x)); pure (Option.some __k_item_16))))); pure (KorePattern.And s __k_ca_17)) | _ => (pure p)))
def kayo_settled_calls_body : kayo_settled_callsIn → KayoBody kayo_settled_callsIn kayo_settled_callsOut Empty kayo_settled_callsOut
  | .call_settled_calls th p => do let v ← __kayo_body_settled_calls th p; pure (.ret_settled_calls v)
def kayo_settled_calls_step (r : kayo_settled_callsIn → Outcome kayo_settled_callsOut) (s : kayo_settled_callsIn) := (kayo_settled_calls_body s).run r
theorem kayo_settled_calls_fuel_mono : FuelMono (runFuel kayo_settled_calls_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settled_calls_body)
def __kayo_fn_settled_calls_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_settled_calls_step fuel (.call_settled_calls th p) with
  | .ret_settled_calls v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settled_calls := @__kayo_fn_settled_calls_fuel
def __kayo_fn_settled_calls (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_settled_calls_fuel defaultFuel th p
end
@[expose] section
inductive kayo_settled_termIn where
  | call_settled_term (th : Theory) (p : KorePattern)
inductive kayo_settled_termOut where
  | ret_settled_term : KorePattern → kayo_settled_termOut
abbrev __kayo_req_settled_term {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_settled_termIn kayo_settled_termOut ε KorePattern :=
  KayoBody.bind (KayoBody.request (.call_settled_term th p)) fun
    | .ret_settled_term v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settled_term (th : Theory) (p : KorePattern) : KayoBody kayo_settled_termIn kayo_settled_termOut Empty KorePattern :=
  (do let __k_if_4 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if (th).equated_on then (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_has_vars p)); pure (!__k_nb_0)) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_mentions_equated th p)) else pure false); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_marked_inside th p)); pure (!__k_nb_3)) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_norm th MAX_FUEL p)); (match __k_scrut_5 with | ((Ev.Val v), _) => (do let __k_if_10 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (KayoBody.lift (__kayo_fn_denotes_one th p)); if __k_sc_6 then (KayoBody.lift (__kayo_fn_denotes_one th v)) else pure false); if __k_sc_7 then (do let __k_sc_8 ← (KayoBody.lift (__kayo_fn_calls_function_m4eval th p)); if __k_sc_8 then pure true else (do let __k_nb_9 ← (KayoBody.lift (__kayo_fn_ground_cc_equal th p v)); pure (!__k_nb_9))) else pure false); if __k_if_10 then (pure v) else (pure p)) | ((Ev.Stop _), _) => (pure p))) else (KayoBody.lift (__kayo_fn_settled_calls th p)))
def kayo_settled_term_body : kayo_settled_termIn → KayoBody kayo_settled_termIn kayo_settled_termOut Empty kayo_settled_termOut
  | .call_settled_term th p => do let v ← __kayo_body_settled_term th p; pure (.ret_settled_term v)
def kayo_settled_term_step (r : kayo_settled_termIn → Outcome kayo_settled_termOut) (s : kayo_settled_termIn) := (kayo_settled_term_body s).run r
theorem kayo_settled_term_fuel_mono : FuelMono (runFuel kayo_settled_term_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settled_term_body)
def __kayo_fn_settled_term_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome KorePattern := do
  match ← runFuel kayo_settled_term_step fuel (.call_settled_term th p) with
  | .ret_settled_term v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settled_term := @__kayo_fn_settled_term_fuel
def __kayo_fn_settled_term (th : Theory) (p : KorePattern) : Outcome KorePattern := __kayo_fn_settled_term_fuel defaultFuel th p
end
@[expose] def __kayo_fn_settled_rules (th : Theory) : Outcome Theory :=
  ((do let __k_if_2 ← (if (th).equated_on then pure true else (do let __k_fl_0 ← (pure (th).rules); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc r => (if acc then pure true else (match r with | (Rule.Rule _ l _ _ _ _) => (KayoBody.lift (__kayo_fn_calls_function_m4eval th l))))) __k_fi_1)); if __k_if_2 then (do let __k_sf_8 ← (do let __k_fl_3 ← (pure (th).rules); kayoFilterMapGather (β := Rule) __k_fl_3 (fun __fold_el_1 => (let r := __fold_el_1; (do let __k_item_7 ← (match r with | (Rule.Rule p l cs x ps w) => (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_settled_term th l)); pure (Rule.Rule p __k_ca_6 cs x ps w))); pure (Option.some __k_item_7))))); pure ({ th with rules := __k_sf_8 } : Theory)) else (pure th)) : KayoBody Unit Unit Empty Theory).run (fun _ => .timeout)

end KayoSpec
