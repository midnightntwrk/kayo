module
public import Spec.BuiltinsWorldDecls
public import Spec.BuiltinsWorldCmp
public import Spec.BuiltinsWorldCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Signature
public import Spec.Theory
public import Spec.Matching
public import Spec.Pretty
public import Spec.BuiltinsInt
public import Spec.BuiltinsJson
public import Spec.HookViews

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_kvar_sorts (th : Theory) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure ((th).sort_hooks).entries); let __k_fi_1 ← (pure ([] : List KoreSort)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_2 ← (pure __fold_el_1); (let __k_p1_4 := (__k_lv_2).1; let __k_p2_5 := (__k_lv_2).2; (let n := __k_p1_4; (let h := __k_p2_5; (do let __k_scrut_3 ← (if (h == KVAR) then (pure (Option.some (__kayo_fn_named_sort n))) else (pure Option.none)); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0)))))))) __k_fi_1) : Id (List KoreSort))
@[expose] section
inductive kayo_map_pairsIn where
  | call_map_pairs (th : Theory) (m : KorePattern)
inductive kayo_map_pairsOut where
  | ret_map_pairs : (Option (List (KorePattern × KorePattern))) → kayo_map_pairsOut
abbrev __kayo_req_map_pairs {ε : Type} (th : Theory) (m : KorePattern) : KayoBody kayo_map_pairsIn kayo_map_pairsOut ε (Option (List (KorePattern × KorePattern))) :=
  KayoBody.bind (KayoBody.request (.call_map_pairs th m)) fun
    | .ret_map_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_map_pairs (th : Theory) (m : KorePattern) : KayoBody kayo_map_pairsIn kayo_map_pairsOut Empty (Option (List (KorePattern × KorePattern))) :=
  (match m with | (KorePattern.App (KoreApp.App f _ ps)) => (let __k_scrut_0 := ((KayoMap.getOr (th).hooks f ""), ps); (match __k_scrut_0 with | ("MAP.unit", []) => (pure (Option.some ([] : List (KorePattern × KorePattern)))) | ("MAP.element", (k :: [v])) => (pure (Option.some [(k, v)])) | ("MAP.concat", (a :: [b])) => (do let __k_scrut_3 ← (do let __k_t1_1 ← ((__kayo_req_map_pairs th a)); let __k_t2_2 ← ((__kayo_req_map_pairs th b)); pure (__k_t1_1, __k_t2_2)); (match __k_scrut_3 with | ((Option.some xs), (Option.some ys)) => (pure (Option.some (xs ++ ys))) | _ => (pure Option.none))) | _ => (pure Option.none))) | _ => (pure Option.none))
def kayo_map_pairs_body : kayo_map_pairsIn → KayoBody kayo_map_pairsIn kayo_map_pairsOut Empty kayo_map_pairsOut
  | .call_map_pairs th m => do let v ← __kayo_body_map_pairs th m; pure (.ret_map_pairs v)
def kayo_map_pairs_step (r : kayo_map_pairsIn → Outcome kayo_map_pairsOut) (s : kayo_map_pairsIn) := (kayo_map_pairs_body s).run r
theorem kayo_map_pairs_fuel_mono : FuelMono (runFuel kayo_map_pairs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_map_pairs_body)
def __kayo_fn_map_pairs_fuel (fuel : Nat) (th : Theory) (m : KorePattern) : Outcome (Option (List (KorePattern × KorePattern))) := do
  match ← runFuel kayo_map_pairs_step fuel (.call_map_pairs th m) with
  | .ret_map_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_map_pairs := @__kayo_fn_map_pairs_fuel
def __kayo_fn_map_pairs (th : Theory) (m : KorePattern) : Outcome (Option (List (KorePattern × KorePattern))) := __kayo_fn_map_pairs_fuel defaultFuel th m
end
@[expose] section
inductive kayo_middle_binderIn where
  | call_middle_binder (th : Theory) (p : KorePattern)
inductive kayo_middle_binderOut where
  | ret_middle_binder : Bool → kayo_middle_binderOut
abbrev __kayo_req_middle_binder {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_middle_binderIn kayo_middle_binderOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_middle_binder th p)) fun
    | .ret_middle_binder v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_middle_binder (th : Theory) (p : KorePattern) : KayoBody kayo_middle_binderIn kayo_middle_binderOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App n _ ps)) => (do let __k_sc_0 ← (if (KayoSet.contains ((th).jw).sc_binder n) then (pure (decide ((UInt64.ofNat (ps).length) > (2 : UInt64)))) else pure false); if __k_sc_0 then pure true else (do let __k_fl_1 ← (pure ps); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_middle_binder th x)))) __k_fi_2)) | _ => (pure false))
def kayo_middle_binder_body : kayo_middle_binderIn → KayoBody kayo_middle_binderIn kayo_middle_binderOut Empty kayo_middle_binderOut
  | .call_middle_binder th p => do let v ← __kayo_body_middle_binder th p; pure (.ret_middle_binder v)
def kayo_middle_binder_step (r : kayo_middle_binderIn → Outcome kayo_middle_binderOut) (s : kayo_middle_binderIn) := (kayo_middle_binder_body s).run r
theorem kayo_middle_binder_fuel_mono : FuelMono (runFuel kayo_middle_binder_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_middle_binder_body)
def __kayo_fn_middle_binder_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_middle_binder_step fuel (.call_middle_binder th p) with
  | .ret_middle_binder v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_middle_binder := @__kayo_fn_middle_binder_fuel
def __kayo_fn_middle_binder (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_middle_binder_fuel defaultFuel th p
end
def __kayo_fn_position_unread (th : Theory) (key : String) : Bool :=
  ((__kayo_fn_reading th key) == Option.none)
def __kayo_fn_lower (th : Theory) (x : KoreSort) : (List KoreSort) :=
  Id.run ((do let __k_fl_0 ← (pure (th).subsorts); let __k_fi_1 ← (pure [x]); __k_fl_0.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_3 ← (pure __fold_elem); (let __k_p1_8 := (__k_lv_3).1; let __k_p2_9 := (__k_lv_3).2; (let a := __k_p1_8; (do let __k_if_7 ← (if (__kayo_fn_below (th).subsorts a x) then (do let __k_nb_6 ← (do let __k_fl_4 ← (pure acc); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun h y => (if h then pure true else (pure (y == a)))) __k_fi_5); pure (!__k_nb_6)) else pure false); if __k_if_7 then (pure (acc ++ [a])) else (pure acc))))))) __k_fi_1) : Id (List KoreSort))
def __kayo_fn_disjoint_below (th : Theory) (la : (List KoreSort)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (__kayo_fn_kvar_sorts th)); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc s => (if acc then (do let __k_fl_2 ← (pure (__kayo_fn_lower th s)); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun all t => (if all then (do let __k_nb_6 ← (do let __k_fl_4 ← (pure la); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun h y => (if h then pure true else (pure (y == t)))) __k_fi_5); pure (!__k_nb_6)) else pure false)) __k_fi_3) else pure false)) __k_fi_1) : Id Bool)
def __kayo_fn_apart_key_m14builtins_world (th : Theory) (k : KorePattern) : Bool :=
  Id.run ((match k with | (KorePattern.App (KoreApp.App f (a :: [b]) [_])) => (do let __k_sc_0 ← (if (f == "inj") then (pure (b == (__kayo_fn_named_sort SORT_KITEM))) else pure false); if __k_sc_0 then (pure (__kayo_fn_disjoint_below th (__kayo_fn_lower th a))) else pure false) | _ => (pure false)) : Id Bool)
def __kayo_fn_ident_start (c : Int) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_sc_0 then pure true else (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false)); if __k_sc_1 then pure true else (pure (c == (95 : Int)))) : Id Bool)
def __kayo_fn_ident_rest (c : Int) : Bool :=
  Id.run ((if (__kayo_fn_ident_start c) then pure true else (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false)) : Id Bool)
@[expose] def __kayo_fn_kvar_name (raw : String) : Outcome Bool :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); (match __k_scrut_0 with | (c :: cs) => (if (__kayo_fn_ident_start c) then (do let __k_fl_1 ← (pure cs); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc d => (if acc then (pure (__kayo_fn_ident_rest d)) else pure false)) __k_fi_2) else pure false) | [] => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_kvar (th : Theory) (s : KoreSort) (raw : String) : Outcome Bool :=
  ((if (__kayo_fn_sort_domain_is th s KVAR) then (KayoBody.lift (__kayo_fn_kvar_name raw)) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_var_of (s : KoreSort) (raw : String) : Outcome String :=
  ((do let __k_a_1 ← (do let __k_a_0 ← (KayoBody.lift (__kayo_fn_print_sort s)); pure (KayoConcat.kConcat __k_a_0 ":")); let __k_b_2 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_binder_shape (ps : (List KorePattern)) : KayoRes (Option (KorePattern × ((List KorePattern) × KorePattern))) :=
  (match ps with | (x :: rest) => (let __k_scrut_0 := (rest).reverse; (match __k_scrut_0 with | (body :: mid) => (pure (Option.some (x, ((mid).reverse, body)))) | [] => (pure Option.none))) | [] => (pure Option.none))
@[expose] section
inductive kayo_walk_freeIn where
  | call_walk_free (th : Theory) (p : KorePattern)
inductive kayo_walk_freeOut where
  | ret_walk_free : (List String) → kayo_walk_freeOut
abbrev __kayo_req_walk_free {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_walk_freeIn kayo_walk_freeOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_walk_free th p)) fun
    | .ret_walk_free v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_walk_free (th : Theory) (p : KorePattern) : KayoBody kayo_walk_freeIn kayo_walk_freeOut Empty (List String) :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_kvar th s raw)); if __k_if_0 then (do let __k_el_1 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure [__k_el_1]) else (pure ([] : List String))) | (KorePattern.App (KoreApp.App f (a :: [_]) [(KorePattern.Dv s raw)])) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (f == "inj") then (pure (s == a)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_kvar th s raw)) else pure false); if __k_if_3 then (do let __k_el_4 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure [__k_el_4]) else ((__kayo_req_walk_free th (KorePattern.Dv s raw)))) | (KorePattern.App (KoreApp.App n [] ps)) => (if (KayoSet.contains ((th).jw).sc_binder n) then (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_binder_shape ps)); (match __k_scrut_5 with | (Option.some ((KorePattern.Dv s raw), (mid, body))) => (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_var_of s raw)); (let k := __k_lv_6; (do let __k_a_10 ← (do let __k_fl_7 ← (pure mid); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun acc x => (do let __k_b_9 ← ((__kayo_req_walk_free th x)); pure (acc ++ __k_b_9))) __k_fi_8); let __k_b_14 ← (do let __k_fl_11 ← ((__kayo_req_walk_free th body)); let __k_fi_12 ← (pure ([] : List String)); __k_fl_11.foldlM (fun __fold_acc_0 __fold_el_1 => (let y := __fold_el_1; (if (y != k) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_12); pure (__k_a_10 ++ __k_b_14)))) | _ => (pure ([] : List String)))) else (do let __k_fl_15 ← (pure ps); let __k_fi_16 ← (pure ([] : List String)); __k_fl_15.foldlM (fun acc x => (do let __k_b_17 ← ((__kayo_req_walk_free th x)); pure (acc ++ __k_b_17))) __k_fi_16)) | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_fl_18 ← (pure ps); let __k_fi_19 ← (pure ([] : List String)); __k_fl_18.foldlM (fun acc x => (do let __k_b_20 ← ((__kayo_req_walk_free th x)); pure (acc ++ __k_b_20))) __k_fi_19) | _ => (pure ([] : List String)))
def kayo_walk_free_body : kayo_walk_freeIn → KayoBody kayo_walk_freeIn kayo_walk_freeOut Empty kayo_walk_freeOut
  | .call_walk_free th p => do let v ← __kayo_body_walk_free th p; pure (.ret_walk_free v)
def kayo_walk_free_step (r : kayo_walk_freeIn → Outcome kayo_walk_freeOut) (s : kayo_walk_freeIn) := (kayo_walk_free_body s).run r
theorem kayo_walk_free_fuel_mono : FuelMono (runFuel kayo_walk_free_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_walk_free_body)
def __kayo_fn_walk_free_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (List String) := do
  match ← runFuel kayo_walk_free_step fuel (.call_walk_free th p) with
  | .ret_walk_free v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_walk_free := @__kayo_fn_walk_free_fuel
def __kayo_fn_walk_free (th : Theory) (p : KorePattern) : Outcome (List String) := __kayo_fn_walk_free_fuel defaultFuel th p
end
def __kayo_fn_canonical (p : KorePattern) : Bool :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f (_ :: [_]) [(KorePattern.App (KoreApp.App g (_ :: [_]) [_]))])) => (do let __k_nb_0 ← (if (f == "inj") then (pure (g == "inj")) else pure false); pure (!__k_nb_0)) | _ => (pure true)) : Id Bool)
def __kayo_fn_cast_ok (th : Theory) (a : KoreSort) (b : KoreSort) : Outcome Bool :=
  ((do let __k_sc_5 ← (do let __k_sc_0 ← (if (a != b) then (pure (__kayo_fn_below (th).subsorts a b)) else pure false); if __k_sc_0 then (do let __k_e_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (KayoBody.lift (__kayo_fn_print_sort a)); pure (KayoConcat.kConcat __k_a_1 "|")); let __k_b_3 ← (KayoBody.lift (__kayo_fn_print_sort b)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoSet.contains ((th).jw).casts __k_e_4)) else pure false); if __k_sc_5 then (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_profile_in (th).syms "inj" [a, b])); pure (__k_cmp_6 == (Option.some ([a], b)))) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_value_stated (th : Theory) (n : String) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.Axiom _ (KorePattern.Exists _ v (KorePattern.Equals _ _ w (KorePattern.App (KoreApp.App g _ _)))) _) => (if (g == n) then (pure (w == (KorePattern.ElemVar v))) else pure false) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_one_value_ctor (th : Theory) (n : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (__kayo_fn_value_stated th n) then pure true else (if (KayoSet.contains ((th).jw).sc_fn n) then (pure (__kayo_fn_reading_is th "functional-attribute-meaning" "functional-axiom")) else pure false)); if __k_sc_0 then pure true else (if (KayoSet.contains ((th).jw).sc_term n) then (pure (__kayo_fn_reading_is th "constructor-term-value-count" "one-value")) else pure false)) : Id Bool)
@[expose] section
inductive kayo_walk_okIn where
  | call_walk_ok (th : Theory) (p : KorePattern)
inductive kayo_walk_okOut where
  | ret_walk_ok : Bool → kayo_walk_okOut
abbrev __kayo_req_walk_ok {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_walk_okIn kayo_walk_okOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_walk_ok th p)) fun
    | .ret_walk_ok v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_walk_ok (th : Theory) (p : KorePattern) : KayoBody kayo_walk_okIn kayo_walk_okOut Empty Bool :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_sc_4 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoBody.lift (__kayo_fn_kvar th s raw)); if __k_sc_0 then pure true else (pure (__kayo_fn_sort_domain_is th s "STRING.String"))); if __k_sc_1 then pure true else (if (__kayo_fn_sort_domain_is th s "INT.Int") then (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); KayoBody.lift (__kayo_fn_int_literal __k_arg_2)); pure (__k_cmp_3 != Option.none)) else pure false)); if __k_sc_4 then pure true else (if (__kayo_fn_sort_domain_is th s "BOOL.Bool") then (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); pure (__kayo_fn_bool_literal __k_arg_5)); pure (__k_cmp_6 != Option.none)) else pure false)) | (KorePattern.App (KoreApp.App f (a :: [b]) [q])) => (do let __k_sc_8 ← (do let __k_sc_7 ← (if (f == "inj") then (pure (__kayo_fn_canonical p)) else pure false); if __k_sc_7 then (KayoBody.lift (__kayo_fn_cast_ok th a b)) else pure false); if __k_sc_8 then ((__kayo_req_walk_ok th q)) else pure false) | (KorePattern.App (KoreApp.App n [] ps)) => (do let __k_sc_12 ← (do let __k_sc_9 ← (if (KayoSet.contains ((th).jw).sc_ok n) then (pure (__kayo_fn_one_value_ctor th n)) else pure false); if __k_sc_9 then (do let __k_fl_10 ← (pure ps); let __k_fi_11 ← (pure true); __k_fl_10.foldlM (fun acc x => (if acc then ((__kayo_req_walk_ok th x)) else pure false)) __k_fi_11) else pure false); if __k_sc_12 then (if (!(KayoSet.contains ((th).jw).sc_binder n)) then pure true else (do let __k_scrut_13 ← (KayoLift.kLift (__kayo_fn_binder_shape ps)); (match __k_scrut_13 with | (Option.some ((KorePattern.Dv s raw), (_, _))) => (KayoBody.lift (__kayo_fn_kvar th s raw)) | _ => (pure false)))) else pure false) | _ => (pure false))
def kayo_walk_ok_body : kayo_walk_okIn → KayoBody kayo_walk_okIn kayo_walk_okOut Empty kayo_walk_okOut
  | .call_walk_ok th p => do let v ← __kayo_body_walk_ok th p; pure (.ret_walk_ok v)
def kayo_walk_ok_step (r : kayo_walk_okIn → Outcome kayo_walk_okOut) (s : kayo_walk_okIn) := (kayo_walk_ok_body s).run r
theorem kayo_walk_ok_fuel_mono : FuelMono (runFuel kayo_walk_ok_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_walk_ok_body)
def __kayo_fn_walk_ok_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_walk_ok_step fuel (.call_walk_ok th p) with
  | .ret_walk_ok v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_walk_ok := @__kayo_fn_walk_ok_fuel
def __kayo_fn_walk_ok (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_walk_ok_fuel defaultFuel th p
end
def __kayo_fn_entry_of (th : Theory) (k : KorePattern) (v : KorePattern) : Outcome (Option SEntry) :=
  ((match k with | (KorePattern.App (KoreApp.App f (s :: [b]) [(KorePattern.Dv a raw)])) => (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (f == "inj") then (pure (s == a)) else pure false); if __k_sc_0 then (pure (b == (__kayo_fn_named_sort SORT_KITEM))) else pure false); if __k_sc_1 then (KayoBody.lift (__kayo_fn_kvar th s raw)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_walk_ok th k)) else pure false); if __k_sc_3 then (KayoBody.lift (__kayo_fn_walk_ok th v)) else pure false); if __k_if_4 then (do let __k_arg_7 ← (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_var_of s raw)); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_walk_free th v)); pure (SEntry.Entry __k_ca_5 v __k_ca_6)); pure (Option.some __k_arg_7)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option SEntry)).run (fun _ => .timeout)
def __kayo_fn_named_variable (th : Theory) (k : KorePattern) : Outcome (Option String) :=
  ((match k with | (KorePattern.App (KoreApp.App "inj" (s :: [b]) [(KorePattern.Dv a raw)])) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (s == a) then (pure (b == (__kayo_fn_named_sort SORT_KITEM))) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_kvar th s raw)) else pure false); if __k_if_1 then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure (Option.some __k_arg_2)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option String)).run (fun _ => .timeout)
def __kayo_fn_ticket (param : String) : JwOut :=
  Id.run ((pure (JwOut.Halt (KoreEnd.Unsupported (KayoConcat.kConcat "reading:" param)))) : Id JwOut)
def __kayo_fn_uncovered_result (th : Theory) : JwOut :=
  (match (__kayo_fn_reading th "substitution-uncovered-argument") with | Option.none => (__kayo_fn_ticket "substitution-uncovered-argument") | (Option.some v) => (if (v == "uncovered-no-value") then (JwOut.NoVal ) else (JwOut.Unknown )))
def __kayo_fn_subst_result (th : Theory) (a : SAns) : JwOut :=
  (match a with | (SAns.Term t) => (JwOut.Val t) | (SAns.Capture ) => (JwOut.Itself true) | (SAns.Uncovered ) => (__kayo_fn_uncovered_result th))
def __kayo_fn_place (th : Theory) (s : KoreSort) (v : KorePattern) : SAns :=
  Id.run ((if (s == (__kayo_fn_named_sort SORT_KITEM)) then (pure (SAns.Term v)) else (match v with | (KorePattern.App (KoreApp.App f (a :: [_]) [q])) => (if (f != "inj") then (pure SAns.Uncovered) else (if (a == s) then (pure (SAns.Term q)) else (if (__kayo_fn_below (th).subsorts a s) then (pure (SAns.Term (KorePattern.App (KoreApp.App "inj" [a, s] [q])))) else (pure SAns.Uncovered)))) | _ => (pure SAns.Uncovered))) : Id SAns)
def __kayo_fn_occurrence (th : Theory) (entries : (List SEntry)) (bound : (List String)) (k : String) (s : KoreSort) (original : KorePattern) : SAns :=
  Id.run ((if (__kayo_fn_has bound k) then (pure (SAns.Term original)) else (do let __k_scrut_3 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure Option.none); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := (acc, e); (match __k_scrut_2 with | (Option.none, (SEntry.Entry ek v fr)) => (if (ek == k) then (pure (Option.some (v, fr))) else (pure Option.none)) | _ => (pure acc)))) __k_fi_1); (match __k_scrut_3 with | Option.none => (pure (SAns.Term original)) | (Option.some (v, fr)) => (let __k_scrut_4 := (__kayo_fn_place th s v); (match __k_scrut_4 with | (SAns.Uncovered ) => (pure SAns.Uncovered) | placed => (do let __k_if_7 ← (do let __k_fl_5 ← (pure fr); let __k_fi_6 ← (pure false); __k_fl_5.foldlM (fun acc x => (if acc then pure true else (pure (__kayo_fn_has bound x)))) __k_fi_6); if __k_if_7 then (pure SAns.Capture) else (pure placed))))))) : Id SAns)
def __kayo_fn_wrap (f : String) (fs : (List KoreSort)) (xs : (List SAns)) : SAns :=
  Id.run ((do let __k_if_2 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (pure (x == SAns.Uncovered)))) __k_fi_1); if __k_if_2 then (pure SAns.Uncovered) else (do let __k_if_5 ← (do let __k_fl_3 ← (pure xs); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc x => (if acc then pure true else (pure (x == SAns.Capture)))) __k_fi_4); if __k_if_5 then (pure SAns.Capture) else (do let __k_ca_12 ← (do let __k_ca_11 ← (do let __k_ca_10 ← (do let __k_fl_6 ← (pure xs); let __k_fi_7 ← (pure ([] : List KorePattern)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_9 ← (match x with | (SAns.Term t) => (pure (Option.some t)) | _ => (pure Option.none)); (match __k_scrut_9 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_7); pure (KoreApp.App f fs __k_ca_10)); pure (KorePattern.App __k_ca_11)); pure (SAns.Term __k_ca_12)))) : Id SAns)
@[expose] section
inductive kayo_walk_applyIn where
  | call_walk_apply (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern)
inductive kayo_walk_applyOut where
  | ret_walk_apply : SAns → kayo_walk_applyOut
abbrev __kayo_req_walk_apply {ε : Type} (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) : KayoBody kayo_walk_applyIn kayo_walk_applyOut ε SAns :=
  KayoBody.bind (KayoBody.request (.call_walk_apply th entries bound p)) fun
    | .ret_walk_apply v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_walk_apply (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) : KayoBody kayo_walk_applyIn kayo_walk_applyOut Empty SAns :=
  (match p with | (KorePattern.Dv s raw) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_kvar th s raw)); if __k_if_0 then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure (__kayo_fn_occurrence th entries bound __k_arg_1 s p)) else (pure (SAns.Term p))) | (KorePattern.App (KoreApp.App f (a :: [b]) [(KorePattern.Dv s raw)])) => (do let __k_if_3 ← (do let __k_sc_2 ← (if (f == "inj") then (pure (s == a)) else pure false); if __k_sc_2 then (KayoBody.lift (__kayo_fn_kvar th s raw)) else pure false); if __k_if_3 then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure (__kayo_fn_occurrence th entries bound __k_arg_4 b p)) else (do let __k_arg_6 ← (do let __k_el_5 ← ((__kayo_req_walk_apply th entries bound (KorePattern.Dv s raw))); pure [__k_el_5]); pure (__kayo_fn_wrap f [a, b] __k_arg_6))) | (KorePattern.App (KoreApp.App n fs ps)) => (if (KayoSet.contains ((th).jw).sc_binder n) then (do let __k_scrut_7 ← (KayoLift.kLift (__kayo_fn_binder_shape ps)); (match __k_scrut_7 with | (Option.some ((KorePattern.Dv s raw), (mid, body))) => (do let __k_arg_18 ← (do let __k_a_13 ← (do let __k_b_12 ← (do let __k_fl_8 ← (pure mid); let __k_fi_9 ← (pure ([] : List SAns)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_11 ← ((__kayo_req_walk_apply th entries bound x)); pure (__fold_acc_0 ++ [__k_e_11])))) __k_fi_9); pure ([(SAns.Term (KorePattern.Dv s raw))] ++ __k_b_12)); let __k_b_17 ← (do let __k_el_16 ← (do let __k_arg_15 ← (do let __k_e_14 ← (KayoBody.lift (__kayo_fn_var_of s raw)); pure (bound ++ [__k_e_14])); (__kayo_req_walk_apply th entries __k_arg_15 body)); pure [__k_el_16]); pure (__k_a_13 ++ __k_b_17)); pure (__kayo_fn_wrap n fs __k_arg_18)) | _ => (pure SAns.Uncovered))) else (do let __k_arg_23 ← (do let __k_fl_19 ← (pure ps); let __k_fi_20 ← (pure ([] : List SAns)); __k_fl_19.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_22 ← ((__kayo_req_walk_apply th entries bound x)); pure (__fold_acc_2 ++ [__k_e_22])))) __k_fi_20); pure (__kayo_fn_wrap n fs __k_arg_23))) | _ => (pure SAns.Uncovered))
def kayo_walk_apply_body : kayo_walk_applyIn → KayoBody kayo_walk_applyIn kayo_walk_applyOut Empty kayo_walk_applyOut
  | .call_walk_apply th entries bound p => do let v ← __kayo_body_walk_apply th entries bound p; pure (.ret_walk_apply v)
def kayo_walk_apply_step (r : kayo_walk_applyIn → Outcome kayo_walk_applyOut) (s : kayo_walk_applyIn) := (kayo_walk_apply_body s).run r
theorem kayo_walk_apply_fuel_mono : FuelMono (runFuel kayo_walk_apply_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_walk_apply_body)
def __kayo_fn_walk_apply_fuel (fuel : Nat) (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) : Outcome SAns := do
  match ← runFuel kayo_walk_apply_step fuel (.call_walk_apply th entries bound p) with
  | .ret_walk_apply v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_walk_apply := @__kayo_fn_walk_apply_fuel
def __kayo_fn_walk_apply (th : Theory) (entries : (List SEntry)) (bound : (List String)) (p : KorePattern) : Outcome SAns := __kayo_fn_walk_apply_fuel defaultFuel th entries bound p
end
def __kayo_fn_subst_pairs (th : Theory) (p : KorePattern) (pairs : (List (KorePattern × KorePattern))) : Outcome JwOut :=
  ((do let __k_if_1 ← (do let __k_nb_0 ← (KayoBody.lift (__kayo_fn_walk_ok th p)); pure (!__k_nb_0)); if __k_if_1 then (pure JwOut.Unknown) else (do let __k_if_8 ← (do let __k_fl_2 ← (pure pairs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_5 ← (pure __fold_elem); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let k := __k_p1_6; (if acc then pure true else (if (__kayo_fn_apart_key_m14builtins_world th k) then (KayoBody.lift (__kayo_fn_walk_ok th k)) else pure false))))))) __k_fi_3); if __k_if_8 then (pure (__kayo_fn_uncovered_result th)) else (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_walk_free th p)); (let free := __k_lv_9; (do let __k_lv_17 ← (do let __k_fl_10 ← (pure pairs); let __k_fi_11 ← (pure ([] : List (KorePattern × KorePattern))); __k_fl_10.foldlM (fun __fold_acc_0 __fold_el_1 => (do let __k_lv_12 ← (pure __fold_el_1); (let __k_p1_15 := (__k_lv_12).1; let __k_p2_16 := (__k_lv_12).2; (let k := __k_p1_15; (do let __k_if_14 ← (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_named_variable th k)); (match __k_scrut_13 with | (Option.some x) => (pure (__kayo_fn_has free x)) | Option.none => (pure true))); if __k_if_14 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))))) __k_fi_11); (let bearing := __k_lv_17; (do let __k_lv_24 ← (do let __k_fl_18 ← (pure bearing); let __k_fi_19 ← (pure ([] : List SEntry)); __k_fl_18.foldlM (fun __fold_acc_2 __fold_el_3 => (do let __k_lv_20 ← (pure __fold_el_3); (let __k_p1_22 := (__k_lv_20).1; let __k_p2_23 := (__k_lv_20).2; (let k := __k_p1_22; (let v := __k_p2_23; (do let __k_scrut_21 ← (KayoBody.lift (__kayo_fn_entry_of th k v)); (match __k_scrut_21 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2)))))))) __k_fi_19); (let entries := __k_lv_24; (if ((UInt64.ofNat (entries).length) != (UInt64.ofNat (bearing).length)) then (pure JwOut.Unknown) else (do let __k_arg_25 ← (KayoBody.lift (__kayo_fn_walk_apply th entries ([] : List String) p)); pure (__kayo_fn_subst_result th __k_arg_25))))))))))) : KayoBody Unit Unit Empty JwOut).run (fun _ => .timeout)
def __kayo_fn_subst_ready (th : Theory) (f : String) (hs : (List KoreSort)) : Outcome (Option ((List KoreSort) × KoreSort)) :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym ps dargs r)) => (do let __k_if_11 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (if ((UInt64.ofNat (ps).length) == (1 : UInt64)) then (pure ((UInt64.ofNat (hs).length) == (1 : UInt64))) else pure false); if __k_sc_1 then (pure ((th).jw).one_inj) else pure false); if __k_sc_2 then (pure (KayoSet.contains (th).funcs f)) else pure false); if __k_sc_3 then (do let __k_fl_4 ← (pure (th).subsorts); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_7 ← (pure __fold_elem); (let __k_p1_9 := (__k_lv_7).1; let __k_p2_10 := (__k_lv_7).2; (let a := __k_p1_9; (let b := __k_p2_10; (do let __k_sc_8 ← (if acc then (KayoBody.lift (__kayo_fn_ground a)) else pure false); if __k_sc_8 then (KayoBody.lift (__kayo_fn_ground b)) else pure false))))))) __k_fi_5) else pure false); if __k_if_11 then (do let __k_lv_12 ← (KayoBody.lift (__kayo_fn_subst_sort ps hs r)); (let res := __k_lv_12; (if (hs == [res]) then (do let __k_arg_18 ← (do let __k_t1_17 ← (do let __k_fl_13 ← (pure dargs); let __k_fi_14 ← (pure ([] : List KoreSort)); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_e_16 ← (KayoBody.lift (__kayo_fn_subst_sort ps hs d)); pure (__fold_acc_0 ++ [__k_e_16])))) __k_fi_14); pure (__k_t1_17, res)); pure (Option.some __k_arg_18)) else (pure Option.none)))) else (pure Option.none)) | Option.none => (pure Option.none))) : KayoBody Unit Unit Empty (Option ((List KoreSort) × KoreSort))).run (fun _ => .timeout)
def __kayo_fn_variable_first (th : Theory) (key : String) : Bool :=
  (__kayo_fn_reading_is th key "variable-first")
@[expose] def __kayo_fn_subst_hook (th : Theory) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : Outcome JwOut :=
  ((if ((__kayo_fn_kvar_sorts th) == ([] : List KoreSort)) then (pure JwOut.Unknown) else (do let __k_lv_1 ← (match args with | (p :: _) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_middle_binder th p)); if __k_if_0 then (pure "binder-middle-variable-position") else (pure "substitution-variable-position")) | _ => (pure "substitution-variable-position")); (let place := __k_lv_1; (do let __k_scrut_3 ← (do let __k_t1_2 ← (KayoBody.lift (__kayo_fn_subst_ready th f hs)); pure (__k_t1_2, args)); (match __k_scrut_3 with | ((Option.some (ts, s)), (p :: (a :: [b]))) => (if (ts != [s, (__kayo_fn_named_sort SORT_KITEM), (__kayo_fn_named_sort SORT_KITEM)]) then (pure JwOut.Unknown) else (if (__kayo_fn_position_unread th place) then (pure (__kayo_fn_ticket place)) else (if (__kayo_fn_reading_is th place "position-rest") then (pure JwOut.Unknown) else (if (__kayo_fn_variable_first th place) then (KayoBody.lift (__kayo_fn_subst_pairs th p [(a, b)])) else (if (__kayo_fn_reading_is th place "variable-last") then (KayoBody.lift (__kayo_fn_subst_pairs th p [(b, a)])) else (pure (__kayo_fn_ticket place))))))) | ((Option.some (ts, s)), (p :: [m])) => (match ts with | (t :: [(KoreSort.App n [])]) => (do let __k_if_4 ← (if (t == s) then (pure ((KayoMap.get (th).sort_hooks n) == (Option.some "MAP.Map"))) else pure false); if __k_if_4 then (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_map_pairs th m)); (match __k_scrut_5 with | (Option.some pairs) => (KayoBody.lift (__kayo_fn_subst_pairs th p pairs)) | Option.none => (pure JwOut.Unknown))) else (pure JwOut.Unknown)) | _ => (pure JwOut.Unknown)) | _ => (pure JwOut.Unknown)))))) : KayoBody Unit Unit Empty JwOut).run (fun _ => .timeout)
def __kayo_fn_carries (th : Theory) : Bool :=
  Id.run ((if (__kayo_fn_reading_is th "hook-at-declared-sort" "hook-carries") then pure true else (pure (__kayo_fn_reading_is th "hook-at-declared-sort" "dedup"))) : Id Bool)
def __kayo_fn_dotk : KorePattern :=
  (KorePattern.App (KoreApp.App "dotk" [] []))
def __kayo_fn_residual (th : Theory) (param : String) : JwOut :=
  (match (__kayo_fn_reading th param) with | (Option.some "closure-none") => (JwOut.NoVal ) | (Option.some "any-member") => (JwOut.Itself true) | (Option.some "rest") => (JwOut.Unknown ) | _ => (__kayo_fn_ticket param))
def __kayo_fn_writer (th : Theory) : Bool :=
  Id.run ((pure ((KayoMap.get (th).syms "dotk") == (Option.some (SymInfo.Sym ([] : List String) ([] : List KoreSort) (__kayo_fn_named_sort K_SORT))))) : Id Bool)
def __kayo_fn_free_answer (th : Theory) (dargs : (List KoreSort)) (r : KoreSort) (one : Bool) : JwOut :=
  Id.run ((match dargs with | [a] => (if (r != (__kayo_fn_named_sort K_SORT)) then (if one then (pure JwOut.Unknown) else (if (__kayo_fn_carries th) then (pure JwOut.NoVal) else (pure (__kayo_fn_ticket "hook-at-declared-sort")))) else (do let __k_if_0 ← (if (a != (__kayo_fn_named_sort SORT_KITEM)) then (pure (!(__kayo_fn_carries th))) else pure false); if __k_if_0 then (pure (__kayo_fn_ticket "hook-at-declared-sort")) else (if (__kayo_fn_writer th) then (pure (JwOut.Val (__kayo_fn_dotk ))) else (pure (JwOut.Halt (KoreEnd.Unwritable (__kayo_fn_named_sort K_SORT) T778)))))) | _ => (if one then (pure (JwOut.Itself true)) else (pure (__kayo_fn_residual th "random-and-uuid-results")))) : Id JwOut)
def __kayo_fn_off_hook (key : String) : Bool :=
  Id.run ((do let __k_sc_6 ← (do let __k_sc_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "IO.open") then pure true else (pure (key == "IO.tell"))); if __k_sc_0 then pure true else (pure (key == "IO.getc"))); if __k_sc_1 then pure true else (pure (key == "IO.read"))); if __k_sc_2 then pure true else (pure (key == "IO.putc"))); if __k_sc_3 then pure true else (pure (key == "IO.write"))); if __k_sc_4 then pure true else (pure (key == "IO.close"))); if __k_sc_5 then pure true else (pure (key == "IO.time"))); if __k_sc_6 then pure true else (pure (key == "IO.remove"))) : Id Bool)
def __kayo_fn_off_sort (th : Theory) (r : KoreSort) : Outcome Bool :=
  ((match r with | (KoreSort.App n []) => (do let __k_sc_5 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (n != K_SORT) then (pure (n != SORT_KITEM)) else pure false); if __k_sc_0 then (pure (KayoSet.contains ((th).jw).valueless n)) else pure false); if __k_sc_1 then (pure (!((th).jw).ctor_poly)) else pure false); if __k_sc_2 then (do let __k_nb_4 ← (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_print_sort r)); pure (KayoSet.contains ((th).jw).ctor_sorts __k_e_3)); pure (!__k_nb_4)) else pure false); if __k_sc_5 then (do let __k_fl_6 ← (pure (th).subsorts); let __k_fi_7 ← (pure true); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_9 ← (pure __fold_elem); (let __k_p1_13 := (__k_lv_9).1; let __k_p2_14 := (__k_lv_9).2; (let a := __k_p1_13; (let b := __k_p2_14; (do let __k_sc_12 ← (do let __k_sc_11 ← (do let __k_sc_10 ← (if acc then (KayoBody.lift (__kayo_fn_ground a)) else pure false); if __k_sc_10 then (KayoBody.lift (__kayo_fn_ground b)) else pure false); if __k_sc_11 then (pure (a != r)) else pure false); if __k_sc_12 then (pure (b != r)) else pure false))))))) __k_fi_7) else pure false) | _ => (pure false)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_jw_active (th : Theory) : Bool :=
  Id.run ((pure (th).jw_on) : Id Bool)
def __kayo_fn_unit_decl (th : Theory) (key : String) (dargs : (List KoreSort)) (r : KoreSort) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (r == (__kayo_fn_named_sort K_SORT)) then (pure (__kayo_fn_writer th)) else pure false); if __k_sc_0 then (match dargs with | (a :: [b]) => (do let __k_sc_1 ← (if (key == "IO.log") then (pure (__kayo_fn_sort_domain_is th a "STRING.String")) else pure false); if __k_sc_1 then (pure (__kayo_fn_sort_domain_is th b "STRING.String")) else pure false) | [a] => (if (key == "IO.traceTerm") then (if (a == (__kayo_fn_named_sort SORT_KITEM)) then pure true else (pure (a == (__kayo_fn_named_sort K_SORT)))) else pure false) | _ => (pure false)) else pure false) : Id Bool)
@[expose] section
inductive kayo_jw_hookIn where
  | call_jw_hook (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern))
  | call_one_valued (th : Theory) (p : KorePattern)
  | call_standing (th : Theory) (p : KorePattern)
  | call_world_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern))
inductive kayo_jw_hookOut where
  | ret_jw_hook : JwOut → kayo_jw_hookOut
  | ret_one_valued : Bool → kayo_jw_hookOut
  | ret_standing : (Option Bool) → kayo_jw_hookOut
  | ret_world_hook : JwOut → kayo_jw_hookOut
abbrev __kayo_req_jw_hook {ε : Type} (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_jw_hookIn kayo_jw_hookOut ε JwOut :=
  KayoBody.bind (KayoBody.request (.call_jw_hook th key f hs args)) fun
    | .ret_jw_hook v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_one_valued {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_jw_hookIn kayo_jw_hookOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_one_valued th p)) fun
    | .ret_one_valued v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_standing {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_jw_hookIn kayo_jw_hookOut ε (Option Bool) :=
  KayoBody.bind (KayoBody.request (.call_standing th p)) fun
    | .ret_standing v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_world_hook {ε : Type} (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_jw_hookIn kayo_jw_hookOut ε JwOut :=
  KayoBody.bind (KayoBody.request (.call_world_hook th key f args)) fun
    | .ret_world_hook v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_jw_hook (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : KayoBody kayo_jw_hookIn kayo_jw_hookOut Empty JwOut :=
  (if (__kayo_fn_json_key key) then (KayoBody.lift (__kayo_fn_json_hook th key f hs args)) else (if (__kayo_fn_subst_key key) then (KayoBody.lift (__kayo_fn_subst_hook th f hs args)) else (if (__kayo_fn_world_key key) then ((__kayo_req_world_hook th key f args)) else (pure JwOut.Unknown))))
def __kayo_body_one_valued (th : Theory) (p : KorePattern) : KayoBody kayo_jw_hookIn kayo_jw_hookOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_1 ← (if (KayoSet.contains (th).total f) then pure true else (do let __k_cmp_0 ← ((__kayo_req_standing th p)); pure (__k_cmp_0 == (Option.some true)))); if __k_sc_1 then (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_one_valued th x)) else pure false)) __k_fi_3) else pure false) | _ => (pure false))
def __kayo_body_standing (th : Theory) (p : KorePattern) : KayoBody kayo_jw_hookIn kayo_jw_hookOut Empty (Option Bool) :=
  (if (!(__kayo_fn_jw_active th)) then (pure Option.none) else (match p with | (KorePattern.App (KoreApp.App f hs args)) => (let __k_scrut_0 := (KayoMap.get (th).hooks f); (match __k_scrut_0 with | (Option.some key) => (if (__kayo_fn_jw_key key) then (do let __k_scrut_1 ← ((__kayo_req_jw_hook th key f hs args)); (match __k_scrut_1 with | (JwOut.Itself d) => (pure (Option.some d)) | _ => (pure Option.none))) else (pure Option.none)) | Option.none => (pure Option.none))) | _ => (pure Option.none)))
def __kayo_body_world_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : KayoBody kayo_jw_hookIn kayo_jw_hookOut Empty JwOut :=
  (let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | (Option.some (SymInfo.Sym [] dargs r)) => (do let __k_if_5 ← (do let __k_sc_1 ← (if (!((th).jw).has_domain) then pure true else (pure (!(KayoSet.contains (th).funcs f)))); if __k_sc_1 then pure true else (do let __k_nb_4 ← (do let __k_fl_2 ← (pure args); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc x => (if acc then ((__kayo_req_one_valued th x)) else pure false)) __k_fi_3); pure (!__k_nb_4))); if __k_if_5 then (pure JwOut.Unknown) else (let one := (KayoSet.contains (th).total f); (if (key == "FFI.free") then (pure (__kayo_fn_free_answer th dargs r one)) else (do let __k_if_7 ← (if (key == "IO.log") then pure true else (pure (key == "IO.traceTerm"))); if __k_if_7 then (if (__kayo_fn_unit_decl th key dargs r) then (pure (JwOut.Val (__kayo_fn_dotk ))) else (pure JwOut.Unknown)) else (if (key == "IO.logString") then (if one then (pure (JwOut.Itself true)) else (pure (__kayo_fn_residual th "log-string-not-total-results"))) else (do let __k_if_8 ← (if (__kayo_fn_off_hook key) then (KayoBody.lift (__kayo_fn_off_sort th r)) else pure false); if __k_if_8 then (if one then (pure JwOut.Unknown) else (if (__kayo_fn_carries th) then (pure JwOut.NoVal) else (pure (__kayo_fn_ticket "hook-at-declared-sort")))) else (if one then (pure (JwOut.Itself true)) else (if (__kayo_fn_io_key key) then (pure (__kayo_fn_residual th "io-world-results")) else (if (__kayo_fn_ffi_key key) then (pure (__kayo_fn_residual th "ffi-world-results")) else (pure JwOut.Unknown)))))))))) | _ => (pure JwOut.Unknown)))
def kayo_jw_hook_body : kayo_jw_hookIn → KayoBody kayo_jw_hookIn kayo_jw_hookOut Empty kayo_jw_hookOut
  | .call_jw_hook th key f hs args => do let v ← __kayo_body_jw_hook th key f hs args; pure (.ret_jw_hook v)
  | .call_one_valued th p => do let v ← __kayo_body_one_valued th p; pure (.ret_one_valued v)
  | .call_standing th p => do let v ← __kayo_body_standing th p; pure (.ret_standing v)
  | .call_world_hook th key f args => do let v ← __kayo_body_world_hook th key f args; pure (.ret_world_hook v)
def kayo_jw_hook_step (r : kayo_jw_hookIn → Outcome kayo_jw_hookOut) (s : kayo_jw_hookIn) := (kayo_jw_hook_body s).run r
theorem kayo_jw_hook_fuel_mono : FuelMono (runFuel kayo_jw_hook_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_jw_hook_body)
theorem kayo_jw_hook_step_eq (__r : kayo_jw_hookIn → Outcome kayo_jw_hookOut) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) :
    kayo_jw_hook_step __r (.call_jw_hook th key f hs args) =
      KayoProg.run (do let v ← __kayo_body_jw_hook th key f hs args; pure (.ret_jw_hook v)) __r := rfl
abbrev kayo_one_valuedIn := kayo_jw_hookIn
abbrev kayo_one_valuedOut := kayo_jw_hookOut
abbrev kayo_one_valued_step := kayo_jw_hook_step
theorem kayo_one_valued_fuel_mono : FuelMono (runFuel kayo_one_valued_step) := kayo_jw_hook_fuel_mono
theorem kayo_one_valued_step_eq (__r : kayo_jw_hookIn → Outcome kayo_jw_hookOut) (th : Theory) (p : KorePattern) :
    kayo_one_valued_step __r (.call_one_valued th p) =
      KayoProg.run (do let v ← __kayo_body_one_valued th p; pure (.ret_one_valued v)) __r := rfl
abbrev kayo_standingIn := kayo_jw_hookIn
abbrev kayo_standingOut := kayo_jw_hookOut
abbrev kayo_standing_step := kayo_jw_hook_step
theorem kayo_standing_fuel_mono : FuelMono (runFuel kayo_standing_step) := kayo_jw_hook_fuel_mono
theorem kayo_standing_step_eq (__r : kayo_jw_hookIn → Outcome kayo_jw_hookOut) (th : Theory) (p : KorePattern) :
    kayo_standing_step __r (.call_standing th p) =
      KayoProg.run (do let v ← __kayo_body_standing th p; pure (.ret_standing v)) __r := rfl
abbrev kayo_world_hookIn := kayo_jw_hookIn
abbrev kayo_world_hookOut := kayo_jw_hookOut
abbrev kayo_world_hook_step := kayo_jw_hook_step
theorem kayo_world_hook_fuel_mono : FuelMono (runFuel kayo_world_hook_step) := kayo_jw_hook_fuel_mono
theorem kayo_world_hook_step_eq (__r : kayo_jw_hookIn → Outcome kayo_jw_hookOut) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    kayo_world_hook_step __r (.call_world_hook th key f args) =
      KayoProg.run (do let v ← __kayo_body_world_hook th key f args; pure (.ret_world_hook v)) __r := rfl
def __kayo_fn_jw_hook_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : Outcome JwOut := do
  match ← runFuel kayo_jw_hook_step fuel (.call_jw_hook th key f hs args) with
  | .ret_jw_hook v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_jw_hook := @__kayo_fn_jw_hook_fuel
def __kayo_fn_jw_hook (th : Theory) (key : String) (f : String) (hs : (List KoreSort)) (args : (List KorePattern)) : Outcome JwOut := __kayo_fn_jw_hook_fuel defaultFuel th key f hs args
def __kayo_fn_one_valued_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_jw_hook_step fuel (.call_one_valued th p) with
  | .ret_one_valued v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_one_valued := @__kayo_fn_one_valued_fuel
def __kayo_fn_one_valued (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_one_valued_fuel defaultFuel th p
def __kayo_fn_standing_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome (Option Bool) := do
  match ← runFuel kayo_jw_hook_step fuel (.call_standing th p) with
  | .ret_standing v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_standing := @__kayo_fn_standing_fuel
def __kayo_fn_standing (th : Theory) (p : KorePattern) : Outcome (Option Bool) := __kayo_fn_standing_fuel defaultFuel th p
def __kayo_fn_world_hook_fuel (fuel : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome JwOut := do
  match ← runFuel kayo_jw_hook_step fuel (.call_world_hook th key f args) with
  | .ret_world_hook v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_world_hook := @__kayo_fn_world_hook_fuel
def __kayo_fn_world_hook (th : Theory) (key : String) (f : String) (args : (List KorePattern)) : Outcome JwOut := __kayo_fn_world_hook_fuel defaultFuel th key f args
end
@[expose] section
inductive kayo_holds_residualIn where
  | call_holds_residual (th : Theory) (p : KorePattern)
inductive kayo_holds_residualOut where
  | ret_holds_residual : Bool → kayo_holds_residualOut
abbrev __kayo_req_holds_residual {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_holds_residualIn kayo_holds_residualOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_holds_residual th p)) fun
    | .ret_holds_residual v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_holds_residual (th : Theory) (p : KorePattern) : KayoBody kayo_holds_residualIn kayo_holds_residualOut Empty Bool :=
  (match p with | (KorePattern.App (KoreApp.App _ _ ps)) => (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_standing th p)); pure (__k_cmp_0 == (Option.some false))); if __k_sc_1 then pure true else (do let __k_fl_2 ← (pure ps); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_holds_residual th x)))) __k_fi_3)) | _ => (pure false))
def kayo_holds_residual_body : kayo_holds_residualIn → KayoBody kayo_holds_residualIn kayo_holds_residualOut Empty kayo_holds_residualOut
  | .call_holds_residual th p => do let v ← __kayo_body_holds_residual th p; pure (.ret_holds_residual v)
def kayo_holds_residual_step (r : kayo_holds_residualIn → Outcome kayo_holds_residualOut) (s : kayo_holds_residualIn) := (kayo_holds_residual_body s).run r
theorem kayo_holds_residual_fuel_mono : FuelMono (runFuel kayo_holds_residual_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_holds_residual_body)
def __kayo_fn_holds_residual_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_holds_residual_step fuel (.call_holds_residual th p) with
  | .ret_holds_residual v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_holds_residual := @__kayo_fn_holds_residual_fuel
def __kayo_fn_holds_residual (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_holds_residual_fuel defaultFuel th p
end
@[expose] def __kayo_fn_drops_residual (th : Theory) (env : Env) (rhs : KorePattern) : Outcome Bool :=
  ((do let __k_sc_0 ← (if (th).jw_on then (pure ((th).jw).world) else pure false); if __k_sc_0 then (do let __k_fl_1 ← (pure ((env).terms).entries); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_4 ← (pure __fold_elem); (let __k_p1_7 := (__k_lv_4).1; let __k_p2_8 := (__k_lv_4).2; (let k := __k_p1_7; (let v := __k_p2_8; (if acc then pure true else (do let __k_sc_5 ← (KayoBody.lift (__kayo_fn_holds_residual th v)); if __k_sc_5 then (do let __k_nb_6 ← (KayoBody.lift (__kayo_fn_free_in k rhs)); pure (!__k_nb_6)) else pure false)))))))) __k_fi_2) else pure false) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_meets_standingIn where
  | call_meets_standing (th : Theory) (p : KorePattern) (t : KorePattern)
  | call_pairs_meet (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern))
inductive kayo_meets_standingOut where
  | ret_meets_standing : Bool → kayo_meets_standingOut
  | ret_pairs_meet : Bool → kayo_meets_standingOut
abbrev __kayo_req_meets_standing {ε : Type} (th : Theory) (p : KorePattern) (t : KorePattern) : KayoBody kayo_meets_standingIn kayo_meets_standingOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_meets_standing th p t)) fun
    | .ret_meets_standing v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pairs_meet {ε : Type} (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_meets_standingIn kayo_meets_standingOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_pairs_meet th ps qs)) fun
    | .ret_pairs_meet v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_meets_standing (th : Theory) (p : KorePattern) (t : KorePattern) : KayoBody kayo_meets_standingIn kayo_meets_standingOut Empty Bool :=
  (do let __k_if_0 ← (if (!(__kayo_fn_jw_active th)) then pure true else (pure (p == t))); if __k_if_0 then (pure false) else (match p with | (KorePattern.ElemVar _) => (pure false) | (KorePattern.SetVar _) => (pure false) | (KorePattern.And _ xs) => (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure false); __k_fl_1.foldlM (fun acc x => (if acc then pure true else ((__kayo_req_meets_standing th x t)))) __k_fi_2) | _ => (match t with | (KorePattern.App (KoreApp.App g _ qs)) => (do let __k_if_4 ← (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_standing th t)); pure (__k_cmp_3 != Option.none)); if __k_if_4 then (pure true) else (match p with | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_5 ← (if (f == g) then (pure ((UInt64.ofNat (ps).length) == (UInt64.ofNat (qs).length))) else pure false); if __k_sc_5 then ((__kayo_req_pairs_meet th ps qs)) else pure false) | _ => (pure false))) | _ => (pure false))))
def __kayo_body_pairs_meet (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : KayoBody kayo_meets_standingIn kayo_meets_standingOut Empty Bool :=
  (let __k_scrut_0 := (ps, qs); (match __k_scrut_0 with | ((p :: pr), (q :: qr)) => (do let __k_sc_1 ← ((__kayo_req_meets_standing th p q)); if __k_sc_1 then pure true else ((__kayo_req_pairs_meet th pr qr))) | _ => (pure false)))
def kayo_meets_standing_body : kayo_meets_standingIn → KayoBody kayo_meets_standingIn kayo_meets_standingOut Empty kayo_meets_standingOut
  | .call_meets_standing th p t => do let v ← __kayo_body_meets_standing th p t; pure (.ret_meets_standing v)
  | .call_pairs_meet th ps qs => do let v ← __kayo_body_pairs_meet th ps qs; pure (.ret_pairs_meet v)
def kayo_meets_standing_step (r : kayo_meets_standingIn → Outcome kayo_meets_standingOut) (s : kayo_meets_standingIn) := (kayo_meets_standing_body s).run r
theorem kayo_meets_standing_fuel_mono : FuelMono (runFuel kayo_meets_standing_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_meets_standing_body)
theorem kayo_meets_standing_step_eq (__r : kayo_meets_standingIn → Outcome kayo_meets_standingOut) (th : Theory) (p : KorePattern) (t : KorePattern) :
    kayo_meets_standing_step __r (.call_meets_standing th p t) =
      KayoProg.run (do let v ← __kayo_body_meets_standing th p t; pure (.ret_meets_standing v)) __r := rfl
abbrev kayo_pairs_meetIn := kayo_meets_standingIn
abbrev kayo_pairs_meetOut := kayo_meets_standingOut
abbrev kayo_pairs_meet_step := kayo_meets_standing_step
theorem kayo_pairs_meet_fuel_mono : FuelMono (runFuel kayo_pairs_meet_step) := kayo_meets_standing_fuel_mono
theorem kayo_pairs_meet_step_eq (__r : kayo_meets_standingIn → Outcome kayo_meets_standingOut) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    kayo_pairs_meet_step __r (.call_pairs_meet th ps qs) =
      KayoProg.run (do let v ← __kayo_body_pairs_meet th ps qs; pure (.ret_pairs_meet v)) __r := rfl
def __kayo_fn_meets_standing_fuel (fuel : Nat) (th : Theory) (p : KorePattern) (t : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_meets_standing_step fuel (.call_meets_standing th p t) with
  | .ret_meets_standing v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_meets_standing := @__kayo_fn_meets_standing_fuel
def __kayo_fn_meets_standing (th : Theory) (p : KorePattern) (t : KorePattern) : Outcome Bool := __kayo_fn_meets_standing_fuel defaultFuel th p t
def __kayo_fn_pairs_meet_fuel (fuel : Nat) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := do
  match ← runFuel kayo_meets_standing_step fuel (.call_pairs_meet th ps qs) with
  | .ret_pairs_meet v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pairs_meet := @__kayo_fn_pairs_meet_fuel
def __kayo_fn_pairs_meet (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) : Outcome Bool := __kayo_fn_pairs_meet_fuel defaultFuel th ps qs
end
@[expose] section
inductive kayo_settled_valueIn where
  | call_settled_value (th : Theory) (p : KorePattern)
inductive kayo_settled_valueOut where
  | ret_settled_value : Bool → kayo_settled_valueOut
abbrev __kayo_req_settled_value {ε : Type} (th : Theory) (p : KorePattern) : KayoBody kayo_settled_valueIn kayo_settled_valueOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_settled_value th p)) fun
    | .ret_settled_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settled_value (th : Theory) (p : KorePattern) : KayoBody kayo_settled_valueIn kayo_settled_valueOut Empty Bool :=
  (match p with | (KorePattern.Dv _ _) => (pure true) | (KorePattern.App (KoreApp.App f _ ps)) => (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_standing th p)); pure (__k_cmp_0 == (Option.some true))); if __k_sc_1 then pure true else (if (!(KayoMap.contains (th).hooks f)) then (pure (!(KayoSet.contains (th).funcs f))) else pure false)); if __k_sc_2 then (do let __k_fl_3 ← (pure ps); let __k_fi_4 ← (pure true); __k_fl_3.foldlM (fun acc x => (if acc then ((__kayo_req_settled_value th x)) else pure false)) __k_fi_4) else pure false) | _ => (pure false))
def kayo_settled_value_body : kayo_settled_valueIn → KayoBody kayo_settled_valueIn kayo_settled_valueOut Empty kayo_settled_valueOut
  | .call_settled_value th p => do let v ← __kayo_body_settled_value th p; pure (.ret_settled_value v)
def kayo_settled_value_step (r : kayo_settled_valueIn → Outcome kayo_settled_valueOut) (s : kayo_settled_valueIn) := (kayo_settled_value_body s).run r
theorem kayo_settled_value_fuel_mono : FuelMono (runFuel kayo_settled_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settled_value_body)
def __kayo_fn_settled_value_fuel (fuel : Nat) (th : Theory) (p : KorePattern) : Outcome Bool := do
  match ← runFuel kayo_settled_value_step fuel (.call_settled_value th p) with
  | .ret_settled_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settled_value := @__kayo_fn_settled_value_fuel
def __kayo_fn_settled_value (th : Theory) (p : KorePattern) : Outcome Bool := __kayo_fn_settled_value_fuel defaultFuel th p
end

end KayoSpec
