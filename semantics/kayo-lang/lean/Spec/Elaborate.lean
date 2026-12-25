module
public import Spec.ElaborateDecls
public import Spec.ElaborateCmp
public import Spec.ElaborateCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers
public import Spec.Tyforms
public import Spec.Usefulness
public import Spec.Verify

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_applied (ts : (List KType)) (x : KExpr) : KExpr :=
  (match ts with | [] => x | _ => (KExpr.Inst ts x))
def __kayo_fn_normal_nat (t : KType) : KayoRes KType :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_nat_form t)); (match __k_scrut_0 with | (Option.some form) => (KayoLift.kLift (__kayo_fn_nat_type form)) | Option.none => (pure t)))
@[expose] section
inductive kayo_resolve_inIn where
  | call_resolve_in (t : KType) (solved : (KayoMap String KType))
inductive kayo_resolve_inOut where
  | ret_resolve_in : KType → kayo_resolve_inOut
abbrev __kayo_req_resolve_in {ε : Type} (t : KType) (solved : (KayoMap String KType)) : KayoBody kayo_resolve_inIn kayo_resolve_inOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_resolve_in t solved)) fun
    | .ret_resolve_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resolve_in (t : KType) (solved : (KayoMap String KType)) : KayoBody kayo_resolve_inIn kayo_resolve_inOut Empty KType :=
  (match t with | (KType.Named n) => (let __k_scrut_0 := (KayoMap.get solved n); (match __k_scrut_0 with | (Option.some u) => ((__kayo_req_resolve_in u solved)) | Option.none => (pure t))) | (KType.Generic n ts) => (do let __k_ca_6 ← (do let __k_arg_5 ← (do let __k_fl_1 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_2 ← (pure ([] : List KType)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_4 ← ((__kayo_req_resolve_in a solved)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); KayoLift.kLift (__kayo_fn_ty_list __k_arg_5)); pure (KType.Generic n __k_ca_6)) | (KType.Tuple a ts) => (do let __k_ca_7 ← ((__kayo_req_resolve_in a solved)); let __k_ca_13 ← (do let __k_arg_12 ← (do let __k_fl_8 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_9 ← (pure ([] : List KType)); __k_fl_8.foldlM (fun __fold_acc_2 __fold_el_3 => (let b := __fold_el_3; (do let __k_e_11 ← ((__kayo_req_resolve_in b solved)); pure (__fold_acc_2 ++ [__k_e_11])))) __k_fi_9); KayoLift.kLift (__kayo_fn_ty_list __k_arg_12)); pure (KType.Tuple __k_ca_7 __k_ca_13)) | (KType.MachineStep m) => (do let __k_ca_14 ← ((__kayo_req_resolve_in m solved)); pure (KType.MachineStep __k_ca_14)) | (KType.MachineTapes m) => (do let __k_ca_15 ← ((__kayo_req_resolve_in m solved)); pure (KType.MachineTapes __k_ca_15)) | (KType.MachineStates m ss) => (do let __k_ca_16 ← ((__kayo_req_resolve_in m solved)); pure (KType.MachineStates __k_ca_16 ss)) | (KType.NatAdd a b) => (do let __k_arg_19 ← (do let __k_ca_17 ← ((__kayo_req_resolve_in a solved)); let __k_ca_18 ← ((__kayo_req_resolve_in b solved)); pure (KType.NatAdd __k_ca_17 __k_ca_18)); KayoLift.kLift (__kayo_fn_normal_nat __k_arg_19)) | (KType.NatSub a b) => (do let __k_arg_22 ← (do let __k_ca_20 ← ((__kayo_req_resolve_in a solved)); let __k_ca_21 ← ((__kayo_req_resolve_in b solved)); pure (KType.NatSub __k_ca_20 __k_ca_21)); KayoLift.kLift (__kayo_fn_normal_nat __k_arg_22)) | (KType.NatMul a b) => (do let __k_arg_25 ← (do let __k_ca_23 ← ((__kayo_req_resolve_in a solved)); let __k_ca_24 ← ((__kayo_req_resolve_in b solved)); pure (KType.NatMul __k_ca_23 __k_ca_24)); KayoLift.kLift (__kayo_fn_normal_nat __k_arg_25)) | _ => (pure t))
def kayo_resolve_in_body : kayo_resolve_inIn → KayoBody kayo_resolve_inIn kayo_resolve_inOut Empty kayo_resolve_inOut
  | .call_resolve_in t solved => do let v ← __kayo_body_resolve_in t solved; pure (.ret_resolve_in v)
def kayo_resolve_in_step (r : kayo_resolve_inIn → Outcome kayo_resolve_inOut) (s : kayo_resolve_inIn) := (kayo_resolve_in_body s).run r
theorem kayo_resolve_in_fuel_mono : FuelMono (runFuel kayo_resolve_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resolve_in_body)
def __kayo_fn_resolve_in_fuel (fuel : Nat) (t : KType) (solved : (KayoMap String KType)) : Outcome KType := do
  match ← runFuel kayo_resolve_in_step fuel (.call_resolve_in t solved) with
  | .ret_resolve_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_in := @__kayo_fn_resolve_in_fuel
def __kayo_fn_resolve_in (t : KType) (solved : (KayoMap String KType)) : Outcome KType := __kayo_fn_resolve_in_fuel defaultFuel t solved
end
def __kayo_fn_resolve (t : KType) (s : Elab) : Outcome KType :=
  ((KayoBody.lift (__kayo_fn_resolve_in t (s).solved)) : KayoBody Unit Unit Empty KType).run (fun _ => .timeout)
def __kayo_fn_mismatch {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] : (Except String T) :=
  (Except.error "type-mismatch")
def __kayo_fn_needed_m9elaborate {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (x : (Option T)) : (Except String T) :=
  (match x with | (Option.some v) => (Except.ok v) | Option.none => (__kayo_fn_mismatch ))
def __kayo_fn_negated_quotient (form : NatForm_m7tyforms) (k : Int) : (Option NatForm_m7tyforms) :=
  Id.run ((do let __k_lv_2 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure ((Int.tmod ((form).constant : Int) k) == (0 : Int))); __k_fl_0.foldlM (fun ok t => (if ok then (pure ((Int.tmod ((t).snd : Int) k) == (0 : Int))) else pure false)) __k_fi_1); (let exact := __k_lv_2; (if exact then (do let __k_arg_7 ← (do let __k_sf_6 ← (do let __k_fl_3 ← (pure (form).terms); let __k_fi_4 ← (pure ([] : List (String × Int))); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (pure (__fold_acc_0 ++ [((t).fst, (((0 : Int) : Int) - (Int.tdiv ((t).snd : Int) k)))])))) __k_fi_4); pure ({ constant := (((0 : Int) : Int) - (Int.tdiv ((form).constant : Int) k)), terms := __k_sf_6 } : NatForm_m7tyforms)); pure (Option.some __k_arg_7)) else (pure Option.none)))) : Id (Option NatForm_m7tyforms))
def __kayo_checked_negated_quotient (form : NatForm_m7tyforms) (k : Int) : KayoRes (Option NatForm_m7tyforms) :=
  (do let __k_lv_4 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kTruncRem (form).constant k)); pure (__k_cmp_2 == (0 : Int))); __k_fl_0.foldlM (fun ok t => (if ok then (do let __k_cmp_3 ← (KayoLift.kLift (KayoInt.kTruncRem (t).snd k)); pure (__k_cmp_3 == (0 : Int))) else pure false)) __k_fi_1); (let exact := __k_lv_4; (if exact then (do let __k_arg_14 ← (do let __k_sf_6 ← (do let __k_b_5 ← (KayoLift.kLift (KayoInt.kTruncDiv (form).constant k)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_5)); let __k_sf_13 ← (do let __k_fl_7 ← (pure (form).terms); let __k_fi_8 ← (pure ([] : List (String × Int))); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_12 ← (do let __k_t2_11 ← (do let __k_b_10 ← (KayoLift.kLift (KayoInt.kTruncDiv (t).snd k)); KayoLift.kLift (KayoInt.kSub (0 : Int) __k_b_10)); pure ((t).fst, __k_t2_11)); pure (__fold_acc_0 ++ [__k_e_12])))) __k_fi_8); pure ({ constant := __k_sf_6, terms := __k_sf_13 } : NatForm_m7tyforms)); pure (Option.some __k_arg_14)) else (pure Option.none))))
def __kayo_fn_without_term (form : NatForm_m7tyforms) (n : String) : NatForm_m7tyforms :=
  Id.run ((do let __k_sf_3 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure ([] : List (String × Int))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (if ((t).fst != n) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); pure ({ form with terms := __k_sf_3 } : NatForm_m7tyforms)) : Id NatForm_m7tyforms)
@[expose] section
inductive kayo_bindIn where
  | call_bind (n : String) (t : KType) (s : Elab)
  | call_solve (form : NatForm_m7tyforms) (s : Elab)
inductive kayo_bindOut where
  | ret_bind : (Except String Elab) → kayo_bindOut
  | ret_solve : (Except String Elab) → kayo_bindOut
abbrev __kayo_req_bind {ε : Type} (n : String) (t : KType) (s : Elab) : KayoBody kayo_bindIn kayo_bindOut ε (Except String Elab) :=
  KayoBody.bind (KayoBody.request (.call_bind n t s)) fun
    | .ret_bind v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_solve {ε : Type} (form : NatForm_m7tyforms) (s : Elab) : KayoBody kayo_bindIn kayo_bindOut ε (Except String Elab) :=
  KayoBody.bind (KayoBody.request (.call_solve form s)) fun
    | .ret_solve v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind (n : String) (t : KType) (s : Elab) : KayoBody kayo_bindIn kayo_bindOut Empty (Except String Elab) :=
  KayoBody.finish ((let bound := ({ s with solved := (KayoMap.insert (s).solved n t), pending := ([] : List NatForm_m7tyforms) } : Elab); (do let __k_fl_1 ← (pure (s).pending); let __k_fi_2 ← (pure (Except.ok bound)); __k_fl_1.foldlM (fun acc form => (do let __k_arg_4 ← (do let __k_tr_3 ← (pure acc); KayoBody.err __k_tr_3); (__kayo_req_solve form __k_arg_4))) __k_fi_2)) : KayoBody kayo_bindIn kayo_bindOut String (Except String Elab)) Except.error
def __kayo_body_solve (form : NatForm_m7tyforms) (s : Elab) : KayoBody kayo_bindIn kayo_bindOut Empty (Except String Elab) :=
  KayoBody.finish ((do let __k_lv_4 ← (do let __k_tr_0 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_nat_type form)); KayoBody.lift (__kayo_fn_resolve __k_arg_1 s)); KayoLift.kLift (__kayo_fn_nat_form __k_arg_2)); pure (__kayo_fn_needed_m9elaborate __k_arg_3)); KayoBody.err __k_tr_0); (let now := __k_lv_4; (do let __k_lv_8 ← (do let __k_fl_5 ← (pure (now).terms); let __k_fi_6 ← (pure ([] : List (String × Int))); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (if (kayoStrStartsWith (t).fst "?") then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_6); (let vars := __k_lv_8; (do let __k_lv_15 ← (do let __k_fl_9 ← (pure vars); let __k_fi_10 ← (pure Option.none); __k_fl_9.foldlM (fun acc v => (match acc with | (Option.some _) => (pure acc) | Option.none => (do let __k_scrut_11 ← (KayoLift.kLift (__kayo_checked_negated_quotient (__kayo_fn_without_term now (v).fst) (v).snd)); (match __k_scrut_11 with | (Option.some value) => (do let __k_if_14 ← (if (decide ((value).constant >= (0 : Int))) then (do let __k_fl_12 ← (pure (value).terms); let __k_fi_13 ← (pure true); __k_fl_12.foldlM (fun ok t => (if ok then (pure (decide ((t).snd >= (0 : Int)))) else pure false)) __k_fi_13) else pure false); if __k_if_14 then (pure (Option.some ((v).fst, value))) else (pure Option.none)) | Option.none => (pure Option.none))))) __k_fi_10); (let solution := __k_lv_15; (let __k_scrut_16 := (solution, vars); (match __k_scrut_16 with | ((Option.some (n, value)), _) => (do let __k_arg_17 ← (KayoLift.kLift (__kayo_fn_nat_type value)); (__kayo_req_bind n __k_arg_17 s)) | (Option.none, []) => (do let __k_if_18 ← (if ((now).constant == (0 : Int)) then (pure ((now).terms == ([] : List (String × Int)))) else pure false); if __k_if_18 then (pure (Except.ok s)) else (pure (__kayo_fn_mismatch ))) | (Option.none, [(n, k)]) => (do let __k_lv_21 ← (do let __k_tr_19 ← (do let __k_arg_20 ← (KayoLift.kLift (__kayo_checked_negated_quotient (__kayo_fn_without_term now n) k)); pure (__kayo_fn_needed_m9elaborate __k_arg_20)); KayoBody.err __k_tr_19); (let value := __k_lv_21; (do let __k_if_22 ← (KayoLift.kLift (__kayo_fn_nat_ge value (0 : Int) (s).bounds)); if __k_if_22 then (do let __k_arg_23 ← (KayoLift.kLift (__kayo_fn_nat_type value)); (__kayo_req_bind n __k_arg_23 s)) else (pure (__kayo_fn_mismatch ))))) | _ => (pure (Except.ok ({ s with pending := (KayoConcat.kConcat (s).pending [now]) } : Elab))))))))))) : KayoBody kayo_bindIn kayo_bindOut String (Except String Elab)) Except.error
def kayo_bind_body : kayo_bindIn → KayoBody kayo_bindIn kayo_bindOut Empty kayo_bindOut
  | .call_bind n t s => do let v ← __kayo_body_bind n t s; pure (.ret_bind v)
  | .call_solve form s => do let v ← __kayo_body_solve form s; pure (.ret_solve v)
def kayo_bind_step (r : kayo_bindIn → Outcome kayo_bindOut) (s : kayo_bindIn) := (kayo_bind_body s).run r
theorem kayo_bind_fuel_mono : FuelMono (runFuel kayo_bind_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_body)
theorem kayo_bind_step_eq (__r : kayo_bindIn → Outcome kayo_bindOut) (n : String) (t : KType) (s : Elab) :
    kayo_bind_step __r (.call_bind n t s) =
      KayoProg.run (do let v ← __kayo_body_bind n t s; pure (.ret_bind v)) __r := rfl
abbrev kayo_solveIn := kayo_bindIn
abbrev kayo_solveOut := kayo_bindOut
abbrev kayo_solve_step := kayo_bind_step
theorem kayo_solve_fuel_mono : FuelMono (runFuel kayo_solve_step) := kayo_bind_fuel_mono
theorem kayo_solve_step_eq (__r : kayo_bindIn → Outcome kayo_bindOut) (form : NatForm_m7tyforms) (s : Elab) :
    kayo_solve_step __r (.call_solve form s) =
      KayoProg.run (do let v ← __kayo_body_solve form s; pure (.ret_solve v)) __r := rfl
def __kayo_fn_bind_fuel (fuel : Nat) (n : String) (t : KType) (s : Elab) : Outcome (Except String Elab) := do
  match ← runFuel kayo_bind_step fuel (.call_bind n t s) with
  | .ret_bind v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind := @__kayo_fn_bind_fuel
def __kayo_fn_bind (n : String) (t : KType) (s : Elab) : Outcome (Except String Elab) := __kayo_fn_bind_fuel defaultFuel n t s
def __kayo_fn_solve_fuel (fuel : Nat) (form : NatForm_m7tyforms) (s : Elab) : Outcome (Except String Elab) := do
  match ← runFuel kayo_bind_step fuel (.call_solve form s) with
  | .ret_solve v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_solve := @__kayo_fn_solve_fuel
def __kayo_fn_solve (form : NatForm_m7tyforms) (s : Elab) : Outcome (Except String Elab) := __kayo_fn_solve_fuel defaultFuel form s
end
def __kayo_fn_joined_kind (a : VarKind) (b : VarKind) : (Option VarKind) :=
  Id.run ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((VarKind.Any ), _) => (pure (Option.some b)) | (_, (VarKind.Any )) => (pure (Option.some a)) | ((VarKind.Scalar ), (VarKind.Integer )) | ((VarKind.Scalar ), (VarKind.Float )) => (pure (Option.some b)) | ((VarKind.Integer ), (VarKind.Scalar )) | ((VarKind.Float ), (VarKind.Scalar )) => (pure (Option.some a)) | _ => (if (a == b) then (pure (Option.some a)) else (pure Option.none)))) : Id (Option VarKind))
def __kayo_fn_kind_admits (k : VarKind) (t : KType) : KayoRes Bool :=
  (match k with | (VarKind.Any ) | (VarKind.Nat ) => (pure true) | (VarKind.Integer ) => (pure (__kayo_fn_is_integer t)) | (VarKind.Float ) => (pure (__kayo_fn_is_float t)) | (VarKind.Scalar ) => (if (__kayo_fn_is_integer t) then pure true else (pure (__kayo_fn_is_float t))))
@[expose] section
inductive kayo_occursIn where
  | call_occurs (n : String) (t : KType)
inductive kayo_occursOut where
  | ret_occurs : Bool → kayo_occursOut
abbrev __kayo_req_occurs {ε : Type} (n : String) (t : KType) : KayoBody kayo_occursIn kayo_occursOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_occurs n t)) fun
    | .ret_occurs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_occurs (n : String) (t : KType) : KayoBody kayo_occursIn kayo_occursOut Empty Bool :=
  (match t with | (KType.Named m) => (pure (m == n)) | (KType.Generic _ ts) => (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else ((__kayo_req_occurs n a)))) __k_fi_1) | (KType.Tuple a ts) => (do let __k_sc_2 ← ((__kayo_req_occurs n a)); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc b => (if acc then pure true else ((__kayo_req_occurs n b)))) __k_fi_4)) | (KType.MachineStep m) | (KType.MachineTapes m) | (KType.MachineStates m _) => ((__kayo_req_occurs n m)) | (KType.NatAdd a b) | (KType.NatSub a b) | (KType.NatMul a b) => (do let __k_sc_5 ← ((__kayo_req_occurs n a)); if __k_sc_5 then pure true else ((__kayo_req_occurs n b))) | _ => (pure false))
def kayo_occurs_body : kayo_occursIn → KayoBody kayo_occursIn kayo_occursOut Empty kayo_occursOut
  | .call_occurs n t => do let v ← __kayo_body_occurs n t; pure (.ret_occurs v)
def kayo_occurs_step (r : kayo_occursIn → Outcome kayo_occursOut) (s : kayo_occursIn) := (kayo_occurs_body s).run r
theorem kayo_occurs_fuel_mono : FuelMono (runFuel kayo_occurs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_occurs_body)
def __kayo_fn_occurs_fuel (fuel : Nat) (n : String) (t : KType) : Outcome Bool := do
  match ← runFuel kayo_occurs_step fuel (.call_occurs n t) with
  | .ret_occurs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_occurs := @__kayo_fn_occurs_fuel
def __kayo_fn_occurs (n : String) (t : KType) : Outcome Bool := __kayo_fn_occurs_fuel defaultFuel n t
end
def __kayo_fn_var_name (t : KType) : (Option String) :=
  Id.run ((match t with | (KType.Named n) => (if (kayoStrStartsWith n "?") then (pure (Option.some n)) else (pure Option.none)) | _ => (pure Option.none)) : Id (Option String))
def __kayo_fn_compound_nat (t : KType) : Bool :=
  Id.run ((match t with | (KType.NatLit _) | (KType.NatAdd _ _) | (KType.NatSub _ _) | (KType.NatMul _ _) => (pure true) | _ => (pure false)) : Id Bool)
def __kayo_fn_init_type (m : KType) (t : KType) : KayoRes (Except String KType) :=
  (let head := ((__kayo_fn_ty_head t)).fst; (if (head == ((__kayo_fn_ty_head m)).fst) then (pure (Except.ok m)) else (if (head == "Trace") then (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_ty_generic "Trace" [m])); pure (Except.ok __k_arg_1)) else (pure (__kayo_fn_mismatch )))))
def __kayo_fn_is_update (t : KType) : Bool :=
  Id.run ((pure (((__kayo_fn_ty_head t)).fst == "#update")) : Id Bool)
def __kayo_fn_takes (a : KType) (b : KType) : Outcome Bool :=
  ((let __k_scrut_0 := (__kayo_fn_var_name a); (match __k_scrut_0 with | (Option.some n) => (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_occurs n b)); pure (!__k_nb_1)) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_widenedIn where
  | call_widened (t : KType)
inductive kayo_widenedOut where
  | ret_widened : KType → kayo_widenedOut
abbrev __kayo_req_widened {ε : Type} (t : KType) : KayoBody kayo_widenedIn kayo_widenedOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_widened t)) fun
    | .ret_widened v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_widened (t : KType) : KayoBody kayo_widenedIn kayo_widenedOut Empty KType :=
  (match t with | (KType.MachineStates m _) => (pure m) | (KType.Generic "Map" (KTypeList.Cons k (KTypeList.Single v))) => (do let __k_ca_2 ← (do let __k_ca_1 ← (do let __k_ca_0 ← ((__kayo_req_widened v)); pure (KTypeList.Single __k_ca_0)); pure (KTypeList.Cons k __k_ca_1)); pure (KType.Generic "Map" __k_ca_2)) | (KType.Generic "->" ts) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_last_type (__kayo_fn_type_list_vec ts))); (match __k_scrut_3 with | (Option.some (ps, r)) => (do let __k_arg_4 ← ((__kayo_req_widened r)); KayoLift.kLift (__kayo_fn_ty_fn ps __k_arg_4)) | Option.none => (pure t))) | (KType.Generic "Option" ts) | (KType.Generic "List" ts) | (KType.Generic "Result" ts) | (KType.Generic "Trace" ts) | (KType.Generic "#update" ts) => (do let __k_arg_9 ← (do let __k_fl_5 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_6 ← (pure ([] : List KType)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_8 ← ((__kayo_req_widened a)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); KayoLift.kLift (__kayo_fn_ty_generic ((__kayo_fn_ty_head t)).fst __k_arg_9)) | (KType.Tuple a ts) => (do let __k_ca_10 ← ((__kayo_req_widened a)); let __k_ca_16 ← (do let __k_arg_15 ← (do let __k_fl_11 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_12 ← (pure ([] : List KType)); __k_fl_11.foldlM (fun __fold_acc_2 __fold_el_3 => (let b := __fold_el_3; (do let __k_e_14 ← ((__kayo_req_widened b)); pure (__fold_acc_2 ++ [__k_e_14])))) __k_fi_12); KayoLift.kLift (__kayo_fn_ty_list __k_arg_15)); pure (KType.Tuple __k_ca_10 __k_ca_16)) | _ => (pure t))
def kayo_widened_body : kayo_widenedIn → KayoBody kayo_widenedIn kayo_widenedOut Empty kayo_widenedOut
  | .call_widened t => do let v ← __kayo_body_widened t; pure (.ret_widened v)
def kayo_widened_step (r : kayo_widenedIn → Outcome kayo_widenedOut) (s : kayo_widenedIn) := (kayo_widened_body s).run r
theorem kayo_widened_fuel_mono : FuelMono (runFuel kayo_widened_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_widened_body)
def __kayo_fn_widened_fuel (fuel : Nat) (t : KType) : Outcome KType := do
  match ← runFuel kayo_widened_step fuel (.call_widened t) with
  | .ret_widened v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_widened := @__kayo_fn_widened_fuel
def __kayo_fn_widened (t : KType) : Outcome KType := __kayo_fn_widened_fuel defaultFuel t
end
@[expose] section
inductive kayo_bind_var_m9elaborateIn where
  | call_bind_var_m9elaborate (n : String) (t : KType) (s : Elab)
  | call_share_init (n : String) (m : String) (s : Elab)
  | call_unify (a0 : KType) (b0 : KType) (s : Elab)
  | call_unify_all (ts : (List KType)) (us : (List KType)) (s : Elab)
  | call_unify_args (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab)
  | call_unify_formers (a : KType) (b : KType) (s : Elab)
  | call_unify_machines (a : KType) (b : KType) (s : Elab)
  | call_unify_same (ts : (List KType)) (us : (List KType)) (s : Elab)
inductive kayo_bind_var_m9elaborateOut where
  | ret_bind_var_m9elaborate : (Except String (KType × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_share_init : (Except String Elab) → kayo_bind_var_m9elaborateOut
  | ret_unify : (Except String (KType × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_unify_all : (Except String ((List KType) × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_unify_args : (Except String ((List KType) × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_unify_formers : (Except String (KType × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_unify_machines : (Except String (KType × Elab)) → kayo_bind_var_m9elaborateOut
  | ret_unify_same : (Except String ((List KType) × Elab)) → kayo_bind_var_m9elaborateOut
abbrev __kayo_req_bind_var_m9elaborate {ε : Type} (n : String) (t : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String (KType × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_bind_var_m9elaborate n t s)) fun
    | .ret_bind_var_m9elaborate v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_share_init {ε : Type} (n : String) (m : String) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String Elab) :=
  KayoBody.bind (KayoBody.request (.call_share_init n m s)) fun
    | .ret_share_init v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify {ε : Type} (a0 : KType) (b0 : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String (KType × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify a0 b0 s)) fun
    | .ret_unify v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify_all {ε : Type} (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String ((List KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify_all ts us s)) fun
    | .ret_unify_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify_args {ε : Type} (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String ((List KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify_args n ts us s)) fun
    | .ret_unify_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify_formers {ε : Type} (a : KType) (b : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String (KType × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify_formers a b s)) fun
    | .ret_unify_formers v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify_machines {ε : Type} (a : KType) (b : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String (KType × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify_machines a b s)) fun
    | .ret_unify_machines v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_unify_same {ε : Type} (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut ε (Except String ((List KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_unify_same ts us s)) fun
    | .ret_unify_same v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind_var_m9elaborate (n : String) (t : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String (KType × Elab)) :=
  KayoBody.finish ((let kind := (KayoMap.getOr (s).kinds n VarKind.Any); (do let __k_lv_7 ← (let __k_scrut_1 := (__kayo_fn_var_name t); (match __k_scrut_1 with | (Option.some m) => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure (__kayo_fn_needed_m9elaborate (__kayo_fn_joined_kind kind (KayoMap.getOr (s).kinds m VarKind.Any)))); KayoBody.err __k_tr_2); (let joined := __k_lv_3; (do let __k_tr_4 ← ((__kayo_req_share_init n m ({ s with kinds := (KayoMap.insert (s).kinds m joined) } : Elab))); KayoBody.err __k_tr_4))) | Option.none => (do let __k_if_5 ← (KayoLift.kLift (__kayo_fn_kind_admits kind t)); if __k_if_5 then (pure s) else (do let __k_tr_6 ← (pure (__kayo_fn_mismatch )); KayoBody.err __k_tr_6)))); (let s1 := __k_lv_7; (do let __k_if_8 ← (KayoBody.lift (__kayo_fn_occurs n t)); if __k_if_8 then (pure (__kayo_fn_mismatch )) else (do let __k_arg_11 ← (do let __k_t2_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_bind n t s1)); KayoBody.err __k_tr_9); pure (t, __k_t2_10)); pure (Except.ok __k_arg_11)))))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String (KType × Elab))) Except.error
def __kayo_body_share_init (n : String) (m : String) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String Elab) :=
  KayoBody.finish ((let __k_scrut_0 := ((KayoMap.get (s).inits n), (KayoMap.get (s).inits m)); (match __k_scrut_0 with | ((Option.some a), (Option.some b)) => (do let __k_arg_3 ← (do let __k_fb_2 ← (do let __k_tr_1 ← ((__kayo_req_unify a b s)); KayoBody.err __k_tr_1); pure (__k_fb_2).snd); pure (Except.ok __k_arg_3)) | ((Option.some a), Option.none) => (pure (Except.ok ({ s with inits := (KayoMap.insert (s).inits m a) } : Elab))) | _ => (pure (Except.ok s)))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String Elab)) Except.error
def __kayo_body_unify (a0 : KType) (b0 : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String (KType × Elab)) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_resolve a0 s)); (let a := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_resolve b0 s)); (let b := __k_lv_1; (if (a == b) then (pure (Except.ok (a, s))) else (do let __k_if_6 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (if (__kayo_fn_compound_nat a) then pure true else (pure (__kayo_fn_compound_nat b))); if __k_sc_2 then (do let __k_nb_3 ← (KayoBody.lift (__kayo_fn_takes a b)); pure (!__k_nb_3)) else pure false); if __k_sc_4 then (do let __k_nb_5 ← (KayoBody.lift (__kayo_fn_takes b a)); pure (!__k_nb_5)) else pure false); if __k_if_6 then (do let __k_lv_15 ← (do let __k_tr_7 ← (do let __k_arg_14 ← (do let __k_arg_10 ← (do let __k_tr_8 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_nat_form a)); pure (__kayo_fn_needed_m9elaborate __k_arg_9)); KayoBody.err __k_tr_8); let __k_arg_13 ← (do let __k_tr_11 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_nat_form b)); pure (__kayo_fn_needed_m9elaborate __k_arg_12)); KayoBody.err __k_tr_11); KayoLift.kLift (__kayo_fn_nat_sub __k_arg_10 __k_arg_13)); KayoBody.lift (__kayo_fn_solve __k_arg_14 s)); KayoBody.err __k_tr_7); (let s1 := __k_lv_15; (do let __k_arg_17 ← (do let __k_t1_16 ← (KayoBody.lift (__kayo_fn_resolve b s1)); pure (__k_t1_16, s1)); pure (Except.ok __k_arg_17)))) else (let __k_scrut_18 := ((__kayo_fn_var_name a), (__kayo_fn_var_name b)); (match __k_scrut_18 with | ((Option.some n), Option.none) => (let __k_scrut_19 := (KayoMap.get (s).inits n); (match __k_scrut_19 with | (Option.some m) => (do let __k_lv_21 ← (do let __k_tr_20 ← (KayoLift.kLift (__kayo_fn_init_type m b)); KayoBody.err __k_tr_20); (let t := __k_lv_21; (do let __k_arg_23 ← (do let __k_tr_22 ← (KayoBody.lift (__kayo_fn_bind n t s)); KayoBody.err __k_tr_22); (__kayo_req_unify t b __k_arg_23)))) | Option.none => ((__kayo_req_bind_var_m9elaborate n b s)))) | (Option.none, (Option.some n)) => (let __k_scrut_24 := (KayoMap.get (s).inits n); (match __k_scrut_24 with | (Option.some m) => (do let __k_lv_26 ← (do let __k_tr_25 ← (KayoLift.kLift (__kayo_fn_init_type m a)); KayoBody.err __k_tr_25); (let t := __k_lv_26; (do let __k_arg_28 ← (do let __k_tr_27 ← (KayoBody.lift (__kayo_fn_bind n t s)); KayoBody.err __k_tr_27); (__kayo_req_unify a t __k_arg_28)))) | Option.none => (do let __k_arg_30 ← (do let __k_if_29 ← (if (s).«invariant» then pure true else (pure (KayoSet.contains (s).exact n))); if __k_if_29 then (pure a) else (KayoBody.lift (__kayo_fn_widened a))); (__kayo_req_bind_var_m9elaborate n __k_arg_30 s)))) | ((Option.some n), (Option.some m)) => (do let __k_lv_34 ← (let __k_scrut_31 := ((KayoMap.get (s).inits n), (KayoMap.get (s).inits m)); (match __k_scrut_31 with | ((Option.some i), Option.none) => (do let __k_sf_33 ← (do let __k_v_32 ← (if (KayoSet.contains (s).exact m) then (pure i) else (KayoBody.lift (__kayo_fn_widened i))); pure (KayoMap.insert (s).inits n __k_v_32)); pure ({ s with inits := __k_sf_33 } : Elab)) | _ => (pure s))); (let s1 := __k_lv_34; ((__kayo_req_bind_var_m9elaborate n b s1)))) | _ => (do let __k_if_35 ← (if (!(__kayo_fn_is_update b)) then (if ((__kayo_fn_plain_machine a) != a) then pure true else (pure ((__kayo_fn_plain_machine b) != b))) else pure false); if __k_if_35 then ((__kayo_req_unify_machines a b s)) else ((__kayo_req_unify_formers a b s))))))))))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String (KType × Elab))) Except.error
def __kayo_body_unify_all (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String ((List KType) × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (ts, us); (match __k_scrut_0 with | ([], []) => (pure (Except.ok (([] : List KType), s))) | ((t :: tr), (u :: ur)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_unify t u s)); KayoBody.err __k_tr_1); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let v := __k_p1_7; (let s1 := __k_p2_8; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_unify_all tr ur s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let vs := __k_p1_5; (let s2 := __k_p2_6; (pure (Except.ok ((KayoConcat.kConcat [v] vs), s2))))))))))) | _ => (pure (__kayo_fn_mismatch )))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String ((List KType) × Elab))) Except.error
def __kayo_body_unify_args (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String ((List KType) × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (n, (ts, us)); (match __k_scrut_0 with | ("Option", (_, _)) | ("List", (_, _)) | ("Result", (_, _)) | ("Trace", (_, _)) => ((__kayo_req_unify_all ts us s)) | ("Map", ((k :: [v]), (j :: [w]))) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_unify_same [k] [j] s)); KayoBody.err __k_tr_1); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let key := __k_p1_7; (let s1 := __k_p2_8; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_unify v w s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let value := __k_p1_5; (let s2 := __k_p2_6; (pure (Except.ok ((KayoConcat.kConcat key [value]), s2))))))))))) | _ => ((__kayo_req_unify_same ts us s)))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String ((List KType) × Elab))) Except.error
def __kayo_body_unify_formers (a : KType) (b : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String (KType × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KType.Generic "Trace" (KTypeList.Single m)), (KType.Generic "List" (KTypeList.Single e))) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_unify (KType.MachineStep (__kayo_fn_plain_machine m)) e s)); KayoBody.err __k_tr_1); (let __k_p1_5 := (__k_lv_2).1; let __k_p2_6 := (__k_lv_2).2; (let step := __k_p1_5; (let s1 := __k_p2_6; (do let __k_arg_4 ← (do let __k_t1_3 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [step])); pure (__k_t1_3, s1)); pure (Except.ok __k_arg_4)))))) | ((KType.Generic "->" ts), (KType.Generic "->" us)) => (do let __k_lv_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_last_type (__kayo_fn_type_list_vec ts))); pure (__kayo_fn_needed_m9elaborate __k_arg_8)); KayoBody.err __k_tr_7); (let __k_p1_25 := (__k_lv_9).1; let __k_p2_26 := (__k_lv_9).2; (let ps := __k_p1_25; (let r := __k_p2_26; (do let __k_lv_12 ← (do let __k_tr_10 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_last_type (__kayo_fn_type_list_vec us))); pure (__kayo_fn_needed_m9elaborate __k_arg_11)); KayoBody.err __k_tr_10); (let __k_p1_23 := (__k_lv_12).1; let __k_p2_24 := (__k_lv_12).2; (let qs := __k_p1_23; (let q := __k_p2_24; (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_unify_all qs ps s)); KayoBody.err __k_tr_13); (let __k_p1_21 := (__k_lv_14).1; let __k_p2_22 := (__k_lv_14).2; (let params := __k_p1_21; (let s1 := __k_p2_22; (do let __k_lv_16 ← (do let __k_tr_15 ← ((__kayo_req_unify r q s1)); KayoBody.err __k_tr_15); (let __k_p1_19 := (__k_lv_16).1; let __k_p2_20 := (__k_lv_16).2; (let ret := __k_p1_19; (let s2 := __k_p2_20; (do let __k_arg_18 ← (do let __k_t1_17 ← (KayoLift.kLift (__kayo_fn_ty_fn params ret)); pure (__k_t1_17, s2)); pure (Except.ok __k_arg_18)))))))))))))))))) | ((KType.Tuple _ _), (KType.Generic "#update" (KTypeList.Cons v rest))) => ((__kayo_req_unify a (KType.Tuple v rest) s)) | (_, (KType.Generic "#update" (KTypeList.Cons v (KTypeList.Single o)))) => (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_unify a v s)); KayoBody.err __k_tr_27); (let __k_p1_33 := (__k_lv_28).1; let __k_p2_34 := (__k_lv_28).2; (let s1 := __k_p2_34; (do let __k_lv_30 ← (do let __k_tr_29 ← ((__kayo_req_unify KType.Unit o s1)); KayoBody.err __k_tr_29); (let __k_p1_31 := (__k_lv_30).1; let __k_p2_32 := (__k_lv_30).2; (let s2 := __k_p2_32; (pure (Except.ok (a, s2))))))))) | ((KType.Generic n ts), (KType.Generic m us)) => (if (n == m) then (do let __k_lv_36 ← (do let __k_tr_35 ← ((__kayo_req_unify_args n (__kayo_fn_type_list_vec ts) (__kayo_fn_type_list_vec us) s)); KayoBody.err __k_tr_35); (let __k_p1_39 := (__k_lv_36).1; let __k_p2_40 := (__k_lv_36).2; (let args := __k_p1_39; (let s1 := __k_p2_40; (do let __k_arg_38 ← (do let __k_t1_37 ← (KayoLift.kLift (__kayo_fn_ty_generic n args)); pure (__k_t1_37, s1)); pure (Except.ok __k_arg_38)))))) else (pure (__kayo_fn_mismatch ))) | ((KType.Tuple x ts), (KType.Tuple y us)) => (do let __k_lv_42 ← (do let __k_tr_41 ← ((__kayo_req_unify x y s)); KayoBody.err __k_tr_41); (let __k_p1_50 := (__k_lv_42).1; let __k_p2_51 := (__k_lv_42).2; (let z := __k_p1_50; (let s1 := __k_p2_51; (do let __k_lv_44 ← (do let __k_tr_43 ← ((__kayo_req_unify_all (__kayo_fn_type_list_vec ts) (__kayo_fn_type_list_vec us) s1)); KayoBody.err __k_tr_43); (let __k_p1_48 := (__k_lv_44).1; let __k_p2_49 := (__k_lv_44).2; (let args := __k_p1_48; (let s2 := __k_p2_49; (do let __k_arg_47 ← (do let __k_t1_46 ← (do let __k_ca_45 ← (KayoLift.kLift (__kayo_fn_ty_list args)); pure (KType.Tuple z __k_ca_45)); pure (__k_t1_46, s2)); pure (Except.ok __k_arg_47)))))))))) | ((KType.MachineStep m), (KType.MachineStep n)) => (do let __k_lv_53 ← (do let __k_tr_52 ← ((__kayo_req_unify m n s)); KayoBody.err __k_tr_52); (let __k_p1_54 := (__k_lv_53).1; let __k_p2_55 := (__k_lv_53).2; (let t := __k_p1_54; (let s1 := __k_p2_55; (pure (Except.ok ((KType.MachineStep t), s1))))))) | ((KType.MachineTapes m), (KType.MachineTapes n)) => (do let __k_lv_57 ← (do let __k_tr_56 ← ((__kayo_req_unify m n s)); KayoBody.err __k_tr_56); (let __k_p1_58 := (__k_lv_57).1; let __k_p2_59 := (__k_lv_57).2; (let t := __k_p1_58; (let s1 := __k_p2_59; (pure (Except.ok ((KType.MachineTapes t), s1))))))) | _ => (pure (__kayo_fn_mismatch )))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String (KType × Elab))) Except.error
def __kayo_body_unify_machines (a : KType) (b : KType) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String (KType × Elab)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_unify (__kayo_fn_plain_machine a) (__kayo_fn_plain_machine b) s)); KayoBody.err __k_tr_0); (let __k_p1_7 := (__k_lv_1).1; let __k_p2_8 := (__k_lv_1).2; (let s1 := __k_p2_8; (do let __k_if_4 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_type_states (s1).machines a)); let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_type_states (s1).machines b)); KayoLift.kLift (__kayo_fn_state_set_sub __k_arg_2 __k_arg_3)); if __k_if_4 then (do let __k_arg_6 ← (do let __k_t1_5 ← (KayoBody.lift (__kayo_fn_resolve b s1)); pure (__k_t1_5, s1)); pure (Except.ok __k_arg_6)) else (pure (__kayo_fn_mismatch )))))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String (KType × Elab))) Except.error
def __kayo_body_unify_same (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty (Except String ((List KType) × Elab)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_unify_all ts us ({ s with «invariant» := true } : Elab))); KayoBody.err __k_tr_0); (let __k_p1_6 := (__k_lv_1).1; let __k_p2_7 := (__k_lv_1).2; (let s1 := __k_p2_7; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_unify_all us ts s1)); KayoBody.err __k_tr_2); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let args := __k_p1_4; (let s2 := __k_p2_5; (pure (Except.ok (args, ({ s2 with «invariant» := (s).«invariant» } : Elab))))))))))) : KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut String (Except String ((List KType) × Elab))) Except.error
def kayo_bind_var_m9elaborate_body : kayo_bind_var_m9elaborateIn → KayoBody kayo_bind_var_m9elaborateIn kayo_bind_var_m9elaborateOut Empty kayo_bind_var_m9elaborateOut
  | .call_bind_var_m9elaborate n t s => do let v ← __kayo_body_bind_var_m9elaborate n t s; pure (.ret_bind_var_m9elaborate v)
  | .call_share_init n m s => do let v ← __kayo_body_share_init n m s; pure (.ret_share_init v)
  | .call_unify a0 b0 s => do let v ← __kayo_body_unify a0 b0 s; pure (.ret_unify v)
  | .call_unify_all ts us s => do let v ← __kayo_body_unify_all ts us s; pure (.ret_unify_all v)
  | .call_unify_args n ts us s => do let v ← __kayo_body_unify_args n ts us s; pure (.ret_unify_args v)
  | .call_unify_formers a b s => do let v ← __kayo_body_unify_formers a b s; pure (.ret_unify_formers v)
  | .call_unify_machines a b s => do let v ← __kayo_body_unify_machines a b s; pure (.ret_unify_machines v)
  | .call_unify_same ts us s => do let v ← __kayo_body_unify_same ts us s; pure (.ret_unify_same v)
def kayo_bind_var_m9elaborate_step (r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (s : kayo_bind_var_m9elaborateIn) := (kayo_bind_var_m9elaborate_body s).run r
theorem kayo_bind_var_m9elaborate_fuel_mono : FuelMono (runFuel kayo_bind_var_m9elaborate_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_var_m9elaborate_body)
theorem kayo_bind_var_m9elaborate_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (n : String) (t : KType) (s : Elab) :
    kayo_bind_var_m9elaborate_step __r (.call_bind_var_m9elaborate n t s) =
      KayoProg.run (do let v ← __kayo_body_bind_var_m9elaborate n t s; pure (.ret_bind_var_m9elaborate v)) __r := rfl
abbrev kayo_share_initIn := kayo_bind_var_m9elaborateIn
abbrev kayo_share_initOut := kayo_bind_var_m9elaborateOut
abbrev kayo_share_init_step := kayo_bind_var_m9elaborate_step
theorem kayo_share_init_fuel_mono : FuelMono (runFuel kayo_share_init_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_share_init_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (n : String) (m : String) (s : Elab) :
    kayo_share_init_step __r (.call_share_init n m s) =
      KayoProg.run (do let v ← __kayo_body_share_init n m s; pure (.ret_share_init v)) __r := rfl
abbrev kayo_unifyIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unifyOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_fuel_mono : FuelMono (runFuel kayo_unify_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (a0 : KType) (b0 : KType) (s : Elab) :
    kayo_unify_step __r (.call_unify a0 b0 s) =
      KayoProg.run (do let v ← __kayo_body_unify a0 b0 s; pure (.ret_unify v)) __r := rfl
abbrev kayo_unify_allIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unify_allOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_all_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_all_fuel_mono : FuelMono (runFuel kayo_unify_all_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_all_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    kayo_unify_all_step __r (.call_unify_all ts us s) =
      KayoProg.run (do let v ← __kayo_body_unify_all ts us s; pure (.ret_unify_all v)) __r := rfl
abbrev kayo_unify_argsIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unify_argsOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_args_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_args_fuel_mono : FuelMono (runFuel kayo_unify_args_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_args_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    kayo_unify_args_step __r (.call_unify_args n ts us s) =
      KayoProg.run (do let v ← __kayo_body_unify_args n ts us s; pure (.ret_unify_args v)) __r := rfl
abbrev kayo_unify_formersIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unify_formersOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_formers_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_formers_fuel_mono : FuelMono (runFuel kayo_unify_formers_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_formers_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (a : KType) (b : KType) (s : Elab) :
    kayo_unify_formers_step __r (.call_unify_formers a b s) =
      KayoProg.run (do let v ← __kayo_body_unify_formers a b s; pure (.ret_unify_formers v)) __r := rfl
abbrev kayo_unify_machinesIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unify_machinesOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_machines_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_machines_fuel_mono : FuelMono (runFuel kayo_unify_machines_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_machines_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (a : KType) (b : KType) (s : Elab) :
    kayo_unify_machines_step __r (.call_unify_machines a b s) =
      KayoProg.run (do let v ← __kayo_body_unify_machines a b s; pure (.ret_unify_machines v)) __r := rfl
abbrev kayo_unify_sameIn := kayo_bind_var_m9elaborateIn
abbrev kayo_unify_sameOut := kayo_bind_var_m9elaborateOut
abbrev kayo_unify_same_step := kayo_bind_var_m9elaborate_step
theorem kayo_unify_same_fuel_mono : FuelMono (runFuel kayo_unify_same_step) := kayo_bind_var_m9elaborate_fuel_mono
theorem kayo_unify_same_step_eq (__r : kayo_bind_var_m9elaborateIn → Outcome kayo_bind_var_m9elaborateOut) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    kayo_unify_same_step __r (.call_unify_same ts us s) =
      KayoProg.run (do let v ← __kayo_body_unify_same ts us s; pure (.ret_unify_same v)) __r := rfl
def __kayo_fn_bind_var_m9elaborate_fuel (fuel : Nat) (n : String) (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_bind_var_m9elaborate n t s) with
  | .ret_bind_var_m9elaborate v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_var_m9elaborate := @__kayo_fn_bind_var_m9elaborate_fuel
def __kayo_fn_bind_var_m9elaborate (n : String) (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := __kayo_fn_bind_var_m9elaborate_fuel defaultFuel n t s
def __kayo_fn_share_init_fuel (fuel : Nat) (n : String) (m : String) (s : Elab) : Outcome (Except String Elab) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_share_init n m s) with
  | .ret_share_init v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_share_init := @__kayo_fn_share_init_fuel
def __kayo_fn_share_init (n : String) (m : String) (s : Elab) : Outcome (Except String Elab) := __kayo_fn_share_init_fuel defaultFuel n m s
def __kayo_fn_unify_fuel (fuel : Nat) (a0 : KType) (b0 : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify a0 b0 s) with
  | .ret_unify v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify := @__kayo_fn_unify_fuel
def __kayo_fn_unify (a0 : KType) (b0 : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := __kayo_fn_unify_fuel defaultFuel a0 b0 s
def __kayo_fn_unify_all_fuel (fuel : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify_all ts us s) with
  | .ret_unify_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify_all := @__kayo_fn_unify_all_fuel
def __kayo_fn_unify_all (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := __kayo_fn_unify_all_fuel defaultFuel ts us s
def __kayo_fn_unify_args_fuel (fuel : Nat) (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify_args n ts us s) with
  | .ret_unify_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify_args := @__kayo_fn_unify_args_fuel
def __kayo_fn_unify_args (n : String) (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := __kayo_fn_unify_args_fuel defaultFuel n ts us s
def __kayo_fn_unify_formers_fuel (fuel : Nat) (a : KType) (b : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify_formers a b s) with
  | .ret_unify_formers v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify_formers := @__kayo_fn_unify_formers_fuel
def __kayo_fn_unify_formers (a : KType) (b : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := __kayo_fn_unify_formers_fuel defaultFuel a b s
def __kayo_fn_unify_machines_fuel (fuel : Nat) (a : KType) (b : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify_machines a b s) with
  | .ret_unify_machines v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify_machines := @__kayo_fn_unify_machines_fuel
def __kayo_fn_unify_machines (a : KType) (b : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := __kayo_fn_unify_machines_fuel defaultFuel a b s
def __kayo_fn_unify_same_fuel (fuel : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := do
  match ← runFuel kayo_bind_var_m9elaborate_step fuel (.call_unify_same ts us s) with
  | .ret_unify_same v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_unify_same := @__kayo_fn_unify_same_fuel
def __kayo_fn_unify_same (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := __kayo_fn_unify_same_fuel defaultFuel ts us s
end
def __kayo_fn_at_type (t : KType) (u : KType) (s : Elab) : Outcome (Except String Elab) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_unify t u s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s1 := __k_p2_3; (pure (Except.ok s1))))) : KayoBody Unit Unit String (Except String Elab)) Except.error : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_open_init (t : KType) (s : Elab) : KayoRes (Option (String × KType)) :=
  kayoFinishOpt ((do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_var_name t)); kayoUnwrapOpt __k_tr_0); (let n := __k_lv_1; (do let __k_arg_4 ← (do let __k_t2_3 ← (do let __k_tr_2 ← (pure (KayoMap.get (s).inits n)); kayoUnwrapOpt __k_tr_2); pure (n, __k_t2_3)); pure (Option.some __k_arg_4)))) : KayoOpt (Option (String × KType)))
def __kayo_fn_tuple_of (ts : (List KType)) : KayoRes KType :=
  (match ts with | (a :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_ty_list rest)); pure (KType.Tuple a __k_ca_0)) | [] => (pure KType.Unit))
@[expose] section
inductive kayo_joined_allIn where
  | call_joined_all (ts : (List KType)) (us : (List KType)) (s : Elab)
  | call_joined_m9elaborate (a0 : KType) (b0 : KType) (s : Elab)
inductive kayo_joined_allOut where
  | ret_joined_all : (Except String ((List KType) × Elab)) → kayo_joined_allOut
  | ret_joined_m9elaborate : (Except String (KType × Elab)) → kayo_joined_allOut
abbrev __kayo_req_joined_all {ε : Type} (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_joined_allIn kayo_joined_allOut ε (Except String ((List KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_joined_all ts us s)) fun
    | .ret_joined_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_joined_m9elaborate {ε : Type} (a0 : KType) (b0 : KType) (s : Elab) : KayoBody kayo_joined_allIn kayo_joined_allOut ε (Except String (KType × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_joined_m9elaborate a0 b0 s)) fun
    | .ret_joined_m9elaborate v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_joined_all (ts : (List KType)) (us : (List KType)) (s : Elab) : KayoBody kayo_joined_allIn kayo_joined_allOut Empty (Except String ((List KType) × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (ts, us); (match __k_scrut_0 with | ([], []) => (pure (Except.ok (([] : List KType), s))) | ((t :: tr), (u :: ur)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_joined_m9elaborate t u s)); KayoBody.err __k_tr_1); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let v := __k_p1_7; (let s1 := __k_p2_8; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_joined_all tr ur s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let vs := __k_p1_5; (let s2 := __k_p2_6; (pure (Except.ok ((KayoConcat.kConcat [v] vs), s2))))))))))) | _ => (pure (__kayo_fn_mismatch )))) : KayoBody kayo_joined_allIn kayo_joined_allOut String (Except String ((List KType) × Elab))) Except.error
def __kayo_body_joined_m9elaborate (a0 : KType) (b0 : KType) (s : Elab) : KayoBody kayo_joined_allIn kayo_joined_allOut Empty (Except String (KType × Elab)) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_resolve a0 s)); (let a := __k_lv_0; (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_resolve b0 s)); (let b := __k_lv_1; (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_ty_join (s).machines a b)); (match __k_scrut_2 with | (Option.some t) => (pure (Except.ok (t, s))) | Option.none => (let __k_scrut_3 := (a, b); (match __k_scrut_3 with | ((KType.Tuple x ts), (KType.Tuple y us)) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_joined_all (KayoConcat.kConcat [x] (__kayo_fn_type_list_vec ts)) (KayoConcat.kConcat [y] (__kayo_fn_type_list_vec us)) s)); KayoBody.err __k_tr_4); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let args := __k_p1_8; (let s1 := __k_p2_9; (do let __k_arg_7 ← (do let __k_t1_6 ← (KayoLift.kLift (__kayo_fn_tuple_of args)); pure (__k_t1_6, s1)); pure (Except.ok __k_arg_7)))))) | ((KType.Generic n ts), (KType.Generic m us)) => (let __k_scrut_10 := ((n == m), n); (match __k_scrut_10 with | (true, "Option") | (true, "List") | (true, "Result") | (true, "Trace") => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_joined_all (__kayo_fn_type_list_vec ts) (__kayo_fn_type_list_vec us) s)); KayoBody.err __k_tr_11); (let __k_p1_15 := (__k_lv_12).1; let __k_p2_16 := (__k_lv_12).2; (let args := __k_p1_15; (let s1 := __k_p2_16; (do let __k_arg_14 ← (do let __k_t1_13 ← (KayoLift.kLift (__kayo_fn_ty_generic n args)); pure (__k_t1_13, s1)); pure (Except.ok __k_arg_14)))))) | (true, "Map") => (let __k_scrut_17 := ((__kayo_fn_type_list_vec ts), (__kayo_fn_type_list_vec us)); (match __k_scrut_17 with | ((k :: [v]), (j :: [w])) => (do let __k_lv_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_unify_same [j] [k] s)); KayoBody.err __k_tr_18); (let __k_p1_26 := (__k_lv_19).1; let __k_p2_27 := (__k_lv_19).2; (let key := __k_p1_26; (let s1 := __k_p2_27; (do let __k_lv_21 ← (do let __k_tr_20 ← ((__kayo_req_joined_m9elaborate v w s1)); KayoBody.err __k_tr_20); (let __k_p1_24 := (__k_lv_21).1; let __k_p2_25 := (__k_lv_21).2; (let value := __k_p1_24; (let s2 := __k_p2_25; (do let __k_arg_23 ← (do let __k_t1_22 ← (KayoLift.kLift (__kayo_fn_ty_generic n (KayoConcat.kConcat key [value]))); pure (__k_t1_22, s2)); pure (Except.ok __k_arg_23)))))))))) | _ => (pure (__kayo_fn_mismatch )))) | _ => (KayoBody.lift (__kayo_fn_unify b a s)))) | _ => (do let __k_scrut_30 ← (do let __k_t1_28 ← (KayoLift.kLift (__kayo_fn_open_init a s)); let __k_t2_29 ← (KayoLift.kLift (__kayo_fn_open_init b s)); pure (__k_t1_28, __k_t2_29)); (match __k_scrut_30 with | ((Option.some (n, m)), Option.none) => (let __k_scrut_31 := (__kayo_fn_var_name b); (match __k_scrut_31 with | (Option.some _) => (KayoBody.lift (__kayo_fn_unify b a s)) | Option.none => (do let __k_lv_33 ← (do let __k_tr_32 ← (KayoLift.kLift (__kayo_fn_init_type m b)); KayoBody.err __k_tr_32); (let t := __k_lv_33; (do let __k_arg_35 ← (do let __k_tr_34 ← (KayoBody.lift (__kayo_fn_bind n t s)); KayoBody.err __k_tr_34); (__kayo_req_joined_m9elaborate t b __k_arg_35)))))) | (Option.none, (Option.some (n, m))) => (let __k_scrut_36 := (__kayo_fn_var_name a); (match __k_scrut_36 with | (Option.some _) => (KayoBody.lift (__kayo_fn_unify b a s)) | Option.none => (do let __k_lv_38 ← (do let __k_tr_37 ← (KayoLift.kLift (__kayo_fn_init_type m a)); KayoBody.err __k_tr_37); (let t := __k_lv_38; (do let __k_arg_40 ← (do let __k_tr_39 ← (KayoBody.lift (__kayo_fn_bind n t s)); KayoBody.err __k_tr_39); (__kayo_req_joined_m9elaborate a t __k_arg_40)))))) | _ => (let __k_scrut_41 := (__kayo_fn_var_name b); (match __k_scrut_41 with | (Option.some n) => (do let __k_arg_42 ← (if (KayoSet.contains (s).exact n) then (pure a) else (KayoBody.lift (__kayo_fn_widened a))); KayoBody.lift (__kayo_fn_unify b __k_arg_42 s)) | Option.none => (KayoBody.lift (__kayo_fn_unify b a s)))))))))))))) : KayoBody kayo_joined_allIn kayo_joined_allOut String (Except String (KType × Elab))) Except.error
def kayo_joined_all_body : kayo_joined_allIn → KayoBody kayo_joined_allIn kayo_joined_allOut Empty kayo_joined_allOut
  | .call_joined_all ts us s => do let v ← __kayo_body_joined_all ts us s; pure (.ret_joined_all v)
  | .call_joined_m9elaborate a0 b0 s => do let v ← __kayo_body_joined_m9elaborate a0 b0 s; pure (.ret_joined_m9elaborate v)
def kayo_joined_all_step (r : kayo_joined_allIn → Outcome kayo_joined_allOut) (s : kayo_joined_allIn) := (kayo_joined_all_body s).run r
theorem kayo_joined_all_fuel_mono : FuelMono (runFuel kayo_joined_all_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_joined_all_body)
theorem kayo_joined_all_step_eq (__r : kayo_joined_allIn → Outcome kayo_joined_allOut) (ts : (List KType)) (us : (List KType)) (s : Elab) :
    kayo_joined_all_step __r (.call_joined_all ts us s) =
      KayoProg.run (do let v ← __kayo_body_joined_all ts us s; pure (.ret_joined_all v)) __r := rfl
abbrev kayo_joined_m9elaborateIn := kayo_joined_allIn
abbrev kayo_joined_m9elaborateOut := kayo_joined_allOut
abbrev kayo_joined_m9elaborate_step := kayo_joined_all_step
theorem kayo_joined_m9elaborate_fuel_mono : FuelMono (runFuel kayo_joined_m9elaborate_step) := kayo_joined_all_fuel_mono
theorem kayo_joined_m9elaborate_step_eq (__r : kayo_joined_allIn → Outcome kayo_joined_allOut) (a0 : KType) (b0 : KType) (s : Elab) :
    kayo_joined_m9elaborate_step __r (.call_joined_m9elaborate a0 b0 s) =
      KayoProg.run (do let v ← __kayo_body_joined_m9elaborate a0 b0 s; pure (.ret_joined_m9elaborate v)) __r := rfl
def __kayo_fn_joined_all_fuel (fuel : Nat) (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := do
  match ← runFuel kayo_joined_all_step fuel (.call_joined_all ts us s) with
  | .ret_joined_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_joined_all := @__kayo_fn_joined_all_fuel
def __kayo_fn_joined_all (ts : (List KType)) (us : (List KType)) (s : Elab) : Outcome (Except String ((List KType) × Elab)) := __kayo_fn_joined_all_fuel defaultFuel ts us s
def __kayo_fn_joined_m9elaborate_fuel (fuel : Nat) (a0 : KType) (b0 : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := do
  match ← runFuel kayo_joined_all_step fuel (.call_joined_m9elaborate a0 b0 s) with
  | .ret_joined_m9elaborate v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_joined_m9elaborate := @__kayo_fn_joined_m9elaborate_fuel
def __kayo_fn_joined_m9elaborate (a0 : KType) (b0 : KType) (s : Elab) : Outcome (Except String (KType × Elab)) := __kayo_fn_joined_m9elaborate_fuel defaultFuel a0 b0 s
end
def __kayo_fn_bind_name_m9elaborate (x : String) (t : KType) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) :=
  (KayoBody.finish ((let __k_scrut_0 := (KayoMap.get acc x); (match __k_scrut_0 with | (Option.some prev) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate t prev s)); KayoBody.err __k_tr_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let s1 := __k_p2_4; (pure (Except.ok (acc, s1)))))) | Option.none => (pure (Except.ok ((KayoMap.insert acc x t), s))))) : KayoBody Unit Unit String (Except String ((KayoMap String KType) × Elab))) Except.error : KayoBody Unit Unit Empty (Except String ((KayoMap String KType) × Elab))).run (fun _ => .timeout)
def __kayo_fn_coded {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (x : (Except String T)) (code : String) : (Except String T) :=
  (match x with | (Except.error "type-mismatch") => (Except.error code) | _ => x)
def __kayo_fn_fresh (kind : VarKind) (s : Elab) : (KType × Elab) :=
  Id.run ((let n := (KayoConcat.kConcat "?" (toString ((s).next : Int))); (pure ((KType.Named n), ({ s with next := (((s).next : Int) + (1 : Int)), kinds := (KayoMap.insert (s).kinds n kind) } : Elab)))) : Id (KType × Elab))
def __kayo_checked_fresh (kind : VarKind) (s : Elab) : KayoRes (KType × Elab) :=
  (let n := (KayoConcat.kConcat "?" (toString ((s).next : Int))); (do let __k_t2_2 ← (do let __k_sf_1 ← (KayoLift.kLift (KayoInt.kAdd (s).next (1 : Int))); pure ({ s with next := __k_sf_1, kinds := (KayoMap.insert (s).kinds n kind) } : Elab)); pure ((KType.Named n), __k_t2_2)))
def __kayo_fn_element (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); (let r := __k_lv_0; (let __k_scrut_1 := (__kayo_fn_elem_type r); (match __k_scrut_1 with | (Option.some a) => (pure (Except.ok (a, s))) | Option.none => (do let __k_lv_2 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_8 := (__k_lv_2).1; let __k_p2_9 := (__k_lv_2).2; (let a := __k_p1_8; (let s1 := __k_p2_9; (do let __k_lv_5 ← (do let __k_tr_3 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [a])); KayoBody.lift (__kayo_fn_unify r __k_arg_4 s1)); KayoBody.err __k_tr_3); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let s2 := __k_p2_7; (pure (Except.ok (a, s2)))))))))))))) : KayoBody Unit Unit String (Except String (KType × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (KType × Elab))).run (fun _ => .timeout)
def __kayo_fn_known {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (x : (Option T)) (code : String) : (Except String T) :=
  (__kayo_fn_coded (__kayo_fn_needed_m9elaborate x) code)
def __kayo_fn_inspects_open (p : KPat) (t : KType) (s : Elab) : Outcome Bool :=
  ((do let __k_scrut_2 ← (do let __k_t2_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); pure (__kayo_fn_var_name __k_arg_0)); pure (p, __k_t2_1)); (match __k_scrut_2 with | ((KPat.Wild ), _) | ((KPat.Var _), _) | ((KPat.At _ _), _) | ((KPat.Or _ _), _) | (_, Option.none) => (pure false) | (_, (Option.some n)) => (pure ((KayoMap.get (s).kinds n) == (Option.some VarKind.Any))))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_join_binds_m9elaborate (xs : (KayoMap String KType)) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure (xs).entries); let __k_fi_1 ← (pure (Except.ok (acc, s))); __k_fl_0.foldlM (fun prev e => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let out := __k_p1_9; (let s1 := __k_p2_10; (let __k_scrut_4 := (KayoMap.get out (e).fst); (match __k_scrut_4 with | (Option.some t) => (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate (e).snd t s1)); KayoBody.err __k_tr_5); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let u := __k_p1_7; (let s2 := __k_p2_8; (pure (Except.ok ((KayoMap.insert out (e).fst u), s2))))))) | Option.none => (pure (Except.ok ((KayoMap.insert out (e).fst (e).snd), s1)))))))))) __k_fi_1) : KayoBody Unit Unit String (Except String ((KayoMap String KType) × Elab))) Except.error : KayoBody Unit Unit Empty (Except String ((KayoMap String KType) × Elab))).run (fun _ => .timeout)
def __kayo_fn_literal_type (e : KExpr) (s : Elab) : (KType × Elab) :=
  Id.run ((match e with | (KExpr.FloatLit text) | (KExpr.Neg (KExpr.FloatLit text)) => (let __k_scrut_0 := (__kayo_fn_float_suffix text); (match __k_scrut_0 with | (Option.some w) => (pure (w, s)) | Option.none => (pure (__kayo_fn_fresh VarKind.Float s)))) | _ => (pure (__kayo_fn_fresh VarKind.Integer s))) : Id (KType × Elab))
def __kayo_checked_literal_type (e : KExpr) (s : Elab) : KayoRes (KType × Elab) :=
  (match e with | (KExpr.FloatLit text) | (KExpr.Neg (KExpr.FloatLit text)) => (let __k_scrut_0 := (__kayo_fn_float_suffix text); (match __k_scrut_0 with | (Option.some w) => (pure (w, s)) | Option.none => (KayoLift.kLift (__kayo_checked_fresh VarKind.Float s)))) | _ => (KayoLift.kLift (__kayo_checked_fresh VarKind.Integer s)))
def __kayo_fn_fresh_args (ps : (List KGenericParam)) (s : Elab) : KayoRes ((List KType) × Elab) :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure (([] : List KType), s)); __k_fl_0.foldlM (fun acc p => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_param_least p)); (match __k_scrut_2 with | (Option.some min) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Nat (acc).snd)); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let t := __k_p1_4; (let s1 := __k_p2_5; (pure ((KayoConcat.kConcat (acc).fst [t]), ({ s1 with floors := (KayoConcat.kConcat (s1).floors [({ actual := t, min := min, bounds := (s1).bounds } : NatFloor)]) } : Elab))))))) | Option.none => (do let __k_lv_6 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any (acc).snd)); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let t := __k_p1_7; (let s1 := __k_p2_8; (pure ((KayoConcat.kConcat (acc).fst [t]), s1))))))))) __k_fi_1)
def __kayo_fn_matched_args (env : VerifyEnv) (n : String) (t : KType) (s : Elab) : Outcome (Except String ((List KType) × Elab)) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); (let r := __k_lv_0; (do let __k_lv_1 ← (pure (__kayo_fn_ty_head r)); (let __k_p1_11 := (__k_lv_1).1; let __k_p2_12 := (__k_lv_1).2; (let m := __k_p1_11; (let ts := __k_p2_12; (if (m == n) then (pure (Except.ok (ts, s))) else (do let __k_lv_2 ← (match n with | "Option" => (pure [(KGenericParam.Type "T")]) | "Result" => (pure [(KGenericParam.Type "T"), (KGenericParam.Type "E")]) | _ => (pure (KayoMap.getOr (env).generics n ([] : List KGenericParam)))); (let gps := __k_lv_2; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_fresh_args gps s)); (let __k_p1_9 := (__k_lv_3).1; let __k_p2_10 := (__k_lv_3).2; (let args := __k_p1_9; (let s1 := __k_p2_10; (do let __k_lv_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_built_type env n args)); KayoBody.lift (__kayo_fn_unify r __k_arg_5 s1)); KayoBody.err __k_tr_4); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let s2 := __k_p2_8; (pure (Except.ok (args, s2))))))))))))))))))) : KayoBody Unit Unit String (Except String ((List KType) × Elab))) Except.error : KayoBody Unit Unit Empty (Except String ((List KType) × Elab))).run (fun _ => .timeout)
def __kayo_fn_matched_kind (t : KType) (kind : VarKind) (s : Elab) : Outcome (Except String Elab) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_fresh kind s)); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let v := __k_p1_5; (let s1 := __k_p2_6; (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_unify t v s1)); KayoBody.err __k_tr_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let s2 := __k_p2_4; (pure (Except.ok s2))))))))) : KayoBody Unit Unit String (Except String Elab)) Except.error : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_matched_payload (env : VerifyEnv) (n : String) (tag : String) (t : KType) (s : Elab) : Outcome (Except String (Payload × Elab)) :=
  (KayoBody.finish ((do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_matched_args env n t s)); pure (__kayo_fn_coded __k_arg_1 "invalid-ctor-pattern")); KayoBody.err __k_tr_0); (let __k_p1_8 := (__k_lv_2).1; let __k_p2_9 := (__k_lv_2).2; (let args := __k_p1_8; (let s1 := __k_p2_9; (do let __k_arg_7 ← (do let __k_t1_6 ← (do let __k_tr_3 ← (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_ty_applied n args)); KayoLift.kLift (__kayo_fn_payload_at env __k_arg_4 n tag)); pure (__kayo_fn_known __k_arg_5 "invalid-ctor-pattern")); KayoBody.err __k_tr_3); pure (__k_t1_6, s1)); pure (Except.ok __k_arg_7)))))) : KayoBody Unit Unit String (Except String (Payload × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (Payload × Elab))).run (fun _ => .timeout)
@[expose] section
inductive kayo_pat_itemsIn where
  | call_pat_items (ps : KPatList)
inductive kayo_pat_itemsOut where
  | ret_pat_items : (List KPat) → kayo_pat_itemsOut
abbrev __kayo_req_pat_items {ε : Type} (ps : KPatList) : KayoBody kayo_pat_itemsIn kayo_pat_itemsOut ε (List KPat) :=
  KayoBody.bind (KayoBody.request (.call_pat_items ps)) fun
    | .ret_pat_items v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pat_items (ps : KPatList) : KayoBody kayo_pat_itemsIn kayo_pat_itemsOut Empty (List KPat) :=
  (match ps with | (KPatList.Nil ) => (pure ([] : List KPat)) | (KPatList.Single p) => (pure [p]) | (KPatList.Cons p rest) => (do let __k_b_0 ← ((__kayo_req_pat_items rest)); pure (KayoConcat.kConcat [p] __k_b_0)))
def kayo_pat_items_body : kayo_pat_itemsIn → KayoBody kayo_pat_itemsIn kayo_pat_itemsOut Empty kayo_pat_itemsOut
  | .call_pat_items ps => do let v ← __kayo_body_pat_items ps; pure (.ret_pat_items v)
def kayo_pat_items_step (r : kayo_pat_itemsIn → Outcome kayo_pat_itemsOut) (s : kayo_pat_itemsIn) := (kayo_pat_items_body s).run r
theorem kayo_pat_items_fuel_mono : FuelMono (runFuel kayo_pat_items_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pat_items_body)
def __kayo_fn_pat_items_fuel (fuel : Nat) (ps : KPatList) : Outcome (List KPat) := do
  match ← runFuel kayo_pat_items_step fuel (.call_pat_items ps) with
  | .ret_pat_items v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pat_items := @__kayo_fn_pat_items_fuel
def __kayo_fn_pat_items (ps : KPatList) : Outcome (List KPat) := __kayo_fn_pat_items_fuel defaultFuel ps
end
def __kayo_fn_pat_literal (p : KPat) : (Option KExpr) :=
  Id.run ((match p with | (KPat.IntLit n) | (KPat.DecLit n) => (pure (Option.some (KExpr.IntLit n))) | (KPat.HexLit h) => (pure (Option.some (KExpr.HexLit h))) | (KPat.FloatLit x) => (pure (Option.some (KExpr.FloatLit x))) | (KPat.NegDecLit n) => (pure (Option.some (KExpr.Neg (KExpr.IntLit n)))) | (KPat.NegHexLit h) => (pure (Option.some (KExpr.Neg (KExpr.HexLit h)))) | (KPat.NegFloatLit x) => (pure (Option.some (KExpr.Neg (KExpr.FloatLit x)))) | _ => (pure Option.none)) : Id (Option KExpr))
@[expose] def __kayo_fn_combine_resource_kind (a : String) (b : String) : String :=
  Id.run ((do let __k_if_0 ← (if (a == "linear") then pure true else (pure (b == "linear"))); if __k_if_0 then (pure "linear") else (do let __k_if_1 ← (if (a == "affine") then pure true else (pure (b == "affine"))); if __k_if_1 then (pure "affine") else (pure "copy"))) : Id String)
def __kayo_fn_fields_types (fs : (List KFieldDecl)) : (List KType) :=
  Id.run ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KFieldDecl.Field _ t) => (pure t)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List KType))
@[expose] section
inductive kayo_resource_kindIn where
  | call_resource_kind (env : VerifyEnv) (t : KType) (seen : (KayoSet String))
  | call_resource_kinds (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String))
inductive kayo_resource_kindOut where
  | ret_resource_kind : String → kayo_resource_kindOut
  | ret_resource_kinds : String → kayo_resource_kindOut
abbrev __kayo_req_resource_kind {ε : Type} (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) : KayoBody kayo_resource_kindIn kayo_resource_kindOut ε String :=
  KayoBody.bind (KayoBody.request (.call_resource_kind env t seen)) fun
    | .ret_resource_kind v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resource_kinds {ε : Type} (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) : KayoBody kayo_resource_kindIn kayo_resource_kindOut ε String :=
  KayoBody.bind (KayoBody.request (.call_resource_kinds env ts seen)) fun
    | .ret_resource_kinds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_resource_kind (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) : KayoBody kayo_resource_kindIn kayo_resource_kindOut Empty String :=
  (match t with | (KType.Named n) => (if (KayoSet.contains seen n) then (pure "copy") else (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (KayoMap.getOr (env).variants n ([] : List KVariantDecl))); let __k_fi_1 ← (pure (__kayo_fn_fields_types (KayoConcat.kConcat (KayoMap.getOr (env).structs n ([] : List KFieldDecl)) (KayoMap.getOr (env).machines n ([] : List KFieldDecl))))); __k_fl_0.foldlM (fun acc v => (do let __k_b_2 ← (match v with | (KVariantDecl.Tuple _ ts) | (KVariantDecl.TermTuple _ ts) => (pure (__kayo_fn_type_list_vec ts)) | (KVariantDecl.Struct _ fs) | (KVariantDecl.TermStruct _ fs) => (pure (__kayo_fn_fields_types fs)) | _ => (pure ([] : List KType))); pure (KayoConcat.kConcat acc __k_b_2))) __k_fi_1); (let held := __k_lv_3; (do let __k_arg_4 ← ((__kayo_req_resource_kinds env held (KayoSet.insert seen n))); pure (__kayo_fn_combine_resource_kind (KayoMap.getOr (env).kinds n "copy") __k_arg_4))))) | (KType.Generic "Trace" _) => (pure "copy") | (KType.Generic n args) => ((__kayo_req_resource_kinds env (KayoConcat.kConcat [(KType.Named n)] (__kayo_fn_type_list_vec args)) seen)) | (KType.Tuple a rest) => ((__kayo_req_resource_kinds env (KayoConcat.kConcat [a] (__kayo_fn_type_list_vec rest)) seen)) | (KType.MachineStates m _) => ((__kayo_req_resource_kind env m seen)) | _ => (pure "copy"))
def __kayo_body_resource_kinds (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) : KayoBody kayo_resource_kindIn kayo_resource_kindOut Empty String :=
  (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure "copy"); __k_fl_0.foldlM (fun acc t => (do let __k_arg_2 ← ((__kayo_req_resource_kind env t seen)); pure (__kayo_fn_combine_resource_kind acc __k_arg_2))) __k_fi_1)
def kayo_resource_kind_body : kayo_resource_kindIn → KayoBody kayo_resource_kindIn kayo_resource_kindOut Empty kayo_resource_kindOut
  | .call_resource_kind env t seen => do let v ← __kayo_body_resource_kind env t seen; pure (.ret_resource_kind v)
  | .call_resource_kinds env ts seen => do let v ← __kayo_body_resource_kinds env ts seen; pure (.ret_resource_kinds v)
def kayo_resource_kind_step (r : kayo_resource_kindIn → Outcome kayo_resource_kindOut) (s : kayo_resource_kindIn) := (kayo_resource_kind_body s).run r
theorem kayo_resource_kind_fuel_mono : FuelMono (runFuel kayo_resource_kind_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_resource_kind_body)
theorem kayo_resource_kind_step_eq (__r : kayo_resource_kindIn → Outcome kayo_resource_kindOut) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) :
    kayo_resource_kind_step __r (.call_resource_kind env t seen) =
      KayoProg.run (do let v ← __kayo_body_resource_kind env t seen; pure (.ret_resource_kind v)) __r := rfl
abbrev kayo_resource_kindsIn := kayo_resource_kindIn
abbrev kayo_resource_kindsOut := kayo_resource_kindOut
abbrev kayo_resource_kinds_step := kayo_resource_kind_step
theorem kayo_resource_kinds_fuel_mono : FuelMono (runFuel kayo_resource_kinds_step) := kayo_resource_kind_fuel_mono
theorem kayo_resource_kinds_step_eq (__r : kayo_resource_kindIn → Outcome kayo_resource_kindOut) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) :
    kayo_resource_kinds_step __r (.call_resource_kinds env ts seen) =
      KayoProg.run (do let v ← __kayo_body_resource_kinds env ts seen; pure (.ret_resource_kinds v)) __r := rfl
def __kayo_fn_resource_kind_fuel (fuel : Nat) (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) : Outcome String := do
  match ← runFuel kayo_resource_kind_step fuel (.call_resource_kind env t seen) with
  | .ret_resource_kind v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resource_kind := @__kayo_fn_resource_kind_fuel
def __kayo_fn_resource_kind (env : VerifyEnv) (t : KType) (seen : (KayoSet String)) : Outcome String := __kayo_fn_resource_kind_fuel defaultFuel env t seen
def __kayo_fn_resource_kinds_fuel (fuel : Nat) (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) : Outcome String := do
  match ← runFuel kayo_resource_kind_step fuel (.call_resource_kinds env ts seen) with
  | .ret_resource_kinds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resource_kinds := @__kayo_fn_resource_kinds_fuel
def __kayo_fn_resource_kinds (env : VerifyEnv) (ts : (List KType)) (seen : (KayoSet String)) : Outcome String := __kayo_fn_resource_kinds_fuel defaultFuel env ts seen
end
@[expose] def __kayo_fn_type_resource_kind (t : KType) (env : VerifyEnv) : Outcome String :=
  ((KayoBody.lift (__kayo_fn_resource_kind env t (KayoSet.empty : KayoSet String))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_with_due (d : Due) (s : Elab) : Elab :=
  Id.run ((pure ({ s with dues := (KayoConcat.kConcat (s).dues [d]) } : Elab)) : Id Elab)
@[expose] section
inductive kayo_elem_patternIn where
  | call_elem_pattern (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab)
  | call_elem_patterns (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab)
  | call_field_pattern (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab)
  | call_field_patterns (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab)
  | call_pattern (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab)
  | call_patterns (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab)
inductive kayo_elem_patternOut where
  | ret_elem_pattern : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
  | ret_elem_patterns : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
  | ret_field_pattern : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
  | ret_field_patterns : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
  | ret_pattern : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
  | ret_patterns : (Except String ((KayoMap String KType) × Elab)) → kayo_elem_patternOut
abbrev __kayo_req_elem_pattern {ε : Type} (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elem_pattern env e a whole acc s)) fun
    | .ret_elem_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elem_patterns {ε : Type} (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elem_patterns env es a whole acc s)) fun
    | .ret_elem_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_field_pattern {ε : Type} (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_field_pattern env f ds acc s)) fun
    | .ret_field_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_field_patterns {ε : Type} (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_field_patterns env fs ds acc s)) fun
    | .ret_field_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_pattern {ε : Type} (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_pattern env p t acc s0)) fun
    | .ret_pattern v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_patterns {ε : Type} (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut ε (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_patterns env ps ts code acc s)) fun
    | .ret_patterns v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elem_pattern (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  (match e with | (KListPatElem.Elem p) => ((__kayo_req_pattern env p a acc s)) | (KListPatElem.RestWild ) => (pure (Except.ok (acc, s))) | (KListPatElem.RestBind x) => (KayoBody.lift (__kayo_fn_bind_name_m9elaborate x whole acc s)))
def __kayo_body_elem_patterns (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.finish ((match es with | (KListPatElemList.Nil ) => (pure (Except.ok (acc, s))) | (KListPatElemList.Single e) => ((__kayo_req_elem_pattern env e a whole acc s)) | (KListPatElemList.Cons e rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elem_pattern env e a whole acc s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let binds := __k_p1_2; (let s1 := __k_p2_3; ((__kayo_req_elem_patterns env rest a whole binds s1))))))) : KayoBody kayo_elem_patternIn kayo_elem_patternOut String (Except String ((KayoMap String KType) × Elab))) Except.error
def __kayo_body_field_pattern (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.finish ((match f with | (KFieldPat.Shorthand n) => (do let __k_arg_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_find_field ds n)); pure (__kayo_fn_known __k_arg_1 "unknown-struct-field")); KayoBody.err __k_tr_0); KayoBody.lift (__kayo_fn_bind_name_m9elaborate n __k_arg_2 acc s)) | (KFieldPat.Field n p) => (do let __k_arg_5 ← (do let __k_tr_3 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_find_field ds n)); pure (__kayo_fn_known __k_arg_4 "unknown-struct-field")); KayoBody.err __k_tr_3); (__kayo_req_pattern env p __k_arg_5 acc s))) : KayoBody kayo_elem_patternIn kayo_elem_patternOut String (Except String ((KayoMap String KType) × Elab))) Except.error
def __kayo_body_field_patterns (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.finish ((match fs with | (KFieldPatList.Nil ) | (KFieldPatList.Rest ) => (pure (Except.ok (acc, s))) | (KFieldPatList.Single f) => ((__kayo_req_field_pattern env f ds acc s)) | (KFieldPatList.Cons f rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_field_pattern env f ds acc s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let binds := __k_p1_2; (let s1 := __k_p2_3; ((__kayo_req_field_patterns env rest ds binds s1))))))) : KayoBody kayo_elem_patternIn kayo_elem_patternOut String (Except String ((KayoMap String KType) × Elab))) Except.error
def __kayo_body_pattern (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_sf_0 ← (if (s0).«open» then pure true else (KayoBody.lift (__kayo_fn_inspects_open p t s0))); pure ({ s0 with «open» := __k_sf_0 } : Elab)); (let s := __k_lv_1; (match p with | (KPat.Wild ) => (pure (Except.ok (acc, s))) | (KPat.Var x) => (KayoBody.lift (__kayo_fn_bind_name_m9elaborate x t acc s)) | (KPat.At x q) => (do let __k_if_4 ← (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoBody.lift (__kayo_fn_type_resource_kind __k_arg_2 env)); pure (__k_cmp_3 == "copy")); if __k_if_4 then (do let __k_lv_8 ← (do let __k_tr_5 ← (do let __k_arg_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoLift.kLift (__kayo_fn_matched_type env q __k_arg_6)); KayoBody.lift (__kayo_fn_bind_name_m9elaborate x __k_arg_7 acc s)); KayoBody.err __k_tr_5); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let binds := __k_p1_9; (let s1 := __k_p2_10; ((__kayo_req_pattern env q t binds s1)))))) else (pure (Except.error "linear-at-alias"))) | (KPat.Or a b) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_pattern env a t (KayoMap.empty : KayoMap String KType) s)); KayoBody.err __k_tr_11); (let __k_p1_32 := (__k_lv_12).1; let __k_p2_33 := (__k_lv_12).2; (let xs := __k_p1_32; (let s1 := __k_p2_33; (do let __k_lv_14 ← (do let __k_tr_13 ← ((__kayo_req_pattern env b t (KayoMap.empty : KayoMap String KType) s1)); KayoBody.err __k_tr_13); (let __k_p1_30 := (__k_lv_14).1; let __k_p2_31 := (__k_lv_14).2; (let ys := __k_p1_30; (let s2 := __k_p2_31; (do let __k_lv_25 ← (do let __k_tr_15 ← (do let __k_if_24 ← (do let __k_cmp_19 ← (do let __k_fl_16 ← (pure (xs).entries); let __k_fi_17 ← (pure ([] : List String)); __k_fl_16.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (pure (__fold_acc_0 ++ [(x).fst])))) __k_fi_17); let __k_cmp_23 ← (do let __k_fl_20 ← (pure (ys).entries); let __k_fi_21 ← (pure ([] : List String)); __k_fl_20.foldlM (fun __fold_acc_2 __fold_el_3 => (let y := __fold_el_3; (pure (__fold_acc_2 ++ [(y).fst])))) __k_fi_21); pure (__k_cmp_19 == __k_cmp_23)); if __k_if_24 then (pure (Except.ok ())) else (pure (Except.error "or-pat-binder-mismatch"))); KayoBody.err __k_tr_15); (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_join_binds_m9elaborate xs acc s2)); KayoBody.err __k_tr_26); (let __k_p1_28 := (__k_lv_27).1; let __k_p2_29 := (__k_lv_27).2; (let binds := __k_p1_28; (let s3 := __k_p2_29; (KayoBody.lift (__kayo_fn_join_binds_m9elaborate ys binds s3))))))))))))))) | (KPat.BoolTrue ) | (KPat.BoolFalse ) => (do let __k_arg_37 ← (do let __k_t2_36 ← (do let __k_tr_34 ← (do let __k_arg_35 ← (KayoBody.lift (__kayo_fn_at_type t KType.Bool s)); pure (__kayo_fn_coded __k_arg_35 "invalid-ctor-pattern")); KayoBody.err __k_tr_34); pure (acc, __k_t2_36)); pure (Except.ok __k_arg_37)) | (KPat.StrLit _) => (do let __k_arg_41 ← (do let __k_t2_40 ← (do let __k_tr_38 ← (do let __k_arg_39 ← (KayoBody.lift (__kayo_fn_at_type t KType.Str s)); pure (__kayo_fn_coded __k_arg_39 "invalid-ctor-pattern")); KayoBody.err __k_tr_38); pure (acc, __k_t2_40)); pure (Except.ok __k_arg_41)) | (KPat.Unit ) => (do let __k_arg_45 ← (do let __k_t2_44 ← (do let __k_tr_42 ← (do let __k_arg_43 ← (KayoBody.lift (__kayo_fn_at_type t KType.Unit s)); pure (__kayo_fn_coded __k_arg_43 "invalid-ctor-pattern")); KayoBody.err __k_tr_42); pure (acc, __k_t2_44)); pure (Except.ok __k_arg_45)) | (KPat.Bits bs) => (do let __k_lv_48 ← (do let __k_fl_46 ← (pure bs); let __k_fi_47 ← (pure (0 : Int)); __k_fl_46.foldlM (fun sum b => (match b with | (KBitField.Lit _ w) | (KBitField.HexLit _ w) | (KBitField.Var _ w) => (KayoLift.kLift (KayoInt.kAdd sum w)))) __k_fi_47); (let width := __k_lv_48; (do let __k_lv_52 ← (do let __k_arg_51 ← (do let __k_tr_49 ← (do let __k_arg_50 ← (KayoBody.lift (__kayo_fn_matched_kind t VarKind.Integer s)); pure (__kayo_fn_coded __k_arg_50 "invalid-ctor-pattern")); KayoBody.err __k_tr_49); pure (__kayo_fn_with_due (Due.Bits width t) __k_arg_51)); (let s1 := __k_lv_52; (do let __k_fl_53 ← (pure bs); let __k_fi_54 ← (pure (Except.ok (acc, s1))); __k_fl_53.foldlM (fun prev b => (do let __k_lv_56 ← (do let __k_tr_55 ← (pure prev); KayoBody.err __k_tr_55); (let __k_p1_57 := (__k_lv_56).1; let __k_p2_58 := (__k_lv_56).2; (let binds := __k_p1_57; (let s2 := __k_p2_58; (match b with | (KBitField.Var x w) => (KayoBody.lift (__kayo_fn_bind_name_m9elaborate x (__kayo_fn_bit_type w) binds s2)) | _ => (pure (Except.ok (binds, s2))))))))) __k_fi_54))))) | (KPat.Tuple q qs) => (do let __k_lv_60 ← (do let __k_b_59 ← (KayoBody.lift (__kayo_fn_pat_items qs)); pure (KayoConcat.kConcat [q] __k_b_59)); (let ps := __k_lv_60; (do let __k_scrut_61 ← (KayoBody.lift (__kayo_fn_resolve t s)); (match __k_scrut_61 with | (KType.Tuple a ts) => ((__kayo_req_patterns env ps (KayoConcat.kConcat [a] (__kayo_fn_type_list_vec ts)) "tuple-arity-mismatch" acc s)) | other => (do let __k_lv_69 ← (do let __k_fl_62 ← (pure ps); let __k_fi_63 ← (pure (([] : List KType), s)); __k_fl_62.foldlM (fun __fold_acc __fold_elem => (let prev := __fold_acc; (do let __k_lv_65 ← (pure __fold_elem); (do let __k_lv_66 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any (prev).snd)); (let __k_p1_67 := (__k_lv_66).1; let __k_p2_68 := (__k_lv_66).2; (let v := __k_p1_67; (let s2 := __k_p2_68; (pure ((KayoConcat.kConcat (prev).fst [v]), s2))))))))) __k_fi_63); (let __k_p1_74 := (__k_lv_69).1; let __k_p2_75 := (__k_lv_69).2; (let ts := __k_p1_74; (let s1 := __k_p2_75; (do let __k_lv_73 ← (do let __k_tr_70 ← (do let __k_arg_72 ← (do let __k_arg_71 ← (KayoLift.kLift (__kayo_fn_tuple_of ts)); KayoBody.lift (__kayo_fn_at_type other __k_arg_71 s1)); pure (__kayo_fn_coded __k_arg_72 "tuple-arity-mismatch")); KayoBody.err __k_tr_70); (let s3 := __k_lv_73; ((__kayo_req_patterns env ps ts "tuple-arity-mismatch" acc s3)))))))))))) | (KPat.List es) => (do let __k_lv_78 ← (do let __k_tr_76 ← (do let __k_arg_77 ← (KayoBody.lift (__kayo_fn_element t s)); pure (__kayo_fn_coded __k_arg_77 "invalid-ctor-pattern")); KayoBody.err __k_tr_76); (let __k_p1_79 := (__k_lv_78).1; let __k_p2_80 := (__k_lv_78).2; (let a := __k_p1_79; (let s1 := __k_p2_80; ((__kayo_req_elem_patterns env es a t acc s1)))))) | (KPat.CtorUnit n tag) => (do let __k_scrut_82 ← (do let __k_tr_81 ← (KayoBody.lift (__kayo_fn_matched_payload env n tag t s)); KayoBody.err __k_tr_81); (match __k_scrut_82 with | ((Payload.Tuple []), s1) => (pure (Except.ok (acc, s1))) | ((Payload.Tuple _), _) => (pure (Except.error "ctor-arity-mismatch")) | _ => (pure (Except.error "invalid-ctor-pattern")))) | (KPat.CtorTuple n tag qs) => (do let __k_scrut_84 ← (do let __k_tr_83 ← (KayoBody.lift (__kayo_fn_matched_payload env n tag t s)); KayoBody.err __k_tr_83); (match __k_scrut_84 with | ((Payload.Tuple ts), s1) => (do let __k_arg_85 ← (KayoBody.lift (__kayo_fn_pat_items qs)); (__kayo_req_patterns env __k_arg_85 ts "ctor-arity-mismatch" acc s1)) | _ => (pure (Except.error "invalid-ctor-pattern")))) | (KPat.CtorStruct n tag fs) => (do let __k_scrut_87 ← (do let __k_tr_86 ← (KayoBody.lift (__kayo_fn_matched_payload env n tag t s)); KayoBody.err __k_tr_86); (match __k_scrut_87 with | ((Payload.Record ds), s1) => ((__kayo_req_field_patterns env fs ds acc s1)) | _ => (pure (Except.error "invalid-ctor-pattern")))) | (KPat.Struct n fs) => (do let __k_lv_89 ← (do let __k_tr_88 ← (pure (__kayo_fn_known (KayoMap.get (env).structs n) "unknown-struct-pattern")); KayoBody.err __k_tr_88); (do let __k_lv_92 ← (do let __k_tr_90 ← (do let __k_arg_91 ← (KayoBody.lift (__kayo_fn_matched_args env n t s)); pure (__kayo_fn_coded __k_arg_91 "unknown-struct-pattern")); KayoBody.err __k_tr_90); (let __k_p1_97 := (__k_lv_92).1; let __k_p2_98 := (__k_lv_92).2; (let args := __k_p1_97; (let s1 := __k_p2_98; (do let __k_arg_96 ← (do let __k_tr_93 ← (do let __k_arg_95 ← (do let __k_arg_94 ← (KayoLift.kLift (__kayo_fn_ty_applied n args)); KayoLift.kLift (__kayo_fn_record_fields env __k_arg_94)); pure (__kayo_fn_known __k_arg_95 "unknown-struct-pattern")); KayoBody.err __k_tr_93); (__kayo_req_field_patterns env fs __k_arg_96 acc s1))))))) | (KPat.AnonStruct fs) => (do let __k_arg_102 ← (do let __k_tr_99 ← (do let __k_arg_101 ← (do let __k_arg_100 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoLift.kLift (__kayo_fn_record_fields env __k_arg_100)); pure (__kayo_fn_known __k_arg_101 "unknown-struct-pattern")); KayoBody.err __k_tr_99); (__kayo_req_field_patterns env fs __k_arg_102 acc s)) | _ => (do let __k_lv_104 ← (do let __k_tr_103 ← (pure (__kayo_fn_needed_m9elaborate (__kayo_fn_pat_literal p))); KayoBody.err __k_tr_103); (let e := __k_lv_104; (do let __k_lv_106 ← (do let __k_scrut_105 ← (KayoLift.kLift (__kayo_checked_literal_type e s)); (match __k_scrut_105 with | (w, s2) => (KayoBody.lift (__kayo_fn_at_type t w s2)))); (let s1 := __k_lv_106; (do let __k_arg_110 ← (do let __k_t2_109 ← (do let __k_arg_108 ← (do let __k_tr_107 ← (pure (__kayo_fn_coded s1 "invalid-ctor-pattern")); KayoBody.err __k_tr_107); pure (__kayo_fn_with_due (Due.Literal e t) __k_arg_108)); pure (acc, __k_t2_109)); pure (Except.ok __k_arg_110))))))))) : KayoBody kayo_elem_patternIn kayo_elem_patternOut String (Except String ((KayoMap String KType) × Elab))) Except.error
def __kayo_body_patterns (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) : KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty (Except String ((KayoMap String KType) × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, ts); (match __k_scrut_0 with | ([], []) => (pure (Except.ok (acc, s))) | ((p :: pr), (t :: tr)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_pattern env p t acc s)); KayoBody.err __k_tr_1); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let binds := __k_p1_3; (let s1 := __k_p2_4; ((__kayo_req_patterns env pr tr code binds s1)))))) | _ => (pure (Except.error code)))) : KayoBody kayo_elem_patternIn kayo_elem_patternOut String (Except String ((KayoMap String KType) × Elab))) Except.error
def kayo_elem_pattern_body : kayo_elem_patternIn → KayoBody kayo_elem_patternIn kayo_elem_patternOut Empty kayo_elem_patternOut
  | .call_elem_pattern env e a whole acc s => do let v ← __kayo_body_elem_pattern env e a whole acc s; pure (.ret_elem_pattern v)
  | .call_elem_patterns env es a whole acc s => do let v ← __kayo_body_elem_patterns env es a whole acc s; pure (.ret_elem_patterns v)
  | .call_field_pattern env f ds acc s => do let v ← __kayo_body_field_pattern env f ds acc s; pure (.ret_field_pattern v)
  | .call_field_patterns env fs ds acc s => do let v ← __kayo_body_field_patterns env fs ds acc s; pure (.ret_field_patterns v)
  | .call_pattern env p t acc s0 => do let v ← __kayo_body_pattern env p t acc s0; pure (.ret_pattern v)
  | .call_patterns env ps ts code acc s => do let v ← __kayo_body_patterns env ps ts code acc s; pure (.ret_patterns v)
def kayo_elem_pattern_step (r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (s : kayo_elem_patternIn) := (kayo_elem_pattern_body s).run r
theorem kayo_elem_pattern_fuel_mono : FuelMono (runFuel kayo_elem_pattern_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elem_pattern_body)
theorem kayo_elem_pattern_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    kayo_elem_pattern_step __r (.call_elem_pattern env e a whole acc s) =
      KayoProg.run (do let v ← __kayo_body_elem_pattern env e a whole acc s; pure (.ret_elem_pattern v)) __r := rfl
abbrev kayo_elem_patternsIn := kayo_elem_patternIn
abbrev kayo_elem_patternsOut := kayo_elem_patternOut
abbrev kayo_elem_patterns_step := kayo_elem_pattern_step
theorem kayo_elem_patterns_fuel_mono : FuelMono (runFuel kayo_elem_patterns_step) := kayo_elem_pattern_fuel_mono
theorem kayo_elem_patterns_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) :
    kayo_elem_patterns_step __r (.call_elem_patterns env es a whole acc s) =
      KayoProg.run (do let v ← __kayo_body_elem_patterns env es a whole acc s; pure (.ret_elem_patterns v)) __r := rfl
abbrev kayo_field_patternIn := kayo_elem_patternIn
abbrev kayo_field_patternOut := kayo_elem_patternOut
abbrev kayo_field_pattern_step := kayo_elem_pattern_step
theorem kayo_field_pattern_fuel_mono : FuelMono (runFuel kayo_field_pattern_step) := kayo_elem_pattern_fuel_mono
theorem kayo_field_pattern_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    kayo_field_pattern_step __r (.call_field_pattern env f ds acc s) =
      KayoProg.run (do let v ← __kayo_body_field_pattern env f ds acc s; pure (.ret_field_pattern v)) __r := rfl
abbrev kayo_field_patternsIn := kayo_elem_patternIn
abbrev kayo_field_patternsOut := kayo_elem_patternOut
abbrev kayo_field_patterns_step := kayo_elem_pattern_step
theorem kayo_field_patterns_fuel_mono : FuelMono (runFuel kayo_field_patterns_step) := kayo_elem_pattern_fuel_mono
theorem kayo_field_patterns_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) :
    kayo_field_patterns_step __r (.call_field_patterns env fs ds acc s) =
      KayoProg.run (do let v ← __kayo_body_field_patterns env fs ds acc s; pure (.ret_field_patterns v)) __r := rfl
abbrev kayo_patternIn := kayo_elem_patternIn
abbrev kayo_patternOut := kayo_elem_patternOut
abbrev kayo_pattern_step := kayo_elem_pattern_step
theorem kayo_pattern_fuel_mono : FuelMono (runFuel kayo_pattern_step) := kayo_elem_pattern_fuel_mono
theorem kayo_pattern_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) :
    kayo_pattern_step __r (.call_pattern env p t acc s0) =
      KayoProg.run (do let v ← __kayo_body_pattern env p t acc s0; pure (.ret_pattern v)) __r := rfl
abbrev kayo_patternsIn := kayo_elem_patternIn
abbrev kayo_patternsOut := kayo_elem_patternOut
abbrev kayo_patterns_step := kayo_elem_pattern_step
theorem kayo_patterns_fuel_mono : FuelMono (runFuel kayo_patterns_step) := kayo_elem_pattern_fuel_mono
theorem kayo_patterns_step_eq (__r : kayo_elem_patternIn → Outcome kayo_elem_patternOut) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) :
    kayo_patterns_step __r (.call_patterns env ps ts code acc s) =
      KayoProg.run (do let v ← __kayo_body_patterns env ps ts code acc s; pure (.ret_patterns v)) __r := rfl
def __kayo_fn_elem_pattern_fuel (fuel : Nat) (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_elem_pattern env e a whole acc s) with
  | .ret_elem_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elem_pattern := @__kayo_fn_elem_pattern_fuel
def __kayo_fn_elem_pattern (env : VerifyEnv) (e : KListPatElem) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_elem_pattern_fuel defaultFuel env e a whole acc s
def __kayo_fn_elem_patterns_fuel (fuel : Nat) (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_elem_patterns env es a whole acc s) with
  | .ret_elem_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elem_patterns := @__kayo_fn_elem_patterns_fuel
def __kayo_fn_elem_patterns (env : VerifyEnv) (es : KListPatElemList) (a : KType) (whole : KType) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_elem_patterns_fuel defaultFuel env es a whole acc s
def __kayo_fn_field_pattern_fuel (fuel : Nat) (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_field_pattern env f ds acc s) with
  | .ret_field_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_field_pattern := @__kayo_fn_field_pattern_fuel
def __kayo_fn_field_pattern (env : VerifyEnv) (f : KFieldPat) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_field_pattern_fuel defaultFuel env f ds acc s
def __kayo_fn_field_patterns_fuel (fuel : Nat) (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_field_patterns env fs ds acc s) with
  | .ret_field_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_field_patterns := @__kayo_fn_field_patterns_fuel
def __kayo_fn_field_patterns (env : VerifyEnv) (fs : KFieldPatList) (ds : (List KFieldDecl)) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_field_patterns_fuel defaultFuel env fs ds acc s
def __kayo_fn_pattern_fuel (fuel : Nat) (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_pattern env p t acc s0) with
  | .ret_pattern v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pattern := @__kayo_fn_pattern_fuel
def __kayo_fn_pattern (env : VerifyEnv) (p : KPat) (t : KType) (acc : (KayoMap String KType)) (s0 : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_pattern_fuel defaultFuel env p t acc s0
def __kayo_fn_patterns_fuel (fuel : Nat) (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := do
  match ← runFuel kayo_elem_pattern_step fuel (.call_patterns env ps ts code acc s) with
  | .ret_patterns v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_patterns := @__kayo_fn_patterns_fuel
def __kayo_fn_patterns (env : VerifyEnv) (ps : (List KPat)) (ts : (List KType)) (code : String) (acc : (KayoMap String KType)) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) := __kayo_fn_patterns_fuel defaultFuel env ps ts code acc s
end
def __kayo_fn_scope_of (env : VerifyEnv) (p : KPat) (t : KType) (s : Elab) : Outcome (Except String (VerifyEnv × Elab)) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_pattern env p t (KayoMap.empty : KayoMap String KType) s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let binds := __k_p1_2; (let s1 := __k_p2_3; (pure (Except.ok ((__kayo_fn_bind_vars env binds), s1))))))) : KayoBody Unit Unit String (Except String (VerifyEnv × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (VerifyEnv × Elab))).run (fun _ => .timeout)
def __kayo_fn_arm_scope_m9elaborate (env : VerifyEnv) (x : (Option String)) (p : KPat) (t : KType) (s : Elab) : Outcome (Except String (VerifyEnv × Elab)) :=
  ((do let __k_lv_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoLift.kLift (__kayo_fn_matched_type env p __k_arg_0)); (let u := __k_lv_1; (KayoBody.lift (__kayo_fn_scope_of (__kayo_fn_subject_env env x u) p u ({ s with «open» := false } : Elab))))) : KayoBody Unit Unit Empty (Except String (VerifyEnv × Elab))).run (fun _ => .timeout)
def __kayo_fn_as_list (x : KExpr) (t : KType) (s : Elab) : Outcome (KExpr × KType) :=
  ((do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); (match __k_scrut_0 with | (KType.Generic "Trace" (KTypeList.Single m)) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [(KType.MachineStep (__kayo_fn_plain_machine m))])); (let steps := __k_lv_1; (pure ((KExpr.Inst [steps] x), steps)))) | u => (pure (x, u)))) : KayoBody Unit Unit Empty (KExpr × KType)).run (fun _ => .timeout)
def __kayo_fn_stmt_expr (st : KStmt) : KayoRes KExpr :=
  (match st with | (KStmt.Let _ _ e) | (KStmt.Requires e) | (KStmt.Emit e) | (KStmt.Discard e) | (KStmt.Expr e) => (pure e))
@[expose] section
inductive kayo_block_partsIn where
  | call_block_parts (b : KBlock)
inductive kayo_block_partsOut where
  | ret_block_parts : (List KExpr) → kayo_block_partsOut
abbrev __kayo_req_block_parts {ε : Type} (b : KBlock) : KayoBody kayo_block_partsIn kayo_block_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_block_parts b)) fun
    | .ret_block_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_block_parts (b : KBlock) : KayoBody kayo_block_partsIn kayo_block_partsOut Empty (List KExpr) :=
  (match b with | (KBlock.Empty ) => (pure ([] : List KExpr)) | (KBlock.Tail e) => (pure [e]) | (KBlock.ExprSeq e rest) => (do let __k_b_0 ← ((__kayo_req_block_parts rest)); pure (KayoConcat.kConcat [e] __k_b_0)) | (KBlock.StmtSeq st rest) => (do let __k_a_2 ← (do let __k_el_1 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_block_parts rest)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)))
def kayo_block_parts_body : kayo_block_partsIn → KayoBody kayo_block_partsIn kayo_block_partsOut Empty kayo_block_partsOut
  | .call_block_parts b => do let v ← __kayo_body_block_parts b; pure (.ret_block_parts v)
def kayo_block_parts_step (r : kayo_block_partsIn → Outcome kayo_block_partsOut) (s : kayo_block_partsIn) := (kayo_block_parts_body s).run r
theorem kayo_block_parts_fuel_mono : FuelMono (runFuel kayo_block_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_block_parts_body)
def __kayo_fn_block_parts_fuel (fuel : Nat) (b : KBlock) : Outcome (List KExpr) := do
  match ← runFuel kayo_block_parts_step fuel (.call_block_parts b) with
  | .ret_block_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_block_parts := @__kayo_fn_block_parts_fuel
def __kayo_fn_block_parts (b : KBlock) : Outcome (List KExpr) := __kayo_fn_block_parts_fuel defaultFuel b
end
@[expose] section
inductive kayo_block_stmtsIn where
  | call_block_stmts (b : KBlock)
inductive kayo_block_stmtsOut where
  | ret_block_stmts : (List KStmt) → kayo_block_stmtsOut
abbrev __kayo_req_block_stmts {ε : Type} (b : KBlock) : KayoBody kayo_block_stmtsIn kayo_block_stmtsOut ε (List KStmt) :=
  KayoBody.bind (KayoBody.request (.call_block_stmts b)) fun
    | .ret_block_stmts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_block_stmts (b : KBlock) : KayoBody kayo_block_stmtsIn kayo_block_stmtsOut Empty (List KStmt) :=
  (match b with | (KBlock.StmtSeq st rest) => (do let __k_b_0 ← ((__kayo_req_block_stmts rest)); pure (KayoConcat.kConcat [st] __k_b_0)) | _ => (pure ([] : List KStmt)))
def kayo_block_stmts_body : kayo_block_stmtsIn → KayoBody kayo_block_stmtsIn kayo_block_stmtsOut Empty kayo_block_stmtsOut
  | .call_block_stmts b => do let v ← __kayo_body_block_stmts b; pure (.ret_block_stmts v)
def kayo_block_stmts_step (r : kayo_block_stmtsIn → Outcome kayo_block_stmtsOut) (s : kayo_block_stmtsIn) := (kayo_block_stmts_body s).run r
theorem kayo_block_stmts_fuel_mono : FuelMono (runFuel kayo_block_stmts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_block_stmts_body)
def __kayo_fn_block_stmts_fuel (fuel : Nat) (b : KBlock) : Outcome (List KStmt) := do
  match ← runFuel kayo_block_stmts_step fuel (.call_block_stmts b) with
  | .ret_block_stmts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_block_stmts := @__kayo_fn_block_stmts_fuel
def __kayo_fn_block_stmts (b : KBlock) : Outcome (List KStmt) := __kayo_fn_block_stmts_fuel defaultFuel b
end
@[expose] section
inductive kayo_bounded_initsIn where
  | call_bounded_inits (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab)
inductive kayo_bounded_initsOut where
  | ret_bounded_inits : (Except String Elab) → kayo_bounded_initsOut
abbrev __kayo_req_bounded_inits {ε : Type} (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) : KayoBody kayo_bounded_initsIn kayo_bounded_initsOut ε (Except String Elab) :=
  KayoBody.bind (KayoBody.request (.call_bounded_inits ps ts s)) fun
    | .ret_bounded_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bounded_inits (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) : KayoBody kayo_bounded_initsIn kayo_bounded_initsOut Empty (Except String Elab) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, ts); (match __k_scrut_0 with | (((KGenericParam.Bound _ _) :: pr), (t :: tr)) => (do let __k_arg_4 ← (do let __k_scrut_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoLift.kLift (__kayo_fn_open_init __k_arg_1 s)); (match __k_scrut_2 with | (Option.some (n, m)) => (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_bind n m s)); KayoBody.err __k_tr_3) | Option.none => (pure s))); (__kayo_req_bounded_inits pr tr __k_arg_4)) | ((_ :: pr), (_ :: tr)) => ((__kayo_req_bounded_inits pr tr s)) | _ => (pure (Except.ok s)))) : KayoBody kayo_bounded_initsIn kayo_bounded_initsOut String (Except String Elab)) Except.error
def kayo_bounded_inits_body : kayo_bounded_initsIn → KayoBody kayo_bounded_initsIn kayo_bounded_initsOut Empty kayo_bounded_initsOut
  | .call_bounded_inits ps ts s => do let v ← __kayo_body_bounded_inits ps ts s; pure (.ret_bounded_inits v)
def kayo_bounded_inits_step (r : kayo_bounded_initsIn → Outcome kayo_bounded_initsOut) (s : kayo_bounded_initsIn) := (kayo_bounded_inits_body s).run r
theorem kayo_bounded_inits_fuel_mono : FuelMono (runFuel kayo_bounded_inits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bounded_inits_body)
def __kayo_fn_bounded_inits_fuel (fuel : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) : Outcome (Except String Elab) := do
  match ← runFuel kayo_bounded_inits_step fuel (.call_bounded_inits ps ts s) with
  | .ret_bounded_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bounded_inits := @__kayo_fn_bounded_inits_fuel
def __kayo_fn_bounded_inits (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) : Outcome (Except String Elab) := __kayo_fn_bounded_inits_fuel defaultFuel ps ts s
end
@[expose] section
inductive kayo_bounded_varsIn where
  | call_bounded_vars (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String))
inductive kayo_bounded_varsOut where
  | ret_bounded_vars : (KayoSet String) → kayo_bounded_varsOut
abbrev __kayo_req_bounded_vars {ε : Type} (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) : KayoBody kayo_bounded_varsIn kayo_bounded_varsOut ε (KayoSet String) :=
  KayoBody.bind (KayoBody.request (.call_bounded_vars ps ts acc)) fun
    | .ret_bounded_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bounded_vars (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) : KayoBody kayo_bounded_varsIn kayo_bounded_varsOut Empty (KayoSet String) :=
  (let __k_scrut_0 := (ps, ts); (match __k_scrut_0 with | (((KGenericParam.Bound _ _) :: pr), (t :: tr)) => (do let __k_arg_2 ← (let __k_scrut_1 := (__kayo_fn_var_name t); (match __k_scrut_1 with | (Option.some n) => (pure (KayoSet.insert acc n)) | Option.none => (pure acc))); (__kayo_req_bounded_vars pr tr __k_arg_2)) | ((_ :: pr), (_ :: tr)) => ((__kayo_req_bounded_vars pr tr acc)) | _ => (pure acc)))
def kayo_bounded_vars_body : kayo_bounded_varsIn → KayoBody kayo_bounded_varsIn kayo_bounded_varsOut Empty kayo_bounded_varsOut
  | .call_bounded_vars ps ts acc => do let v ← __kayo_body_bounded_vars ps ts acc; pure (.ret_bounded_vars v)
def kayo_bounded_vars_step (r : kayo_bounded_varsIn → Outcome kayo_bounded_varsOut) (s : kayo_bounded_varsIn) := (kayo_bounded_vars_body s).run r
theorem kayo_bounded_vars_fuel_mono : FuelMono (runFuel kayo_bounded_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bounded_vars_body)
def __kayo_fn_bounded_vars_fuel (fuel : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) : Outcome (KayoSet String) := do
  match ← runFuel kayo_bounded_vars_step fuel (.call_bounded_vars ps ts acc) with
  | .ret_bounded_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bounded_vars := @__kayo_fn_bounded_vars_fuel
def __kayo_fn_bounded_vars (ps : (List KGenericParam)) (ts : (List KType)) (acc : (KayoSet String)) : Outcome (KayoSet String) := __kayo_fn_bounded_vars_fuel defaultFuel ps ts acc
end
def __kayo_fn_branch_want (want : (Option KType)) : (Option KType) :=
  (match want with | (Option.some w) => (if (__kayo_fn_is_update w) then Option.none else want) | Option.none => want)
def __kayo_fn_try_option (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) :=
  (KayoBody.finish ((match t with | (KType.Generic "Option" (KTypeList.Single a)) => (pure (Except.ok (a, s))) | _ => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_8 := (__k_lv_0).1; let __k_p2_9 := (__k_lv_0).2; (let a := __k_p1_8; (let s1 := __k_p2_9; (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_ty_generic "Option" [a])); KayoBody.lift (__kayo_fn_unify t __k_arg_2 s1)); KayoBody.err __k_tr_1); (let __k_p1_6 := (__k_lv_3).1; let __k_p2_7 := (__k_lv_3).2; (let s2 := __k_p2_7; (do let __k_arg_5 ← (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_resolve a s2)); pure (__k_t1_4, s2)); pure (Except.ok __k_arg_5)))))))))) : KayoBody Unit Unit String (Except String (KType × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (KType × Elab))).run (fun _ => .timeout)
def __kayo_fn_try_result (t : KType) (e : KType) (s : Elab) : Outcome (Except String (KType × Elab)) :=
  (KayoBody.finish ((match t with | (KType.Generic "Result" (KTypeList.Cons a (KTypeList.Single f))) => (do let __k_arg_3 ← (do let __k_t2_2 ← (do let __k_fb_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_unify f e s)); KayoBody.err __k_tr_0); pure (__k_fb_1).snd); pure (a, __k_t2_2)); pure (Except.ok __k_arg_3)) | _ => (do let __k_lv_4 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_12 := (__k_lv_4).1; let __k_p2_13 := (__k_lv_4).2; (let a := __k_p1_12; (let s1 := __k_p2_13; (do let __k_lv_7 ← (do let __k_tr_5 ← (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_ty_generic "Result" [a, e])); KayoBody.lift (__kayo_fn_unify t __k_arg_6 s1)); KayoBody.err __k_tr_5); (let __k_p1_10 := (__k_lv_7).1; let __k_p2_11 := (__k_lv_7).2; (let s2 := __k_p2_11; (do let __k_arg_9 ← (do let __k_t1_8 ← (KayoBody.lift (__kayo_fn_resolve a s2)); pure (__k_t1_8, s2)); pure (Except.ok __k_arg_9)))))))))) : KayoBody Unit Unit String (Except String (KType × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (KType × Elab))).run (fun _ => .timeout)
def __kayo_fn_try_target (env : VerifyEnv) (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) :=
  ((let __k_scrut_0 := ((env).fn_ret, t); (match __k_scrut_0 with | ((Option.some (KType.Generic "Option" _)), _) => (KayoBody.lift (__kayo_fn_try_option t s)) | ((Option.some (KType.Generic "Result" (KTypeList.Cons _ (KTypeList.Single e)))), _) => (KayoBody.lift (__kayo_fn_try_result t e s)) | ((Option.some _), _) => (pure (__kayo_fn_mismatch )) | (Option.none, (KType.Generic "Result" (KTypeList.Cons a _))) => (if (env).in_rule then (pure (Except.error "result-try-in-rule")) else (pure (Except.ok (a, s)))) | (Option.none, _) => (KayoBody.lift (__kayo_fn_try_option t s)))) : KayoBody Unit Unit Empty (Except String (KType × Elab))).run (fun _ => .timeout)
def __kayo_fn_callback_try (env : VerifyEnv) (t : KType) (ret : KType) (s : Elab) : Outcome (Except String Elab) :=
  (KayoBody.finish ((do let __k_lv_7 ← (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); (match __k_scrut_0 with | (KType.Generic "Result" (KTypeList.Cons _ (KTypeList.Single e))) => (do let __k_fb_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve ret s)); KayoBody.lift (__kayo_fn_try_result __k_arg_2 e s)); KayoBody.err __k_tr_1); pure (__k_fb_3).snd) | _ => (do let __k_fb_6 ← (do let __k_tr_4 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_resolve ret s)); KayoBody.lift (__kayo_fn_try_option __k_arg_5 s)); KayoBody.err __k_tr_4); pure (__k_fb_6).snd))); (let s1 := __k_lv_7; (do let __k_lv_10 ← (do let __k_tr_8 ← (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_resolve t s1)); KayoBody.lift (__kayo_fn_try_target env __k_arg_9 s1)); KayoBody.err __k_tr_8); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let s2 := __k_p2_12; (pure (Except.ok s2))))))) : KayoBody Unit Unit String (Except String Elab)) Except.error : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_init_parts (fs : (List KFieldInit)) : KayoRes (List KExpr) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_scrut_3 ← (match f with | (KFieldInit.Shorthand _) => (pure Option.none) | (KFieldInit.Init _ e) | (KFieldInit.Spread e) => (pure (Option.some e))); (match __k_scrut_3 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1)
def __kayo_fn_opt_block_parts (b : (Option KBlock)) : Outcome (List KExpr) :=
  ((match b with | (Option.some c) => (KayoBody.lift (__kayo_fn_block_parts c)) | Option.none => (pure ([] : List KExpr))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] def __kayo_fn_parts (e : KExpr) : Outcome (List KExpr) :=
  ((match e with | (KExpr.Block b) => (KayoBody.lift (__kayo_fn_block_parts b)) | (KExpr.Tuple a es) => (pure (KayoConcat.kConcat [a] es)) | (KExpr.List es) => (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← (match x with | (KListElem.Expr a) | (KListElem.Spread a) => (pure a)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) | (KExpr.StructLit _ fs) | (KExpr.QualStruct _ _ fs) | (KExpr.MachineInit _ fs) | (KExpr.MachineRun _ fs) => (KayoLift.kLift (__kayo_fn_init_parts fs)) | (KExpr.Call _ es) | (KExpr.QualCall _ _ es) => (pure es) | (KExpr.Inst _ a) | (KExpr.Field a _) | (KExpr.Index a _) | (KExpr.Try a) | (KExpr.HandleEffect a _) | (KExpr.IsPat a _) | (KExpr.Neg a) | (KExpr.Not a) | (KExpr.Lambda _ a) | (KExpr.Forall _ _ a) | (KExpr.Exists _ _ a) => (pure [a]) | (KExpr.MethodCall a _ es) => (pure (KayoConcat.kConcat [a] es)) | (KExpr.Handle a arms) => (do let __k_b_8 ← (do let __k_fl_4 ← (pure arms); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_2 __fold_el_3 => (let arm := __fold_el_3; (do let __k_e_7 ← (match arm with | (KHandleArm.Arm _ (KExpr.Call _ [x])) | (KHandleArm.Arm _ x) => (pure x)); pure (__fold_acc_2 ++ [__k_e_7])))) __k_fi_5); pure (KayoConcat.kConcat [a] __k_b_8)) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Concat a b) | (KExpr.Shl a b) | (KExpr.Shr a b) | (KExpr.BitAnd a b) | (KExpr.BitXor a b) | (KExpr.BitOr a b) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (pure [a, b]) | (KExpr.If (KCondExpr.Wrap c) b el) => (do let __k_a_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (KayoConcat.kConcat [c] __k_b_9)); let __k_b_11 ← (match el with | (Option.some x) => (pure [x]) | Option.none => (pure ([] : List KExpr))); pure (KayoConcat.kConcat __k_a_10 __k_b_11)) | (KExpr.Match (KCondExpr.Wrap a) arms) => (do let __k_fl_12 ← (pure arms); let __k_fi_13 ← (pure [a]); __k_fl_12.foldlM (fun acc arm => (match arm with | (KMatchArm.Arm _ wh x) => (do let __k_a_15 ← (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_opt_block_parts wh)); pure (KayoConcat.kConcat acc __k_b_14)); pure (KayoConcat.kConcat __k_a_15 [x])))) __k_fi_13) | (KExpr.Let _ _ a b) => (pure [a, b]) | _ => (pure ([] : List KExpr))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] section
inductive kayo_calls_inIn where
  | call_calls_in (env : VerifyEnv) (decl : String) (e : KExpr)
  | call_calls_of (env : VerifyEnv) (decl : String) (es : (List KExpr))
inductive kayo_calls_inOut where
  | ret_calls_in : (List ElabCall) → kayo_calls_inOut
  | ret_calls_of : (List ElabCall) → kayo_calls_inOut
abbrev __kayo_req_calls_in {ε : Type} (env : VerifyEnv) (decl : String) (e : KExpr) : KayoBody kayo_calls_inIn kayo_calls_inOut ε (List ElabCall) :=
  KayoBody.bind (KayoBody.request (.call_calls_in env decl e)) fun
    | .ret_calls_in v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_calls_of {ε : Type} (env : VerifyEnv) (decl : String) (es : (List KExpr)) : KayoBody kayo_calls_inIn kayo_calls_inOut ε (List ElabCall) :=
  KayoBody.bind (KayoBody.request (.call_calls_of env decl es)) fun
    | .ret_calls_of v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_calls_in (env : VerifyEnv) (decl : String) (e : KExpr) : KayoBody kayo_calls_inIn kayo_calls_inOut Empty (List ElabCall) :=
  (do let __k_lv_2 ← (match e with | (KExpr.Inst ts (KExpr.Call f _)) => (let __k_scrut_0 := (KayoMap.get (env).fns f); (match __k_scrut_0 with | (Option.some sig) => (do let __k_if_1 ← (if (sig).is_fn then (pure ((sig).generics != ([] : List KGenericParam))) else pure false); if __k_if_1 then (pure [({ decl := decl, callee := f, args := ts } : ElabCall)]) else (pure ([] : List ElabCall))) | Option.none => (pure ([] : List ElabCall)))) | (KExpr.Inst ts (KExpr.MachineInit n _)) | (KExpr.Inst ts (KExpr.MachineRun n _)) => (if ((KayoMap.getOr (env).generics n ([] : List KGenericParam)) != ([] : List KGenericParam)) then (pure [({ decl := decl, callee := n, args := ts } : ElabCall)]) else (pure ([] : List ElabCall))) | _ => (pure ([] : List ElabCall))); (let own := __k_lv_2; (do let __k_b_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_parts e)); (__kayo_req_calls_of env decl __k_arg_3)); pure (KayoConcat.kConcat own __k_b_4))))
def __kayo_body_calls_of (env : VerifyEnv) (decl : String) (es : (List KExpr)) : KayoBody kayo_calls_inIn kayo_calls_inOut Empty (List ElabCall) :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List ElabCall)); __k_fl_0.foldlM (fun acc e => (do let __k_b_2 ← ((__kayo_req_calls_in env decl e)); pure (KayoConcat.kConcat acc __k_b_2))) __k_fi_1)
def kayo_calls_in_body : kayo_calls_inIn → KayoBody kayo_calls_inIn kayo_calls_inOut Empty kayo_calls_inOut
  | .call_calls_in env decl e => do let v ← __kayo_body_calls_in env decl e; pure (.ret_calls_in v)
  | .call_calls_of env decl es => do let v ← __kayo_body_calls_of env decl es; pure (.ret_calls_of v)
def kayo_calls_in_step (r : kayo_calls_inIn → Outcome kayo_calls_inOut) (s : kayo_calls_inIn) := (kayo_calls_in_body s).run r
theorem kayo_calls_in_fuel_mono : FuelMono (runFuel kayo_calls_in_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_calls_in_body)
theorem kayo_calls_in_step_eq (__r : kayo_calls_inIn → Outcome kayo_calls_inOut) (env : VerifyEnv) (decl : String) (e : KExpr) :
    kayo_calls_in_step __r (.call_calls_in env decl e) =
      KayoProg.run (do let v ← __kayo_body_calls_in env decl e; pure (.ret_calls_in v)) __r := rfl
abbrev kayo_calls_ofIn := kayo_calls_inIn
abbrev kayo_calls_ofOut := kayo_calls_inOut
abbrev kayo_calls_of_step := kayo_calls_in_step
theorem kayo_calls_of_fuel_mono : FuelMono (runFuel kayo_calls_of_step) := kayo_calls_in_fuel_mono
theorem kayo_calls_of_step_eq (__r : kayo_calls_inIn → Outcome kayo_calls_inOut) (env : VerifyEnv) (decl : String) (es : (List KExpr)) :
    kayo_calls_of_step __r (.call_calls_of env decl es) =
      KayoProg.run (do let v ← __kayo_body_calls_of env decl es; pure (.ret_calls_of v)) __r := rfl
def __kayo_fn_calls_in_fuel (fuel : Nat) (env : VerifyEnv) (decl : String) (e : KExpr) : Outcome (List ElabCall) := do
  match ← runFuel kayo_calls_in_step fuel (.call_calls_in env decl e) with
  | .ret_calls_in v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_in := @__kayo_fn_calls_in_fuel
def __kayo_fn_calls_in (env : VerifyEnv) (decl : String) (e : KExpr) : Outcome (List ElabCall) := __kayo_fn_calls_in_fuel defaultFuel env decl e
def __kayo_fn_calls_of_fuel (fuel : Nat) (env : VerifyEnv) (decl : String) (es : (List KExpr)) : Outcome (List ElabCall) := do
  match ← runFuel kayo_calls_in_step fuel (.call_calls_of env decl es) with
  | .ret_calls_of v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_calls_of := @__kayo_fn_calls_of_fuel
def __kayo_fn_calls_of (env : VerifyEnv) (decl : String) (es : (List KExpr)) : Outcome (List ElabCall) := __kayo_fn_calls_of_fuel defaultFuel env decl es
end
def __kayo_fn_first_late (late : (Option String)) (code : String) : (Option String) :=
  Id.run ((let __k_scrut_0 := (late, code); (match __k_scrut_0 with | ((Option.some "non-exhaustive-match"), _) | ((Option.some "ambiguous-type-argument"), "const-nat-out-of-range") => (pure late) | _ => (pure (Option.some code)))) : Id (Option String))
@[expose] def __kayo_fn_is_late (code : String) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (code == "non-exhaustive-match") then pure true else (pure (code == "ambiguous-type-argument"))); if __k_sc_0 then pure true else (pure (code == "const-nat-out-of-range"))) : Id Bool)
@[expose] def __kayo_fn_collected {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (done : ((List T) × (Option String))) (next : (Except String T)) : (Except String ((List T) × (Option String))) :=
  Id.run ((match next with | (Except.ok x) => (pure (Except.ok ((KayoConcat.kConcat (done).fst [x]), (done).snd))) | (Except.error code) => (if (__kayo_fn_is_late code) then (pure (Except.ok ((done).fst, (__kayo_fn_first_late (done).snd code)))) else (pure (Except.error code)))) : Id (Except String ((List T) × (Option String))))
def __kayo_fn_due_holds (env : VerifyEnv) (d : Due) (s : Elab) : Outcome (Except String Unit) :=
  ((do let __k_lv_10 ← (match d with | (Due.Literal e t) => (do let __k_t1_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoLift.kLift (__kayo_fn_literal_fits e __k_arg_0)); pure (__k_t1_1, "type-mismatch")) | (Due.Fixed t) => (do let __k_t1_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve t s)); pure (__kayo_fn_is_fixed __k_arg_2)); pure (__k_t1_3, "type-mismatch")) | (Due.Bits width t) => (do let __k_t1_6 ← (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_resolve t s)); pure (__kayo_fn_bit_width __k_arg_4)); pure (__k_cmp_5 == width)); pure (__k_t1_6, "bits-width-mismatch")) | (Due.Measure t) => (do let __k_t1_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_resolve t s)); pure (__kayo_fn_is_measure __k_arg_7)); pure (__k_t1_8, "type-mismatch")) | (Due.Covered rows) => (do let __k_t1_9 ← (KayoBody.lift (__kayo_fn_covers env rows)); pure (__k_t1_9, "non-exhaustive-match"))); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let ok := __k_p1_11; (let code := __k_p2_12; (if ok then (pure (Except.ok ())) else (pure (Except.error code))))))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_dues_hold (env : VerifyEnv) (covered : Bool) (s : Elab) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure (s).dues); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev d => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (do let __k_lv_4 ← (match d with | (Due.Covered _) => (pure true) | _ => (pure false)); (let of_arms := __k_lv_4; (if (of_arms == covered) then (KayoBody.lift (__kayo_fn_due_holds env d s)) else (pure (Except.ok ()))))))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_floor_holds (floor : NatFloor) (s : Elab) : Outcome Bool :=
  ((do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve (floor).actual s)); KayoLift.kLift (__kayo_fn_nat_form __k_arg_0)); (match __k_scrut_1 with | (Option.some form) => (KayoLift.kLift (__kayo_fn_nat_ge form (floor).min (floor).bounds)) | Option.none => (pure false))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_raised (floor : NatFloor) (form : NatForm_m7tyforms) (least : (KayoMap String Int)) : KayoRes (KayoMap String Int) :=
  (do let __k_lv_3 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (form).constant); __k_fl_0.foldlM (fun acc t => (do let __k_b_2 ← (KayoLift.kLift (KayoInt.kMul (t).snd (KayoMap.getOr least (t).fst (KayoMap.getOr (floor).bounds (t).fst (0 : Int))))); KayoLift.kLift (KayoInt.kAdd acc __k_b_2))) __k_fi_1); (let value := __k_lv_3; (do let __k_lv_4 ← (KayoLift.kLift (KayoInt.kSub (floor).min value)); (let missing := __k_lv_4; (do let __k_scrut_8 ← (do let __k_fl_5 ← (pure (form).terms); let __k_fi_6 ← (pure ([] : List (String × Int))); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (if (kayoStrStartsWith (t).fst "?") then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_6); (match __k_scrut_8 with | ((n, k) :: _) => (do let __k_if_9 ← (if (decide (missing > (0 : Int))) then (pure (decide (k > (0 : Int)))) else pure false); if __k_if_9 then (do let __k_v_13 ← (do let __k_b_12 ← (do let __k_a_11 ← (do let __k_a_10 ← (KayoLift.kLift (KayoInt.kAdd missing k)); KayoLift.kLift (KayoInt.kSub __k_a_10 (1 : Int))); KayoLift.kLift (KayoInt.kDiv __k_a_11 k)); KayoLift.kLift (KayoInt.kAdd (KayoMap.getOr least n (0 : Int)) __k_b_12)); pure (KayoMap.insert least n __k_v_13)) else (pure least)) | [] => (pure least)))))))
def __kayo_fn_shares (form : NatForm_m7tyforms) : Bool :=
  Id.run ((do let __k_cmp_4 ← (do let __k_l_3 ← (do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure ([] : List (String × Int))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (if (kayoStrStartsWith (t).fst "?") then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1); pure (UInt64.ofNat (__k_l_3).length)); pure (decide (__k_cmp_4 > (1 : UInt64)))) : Id Bool)
def __kayo_fn_least_nats (s : Elab) : Outcome (KayoMap String Int) :=
  ((do let __k_lv_6 ← (do let __k_fl_0 ← (pure (s).floors); let __k_fi_1 ← (pure ([] : List (NatFloor × NatForm_m7tyforms))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_scrut_5 ← (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_resolve (f).actual s)); KayoLift.kLift (__kayo_fn_nat_form __k_arg_3)); (match __k_scrut_4 with | (Option.some form) => (pure (Option.some (f, form))) | Option.none => (pure Option.none))); (match __k_scrut_5 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1); (let forms := __k_lv_6; (do let __k_lv_12 ← (do let __k_fl_7 ← (do let __k_fl_9 ← (pure forms); let __k_fi_10 ← (pure ([] : List (NatFloor × NatForm_m7tyforms))); __k_fl_9.foldlM (fun __fold_acc_3 __fold_el_4 => (let f := __fold_el_4; (if (!(__kayo_fn_shares (f).snd)) then (pure (__fold_acc_3 ++ [__fold_el_4])) else (pure __fold_acc_3)))) __k_fi_10); let __k_fi_8 ← (pure (KayoMap.empty : KayoMap String Int)); __k_fl_7.foldlM (fun acc f => (KayoLift.kLift (__kayo_fn_raised (f).fst (f).snd acc))) __k_fi_8); (let single := __k_lv_12; (do let __k_fl_13 ← (do let __k_fl_15 ← (pure forms); let __k_fi_16 ← (pure ([] : List (NatFloor × NatForm_m7tyforms))); __k_fl_15.foldlM (fun __fold_acc_5 __fold_el_6 => (let f := __fold_el_6; (if (__kayo_fn_shares (f).snd) then (pure (__fold_acc_5 ++ [__fold_el_6])) else (pure __fold_acc_5)))) __k_fi_16); let __k_fi_14 ← (pure single); __k_fl_13.foldlM (fun acc f => (KayoLift.kLift (__kayo_fn_raised (f).fst (f).snd acc))) __k_fi_14))))) : KayoBody Unit Unit Empty (KayoMap String Int)).run (fun _ => .timeout)
def __kayo_fn_recovering (env : VerifyEnv) : Bool :=
  Id.run ((pure (KayoMap.contains (env).fns "")) : Id Bool)
def __kayo_fn_traced (t : KType) (s : Elab) : Outcome (KType × Elab) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); (let r := __k_lv_0; (let __k_scrut_1 := (__kayo_fn_var_name r); (match __k_scrut_1 with | (Option.some n) => (let __k_scrut_2 := (KayoMap.get (s).inits n); (match __k_scrut_2 with | (Option.some m) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_ty_generic "Trace" [m])); (let u := __k_lv_3; (pure (u, ({ s with solved := (KayoMap.insert (s).solved n u) } : Elab))))) | Option.none => (pure (r, s)))) | Option.none => (pure (r, s)))))) : KayoBody Unit Unit Empty (KType × Elab)).run (fun _ => .timeout)
def __kayo_fn_unsolved (s : Elab) : (List (String × VarKind)) :=
  Id.run ((do let __k_fl_0 ← (pure ((s).kinds).entries); let __k_fi_1 ← (pure ([] : List (String × VarKind))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let e := __fold_el_1; (if (!(KayoMap.contains (s).solved (e).fst)) then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_1) : Id (List (String × VarKind)))
def __kayo_fn_solved_all (env : VerifyEnv) (s : Elab) : Outcome (Except String (Elab × Bool)) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure (__kayo_fn_unsolved s)); let __k_fi_1 ← (pure s); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := (e).snd; (match __k_scrut_2 with | (VarKind.Integer ) | (VarKind.Scalar ) => (pure ({ acc with solved := (KayoMap.insert (acc).solved (e).fst KType.Int) } : Elab)) | (VarKind.Float ) => (pure ({ acc with solved := (KayoMap.insert (acc).solved (e).fst KType.F64) } : Elab)) | _ => (pure acc)))) __k_fi_1); (let numbers := __k_lv_3; (do let __k_lv_7 ← (do let __k_fl_4 ← (pure ((s).inits).entries); let __k_fi_5 ← (pure numbers); __k_fl_4.foldlM (fun acc e => (do let __k_fb_6 ← (KayoBody.lift (__kayo_fn_traced (KType.Named (e).fst) acc)); pure (__k_fb_6).snd)) __k_fi_5); (let machines := __k_lv_7; (if ((machines).pending != ([] : List NatForm_m7tyforms)) then (pure (__kayo_fn_mismatch )) else (do let __k_lv_8 ← (KayoBody.lift (__kayo_fn_least_nats machines)); (let least := __k_lv_8; (do let __k_arg_12 ← (do let __k_fl_9 ← (pure (__kayo_fn_unsolved machines)); let __k_fi_10 ← (pure (machines, false)); __k_fl_9.foldlM (fun acc e => (let __k_scrut_11 := (e).snd; (match __k_scrut_11 with | (VarKind.Nat ) => (pure (({ (acc).fst with solved := (KayoMap.insert ((acc).fst).solved (e).fst (KType.NatLit (KayoMap.getOr least (e).fst (0 : Int)))) } : Elab), (acc).snd)) | _ => (pure (({ (acc).fst with solved := (KayoMap.insert ((acc).fst).solved (e).fst KType.Unit) } : Elab), (!(__kayo_fn_recovering env))))))) __k_fi_10); pure (Except.ok __k_arg_12))))))))) : KayoBody Unit Unit Empty (Except String (Elab × Bool))).run (fun _ => .timeout)
def __kayo_fn_finished (env : VerifyEnv) (s : Elab) : Outcome (Except String Elab) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_solved_all env s)); KayoBody.err __k_tr_0); (let __k_p1_19 := (__k_lv_1).1; let __k_p2_20 := (__k_lv_1).2; (let done := __k_p1_19; (let «open» := __k_p2_20; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_dues_hold env false done)); KayoBody.err __k_tr_2); (do let __k_if_12 ← (do let __k_nb_11 ← (do let __k_fl_4 ← (pure (done).uses); let __k_fi_5 ← (pure true); __k_fl_4.foldlM (fun ok u => (if ok then (do let __k_arg_10 ← (do let __k_fl_6 ← (pure (u).args); let __k_fi_7 ← (pure ([] : List KType)); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_resolve t done)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); KayoLift.kLift (__kayo_fn_bounds_met env (u).callee (u).params __k_arg_10)) else pure false)) __k_fi_5); pure (!__k_nb_11)); if __k_if_12 then (pure (Except.error "abi-bound-unsatisfied")) else (do let __k_lv_14 ← (do let __k_tr_13 ← (KayoBody.lift (__kayo_fn_dues_hold env true done)); KayoBody.err __k_tr_13); (if «open» then (pure (Except.error "ambiguous-type-argument")) else (do let __k_if_18 ← (do let __k_nb_17 ← (do let __k_fl_15 ← (pure (done).floors); let __k_fi_16 ← (pure true); __k_fl_15.foldlM (fun ok f => (if ok then (KayoBody.lift (__kayo_fn_floor_holds f done)) else pure false)) __k_fi_16); pure (!__k_nb_17)); if __k_if_18 then (pure (Except.error "const-nat-out-of-range")) else (pure (Except.ok done))))))))))) : KayoBody Unit Unit String (Except String Elab)) Except.error : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_new_elab (env : VerifyEnv) : Elab :=
  Id.run ((pure ({ next := (1000000 : Int), kinds := (KayoMap.empty : KayoMap String VarKind), solved := (KayoMap.empty : KayoMap String KType), inits := (KayoMap.empty : KayoMap String KType), pending := ([] : List NatForm_m7tyforms), floors := ([] : List NatFloor), tries := ([] : List KType), bounds := (env).bounds, uses := ([] : List BoundUse), dues := ([] : List Due), calls := ([] : List (String × (List KType))), exact := (KayoSet.empty : KayoSet String), machines := (env).machine_states, «invariant» := false, «open» := false } : Elab)) : Id Elab)
def __kayo_fn_check_mapping_arms (env : VerifyEnv) (src : KType) (dst : KType) (arms : (List KMappingArm)) : Outcome (Except String Unit) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure arms); let __k_fi_1 ← (pure (Except.ok ())); __k_fl_0.foldlM (fun prev arm => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure prev); KayoBody.err __k_tr_2); (do let __k_lv_4 ← (pure arm); (match __k_lv_4 with | KMappingArm.Arm __k_cv_15 __k_cv_16 => (let p := __k_cv_15; (let q := __k_cv_16; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_pattern env p src (KayoMap.empty : KayoMap String KType) (__kayo_fn_new_elab env))); KayoBody.err __k_tr_5); (let __k_p1_13 := (__k_lv_6).1; let __k_p2_14 := (__k_lv_6).2; (let s1 := __k_p2_14; (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_pattern env q dst (KayoMap.empty : KayoMap String KType) s1)); KayoBody.err __k_tr_7); (let __k_p1_11 := (__k_lv_8).1; let __k_p2_12 := (__k_lv_8).2; (let s2 := __k_p2_12; (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_finished env s2)); KayoBody.err __k_tr_9); (pure (Except.ok ()))))))))))))))) __k_fi_1) : KayoBody Unit Unit String (Except String Unit)) Except.error : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
def __kayo_fn_read_at (x : KExpr) (t : KType) (u : KType) (s : Elab) : Outcome KExpr :=
  ((do let __k_scrut_2 ← (do let __k_t1_0 ← (KayoBody.lift (__kayo_fn_resolve t s)); let __k_t2_1 ← (KayoBody.lift (__kayo_fn_resolve u s)); pure (__k_t1_0, __k_t2_1)); (match __k_scrut_2 with | ((KType.Generic "Trace" _), (KType.Generic "List" _)) => (pure (KExpr.Inst [u] x)) | _ => (pure x))) : KayoBody Unit Unit Empty KExpr).run (fun _ => .timeout)
def __kayo_fn_resolve_opt (t : (Option KType)) (s : Elab) : Outcome (Option KType) :=
  ((match t with | (Option.some u) => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve u s)); pure (Option.some __k_arg_0)) | Option.none => (pure Option.none)) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
def __kayo_fn_holds_init (t : KType) (s : Elab) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure ((s).inits).entries); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (KayoBody.lift (__kayo_fn_occurs (e).fst t)))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] section
inductive kayo_tested_namesIn where
  | call_tested_names (e : KExpr)
inductive kayo_tested_namesOut where
  | ret_tested_names : (List String) → kayo_tested_namesOut
abbrev __kayo_req_tested_names {ε : Type} (e : KExpr) : KayoBody kayo_tested_namesIn kayo_tested_namesOut ε (List String) :=
  KayoBody.bind (KayoBody.request (.call_tested_names e)) fun
    | .ret_tested_names v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_tested_names (e : KExpr) : KayoBody kayo_tested_namesIn kayo_tested_namesOut Empty (List String) :=
  (match e with | (KExpr.IsPat (KExpr.Var x) _) => (pure [x]) | (KExpr.Not a) => ((__kayo_req_tested_names a)) | (KExpr.And a b) | (KExpr.Or a b) => (do let __k_a_0 ← ((__kayo_req_tested_names a)); let __k_b_1 ← ((__kayo_req_tested_names b)); pure (KayoConcat.kConcat __k_a_0 __k_b_1)) | _ => (pure ([] : List String)))
def kayo_tested_names_body : kayo_tested_namesIn → KayoBody kayo_tested_namesIn kayo_tested_namesOut Empty kayo_tested_namesOut
  | .call_tested_names e => do let v ← __kayo_body_tested_names e; pure (.ret_tested_names v)
def kayo_tested_names_step (r : kayo_tested_namesIn → Outcome kayo_tested_namesOut) (s : kayo_tested_namesIn) := (kayo_tested_names_body s).run r
theorem kayo_tested_names_fuel_mono : FuelMono (runFuel kayo_tested_names_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_tested_names_body)
def __kayo_fn_tested_names_fuel (fuel : Nat) (e : KExpr) : Outcome (List String) := do
  match ← runFuel kayo_tested_names_step fuel (.call_tested_names e) with
  | .ret_tested_names v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_tested_names := @__kayo_fn_tested_names_fuel
def __kayo_fn_tested_names (e : KExpr) : Outcome (List String) := __kayo_fn_tested_names_fuel defaultFuel e
end
def __kayo_fn_env_where (env : VerifyEnv) (e : KExpr) (holds : Bool) (s : Elab) : Outcome VerifyEnv :=
  ((do let __k_lv_4 ← (do let __k_fl_0 ← (KayoBody.lift (__kayo_fn_tested_names e)); let __k_fi_1 ← (pure env); __k_fl_0.foldlM (fun acc x => (let __k_scrut_2 := (KayoMap.get (acc).vars x); (match __k_scrut_2 with | (Option.some t) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_resolve t s)); pure (__kayo_fn_subject_env acc (Option.some x) __k_arg_3)) | Option.none => (pure acc)))) __k_fi_1); (let scope := __k_lv_4; (if holds then (KayoLift.kLift (__kayo_fn_where_true scope e)) else (KayoLift.kLift (__kayo_fn_where_false scope e))))) : KayoBody Unit Unit Empty VerifyEnv).run (fun _ => .timeout)
def __kayo_fn_with_row (rows : (List (KPat × Bool))) (p : KPat) (guarded : Bool) (s : Elab) : (List (KPat × Bool)) :=
  Id.run ((if (s).«open» then (pure rows) else (pure (KayoConcat.kConcat rows [(p, guarded)]))) : Id (List (KPat × Bool)))
@[expose] section
inductive kayo_has_openIn where
  | call_has_open (t : KType)
inductive kayo_has_openOut where
  | ret_has_open : Bool → kayo_has_openOut
abbrev __kayo_req_has_open {ε : Type} (t : KType) : KayoBody kayo_has_openIn kayo_has_openOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_has_open t)) fun
    | .ret_has_open v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_has_open (t : KType) : KayoBody kayo_has_openIn kayo_has_openOut Empty Bool :=
  (match t with | (KType.Named _) => (pure ((__kayo_fn_var_name t) != Option.none)) | (KType.Generic _ ts) => (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc a => (if acc then pure true else ((__kayo_req_has_open a)))) __k_fi_1) | (KType.Tuple a ts) => (do let __k_sc_2 ← ((__kayo_req_has_open a)); if __k_sc_2 then pure true else (do let __k_fl_3 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc b => (if acc then pure true else ((__kayo_req_has_open b)))) __k_fi_4)) | (KType.MachineStep m) | (KType.MachineTapes m) | (KType.MachineStates m _) => ((__kayo_req_has_open m)) | (KType.NatAdd a b) | (KType.NatSub a b) | (KType.NatMul a b) => (do let __k_sc_5 ← ((__kayo_req_has_open a)); if __k_sc_5 then pure true else ((__kayo_req_has_open b))) | _ => (pure false))
def kayo_has_open_body : kayo_has_openIn → KayoBody kayo_has_openIn kayo_has_openOut Empty kayo_has_openOut
  | .call_has_open t => do let v ← __kayo_body_has_open t; pure (.ret_has_open v)
def kayo_has_open_step (r : kayo_has_openIn → Outcome kayo_has_openOut) (s : kayo_has_openIn) := (kayo_has_open_body s).run r
theorem kayo_has_open_fuel_mono : FuelMono (runFuel kayo_has_open_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_has_open_body)
def __kayo_fn_has_open_fuel (fuel : Nat) (t : KType) : Outcome Bool := do
  match ← runFuel kayo_has_open_step fuel (.call_has_open t) with
  | .ret_has_open v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_has_open := @__kayo_fn_has_open_fuel
def __kayo_fn_has_open (t : KType) : Outcome Bool := __kayo_fn_has_open_fuel defaultFuel t
end
def __kayo_fn_other_abi (env : VerifyEnv) (t : KType) (bound : KType) : Outcome (Option KType) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoLift.kLift (__kayo_fn_declared_abi env t)); KayoBody.opt __k_tr_0); (let own := __k_lv_1; (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_2 ← (if (own == bound) then pure true else (pure (((__kayo_fn_ty_head own)).fst != ((__kayo_fn_ty_head bound)).fst))); if __k_sc_2 then pure true else (KayoBody.lift (__kayo_fn_has_open own))); if __k_sc_3 then pure true else (KayoBody.lift (__kayo_fn_has_open bound))); if __k_if_4 then (pure Option.none) else (pure (Option.some own))))) : KayoBody Unit Unit Unit (Option KType)) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option KType)).run (fun _ => .timeout)
def __kayo_fn_declared_abis (env : VerifyEnv) (ps : (List KGenericParam)) (subst : (KayoMap String KType)) (s : Elab) : Outcome (List (KType × KType)) :=
  ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List (KType × KType))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_scrut_7 ← (match p with | (KGenericParam.Bound n b) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_ty_subst b subst)); (let bound := __k_lv_3; (do let __k_scrut_6 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_resolve (KayoMap.getOr subst n KType.Unit) s)); let __k_arg_5 ← (KayoBody.lift (__kayo_fn_resolve bound s)); KayoBody.lift (__kayo_fn_other_abi env __k_arg_4 __k_arg_5)); (match __k_scrut_6 with | (Option.some own) => (pure (Option.some (own, bound))) | Option.none => (pure Option.none))))) | _ => (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_1) : KayoBody Unit Unit Empty (List (KType × KType))).run (fun _ => .timeout)
def __kayo_fn_wanted (t : KType) (want : (Option KType)) (s : Elab) : Outcome (Except String Elab) :=
  ((match want with | (Option.some w) => (KayoBody.lift (__kayo_fn_at_type t w s)) | Option.none => (pure (Except.ok s))) : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_has_bound (ps : (List KGenericParam)) : Bool :=
  Id.run ((do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc p => (if acc then pure true else (match p with | (KGenericParam.Bound _ _) => (pure true) | _ => (pure false)))) __k_fi_1) : Id Bool)
def __kayo_fn_seeded (ts : (List KType)) («given» : (List KType)) (s : Elab) : Outcome (Except String Elab) :=
  (KayoBody.finish ((if (decide ((UInt64.ofNat («given»).length) > (UInt64.ofNat (ts).length))) then (pure (__kayo_fn_mismatch )) else (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_unify_all (kayoListTake ts (UInt64.ofNat («given»).length)) «given» s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let s1 := __k_p2_3; (pure (Except.ok s1)))))) : KayoBody Unit Unit String (Except String Elab)) Except.error : KayoBody Unit Unit Empty (Except String Elab)).run (fun _ => .timeout)
def __kayo_fn_list_of (t : (Option KType)) : KayoRes (Option KType) :=
  (match t with | (Option.some u) => (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [u])); pure (Option.some __k_arg_0)) | Option.none => (pure Option.none))
def __kayo_fn_operation_code (env : VerifyEnv) (n : String) (op : String) : KayoRes String :=
  (do let __k_if_0 ← (if (KayoMap.contains (env).variants n) then pure true else (pure (KayoMap.contains (env).structs n))); if __k_if_0 then (pure "type-mismatch") else (if (!(__kayo_fn_is_number (__kayo_fn_grammar_type n))) then (pure "unsupported-operation") else (do let __k_if_2 ← (do let __k_sc_1 ← (if (n == "Int") then pure true else (pure (n == "I64"))); if __k_sc_1 then (KayoLift.kLift (__kayo_fn_is_fixed_width_op_m6verify op)) else pure false); if __k_if_2 then (pure "builtin-width-unsupported") else (pure "unknown-width-op"))))
def __kayo_fn_qualified (env : VerifyEnv) (n : String) (op : String) (arity : UInt64) (s : Elab) : KayoRes (Except String (FnSig × ((List KType) × Elab))) :=
  kayoFinishErr ((do let __k_lv_1 ← (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_builtin_type n)); if __k_if_0 then (KayoLift.kLift (__kayo_fn_collection_sig n op arity)) else (pure Option.none)); (let builtin := __k_lv_1; (match builtin with | (Option.some b) => (do let __k_lv_5 ← (do let __k_fl_2 ← (pure (b).vars); let __k_fi_3 ← (pure ([] : List KGenericParam)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (pure (__fold_acc_0 ++ [(KGenericParam.Type v)])))) __k_fi_3); (let gps := __k_lv_5; (do let __k_lv_6 ← (KayoLift.kLift (__kayo_fn_fresh_args gps s)); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let ts := __k_p1_7; (let s1 := __k_p2_8; (pure (Except.ok (({ generics := gps, params := (b).params, ret := (b).ret, is_fn := false } : FnSig), (ts, s1)))))))))) | Option.none => (do let __k_scrut_9 ← (KayoLift.kLift (__kayo_fn_plain_op_sig env n op)); (match __k_scrut_9 with | (Option.some sig) => (pure (Except.ok (sig, (([] : List KType), s)))) | Option.none => (let gps := (KayoMap.getOr (env).generics n ([] : List KGenericParam)); (do let __k_lv_16 ← (do let __k_fl_11 ← (pure gps); let __k_fi_12 ← (pure ([] : List KType)); __k_fl_11.foldlM (fun __fold_acc_2 __fold_el_3 => (let p := __fold_el_3; (do let __k_e_15 ← (do let __k_ca_14 ← (KayoLift.kLift (__kayo_fn_param_name p)); pure (KType.Named __k_ca_14)); pure (__fold_acc_2 ++ [__k_e_15])))) __k_fi_12); (let own := __k_lv_16; (do let __k_lv_17 ← (KayoLift.kLift (__kayo_fn_fresh_args gps s)); (let __k_p1_25 := (__k_lv_17).1; let __k_p2_26 := (__k_lv_17).2; (let ts := __k_p1_25; (let s1 := __k_p2_26; (do let __k_scrut_21 ← (do let __k_tr_18 ← (do let __k_arg_19 ← (KayoLift.kLift (__kayo_fn_find_variant (KayoMap.getOr (env).variants n ([] : List KVariantDecl)) op)); let __k_arg_20 ← (KayoLift.kLift (__kayo_fn_operation_code env n op)); pure (__kayo_fn_known __k_arg_19 __k_arg_20)); kayoUnwrapErr __k_tr_18); (match __k_scrut_21 with | (Payload.Tuple ps) => (do let __k_arg_24 ← (do let __k_t1_23 ← (do let __k_sf_22 ← (KayoLift.kLift (__kayo_fn_built_type env n own)); pure ({ generics := gps, params := ps, ret := __k_sf_22, is_fn := false } : FnSig)); pure (__k_t1_23, (ts, s1))); pure (Except.ok __k_arg_24)) | _ => (pure (__kayo_fn_mismatch )))))))))))))))) : KayoErr String (Except String (FnSig × ((List KType) × Elab))))
def __kayo_fn_enabled (ok : Bool) : (Except String Unit) :=
  (if ok then (Except.ok ()) else (Except.error "wrong-submachine-state"))
def __kayo_fn_state_scope_m9elaborate (env : VerifyEnv) (p : KStatePat) (m : KType) (s : Elab) : Outcome (Except String ((KayoMap String KType) × Elab)) :=
  ((let n := ((__kayo_fn_ty_head m)).fst; (do let __k_arg_1 ← (match p with | (KStatePat.Unit tag) => (pure (KPat.CtorUnit n tag)) | (KStatePat.Tuple tag ps) => (pure (KPat.CtorTuple n tag ps)) | (KStatePat.Struct tag fs) => (pure (KPat.CtorStruct n tag fs))); KayoBody.lift (__kayo_fn_pattern env __k_arg_1 m (KayoMap.empty : KayoMap String KType) s))) : KayoBody Unit Unit Empty (Except String ((KayoMap String KType) × Elab))).run (fun _ => .timeout)
def __kayo_fn_with_use (n : String) (ps : (List KGenericParam)) (ts : (List KType)) (s : Elab) : Outcome Elab :=
  ((if (__kayo_fn_has_bound ps) then (do let __k_sf_0 ← (KayoBody.lift (__kayo_fn_bounded_vars ps ts (s).exact)); pure ({ s with uses := (KayoConcat.kConcat (s).uses [({ callee := n, params := ps, args := ts } : BoundUse)]), exact := __k_sf_0 } : Elab)) else (pure s)) : KayoBody Unit Unit Empty Elab).run (fun _ => .timeout)
def __kayo_fn_try_operand (env : VerifyEnv) (t : KType) (s : Elab) : Outcome (Except String (KType × Elab)) :=
  (KayoBody.finish ((let __k_scrut_0 := (env).callback_ret; (match __k_scrut_0 with | Option.none => (KayoBody.lift (__kayo_fn_try_target env t s)) | (Option.some _) => (do let __k_lv_2 ← (match t with | (KType.Generic "Option" (KTypeList.Single a)) | (KType.Generic "Result" (KTypeList.Cons a _)) => (pure (a, s)) | _ => (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_try_target env t s)); KayoBody.err __k_tr_1)); (let __k_p1_3 := (__k_lv_2).1; let __k_p2_4 := (__k_lv_2).2; (let u := __k_p1_3; (let s1 := __k_p2_4; (pure (Except.ok (u, ({ s1 with tries := (KayoConcat.kConcat (s1).tries [t]) } : Elab)))))))))) : KayoBody Unit Unit String (Except String (KType × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (KType × Elab))).run (fun _ => .timeout)
def __kayo_fn_wants_machine (env : VerifyEnv) (want : (Option KType)) : Bool :=
  Id.run ((match want with | (Option.some w) => (pure (KayoMap.contains (env).machines ((__kayo_fn_ty_head w)).fst)) | Option.none => (pure false)) : Id Bool)
@[expose] section
inductive kayo_elabIn where
  | call_elab (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab)
  | call_elab_args (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab)
  | call_elab_arms (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab)
  | call_elab_at (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab)
  | call_elab_block (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab)
  | call_elab_bools (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab)
  | call_elab_branch (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab)
  | call_elab_call (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab)
  | call_elab_each (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab)
  | call_elab_each_init (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab)
  | call_elab_elems (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab)
  | call_elab_fold (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab)
  | call_elab_handlers (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab)
  | call_elab_inits (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab)
  | call_elab_lambda (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab)
  | call_elab_machine (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab)
  | call_elab_operation (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab)
  | call_elab_opt_where (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab)
  | call_elab_pair (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab)
  | call_elab_quantified (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab)
  | call_elab_stmt (env : VerifyEnv) (st : KStmt) (s : Elab)
  | call_elab_where (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab)
  | call_fold_type (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab)
  | call_synth (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab)
inductive kayo_elabOut where
  | ret_elab : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
  | ret_elab_args : (Except String ((List KExpr) × Elab)) → kayo_elabOut
  | ret_elab_arms : (Except String ((List KMatchArm) × ((Option KType) × Elab))) → kayo_elabOut
  | ret_elab_at : (Except String ((List KExpr) × (KType × Elab))) → kayo_elabOut
  | ret_elab_block : (Except String (KBlock × (KType × Elab))) → kayo_elabOut
  | ret_elab_bools : (Except String (KExpr × (KExpr × Elab))) → kayo_elabOut
  | ret_elab_branch : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
  | ret_elab_call : (Except String ((List KExpr) × (KType × Elab))) → kayo_elabOut
  | ret_elab_each : (Except String ((List KExpr) × ((List KType) × Elab))) → kayo_elabOut
  | ret_elab_each_init : (Except String ((List KFieldInit) × Elab)) → kayo_elabOut
  | ret_elab_elems : (Except String ((List KListElem) × ((Option KType) × Elab))) → kayo_elabOut
  | ret_elab_fold : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
  | ret_elab_handlers : (Except String ((List KHandleArm) × Elab)) → kayo_elabOut
  | ret_elab_inits : (Except String ((List KFieldInit) × Elab)) → kayo_elabOut
  | ret_elab_lambda : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
  | ret_elab_machine : (Except String (KType × ((List KFieldInit) × Elab))) → kayo_elabOut
  | ret_elab_operation : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
  | ret_elab_opt_where : (Except String ((Option KBlock) × (VerifyEnv × Elab))) → kayo_elabOut
  | ret_elab_pair : (Except String (KExpr × (KExpr × (KType × Elab)))) → kayo_elabOut
  | ret_elab_quantified : (Except String (KExpr × Elab)) → kayo_elabOut
  | ret_elab_stmt : (Except String (KStmt × (VerifyEnv × Elab))) → kayo_elabOut
  | ret_elab_where : (Except String (KBlock × (VerifyEnv × Elab))) → kayo_elabOut
  | ret_fold_type : (Except String KType) → kayo_elabOut
  | ret_synth : (Except String (KExpr × (KType × Elab))) → kayo_elabOut
abbrev __kayo_req_elab {ε : Type} (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab env e want s)) fun
    | .ret_elab v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_args {ε : Type} (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KExpr) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_args env es ps s)) fun
    | .ret_elab_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_arms {ε : Type} (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KMatchArm) × ((Option KType) × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_arms env arms rows x t want sofar s)) fun
    | .ret_elab_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_at {ε : Type} (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KExpr) × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_at env es params ret want same s)) fun
    | .ret_elab_at v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_block {ε : Type} (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KBlock × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_block env b want s)) fun
    | .ret_elab_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_bools {ε : Type} (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KExpr × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_bools env a b after s)) fun
    | .ret_elab_bools v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_branch {ε : Type} (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_branch env e want sofar s)) fun
    | .ret_elab_branch v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_call {ε : Type} (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KExpr) × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_call env sig ts «given» es want s)) fun
    | .ret_elab_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_each {ε : Type} (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KExpr) × ((List KType) × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_each env es wants s)) fun
    | .ret_elab_each v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_each_init {ε : Type} (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KFieldInit) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_each_init env fs ds whole s)) fun
    | .ret_elab_each_init v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_elems {ε : Type} (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KListElem) × ((Option KType) × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_elems env es want sofar s)) fun
    | .ret_elab_elems v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_fold {ε : Type} (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_fold env xs init f want s)) fun
    | .ret_elab_fold v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_handlers {ε : Type} (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KHandleArm) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_handlers env arms m s)) fun
    | .ret_elab_handlers v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_inits {ε : Type} (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((List KFieldInit) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_inits env fs ds whole spread s)) fun
    | .ret_elab_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_lambda {ε : Type} (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_lambda env ps b want s)) fun
    | .ret_elab_lambda v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_machine {ε : Type} (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KType × ((List KFieldInit) × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_machine env n ts fs s)) fun
    | .ret_elab_machine v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_operation {ε : Type} (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_operation env n op «given» es want s)) fun
    | .ret_elab_operation v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_opt_where {ε : Type} (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String ((Option KBlock) × (VerifyEnv × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_opt_where env b ret s)) fun
    | .ret_elab_opt_where v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_pair {ε : Type} (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KExpr × (KType × Elab)))) :=
  KayoBody.bind (KayoBody.request (.call_elab_pair env a b kind s)) fun
    | .ret_elab_pair v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_quantified {ε : Type} (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_quantified env x xs p s)) fun
    | .ret_elab_quantified v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_stmt {ε : Type} (env : VerifyEnv) (st : KStmt) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KStmt × (VerifyEnv × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_stmt env st s)) fun
    | .ret_elab_stmt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_where {ε : Type} (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KBlock × (VerifyEnv × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_where env b ret s)) fun
    | .ret_elab_where v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_fold_type {ε : Type} (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String KType) :=
  KayoBody.bind (KayoBody.request (.call_fold_type env a acc f s)) fun
    | .ret_fold_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_synth {ε : Type} (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut ε (Except String (KExpr × (KType × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_synth env e «given» want s)) fun
    | .ret_synth v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_resolve_opt want s)); (__kayo_req_synth env e ([] : List KType) __k_arg_1 s)); KayoBody.err __k_tr_0); (let __k_p1_10 := (__k_lv_2).1; let __k_p2_11 := (__k_lv_2).2; (let x := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let t := __k_p1_12; (let s1 := __k_p2_13; (match want with | (Option.some w) => (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_resolve t s1)); (let actual := __k_lv_3; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_unify actual w s1)); KayoBody.err __k_tr_4); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let u := __k_p1_8; (let s2 := __k_p2_9; (do let __k_arg_7 ← (do let __k_t1_6 ← (KayoBody.lift (__kayo_fn_read_at x actual u s2)); pure (__k_t1_6, (u, s2))); pure (Except.ok __k_arg_7)))))))) | Option.none => (pure (Except.ok (x, (t, s1))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def __kayo_body_elab_args (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KExpr) × Elab)) :=
  KayoBody.finish ((let __k_scrut_0 := (es, ps); (match __k_scrut_0 with | ([], []) => (pure (Except.ok (([] : List KExpr), s))) | ((e :: er), (p :: pr)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_elab env e (Option.some p) s)); KayoBody.err __k_tr_1); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let x := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let s1 := __k_p2_10; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_elab_args env er pr s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let xs := __k_p1_5; (let s2 := __k_p2_6; (pure (Except.ok ((KayoConcat.kConcat [x] xs), s2)))))))))))) | _ => (pure (Except.error "ctor-arity-mismatch")))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KExpr) × Elab))) Except.error
def __kayo_body_elab_arms (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KMatchArm) × ((Option KType) × Elab))) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok (([] : List KMatchArm), (sofar, (__kayo_fn_with_due (Due.Covered rows) s))))) | ((KMatchArm.Arm p wh e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_arm_scope_m9elaborate env x p t s)); KayoBody.err __k_tr_0); (let __k_p1_22 := (__k_lv_1).1; let __k_p2_23 := (__k_lv_1).2; (let scope := __k_p1_22; (let s1 := __k_p2_23; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_elab_opt_where scope wh Option.none s1)); KayoBody.err __k_tr_2); (let __k_p1_18 := (__k_lv_3).1; let __k_p2_19 := (__k_lv_3).2; (let wx := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let inner := __k_p1_20; (let s2 := __k_p2_21; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_elab_branch inner e want sofar s2)); KayoBody.err __k_tr_4); (let __k_p1_14 := (__k_lv_5).1; let __k_p2_15 := (__k_lv_5).2; (let y := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let u := __k_p1_16; (let s3 := __k_p2_17; (do let __k_lv_9 ← (do let __k_tr_6 ← (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_resolve t s3)); KayoLift.kLift (__kayo_fn_after_arm env p (wh != Option.none) __k_arg_7)); (__kayo_req_elab_arms env rest (__kayo_fn_with_row rows p (wh != Option.none) s1) x __k_arg_8 want (Option.some u) s3)); KayoBody.err __k_tr_6); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let ys := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let v := __k_p1_12; (let s4 := __k_p2_13; (pure (Except.ok ((KayoConcat.kConcat [(KMatchArm.Arm p wx y)] ys), (v, s4))))))))))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KMatchArm) × ((Option KType) × Elab)))) Except.error
def __kayo_body_elab_at (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KExpr) × (KType × Elab))) :=
  KayoBody.finish ((do let __k_lv_9 ← (do let __k_tr_0 ← (do let __k_arg_4 ← (do let __k_fl_1 ← (pure same); let __k_fi_2 ← (pure ([] : List KType)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (pure (__fold_acc_0 ++ [(p).fst])))) __k_fi_2); let __k_arg_8 ← (do let __k_fl_5 ← (pure same); let __k_fi_6 ← (pure ([] : List KType)); __k_fl_5.foldlM (fun __fold_acc_2 __fold_el_3 => (let p := __fold_el_3; (pure (__fold_acc_2 ++ [(p).snd])))) __k_fi_6); KayoBody.lift (__kayo_fn_unify_same __k_arg_4 __k_arg_8 s)); KayoBody.err __k_tr_0); (let __k_p1_19 := (__k_lv_9).1; let __k_p2_20 := (__k_lv_9).2; (let s1 := __k_p2_20; (do let __k_lv_13 ← (do let __k_tr_10 ← (do let __k_arg_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_wanted ret want s1)); KayoBody.err __k_tr_11); (__kayo_req_elab_args env es params __k_arg_12)); KayoBody.err __k_tr_10); (let __k_p1_17 := (__k_lv_13).1; let __k_p2_18 := (__k_lv_13).2; (let xs := __k_p1_17; (let s2 := __k_p2_18; (do let __k_arg_16 ← (do let __k_t2_15 ← (do let __k_t1_14 ← (KayoBody.lift (__kayo_fn_resolve ret s2)); pure (__k_t1_14, s2)); pure (xs, __k_t2_15)); pure (Except.ok __k_arg_16))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KExpr) × (KType × Elab)))) Except.error
def __kayo_body_elab_block (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KBlock × (KType × Elab))) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (do let __k_arg_3 ← (do let __k_t2_2 ← (do let __k_t2_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_wanted KType.Unit want s)); KayoBody.err __k_tr_0); pure (KType.Unit, __k_t2_1)); pure (b, __k_t2_2)); pure (Except.ok __k_arg_3)) | (KBlock.Tail e) => (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_elab env e want s)); KayoBody.err __k_tr_4); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let x := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let t := __k_p1_8; (let s1 := __k_p2_9; (pure (Except.ok ((KBlock.Tail x), (t, s1)))))))))) | (KBlock.ExprSeq e rest) => (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_elab env e Option.none s)); KayoBody.err __k_tr_10); (let __k_p1_18 := (__k_lv_11).1; let __k_p2_19 := (__k_lv_11).2; (let x := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let s1 := __k_p2_21; (do let __k_lv_13 ← (do let __k_tr_12 ← ((__kayo_req_elab_block env rest want s1)); KayoBody.err __k_tr_12); (let __k_p1_14 := (__k_lv_13).1; let __k_p2_15 := (__k_lv_13).2; (let c := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let t := __k_p1_16; (let s2 := __k_p2_17; (pure (Except.ok ((KBlock.ExprSeq x c), (t, s2))))))))))))))) | (KBlock.StmtSeq st rest) => (do let __k_lv_23 ← (do let __k_tr_22 ← ((__kayo_req_elab_stmt env st s)); KayoBody.err __k_tr_22); (let __k_p1_30 := (__k_lv_23).1; let __k_p2_31 := (__k_lv_23).2; (let su := __k_p1_30; (let __k_p1_32 := (__k_p2_31).1; let __k_p2_33 := (__k_p2_31).2; (let scope := __k_p1_32; (let s1 := __k_p2_33; (do let __k_lv_25 ← (do let __k_tr_24 ← ((__kayo_req_elab_block scope rest want s1)); KayoBody.err __k_tr_24); (let __k_p1_26 := (__k_lv_25).1; let __k_p2_27 := (__k_lv_25).2; (let c := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let t := __k_p1_28; (let s2 := __k_p2_29; (pure (Except.ok ((KBlock.StmtSeq su c), (t, s2))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KBlock × (KType × Elab)))) Except.error
def __kayo_body_elab_bools (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KExpr × Elab))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab env a (Option.some KType.Bool) s)); KayoBody.err __k_tr_0); (let __k_p1_9 := (__k_lv_1).1; let __k_p2_10 := (__k_lv_1).2; (let x := __k_p1_9; (let __k_p1_11 := (__k_p2_10).1; let __k_p2_12 := (__k_p2_10).2; (let s1 := __k_p2_12; (do let __k_lv_2 ← (match after with | (Option.some holds) => (KayoBody.lift (__kayo_fn_env_where env x holds s1)) | Option.none => (pure env)); (let scope := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_elab scope b (Option.some KType.Bool) s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let y := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let s2 := __k_p2_8; (pure (Except.ok (x, (y, s2)))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KExpr × Elab)))) Except.error
def __kayo_body_elab_branch (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_resolve_opt sofar s)); pure (want, __k_t2_0)); (match __k_scrut_1 with | (Option.none, (Option.some t)) => (do let __k_lv_6 ← (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_widened t)); pure (__k_cmp_2 == t)); if __k_sc_3 then (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_holds_init t s)); pure (!__k_nb_4)) else pure false); if __k_if_5 then (pure (Option.some t)) else (pure Option.none)); (let guide := __k_lv_6; (do let __k_lv_8 ← (do let __k_tr_7 ← ((__kayo_req_synth env e ([] : List KType) guide s)); KayoBody.err __k_tr_7); (let __k_p1_16 := (__k_lv_8).1; let __k_p2_17 := (__k_lv_8).2; (let x := __k_p1_16; (let __k_p1_18 := (__k_p2_17).1; let __k_p2_19 := (__k_p2_17).2; (let u := __k_p1_18; (let s1 := __k_p2_19; (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_resolve u s1)); (let actual := __k_lv_9; (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate t actual s1)); KayoBody.err __k_tr_10); (let __k_p1_14 := (__k_lv_11).1; let __k_p2_15 := (__k_lv_11).2; (let v := __k_p1_14; (let s2 := __k_p2_15; (do let __k_arg_13 ← (do let __k_t1_12 ← (KayoBody.lift (__kayo_fn_read_at x actual v s2)); pure (__k_t1_12, (v, s2))); pure (Except.ok __k_arg_13)))))))))))))))) | _ => ((__kayo_req_elab env e want s)))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def __kayo_body_elab_call (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KExpr) × (KType × Elab))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (if ((UInt64.ofNat (es).length) == (UInt64.ofNat ((sig).params).length)) then (pure (Except.ok ())) else (pure (Except.error "ctor-arity-mismatch"))); KayoBody.err __k_tr_0); (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_bind_args (sig).generics ts (KayoMap.empty : KayoMap String KType))); (let subst := __k_lv_2; (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_ty_subst (sig).ret subst)); (let ret := __k_lv_3; (do let __k_lv_4 ← (KayoLift.kLift (__kayo_fn_tys_subst (sig).params subst)); (let params := __k_lv_4; (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_seeded ts «given» s)); KayoBody.err __k_tr_5); (let s1 := __k_lv_6; (do let __k_lv_7 ← (if (__kayo_fn_has_bound (sig).generics) then (pure Option.none) else (pure want)); (let guide := __k_lv_7; (do let __k_lv_11 ← (do let __k_tr_8 ← (do let __k_arg_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_wanted ret guide s1)); KayoBody.err __k_tr_9); (__kayo_req_elab_args env es params __k_arg_10)); KayoBody.err __k_tr_8); (let __k_p1_17 := (__k_lv_11).1; let __k_p2_18 := (__k_lv_11).2; (let xs := __k_p1_17; (let s2 := __k_p2_18; (do let __k_lv_14 ← (do let __k_t2_13 ← (do let __k_t1_12 ← (KayoBody.lift (__kayo_fn_resolve ret s2)); pure (__k_t1_12, s2)); pure (xs, __k_t2_13)); (let first := __k_lv_14; (do let __k_scrut_15 ← (KayoBody.lift (__kayo_fn_declared_abis env (sig).generics subst s2)); (match __k_scrut_15 with | [] => (pure (Except.ok first)) | owns => (do let __k_scrut_16 ← ((__kayo_req_elab_at env es params ret guide owns s1)); (match __k_scrut_16 with | (Except.ok again) => (pure (Except.ok again)) | (Except.error _) => (pure (Except.ok first))))))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KExpr) × (KType × Elab)))) Except.error
def __kayo_body_elab_each (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KExpr) × ((List KType) × Elab))) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok (([] : List KExpr), (([] : List KType), s)))) | (e :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab env e (kayoListGetOr wants (0 : UInt64) Option.none) s)); KayoBody.err __k_tr_0); (let __k_p1_8 := (__k_lv_1).1; let __k_p2_9 := (__k_lv_1).2; (let x := __k_p1_8; (let __k_p1_10 := (__k_p2_9).1; let __k_p2_11 := (__k_p2_9).2; (let t := __k_p1_10; (let s1 := __k_p2_11; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_elab_each env rest (kayoListDrop wants (1 : UInt64)) s1)); KayoBody.err __k_tr_2); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let xs := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let ts := __k_p1_6; (let s2 := __k_p2_7; (pure (Except.ok ((KayoConcat.kConcat [x] xs), ((KayoConcat.kConcat [t] ts), s2))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KExpr) × ((List KType) × Elab)))) Except.error
def __kayo_body_elab_each_init (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KFieldInit) × Elab)) :=
  KayoBody.finish ((match fs with | [] => (pure (Except.ok (([] : List KFieldInit), s))) | (f :: rest) => (do let __k_lv_22 ← (match f with | (KFieldInit.Shorthand n) => (do let __k_scrut_5 ← (do let __k_tr_0 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_find_field ds n)); pure (__kayo_fn_known __k_arg_2 "unknown-struct-field")); KayoBody.err __k_tr_1); pure (Option.some __k_arg_3)); (__kayo_req_elab env (KExpr.Var n) __k_arg_4 s)); KayoBody.err __k_tr_0); (match __k_scrut_5 with | ((KExpr.Var _), (_, s2)) => (pure (f, s2)) | (x, (_, s2)) => (pure ((KFieldInit.Init n x), s2)))) | (KFieldInit.Init n e) => (do let __k_lv_11 ← (do let __k_tr_6 ← (do let __k_arg_10 ← (do let __k_arg_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_find_field ds n)); pure (__kayo_fn_known __k_arg_8 "unknown-struct-field")); KayoBody.err __k_tr_7); pure (Option.some __k_arg_9)); (__kayo_req_elab env e __k_arg_10 s)); KayoBody.err __k_tr_6); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let x := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let s2 := __k_p2_15; (pure ((KFieldInit.Init n x), s2))))))) | (KFieldInit.Spread e) => (do let __k_lv_17 ← (do let __k_tr_16 ← ((__kayo_req_elab env e (Option.some whole) s)); KayoBody.err __k_tr_16); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let x := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let s2 := __k_p2_21; (pure ((KFieldInit.Spread x), s2)))))))); (let __k_p1_27 := (__k_lv_22).1; let __k_p2_28 := (__k_lv_22).2; (let g := __k_p1_27; (let s1 := __k_p2_28; (do let __k_lv_24 ← (do let __k_tr_23 ← ((__kayo_req_elab_each_init env rest ds whole s1)); KayoBody.err __k_tr_23); (let __k_p1_25 := (__k_lv_24).1; let __k_p2_26 := (__k_lv_24).2; (let gs := __k_p1_25; (let s3 := __k_p2_26; (pure (Except.ok ((KayoConcat.kConcat [g] gs), s3)))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KFieldInit) × Elab))) Except.error
def __kayo_body_elab_elems (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KListElem) × ((Option KType) × Elab))) :=
  KayoBody.finish ((match es with | [] => (pure (Except.ok (([] : List KListElem), (sofar, s)))) | ((KListElem.Expr e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab_branch env e want sofar s)); KayoBody.err __k_tr_0); (let __k_p1_8 := (__k_lv_1).1; let __k_p2_9 := (__k_lv_1).2; (let x := __k_p1_8; (let __k_p1_10 := (__k_p2_9).1; let __k_p2_11 := (__k_p2_9).2; (let t := __k_p1_10; (let s1 := __k_p2_11; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_elab_elems env rest want (Option.some t) s1)); KayoBody.err __k_tr_2); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let xs := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let u := __k_p1_6; (let s2 := __k_p2_7; (pure (Except.ok ((KayoConcat.kConcat [(KListElem.Expr x)] xs), (u, s2)))))))))))))))) | ((KListElem.Spread e) :: rest) => (do let __k_lv_15 ← (do let __k_tr_12 ← (do let __k_arg_13 ← (KayoLift.kLift (__kayo_fn_list_of want)); let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_list_of sofar)); (__kayo_req_elab_branch env e __k_arg_13 __k_arg_14 s)); KayoBody.err __k_tr_12); (let __k_p1_29 := (__k_lv_15).1; let __k_p2_30 := (__k_lv_15).2; (let y := __k_p1_29; (let __k_p1_31 := (__k_p2_30).1; let __k_p2_32 := (__k_p2_30).2; (let t := __k_p1_31; (let s1 := __k_p2_32; (do let __k_lv_16 ← (KayoBody.lift (__kayo_fn_as_list y t s1)); (let __k_p1_27 := (__k_lv_16).1; let __k_p2_28 := (__k_lv_16).2; (let x := __k_p1_27; (let steps := __k_p2_28; (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_element steps s1)); KayoBody.err __k_tr_17); (let __k_p1_25 := (__k_lv_18).1; let __k_p2_26 := (__k_lv_18).2; (let a := __k_p1_25; (let s2 := __k_p2_26; (do let __k_lv_20 ← (do let __k_tr_19 ← ((__kayo_req_elab_elems env rest want (Option.some a) s2)); KayoBody.err __k_tr_19); (let __k_p1_21 := (__k_lv_20).1; let __k_p2_22 := (__k_lv_20).2; (let xs := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let u := __k_p1_23; (let s3 := __k_p2_24; (pure (Except.ok ((KayoConcat.kConcat [(KListElem.Spread x)] xs), (u, s3))))))))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KListElem) × ((Option KType) × Elab)))) Except.error
def __kayo_body_elab_fold (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab env init Option.none s)); KayoBody.err __k_tr_0); (let __k_p1_19 := (__k_lv_1).1; let __k_p2_20 := (__k_lv_1).2; (let __k_p1_21 := (__k_p2_20).1; let __k_p2_22 := (__k_p2_20).2; (let t := __k_p1_21; (let s1 := __k_p2_22; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_resolve t s1)); (let start := __k_lv_2; (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_widened start)); pure (__k_cmp_3 == start)); if __k_sc_4 then pure true else (KayoBody.lift (__kayo_fn_has_open start))); if __k_if_5 then ((__kayo_req_elab_operation env "List" "fold" ([] : List KType) [xs, init, f] want s)) else (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_elab env xs Option.none s)); KayoBody.err __k_tr_6); (let __k_p1_15 := (__k_lv_7).1; let __k_p2_16 := (__k_lv_7).2; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let us := __k_p1_17; (let s2 := __k_p2_18; (do let __k_lv_11 ← (do let __k_arg_10 ← (do let __k_fb_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_element us s2)); KayoBody.err __k_tr_8); pure (__k_fb_9).fst); KayoBody.lift (__kayo_fn_resolve __k_arg_10 s2)); (let a := __k_lv_11; (do let __k_arg_14 ← (do let __k_el_13 ← (do let __k_tr_12 ← ((__kayo_req_fold_type env a start f s2)); KayoBody.err __k_tr_12); pure [a, __k_el_13]); (__kayo_req_elab_operation env "List" "fold" __k_arg_14 [xs, init, f] Option.none s))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def __kayo_body_elab_handlers (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KHandleArm) × Elab)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok (([] : List KHandleArm), s))) | ((KHandleArm.Arm p (KExpr.Call r es)) :: rest) => (do let __k_lv_4 ← (do let __k_tr_0 ← (do let __k_if_3 ← (do let __k_cmp_2 ← (do let __k_arg_1 ← (match p with | (KStatePat.Unit tag) | (KStatePat.Tuple tag _) | (KStatePat.Struct tag _) => (pure tag)); KayoLift.kLift (__kayo_fn_find_variant (KayoMap.getOr (env).variants ((__kayo_fn_ty_head m)).fst ([] : List KVariantDecl)) __k_arg_1)); pure (__k_cmp_2 == Option.none)); if __k_if_3 then (pure (Except.error "unknown-machine-state")) else (pure (Except.ok ()))); KayoBody.err __k_tr_0); (do let __k_lv_6 ← (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_state_scope_m9elaborate env p m s)); KayoBody.err __k_tr_5); (let __k_p1_24 := (__k_lv_6).1; let __k_p2_25 := (__k_lv_6).2; (let binds := __k_p1_24; (let s1 := __k_p2_25; (do let __k_lv_10 ← (do let __k_tr_7 ← (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_ty_generic "Trace" [m])); KayoLift.kLift (__kayo_fn_method_sig env __k_arg_8 r (1 : UInt64))); pure (__kayo_fn_needed_m9elaborate __k_arg_9)); KayoBody.err __k_tr_7); (let __k_p1_22 := (__k_lv_10).1; let __k_p2_23 := (__k_lv_10).2; (let ps := __k_p1_22; (do let __k_lv_13 ← (do let __k_tr_11 ← (do let __k_arg_12 ← (KayoLift.kLift (__kayo_fn_handler_enabled env p m r)); pure (__kayo_fn_enabled __k_arg_12)); KayoBody.err __k_tr_11); (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_elab_args (__kayo_fn_bind_vars env binds) es ps s1)); KayoBody.err __k_tr_14); (let __k_p1_20 := (__k_lv_15).1; let __k_p2_21 := (__k_lv_15).2; (let xs := __k_p1_20; (let s2 := __k_p2_21; (do let __k_lv_17 ← (do let __k_tr_16 ← ((__kayo_req_elab_handlers env rest m s2)); KayoBody.err __k_tr_16); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let bs := __k_p1_18; (let s3 := __k_p2_19; (pure (Except.ok ((KayoConcat.kConcat [(KHandleArm.Arm p (KExpr.Call r xs))] bs), s3)))))))))))))))))))) | _ => (pure (__kayo_fn_mismatch ))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KHandleArm) × Elab))) Except.error
def __kayo_body_elab_inits (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((List KFieldInit) × Elab)) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab_each_init env fs ds whole s)); KayoBody.err __k_tr_0); (let out := __k_lv_1; (do let __k_if_2 ← (KayoLift.kLift (__kayo_fn_inits_complete fs ds spread)); if __k_if_2 then (pure (Except.ok out)) else (pure (__kayo_fn_mismatch ))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((List KFieldInit) × Elab))) Except.error
def __kayo_body_elab_lambda (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_pat_items ps)); (let pats := __k_lv_0; (do let __k_lv_16 ← (match want with | (Option.some (KType.Generic "->" us)) => (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_last_type (__kayo_fn_type_list_vec us))); pure (__kayo_fn_needed_m9elaborate __k_arg_2)); KayoBody.err __k_tr_1); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let qs := __k_p1_4; (let r := __k_p2_5; (pure (qs, ((Option.some r), s))))))) | _ => (do let __k_lv_13 ← (do let __k_fl_6 ← (pure pats); let __k_fi_7 ← (pure (([] : List KType), s)); __k_fl_6.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_9 ← (pure __fold_elem); (do let __k_lv_10 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any (acc).snd)); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let v := __k_p1_11; (let s3 := __k_p2_12; (pure ((KayoConcat.kConcat (acc).fst [v]), s3))))))))) __k_fi_7); (let __k_p1_14 := (__k_lv_13).1; let __k_p2_15 := (__k_lv_13).2; (let qs := __k_p1_14; (let s2 := __k_p2_15; (pure (qs, (Option.none, s2)))))))); (let __k_p1_37 := (__k_lv_16).1; let __k_p2_38 := (__k_lv_16).2; (let ts := __k_p1_37; (let __k_p1_39 := (__k_p2_38).1; let __k_p2_40 := (__k_p2_38).2; (let ret := __k_p1_39; (let s1 := __k_p2_40; (do let __k_lv_18 ← (do let __k_tr_17 ← (KayoBody.lift (__kayo_fn_patterns env pats ts "type-mismatch" (KayoMap.empty : KayoMap String KType) s1)); KayoBody.err __k_tr_17); (let __k_p1_35 := (__k_lv_18).1; let __k_p2_36 := (__k_lv_18).2; (let binds := __k_p1_35; (let s4 := __k_p2_36; (let scope := ({ (__kayo_fn_bind_vars env binds) with callback_ret := (Option.some KType.Unit) } : VerifyEnv); (do let __k_lv_21 ← (do let __k_tr_20 ← ((__kayo_req_elab scope b ret ({ s4 with tries := ([] : List KType) } : Elab))); KayoBody.err __k_tr_20); (let __k_p1_31 := (__k_lv_21).1; let __k_p2_32 := (__k_lv_21).2; (let x := __k_p1_31; (let __k_p1_33 := (__k_p2_32).1; let __k_p2_34 := (__k_p2_32).2; (let t := __k_p1_33; (let s5 := __k_p2_34; (do let __k_lv_27 ← (do let __k_tr_22 ← (do let __k_fl_23 ← (pure (s5).tries); let __k_fi_24 ← (pure (Except.ok ({ s5 with tries := (s4).tries } : Elab))); __k_fl_23.foldlM (fun acc u => (do let __k_arg_26 ← (do let __k_tr_25 ← (pure acc); KayoBody.err __k_tr_25); KayoBody.lift (__kayo_fn_callback_try env u t __k_arg_26))) __k_fi_24); KayoBody.err __k_tr_22); (let s6 := __k_lv_27; (do let __k_arg_30 ← (do let __k_t2_29 ← (do let __k_t1_28 ← (KayoLift.kLift (__kayo_fn_ty_fn ts t)); pure (__k_t1_28, s6)); pure ((KExpr.Inst (KayoConcat.kConcat ts [t]) (KExpr.Lambda ps x)), __k_t2_29)); pure (Except.ok __k_arg_30))))))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def __kayo_body_elab_machine (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KType × ((List KFieldInit) × Elab))) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_ty_applied n ts)); (let m := __k_lv_0; (do let __k_lv_4 ← (do let __k_arg_2 ← (do let __k_tr_1 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get (env).machines n))); KayoBody.err __k_tr_1); let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_decl_subst env n ts)); KayoLift.kLift (__kayo_fn_fields_subst __k_arg_2 __k_arg_3)); (let ds := __k_lv_4; (let gps := (KayoMap.getOr (env).generics n ([] : List KGenericParam)); (do let __k_if_9 ← (if ((UInt64.ofNat (ts).length) != (UInt64.ofNat (gps).length)) then pure true else (do let __k_fl_6 ← (KayoLift.kLift (__kayo_fn_init_names fs)); let __k_fi_7 ← (pure false); __k_fl_6.foldlM (fun found x => (if found then pure true else (do let __k_cmp_8 ← (KayoLift.kLift (__kayo_fn_find_field ds x)); pure (__k_cmp_8 == Option.none)))) __k_fi_7)); if __k_if_9 then (pure (__kayo_fn_mismatch )) else (do let __k_lv_13 ← (do let __k_tr_10 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_starting_fields env ds)); let __k_arg_12 ← (KayoBody.lift (__kayo_fn_with_use n gps ts s)); (__kayo_req_elab_inits env fs __k_arg_11 m false __k_arg_12)); KayoBody.err __k_tr_10); (let __k_p1_14 := (__k_lv_13).1; let __k_p2_15 := (__k_lv_13).2; (let gs := __k_p1_14; (let s1 := __k_p2_15; (pure (Except.ok (m, (gs, s1)))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KType × ((List KFieldInit) × Elab)))) Except.error
def __kayo_body_elab_operation (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((let path := (KayoConcat.kConcat (KayoConcat.kConcat n "::") op); (if (KayoMap.contains (env).fns path) then ((__kayo_req_synth env (KExpr.Call path es) «given» want s)) else (do let __k_if_1 ← (if («given» == ([] : List KType)) then (KayoLift.kLift (__kayo_fn_list_contains_str ["Option::Some", "Option::None", "Result::Ok", "Result::Err"] path)) else pure false); if __k_if_1 then (pure (__kayo_fn_mismatch )) else (if (path == "Option::None") then (pure (Except.error "ctor-arity-mismatch")) else (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoLift.kLift (__kayo_fn_qualified env n op (UInt64.ofNat (es).length) s)); KayoBody.err __k_tr_2); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let sig := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let ts := __k_p1_12; (let s1 := __k_p2_13; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_elab_call env sig ts «given» es want s1)); KayoBody.err __k_tr_4); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let xs := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let t := __k_p1_8; (let s2 := __k_p2_9; (pure (Except.ok ((__kayo_fn_applied ts (KExpr.QualCall n op xs)), (t, s2)))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def __kayo_body_elab_opt_where (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String ((Option KBlock) × (VerifyEnv × Elab))) :=
  KayoBody.finish ((match b with | (Option.some c) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab_where env c ret s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let d := __k_p1_2; (let __k_p1_4 := (__k_p2_3).1; let __k_p2_5 := (__k_p2_3).2; (let scope := __k_p1_4; (let s1 := __k_p2_5; (pure (Except.ok ((Option.some d), (scope, s1)))))))))) | Option.none => (pure (Except.ok (Option.none, (env, s))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String ((Option KBlock) × (VerifyEnv × Elab)))) Except.error
def __kayo_body_elab_pair (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KExpr × (KType × Elab)))) :=
  KayoBody.finish ((do let __k_lv_3 ← (match kind with | (Option.some k) => (do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_fresh k s)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let v := __k_p1_1; (let s2 := __k_p2_2; (pure ((Option.some v), s2)))))) | Option.none => (pure (Option.none, s))); (let __k_p1_22 := (__k_lv_3).1; let __k_p2_23 := (__k_lv_3).2; (let want := __k_p1_22; (let s1 := __k_p2_23; (do let __k_lv_5 ← (do let __k_tr_4 ← ((__kayo_req_elab env a want s1)); KayoBody.err __k_tr_4); (let __k_p1_18 := (__k_lv_5).1; let __k_p2_19 := (__k_lv_5).2; (let x := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let t := __k_p1_20; (let s3 := __k_p2_21; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_elab env b want s3)); KayoBody.err __k_tr_6); (let __k_p1_14 := (__k_lv_7).1; let __k_p2_15 := (__k_lv_7).2; (let y := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let u := __k_p1_16; (let s4 := __k_p2_17; (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate u t s4)); KayoBody.err __k_tr_8); (let __k_p1_12 := (__k_lv_9).1; let __k_p2_13 := (__k_lv_9).2; (let v := __k_p1_12; (let s5 := __k_p2_13; (do let __k_arg_11 ← (do let __k_t1_10 ← (KayoBody.lift (__kayo_fn_read_at x t v s5)); pure (__k_t1_10, (y, (v, s5)))); pure (Except.ok __k_arg_11)))))))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KExpr × (KType × Elab))))) Except.error
def __kayo_body_elab_quantified (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × Elab)) :=
  KayoBody.finish ((do let __k_lv_3 ← (do let __k_tr_0 ← (do let __k_arg_2 ← (do let __k_tr_1 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get (env).vars xs))); KayoBody.err __k_tr_1); KayoBody.lift (__kayo_fn_element __k_arg_2 s)); KayoBody.err __k_tr_0); (let __k_p1_11 := (__k_lv_3).1; let __k_p2_12 := (__k_lv_3).2; (let a := __k_p1_11; (let s1 := __k_p2_12; (let scope := ({ env with vars := (KayoMap.insert (env).vars x a) } : VerifyEnv); (do let __k_lv_6 ← (do let __k_tr_5 ← ((__kayo_req_elab scope p (Option.some KType.Bool) s1)); KayoBody.err __k_tr_5); (let __k_p1_7 := (__k_lv_6).1; let __k_p2_8 := (__k_lv_6).2; (let q := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let s2 := __k_p2_10; (pure (Except.ok (q, s2))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × Elab))) Except.error
def __kayo_body_elab_stmt (env : VerifyEnv) (st : KStmt) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KStmt × (VerifyEnv × Elab))) :=
  KayoBody.finish ((match st with | (KStmt.Let p ann e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab env e ann s)); KayoBody.err __k_tr_0); (let __k_p1_6 := (__k_lv_1).1; let __k_p2_7 := (__k_lv_1).2; (let x := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let t := __k_p1_8; (let s1 := __k_p2_9; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_scope_of env p t s1)); KayoBody.err __k_tr_2); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let scope := __k_p1_4; (let s2 := __k_p2_5; (pure (Except.ok ((KStmt.Let p ann x), (scope, s2)))))))))))))) | (KStmt.Requires e) => (do let __k_lv_11 ← (do let __k_tr_10 ← ((__kayo_req_elab env e (Option.some KType.Bool) s)); KayoBody.err __k_tr_10); (let __k_p1_15 := (__k_lv_11).1; let __k_p2_16 := (__k_lv_11).2; (let x := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let s1 := __k_p2_18; (do let __k_arg_14 ← (do let __k_t2_13 ← (do let __k_t1_12 ← (KayoBody.lift (__kayo_fn_env_where env x true s1)); pure (__k_t1_12, s1)); pure ((KStmt.Requires x), __k_t2_13)); pure (Except.ok __k_arg_14))))))) | (KStmt.Emit e) => (do let __k_lv_20 ← (do let __k_tr_19 ← ((__kayo_req_elab env e (KayoMap.get (env).events (env).machine) s)); KayoBody.err __k_tr_19); (let __k_p1_21 := (__k_lv_20).1; let __k_p2_22 := (__k_lv_20).2; (let x := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let s1 := __k_p2_24; (pure (Except.ok ((KStmt.Emit x), (env, s1))))))))) | (KStmt.Discard e) => (do let __k_lv_26 ← (do let __k_tr_25 ← ((__kayo_req_elab env e Option.none s)); KayoBody.err __k_tr_25); (let __k_p1_27 := (__k_lv_26).1; let __k_p2_28 := (__k_lv_26).2; (let x := __k_p1_27; (let __k_p1_29 := (__k_p2_28).1; let __k_p2_30 := (__k_p2_28).2; (let s1 := __k_p2_30; (pure (Except.ok ((KStmt.Discard x), (env, s1))))))))) | (KStmt.Expr e) => (do let __k_lv_32 ← (do let __k_tr_31 ← ((__kayo_req_elab env e Option.none s)); KayoBody.err __k_tr_31); (let __k_p1_33 := (__k_lv_32).1; let __k_p2_34 := (__k_lv_32).2; (let x := __k_p1_33; (let __k_p1_35 := (__k_p2_34).1; let __k_p2_36 := (__k_p2_34).2; (let s1 := __k_p2_36; (pure (Except.ok ((KStmt.Expr x), (env, s1)))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KStmt × (VerifyEnv × Elab)))) Except.error
def __kayo_body_elab_where (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KBlock × (VerifyEnv × Elab))) :=
  KayoBody.finish ((match b with | (KBlock.Empty ) => (pure (Except.ok (b, (env, s)))) | (KBlock.Tail e) => (do let __k_lv_1 ← (do let __k_tr_0 ← ((__kayo_req_elab env e ret s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let x := __k_p1_2; (let __k_p1_4 := (__k_p2_3).1; let __k_p2_5 := (__k_p2_3).2; (let s1 := __k_p2_5; (pure (Except.ok ((KBlock.Tail x), (env, s1))))))))) | (KBlock.ExprSeq e rest) => (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_elab_where env rest ret s)); KayoBody.err __k_tr_6); (let __k_p1_14 := (__k_lv_7).1; let __k_p2_15 := (__k_lv_7).2; (let c := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let scope := __k_p1_16; (let s1 := __k_p2_17; (do let __k_lv_9 ← (do let __k_tr_8 ← ((__kayo_req_elab scope e ret s1)); KayoBody.err __k_tr_8); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let x := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let s2 := __k_p2_13; (pure (Except.ok ((KBlock.ExprSeq x c), (scope, s2))))))))))))))) | (KBlock.StmtSeq st rest) => (do let __k_lv_19 ← (do let __k_tr_18 ← ((__kayo_req_elab_stmt env st s)); KayoBody.err __k_tr_18); (let __k_p1_26 := (__k_lv_19).1; let __k_p2_27 := (__k_lv_19).2; (let su := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let scope := __k_p1_28; (let s1 := __k_p2_29; (do let __k_lv_21 ← (do let __k_tr_20 ← ((__kayo_req_elab_where scope rest ret s1)); KayoBody.err __k_tr_20); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let c := __k_p1_22; (let __k_p1_24 := (__k_p2_23).1; let __k_p2_25 := (__k_p2_23).2; (let inner := __k_p1_24; (let s2 := __k_p2_25; (pure (Except.ok ((KBlock.StmtSeq su c), (inner, s2))))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KBlock × (VerifyEnv × Elab)))) Except.error
def __kayo_body_fold_type (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String KType) :=
  KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_15 := (__k_lv_0).1; let __k_p2_16 := (__k_lv_0).2; (let r := __k_p1_15; (let s1 := __k_p2_16; (do let __k_lv_2 ← (do let __k_tr_1 ← (pure (__kayo_fn_needed_m9elaborate (__kayo_fn_var_name r))); KayoBody.err __k_tr_1); (let n := __k_lv_2; (do let __k_lv_6 ← (do let __k_tr_3 ← (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_ty_fn [acc, a] r)); pure (Option.some __k_arg_4)); (__kayo_req_elab env f __k_arg_5 ({ s1 with exact := (KayoSet.insert (s1).exact n) } : Elab))); KayoBody.err __k_tr_3); (let __k_p1_11 := (__k_lv_6).1; let __k_p2_12 := (__k_lv_6).2; (let __k_p1_13 := (__k_p2_12).1; let __k_p2_14 := (__k_p2_12).2; (let s2 := __k_p2_14; (do let __k_lv_8 ← (do let __k_tr_7 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate acc r s2)); KayoBody.err __k_tr_7); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let next := __k_p1_9; (if (next == acc) then (pure (Except.ok acc)) else ((__kayo_req_fold_type env a next f s)))))))))))))))) : KayoBody kayo_elabIn kayo_elabOut String (Except String KType)) Except.error
def __kayo_body_synth (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) : KayoBody kayo_elabIn kayo_elabOut Empty (Except String (KExpr × (KType × Elab))) :=
  KayoBody.finish ((match e with | (KExpr.Inst ts x) => ((__kayo_req_synth env x ts want s)) | (KExpr.Unconstrained t) => (pure (Except.ok (e, (t, s)))) | (KExpr.Unit ) => (pure (Except.ok (e, (KType.Unit, s)))) | (KExpr.BoolTrue ) | (KExpr.BoolFalse ) => (pure (Except.ok (e, (KType.Bool, s)))) | (KExpr.StrLit _) => (pure (Except.ok (e, (KType.Str, s)))) | (KExpr.Var x) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get (env).vars x))); KayoBody.err __k_tr_0); (let t := __k_lv_1; (do let __k_arg_3 ← (do let __k_t1_2 ← (if (KayoMap.contains (env).bounds x) then (pure (KExpr.Inst [t] e)) else (pure e)); pure (__k_t1_2, (t, s))); pure (Except.ok __k_arg_3)))) | (KExpr.IntLit _) | (KExpr.HexLit _) | (KExpr.FloatLit _) | (KExpr.Neg (KExpr.IntLit _)) | (KExpr.Neg (KExpr.HexLit _)) | (KExpr.Neg (KExpr.FloatLit _)) => (do let __k_lv_4 ← (KayoLift.kLift (__kayo_checked_literal_type e s)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let t := __k_p1_5; (let s1 := __k_p2_6; (pure (Except.ok ((KExpr.Inst [t] e), (t, (__kayo_fn_with_due (Due.Literal e t) s1))))))))) | (KExpr.Block b) => (do let __k_lv_8 ← (do let __k_tr_7 ← ((__kayo_req_elab_block env b want s)); KayoBody.err __k_tr_7); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let x := __k_p1_9; (let __k_p1_11 := (__k_p2_10).1; let __k_p2_12 := (__k_p2_10).2; (let t := __k_p1_11; (let s1 := __k_p2_12; (pure (Except.ok ((KExpr.Block x), (t, s1)))))))))) | (KExpr.Tuple a es) => (do let __k_lv_16 ← (match want with | (Option.some (KType.Tuple t ts)) => (do let __k_fl_13 ← (pure (KayoConcat.kConcat [t] (__kayo_fn_type_list_vec ts))); let __k_fi_14 ← (pure ([] : List (Option KType))); __k_fl_13.foldlM (fun __fold_acc_0 __fold_el_1 => (let u := __fold_el_1; (pure (__fold_acc_0 ++ [(Option.some u)])))) __k_fi_14) | _ => (pure ([] : List (Option KType)))); (let wants := __k_lv_16; (do let __k_lv_18 ← (do let __k_tr_17 ← ((__kayo_req_elab_each env (KayoConcat.kConcat [a] es) wants s)); KayoBody.err __k_tr_17); (let __k_p1_22 := (__k_lv_18).1; let __k_p2_23 := (__k_lv_18).2; (let xs := __k_p1_22; (let __k_p1_24 := (__k_p2_23).1; let __k_p2_25 := (__k_p2_23).2; (let ts := __k_p1_24; (let s1 := __k_p2_25; (match xs with | (x :: rest) => (do let __k_arg_21 ← (do let __k_t2_20 ← (do let __k_t1_19 ← (KayoLift.kLift (__kayo_fn_tuple_of ts)); pure (__k_t1_19, s1)); pure ((KExpr.Tuple x rest), __k_t2_20)); pure (Except.ok __k_arg_21)) | [] => (pure (__kayo_fn_mismatch ))))))))))) | (KExpr.List es) => (do let __k_lv_26 ← (match want with | (Option.some (KType.Generic "List" (KTypeList.Single u))) => (pure (Option.some u)) | _ => (pure Option.none)); (let inner := __k_lv_26; (do let __k_lv_28 ← (do let __k_tr_27 ← ((__kayo_req_elab_elems env es inner inner s)); KayoBody.err __k_tr_27); (let __k_p1_35 := (__k_lv_28).1; let __k_p2_36 := (__k_lv_28).2; (let xs := __k_p1_35; (let __k_p1_37 := (__k_p2_36).1; let __k_p2_38 := (__k_p2_36).2; (let a := __k_p1_37; (let s1 := __k_p2_38; (do let __k_lv_29 ← (match a with | (Option.some u) => (pure (u, s1)) | Option.none => (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s1))); (let __k_p1_33 := (__k_lv_29).1; let __k_p2_34 := (__k_lv_29).2; (let t := __k_p1_33; (let s2 := __k_p2_34; (do let __k_arg_32 ← (do let __k_t2_31 ← (do let __k_t1_30 ← (KayoLift.kLift (__kayo_fn_ty_generic "List" [t])); pure (__k_t1_30, s2)); pure ((KExpr.Inst [t] (KExpr.List xs)), __k_t2_31)); pure (Except.ok __k_arg_32)))))))))))))) | (KExpr.StructLit n fs) => (do let __k_lv_39 ← (KayoLift.kLift (__kayo_fn_fresh_args (KayoMap.getOr (env).generics n ([] : List KGenericParam)) s)); (let __k_p1_54 := (__k_lv_39).1; let __k_p2_55 := (__k_lv_39).2; (let ts := __k_p1_54; (let s0 := __k_p2_55; (do let __k_lv_40 ← (KayoBody.lift (__kayo_fn_with_use n (KayoMap.getOr (env).generics n ([] : List KGenericParam)) ts s0)); (let s1 := __k_lv_40; (do let __k_lv_41 ← (KayoLift.kLift (__kayo_fn_ty_applied n ts)); (let whole := __k_lv_41; (do let __k_lv_45 ← (do let __k_tr_42 ← (do let __k_arg_44 ← (do let __k_tr_43 ← (KayoBody.lift (__kayo_fn_seeded ts «given» s1)); KayoBody.err __k_tr_43); KayoBody.lift (__kayo_fn_wanted whole want __k_arg_44)); KayoBody.err __k_tr_42); (let s2 := __k_lv_45; (do let __k_lv_49 ← (do let __k_arg_47 ← (do let __k_tr_46 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get (env).structs n))); KayoBody.err __k_tr_46); let __k_arg_48 ← (KayoLift.kLift (__kayo_fn_decl_subst env n ts)); KayoLift.kLift (__kayo_fn_fields_subst __k_arg_47 __k_arg_48)); (let ds := __k_lv_49; (do let __k_lv_51 ← (do let __k_tr_50 ← ((__kayo_req_elab_inits env fs ds whole true s2)); KayoBody.err __k_tr_50); (let __k_p1_52 := (__k_lv_51).1; let __k_p2_53 := (__k_lv_51).2; (let gs := __k_p1_52; (let s3 := __k_p2_53; (pure (Except.ok ((__kayo_fn_applied ts (KExpr.StructLit n gs)), (whole, s3)))))))))))))))))))) | (KExpr.QualStruct n tag fs) => (do let __k_lv_56 ← (KayoLift.kLift (__kayo_fn_fresh_args (KayoMap.getOr (env).generics n ([] : List KGenericParam)) s)); (let __k_p1_70 := (__k_lv_56).1; let __k_p2_71 := (__k_lv_56).2; (let ts := __k_p1_70; (let s1 := __k_p2_71; (do let __k_lv_57 ← (KayoLift.kLift (__kayo_fn_ty_applied n ts)); (let whole := __k_lv_57; (do let __k_lv_59 ← (do let __k_tr_58 ← (KayoBody.lift (__kayo_fn_seeded ts «given» s1)); KayoBody.err __k_tr_58); (let s2 := __k_lv_59; (do let __k_scrut_62 ← (do let __k_tr_60 ← (do let __k_arg_61 ← (KayoLift.kLift (__kayo_fn_payload_at env whole n tag)); pure (__kayo_fn_needed_m9elaborate __k_arg_61)); KayoBody.err __k_tr_60); (match __k_scrut_62 with | (Payload.Record ds) => (do let __k_lv_64 ← (do let __k_tr_63 ← ((__kayo_req_elab_inits env fs ds whole false s2)); KayoBody.err __k_tr_63); (let __k_p1_68 := (__k_lv_64).1; let __k_p2_69 := (__k_lv_64).2; (let gs := __k_p1_68; (let s3 := __k_p2_69; (do let __k_arg_67 ← (do let __k_t2_66 ← (do let __k_t1_65 ← (KayoLift.kLift (__kayo_fn_built_type env n ts)); pure (__k_t1_65, s3)); pure ((__kayo_fn_applied ts (KExpr.QualStruct n tag gs)), __k_t2_66)); pure (Except.ok __k_arg_67)))))) | _ => (pure (__kayo_fn_mismatch )))))))))))) | (KExpr.MachineInit n fs) => (do let __k_lv_73 ← (do let __k_tr_72 ← ((__kayo_req_elab_machine env n «given» fs s)); KayoBody.err __k_tr_72); (let __k_p1_82 := (__k_lv_73).1; let __k_p2_83 := (__k_lv_73).2; (let whole := __k_p1_82; (let __k_p1_84 := (__k_p2_83).1; let __k_p2_85 := (__k_p2_83).2; (let gs := __k_p1_84; (let s1 := __k_p2_85; (do let __k_lv_74 ← (KayoLift.kLift (__kayo_fn_initial_type env whole)); (let m := __k_lv_74; (let x := (__kayo_fn_applied «given» (KExpr.MachineInit n gs)); (do let __k_if_76 ← (if (env).in_rule then pure true else (pure (__kayo_fn_wants_machine env want))); if __k_if_76 then (pure (Except.ok ((KExpr.Inst [m] x), (m, s1)))) else (do let __k_lv_77 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s1)); (let __k_p1_80 := (__k_lv_77).1; let __k_p2_81 := (__k_lv_77).2; (let t := __k_p1_80; (let s2 := __k_p2_81; (do let __k_lv_79 ← (do let __k_tr_78 ← (pure (__kayo_fn_needed_m9elaborate (__kayo_fn_var_name t))); KayoBody.err __k_tr_78); (let n1 := __k_lv_79; (pure (Except.ok ((KExpr.Inst [t] x), (t, ({ s2 with inits := (KayoMap.insert (s2).inits n1 m) } : Elab))))))))))))))))))))) | (KExpr.MachineRun n fs) => (do let __k_lv_87 ← (do let __k_tr_86 ← ((__kayo_req_elab_machine env n «given» fs s)); KayoBody.err __k_tr_86); (let __k_p1_90 := (__k_lv_87).1; let __k_p2_91 := (__k_lv_87).2; (let m := __k_p1_90; (let __k_p1_92 := (__k_p2_91).1; let __k_p2_93 := (__k_p2_91).2; (let gs := __k_p1_92; (let s1 := __k_p2_93; (do let __k_lv_89 ← (do let __k_if_88 ← (if (env).in_rule then pure true else (pure (__kayo_fn_wants_machine env want))); if __k_if_88 then (pure m) else (KayoLift.kLift (__kayo_fn_ty_generic "Trace" [m]))); (let t := __k_lv_89; (pure (Except.ok ((KExpr.Inst [t] (__kayo_fn_applied «given» (KExpr.MachineRun n gs))), (t, s1)))))))))))) | (KExpr.Call "undef" _) => (do let __k_lv_94 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_95 := (__k_lv_94).1; let __k_p2_96 := (__k_lv_94).2; (let t := __k_p1_95; (let s1 := __k_p2_96; (pure (Except.ok ((KExpr.Inst [t] e), (t, s1)))))))) | (KExpr.Call f es) => (do let __k_lv_98 ← (do let __k_tr_97 ← (pure (__kayo_fn_needed_m9elaborate (__kayo_fn_call_sig env f))); KayoBody.err __k_tr_97); (let sig := __k_lv_98; (do let __k_lv_99 ← (KayoLift.kLift (__kayo_fn_fresh_args (sig).generics s)); (let __k_p1_112 := (__k_lv_99).1; let __k_p2_113 := (__k_lv_99).2; (let ts := __k_p1_112; (let s1 := __k_p2_113; (do let __k_lv_103 ← (do let __k_tr_100 ← (do let __k_arg_102 ← (do let __k_arg_101 ← (if (ts == ([] : List KType)) then (pure s1) else (pure ({ s1 with calls := (KayoConcat.kConcat (s1).calls [(f, ts)]) } : Elab))); KayoBody.lift (__kayo_fn_with_use "" (sig).generics ts __k_arg_101)); (__kayo_req_elab_call env sig ts «given» es want __k_arg_102)); KayoBody.err __k_tr_100); (let __k_p1_108 := (__k_lv_103).1; let __k_p2_109 := (__k_lv_103).2; (let xs := __k_p1_108; (let __k_p1_110 := (__k_p2_109).1; let __k_p2_111 := (__k_p2_109).2; (let t := __k_p1_110; (let s2 := __k_p2_111; (do let __k_arg_107 ← (do let __k_t2_106 ← (do let __k_t2_105 ← (do let __k_tr_104 ← (KayoBody.lift (__kayo_fn_bounded_inits (sig).generics ts s2)); KayoBody.err __k_tr_104); pure (t, __k_t2_105)); pure ((__kayo_fn_applied ts (KExpr.Call f xs)), __k_t2_106)); pure (Except.ok __k_arg_107)))))))))))))) | (KExpr.QualPath n op) => (do let __k_lv_115 ← (do let __k_tr_114 ← (KayoLift.kLift (__kayo_fn_qualified env n op (0 : UInt64) s)); KayoBody.err __k_tr_114); (let __k_p1_129 := (__k_lv_115).1; let __k_p2_130 := (__k_lv_115).2; (let sig := __k_p1_129; (let __k_p1_131 := (__k_p2_130).1; let __k_p2_132 := (__k_p2_130).2; (let ts := __k_p1_131; (let s0 := __k_p2_132; (do let __k_lv_116 ← (if (KayoMap.contains (env).ops (KayoConcat.kConcat (KayoConcat.kConcat n "::") op)) then (pure ((sig).params == ([] : List KType))) else (if ((sig).params != ([] : List KType)) then (pure (!(KayoMap.contains (env).variants n))) else pure false)); (let is_call := __k_lv_116; (do let __k_lv_120 ← (do let __k_tr_117 ← (if is_call then (do let __k_arg_119 ← (do let __k_if_118 ← (if («given» != ([] : List KType)) then (if (n == "Option") then pure true else (pure (n == "Result"))) else pure false); if __k_if_118 then (pure "ctor-arity-mismatch") else (pure "type-mismatch")); pure (Except.error __k_arg_119)) else (pure (Except.ok ()))); KayoBody.err __k_tr_117); (do let __k_lv_122 ← (let __k_scrut_121 := ((env).in_rule, (n, (op, ts))); (match __k_scrut_121 with | (true, ("Option", ("None", [(KType.Named v)]))) => (pure ({ s0 with exact := (KayoSet.insert (s0).exact v) } : Elab)) | _ => (pure s0))); (let s1 := __k_lv_122; (do let __k_lv_124 ← (do let __k_tr_123 ← ((__kayo_req_elab_call env sig ts «given» ([] : List KExpr) want s1)); KayoBody.err __k_tr_123); (let __k_p1_125 := (__k_lv_124).1; let __k_p2_126 := (__k_lv_124).2; (let __k_p1_127 := (__k_p2_126).1; let __k_p2_128 := (__k_p2_126).2; (let t := __k_p1_127; (let s2 := __k_p2_128; (pure (Except.ok ((__kayo_fn_applied ts e), (t, s2)))))))))))))))))))) | (KExpr.QualCall n op es) => (let __k_scrut_133 := (n, (op, (es, «given»))); (match __k_scrut_133 with | ("Option", ("Some", ([a], []))) => (do let __k_lv_134 ← (match want with | (Option.some (KType.Generic "Option" (KTypeList.Single w))) => (pure (Option.some w)) | _ => (pure Option.none)); (let inner := __k_lv_134; (do let __k_lv_136 ← (do let __k_tr_135 ← ((__kayo_req_elab env a inner s)); KayoBody.err __k_tr_135); (let __k_p1_140 := (__k_lv_136).1; let __k_p2_141 := (__k_lv_136).2; (let x := __k_p1_140; (let __k_p1_142 := (__k_p2_141).1; let __k_p2_143 := (__k_p2_141).2; (let t := __k_p1_142; (let s1 := __k_p2_143; (do let __k_arg_139 ← (do let __k_t2_138 ← (do let __k_t1_137 ← (KayoLift.kLift (__kayo_fn_ty_generic n [t])); pure (__k_t1_137, s1)); pure ((KExpr.Inst [t] (KExpr.QualCall n op [x])), __k_t2_138)); pure (Except.ok __k_arg_139)))))))))) | ("Result", ("Ok", ([a], []))) | ("Result", ("Err", ([a], []))) => (do let __k_lv_144 ← (match want with | (Option.some (KType.Generic "Result" (KTypeList.Cons w (KTypeList.Single f)))) => (pure ((Option.some w), (Option.some f))) | _ => (pure (Option.none, Option.none))); (let __k_p1_159 := (__k_lv_144).1; let __k_p2_160 := (__k_lv_144).2; (let ok := __k_p1_159; (let err := __k_p2_160; (do let __k_lv_145 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_157 := (__k_lv_145).1; let __k_p2_158 := (__k_lv_145).2; (let other := __k_p1_157; (let s1 := __k_p2_158; (do let __k_lv_148 ← (do let __k_tr_146 ← (do let __k_arg_147 ← (if (op == "Ok") then (pure ok) else (pure err)); (__kayo_req_elab env a __k_arg_147 s1)); KayoBody.err __k_tr_146); (let __k_p1_153 := (__k_lv_148).1; let __k_p2_154 := (__k_lv_148).2; (let x := __k_p1_153; (let __k_p1_155 := (__k_p2_154).1; let __k_p2_156 := (__k_p2_154).2; (let t := __k_p1_155; (let s2 := __k_p2_156; (do let __k_lv_149 ← (if (op == "Ok") then (pure [t, other]) else (pure [other, t])); (let ts := __k_lv_149; (do let __k_arg_152 ← (do let __k_t2_151 ← (do let __k_t1_150 ← (KayoLift.kLift (__kayo_fn_ty_generic n ts)); pure (__k_t1_150, s2)); pure ((KExpr.Inst ts (KExpr.QualCall n op [x])), __k_t2_151)); pure (Except.ok __k_arg_152)))))))))))))))))) | ("List", ("fold", ((xs :: (a :: [f])), []))) => ((__kayo_req_elab_fold env xs a f want s)) | ("Pool", ("map_step", ((p :: [f]), []))) => (do let __k_lv_161 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_192 := (__k_lv_161).1; let __k_p2_193 := (__k_lv_161).2; (let a := __k_p1_192; (let s1 := __k_p2_193; (do let __k_lv_162 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s1)); (let __k_p1_190 := (__k_lv_162).1; let __k_p2_191 := (__k_lv_162).2; (let b := __k_p1_190; (let s2 := __k_p2_191; (do let __k_lv_163 ← (KayoLift.kLift (__kayo_fn_ty_generic "Pool" [a])); (let pool := __k_lv_163; (do let __k_lv_165 ← (do let __k_tr_164 ← ((__kayo_req_elab env p (Option.some pool) s2)); KayoBody.err __k_tr_164); (let __k_p1_186 := (__k_lv_165).1; let __k_p2_187 := (__k_lv_165).2; (let x := __k_p1_186; (let __k_p1_188 := (__k_p2_187).1; let __k_p2_189 := (__k_p2_187).2; (let s3 := __k_p2_189; (do let __k_lv_173 ← (do let __k_tr_166 ← (do let __k_arg_172 ← (do let __k_arg_171 ← (do let __k_arg_169 ← (do let __k_el_168 ← (do let __k_arg_167 ← (KayoBody.lift (__kayo_fn_resolve a s3)); KayoLift.kLift (__kayo_fn_member_type env __k_arg_167)); pure [KType.U64, __k_el_168]); let __k_arg_170 ← (KayoLift.kLift (__kayo_fn_update_type a b)); KayoLift.kLift (__kayo_fn_ty_fn __k_arg_169 __k_arg_170)); pure (Option.some __k_arg_171)); (__kayo_req_elab env f __k_arg_172 s3)); KayoBody.err __k_tr_166); (let __k_p1_182 := (__k_lv_173).1; let __k_p2_183 := (__k_lv_173).2; (let g := __k_p1_182; (let __k_p1_184 := (__k_p2_183).1; let __k_p2_185 := (__k_p2_183).2; (let s4 := __k_p2_185; (do let __k_arg_181 ← (do let __k_t2_180 ← (do let __k_t1_179 ← (do let __k_arg_178 ← (do let __k_arg_177 ← (do let __k_el_176 ← (do let __k_arg_175 ← (do let __k_el_174 ← (KayoLift.kLift (__kayo_fn_tuple_of [KType.U64, b])); pure [__k_el_174]); KayoLift.kLift (__kayo_fn_ty_generic "List" __k_arg_175)); pure [pool, __k_el_176]); KayoLift.kLift (__kayo_fn_tuple_of __k_arg_177)); KayoBody.lift (__kayo_fn_resolve __k_arg_178 s4)); pure (__k_t1_179, s4)); pure ((KExpr.Inst [a, b] (KExpr.QualCall n op [x, g])), __k_t2_180)); pure (Except.ok __k_arg_181)))))))))))))))))))))) | ("Pool", ("spawn", ((p :: [a]), []))) => (do let __k_lv_194 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Any s)); (let __k_p1_219 := (__k_lv_194).1; let __k_p2_220 := (__k_lv_194).2; (let v := __k_p1_219; (let s1 := __k_p2_220; (do let __k_lv_195 ← (KayoLift.kLift (__kayo_fn_ty_generic "Pool" [v])); (let pool := __k_lv_195; (do let __k_lv_199 ← (do let __k_tr_196 ← (do let __k_arg_198 ← (do let __k_tr_197 ← (KayoBody.lift (__kayo_fn_wanted pool want s1)); KayoBody.err __k_tr_197); (__kayo_req_elab env p (Option.some pool) __k_arg_198)); KayoBody.err __k_tr_196); (let __k_p1_215 := (__k_lv_199).1; let __k_p2_216 := (__k_lv_199).2; (let x := __k_p1_215; (let __k_p1_217 := (__k_p2_216).1; let __k_p2_218 := (__k_p2_216).2; (let s2 := __k_p2_218; (do let __k_lv_201 ← (do let __k_tr_200 ← ((__kayo_req_elab env a Option.none s2)); KayoBody.err __k_tr_200); (let __k_p1_211 := (__k_lv_201).1; let __k_p2_212 := (__k_lv_201).2; (let y := __k_p1_211; (let __k_p1_213 := (__k_p2_212).1; let __k_p2_214 := (__k_p2_212).2; (let t := __k_p1_213; (let s3 := __k_p2_214; (do let __k_lv_203 ← (do let __k_tr_202 ← (KayoBody.lift (__kayo_fn_unify t v s3)); KayoBody.err __k_tr_202); (let __k_p1_209 := (__k_lv_203).1; let __k_p2_210 := (__k_lv_203).2; (let s4 := __k_p2_210; (do let __k_if_205 ← (if (env).in_rule then (do let __k_arg_204 ← (KayoBody.lift (__kayo_fn_resolve t s4)); KayoLift.kLift (__kayo_fn_can_be_terminal env __k_arg_204)) else pure false); if __k_if_205 then (pure (Except.error "pool-spawn-terminal")) else (do let __k_arg_208 ← (do let __k_t2_207 ← (do let __k_t1_206 ← (KayoBody.lift (__kayo_fn_resolve pool s4)); pure (__k_t1_206, s4)); pure ((KExpr.Inst [v] (KExpr.QualCall n op [x, y])), __k_t2_207)); pure (Except.ok __k_arg_208))))))))))))))))))))))) | _ => ((__kayo_req_elab_operation env n op «given» es want s)))) | (KExpr.Field a f) => (do let __k_lv_222 ← (do let __k_tr_221 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_221); (let __k_p1_235 := (__k_lv_222).1; let __k_p2_236 := (__k_lv_222).2; (let x := __k_p1_235; (let __k_p1_237 := (__k_p2_236).1; let __k_p2_238 := (__k_p2_236).2; (let t := __k_p1_237; (let s1 := __k_p2_238; (do let __k_lv_223 ← (KayoBody.lift (__kayo_fn_traced t s1)); (let __k_p1_233 := (__k_lv_223).1; let __k_p2_234 := (__k_lv_223).2; (let u := __k_p1_233; (let s2 := __k_p2_234; (do let __k_lv_226 ← (do let __k_tr_224 ← (do let __k_if_225 ← (if (env).in_rule then (pure (__kayo_fn_is_machine_type env u)) else pure false); if __k_if_225 then (pure (Except.error "private-submachine-tape")) else (pure (Except.ok ()))); KayoBody.err __k_tr_224); (do let __k_arg_232 ← (do let __k_t2_231 ← (do let __k_t1_230 ← (do let __k_tr_227 ← (do let __k_arg_228 ← (KayoLift.kLift (__kayo_fn_field_type env u f)); let __k_arg_229 ← (if (KayoMap.contains (env).structs ((__kayo_fn_ty_head u)).fst) then (pure "unknown-struct-field") else (pure "type-mismatch")); pure (__kayo_fn_known __k_arg_228 __k_arg_229)); KayoBody.err __k_tr_227); pure (__k_t1_230, s2)); pure ((KExpr.Field x f), __k_t2_231)); pure (Except.ok __k_arg_232))))))))))))) | (KExpr.Index a i) => (do let __k_lv_240 ← (do let __k_tr_239 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_239); (let __k_p1_248 := (__k_lv_240).1; let __k_p2_249 := (__k_lv_240).2; (let x := __k_p1_248; (let __k_p1_250 := (__k_p2_249).1; let __k_p2_251 := (__k_p2_249).2; (let t := __k_p1_250; (let s1 := __k_p2_251; (do let __k_lv_241 ← (KayoBody.lift (__kayo_fn_resolve t s1)); (let u := __k_lv_241; (do let __k_arg_247 ← (do let __k_t2_246 ← (do let __k_t1_245 ← (do let __k_tr_242 ← (do let __k_arg_243 ← (KayoLift.kLift (__kayo_fn_index_type u i)); let __k_arg_244 ← (match u with | (KType.Tuple _ _) => (pure "tuple-index-out-of-bounds") | _ => (pure "type-mismatch")); pure (__kayo_fn_known __k_arg_243 __k_arg_244)); KayoBody.err __k_tr_242); pure (__k_t1_245, s1)); pure ((KExpr.Index x i), __k_t2_246)); pure (Except.ok __k_arg_247)))))))))) | (KExpr.MethodCall a r es) => (do let __k_lv_253 ← (do let __k_tr_252 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_252); (let __k_p1_269 := (__k_lv_253).1; let __k_p2_270 := (__k_lv_253).2; (let x := __k_p1_269; (let __k_p1_271 := (__k_p2_270).1; let __k_p2_272 := (__k_p2_270).2; (let t := __k_p1_271; (let s1 := __k_p2_272; (do let __k_lv_254 ← (KayoBody.lift (__kayo_fn_traced t s1)); (let __k_p1_267 := (__k_lv_254).1; let __k_p2_268 := (__k_lv_254).2; (let u := __k_p1_267; (let s2 := __k_p2_268; (do let __k_lv_257 ← (do let __k_tr_255 ← (do let __k_scrut_256 ← (KayoLift.kLift (__kayo_fn_method_sig env u r (UInt64.ofNat (es).length))); (match __k_scrut_256 with | (Option.some sig) => (pure (Except.ok sig)) | Option.none => (if (__kayo_fn_is_machine_type env u) then (pure (Except.error "unknown-submachine-rule")) else (pure (__kayo_fn_mismatch ))))); KayoBody.err __k_tr_255); (let __k_p1_265 := (__k_lv_257).1; let __k_p2_266 := (__k_lv_257).2; (let ps := __k_p1_265; (let ret := __k_p2_266; (do let __k_lv_260 ← (do let __k_tr_258 ← (do let __k_arg_259 ← (KayoLift.kLift (__kayo_fn_method_enabled env u r)); pure (__kayo_fn_enabled __k_arg_259)); KayoBody.err __k_tr_258); (do let __k_lv_262 ← (do let __k_tr_261 ← ((__kayo_req_elab_args env es ps s2)); KayoBody.err __k_tr_261); (let __k_p1_263 := (__k_lv_262).1; let __k_p2_264 := (__k_lv_262).2; (let xs := __k_p1_263; (let s3 := __k_p2_264; (pure (Except.ok ((KExpr.MethodCall x r xs), (ret, s3))))))))))))))))))))))) | (KExpr.Handle a arms) => (do let __k_lv_274 ← (do let __k_tr_273 ← ((__kayo_req_synth env a ([] : List KType) want s)); KayoBody.err __k_tr_273); (let __k_p1_282 := (__k_lv_274).1; let __k_p2_283 := (__k_lv_274).2; (let x := __k_p1_282; (let __k_p1_284 := (__k_p2_283).1; let __k_p2_285 := (__k_p2_283).2; (let t := __k_p1_284; (let s1 := __k_p2_285; (do let __k_lv_279 ← (do let __k_tr_275 ← (do let __k_arg_278 ← (do let __k_tr_276 ← (do let __k_arg_277 ← (KayoBody.lift (__kayo_fn_resolve t s1)); pure (__kayo_fn_handled_machine __k_arg_277)); KayoBody.err __k_tr_276); (__kayo_req_elab_handlers env arms __k_arg_278 s1)); KayoBody.err __k_tr_275); (let __k_p1_280 := (__k_lv_279).1; let __k_p2_281 := (__k_lv_279).2; (let bs := __k_p1_280; (let s2 := __k_p2_281; (pure (Except.ok ((KExpr.Handle x bs), (t, s2)))))))))))))) | (KExpr.HandleEffect a bs) => (do let __k_lv_287 ← (do let __k_tr_286 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_286); (let __k_p1_301 := (__k_lv_287).1; let __k_p2_302 := (__k_lv_287).2; (let x := __k_p1_301; (let __k_p1_303 := (__k_p2_302).1; let __k_p2_304 := (__k_p2_302).2; (let t := __k_p1_303; (let s1 := __k_p2_304; (do let __k_lv_291 ← (do let __k_tr_288 ← (do let __k_arg_289 ← (KayoBody.lift (__kayo_fn_resolve t s1)); let __k_arg_290 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec bs)); KayoLift.kLift (__kayo_fn_check_handlers env a __k_arg_289 __k_arg_290)); KayoBody.err __k_tr_288); (do let __k_lv_296 ← (do let __k_fl_292 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec bs)); let __k_fi_293 ← (pure ([] : List KType)); __k_fl_292.foldlM (fun __fold_acc_2 __fold_el_3 => (let b := __fold_el_3; (let __k_scrut_295 := (KayoMap.get (env).vars (b).snd); (match __k_scrut_295 with | (Option.some __fm_val_4) => (pure (__fold_acc_2 ++ [__fm_val_4])) | Option.none => (pure __fold_acc_2))))) __k_fi_293); (let hs := __k_lv_296; (do let __k_arg_300 ← (do let __k_t2_299 ← (do let __k_t1_298 ← (do let __k_arg_297 ← (KayoBody.lift (__kayo_fn_resolve t s1)); KayoLift.kLift (__kayo_fn_handled_type __k_arg_297 hs)); pure (__k_t1_298, s1)); pure ((KExpr.HandleEffect x bs), __k_t2_299)); pure (Except.ok __k_arg_300))))))))))) | (KExpr.IsPat a p) => (do let __k_lv_306 ← (do let __k_tr_305 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_305); (let __k_p1_311 := (__k_lv_306).1; let __k_p2_312 := (__k_lv_306).2; (let x := __k_p1_311; (let __k_p1_313 := (__k_p2_312).1; let __k_p2_314 := (__k_p2_312).2; (let t := __k_p1_313; (let s1 := __k_p2_314; (do let __k_lv_308 ← (do let __k_tr_307 ← (KayoBody.lift (__kayo_fn_pattern env p t (KayoMap.empty : KayoMap String KType) s1)); KayoBody.err __k_tr_307); (let __k_p1_309 := (__k_lv_308).1; let __k_p2_310 := (__k_lv_308).2; (let s2 := __k_p2_310; (pure (Except.ok ((KExpr.IsPat x p), (KType.Bool, s2))))))))))))) | (KExpr.Try a) => (do let __k_lv_316 ← (do let __k_tr_315 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_315); (let __k_p1_322 := (__k_lv_316).1; let __k_p2_323 := (__k_lv_316).2; (let x := __k_p1_322; (let __k_p1_324 := (__k_p2_323).1; let __k_p2_325 := (__k_p2_323).2; (let t := __k_p1_324; (let s1 := __k_p2_325; (do let __k_lv_319 ← (do let __k_tr_317 ← (do let __k_arg_318 ← (KayoBody.lift (__kayo_fn_resolve t s1)); KayoBody.lift (__kayo_fn_try_operand env __k_arg_318 s1)); KayoBody.err __k_tr_317); (let __k_p1_320 := (__k_lv_319).1; let __k_p2_321 := (__k_lv_319).2; (let u := __k_p1_320; (let s2 := __k_p2_321; (pure (Except.ok ((KExpr.Inst [t] (KExpr.Try x)), (u, s2)))))))))))))) | (KExpr.Neg a) => (do let __k_lv_326 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Scalar s)); (let __k_p1_333 := (__k_lv_326).1; let __k_p2_334 := (__k_lv_326).2; (let v := __k_p1_333; (let s1 := __k_p2_334; (do let __k_lv_328 ← (do let __k_tr_327 ← ((__kayo_req_elab env a (Option.some v) s1)); KayoBody.err __k_tr_327); (let __k_p1_329 := (__k_lv_328).1; let __k_p2_330 := (__k_lv_328).2; (let x := __k_p1_329; (let __k_p1_331 := (__k_p2_330).1; let __k_p2_332 := (__k_p2_330).2; (let t := __k_p1_331; (let s2 := __k_p2_332; (pure (Except.ok ((KExpr.Neg x), (t, s2)))))))))))))) | (KExpr.Not a) => (do let __k_lv_336 ← (do let __k_tr_335 ← ((__kayo_req_elab env a (Option.some KType.Bool) s)); KayoBody.err __k_tr_335); (let __k_p1_337 := (__k_lv_336).1; let __k_p2_338 := (__k_lv_336).2; (let x := __k_p1_337; (let __k_p1_339 := (__k_p2_338).1; let __k_p2_340 := (__k_p2_338).2; (let s1 := __k_p2_340; (pure (Except.ok ((KExpr.Not x), (KType.Bool, s1))))))))) | (KExpr.Mul a b) => (do let __k_lv_342 ← (do let __k_tr_341 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_341); (let __k_p1_343 := (__k_lv_342).1; let __k_p2_344 := (__k_lv_342).2; (let x := __k_p1_343; (let __k_p1_345 := (__k_p2_344).1; let __k_p2_346 := (__k_p2_344).2; (let y := __k_p1_345; (let __k_p1_347 := (__k_p2_346).1; let __k_p2_348 := (__k_p2_346).2; (let t := __k_p1_347; (let s1 := __k_p2_348; (pure (Except.ok ((KExpr.Mul x y), (t, s1)))))))))))) | (KExpr.Div a b) => (do let __k_lv_350 ← (do let __k_tr_349 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_349); (let __k_p1_351 := (__k_lv_350).1; let __k_p2_352 := (__k_lv_350).2; (let x := __k_p1_351; (let __k_p1_353 := (__k_p2_352).1; let __k_p2_354 := (__k_p2_352).2; (let y := __k_p1_353; (let __k_p1_355 := (__k_p2_354).1; let __k_p2_356 := (__k_p2_354).2; (let t := __k_p1_355; (let s1 := __k_p2_356; (pure (Except.ok ((KExpr.Div x y), (t, s1)))))))))))) | (KExpr.Rem a b) => (do let __k_lv_358 ← (do let __k_tr_357 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_357); (let __k_p1_359 := (__k_lv_358).1; let __k_p2_360 := (__k_lv_358).2; (let x := __k_p1_359; (let __k_p1_361 := (__k_p2_360).1; let __k_p2_362 := (__k_p2_360).2; (let y := __k_p1_361; (let __k_p1_363 := (__k_p2_362).1; let __k_p2_364 := (__k_p2_362).2; (let t := __k_p1_363; (let s1 := __k_p2_364; (pure (Except.ok ((KExpr.Rem x y), (t, s1)))))))))))) | (KExpr.Add a b) => (do let __k_lv_366 ← (do let __k_tr_365 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_365); (let __k_p1_367 := (__k_lv_366).1; let __k_p2_368 := (__k_lv_366).2; (let x := __k_p1_367; (let __k_p1_369 := (__k_p2_368).1; let __k_p2_370 := (__k_p2_368).2; (let y := __k_p1_369; (let __k_p1_371 := (__k_p2_370).1; let __k_p2_372 := (__k_p2_370).2; (let t := __k_p1_371; (let s1 := __k_p2_372; (pure (Except.ok ((KExpr.Add x y), (t, s1)))))))))))) | (KExpr.Sub a b) => (do let __k_lv_374 ← (do let __k_tr_373 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_373); (let __k_p1_375 := (__k_lv_374).1; let __k_p2_376 := (__k_lv_374).2; (let x := __k_p1_375; (let __k_p1_377 := (__k_p2_376).1; let __k_p2_378 := (__k_p2_376).2; (let y := __k_p1_377; (let __k_p1_379 := (__k_p2_378).1; let __k_p2_380 := (__k_p2_378).2; (let t := __k_p1_379; (let s1 := __k_p2_380; (pure (Except.ok ((KExpr.Sub x y), (t, s1)))))))))))) | (KExpr.Shl a b) => (do let __k_lv_382 ← (do let __k_tr_381 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Integer) s)); KayoBody.err __k_tr_381); (let __k_p1_383 := (__k_lv_382).1; let __k_p2_384 := (__k_lv_382).2; (let x := __k_p1_383; (let __k_p1_385 := (__k_p2_384).1; let __k_p2_386 := (__k_p2_384).2; (let y := __k_p1_385; (let __k_p1_387 := (__k_p2_386).1; let __k_p2_388 := (__k_p2_386).2; (let t := __k_p1_387; (let s1 := __k_p2_388; (pure (Except.ok ((KExpr.Shl x y), (t, (__kayo_fn_with_due (Due.Fixed t) s1))))))))))))) | (KExpr.Shr a b) => (do let __k_lv_390 ← (do let __k_tr_389 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Integer) s)); KayoBody.err __k_tr_389); (let __k_p1_391 := (__k_lv_390).1; let __k_p2_392 := (__k_lv_390).2; (let x := __k_p1_391; (let __k_p1_393 := (__k_p2_392).1; let __k_p2_394 := (__k_p2_392).2; (let y := __k_p1_393; (let __k_p1_395 := (__k_p2_394).1; let __k_p2_396 := (__k_p2_394).2; (let t := __k_p1_395; (let s1 := __k_p2_396; (pure (Except.ok ((KExpr.Shr x y), (t, (__kayo_fn_with_due (Due.Fixed t) s1))))))))))))) | (KExpr.BitAnd a b) => (do let __k_lv_398 ← (do let __k_tr_397 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Integer) s)); KayoBody.err __k_tr_397); (let __k_p1_399 := (__k_lv_398).1; let __k_p2_400 := (__k_lv_398).2; (let x := __k_p1_399; (let __k_p1_401 := (__k_p2_400).1; let __k_p2_402 := (__k_p2_400).2; (let y := __k_p1_401; (let __k_p1_403 := (__k_p2_402).1; let __k_p2_404 := (__k_p2_402).2; (let t := __k_p1_403; (let s1 := __k_p2_404; (pure (Except.ok ((KExpr.BitAnd x y), (t, (__kayo_fn_with_due (Due.Fixed t) s1))))))))))))) | (KExpr.BitXor a b) => (do let __k_lv_406 ← (do let __k_tr_405 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Integer) s)); KayoBody.err __k_tr_405); (let __k_p1_407 := (__k_lv_406).1; let __k_p2_408 := (__k_lv_406).2; (let x := __k_p1_407; (let __k_p1_409 := (__k_p2_408).1; let __k_p2_410 := (__k_p2_408).2; (let y := __k_p1_409; (let __k_p1_411 := (__k_p2_410).1; let __k_p2_412 := (__k_p2_410).2; (let t := __k_p1_411; (let s1 := __k_p2_412; (pure (Except.ok ((KExpr.BitXor x y), (t, (__kayo_fn_with_due (Due.Fixed t) s1))))))))))))) | (KExpr.BitOr a b) => (do let __k_lv_414 ← (do let __k_tr_413 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Integer) s)); KayoBody.err __k_tr_413); (let __k_p1_415 := (__k_lv_414).1; let __k_p2_416 := (__k_lv_414).2; (let x := __k_p1_415; (let __k_p1_417 := (__k_p2_416).1; let __k_p2_418 := (__k_p2_416).2; (let y := __k_p1_417; (let __k_p1_419 := (__k_p2_418).1; let __k_p2_420 := (__k_p2_418).2; (let t := __k_p1_419; (let s1 := __k_p2_420; (pure (Except.ok ((KExpr.BitOr x y), (t, (__kayo_fn_with_due (Due.Fixed t) s1))))))))))))) | (KExpr.Eq a b) => (do let __k_lv_422 ← (do let __k_tr_421 ← ((__kayo_req_elab_pair env a b Option.none s)); KayoBody.err __k_tr_421); (let __k_p1_423 := (__k_lv_422).1; let __k_p2_424 := (__k_lv_422).2; (let x := __k_p1_423; (let __k_p1_425 := (__k_p2_424).1; let __k_p2_426 := (__k_p2_424).2; (let y := __k_p1_425; (let __k_p1_427 := (__k_p2_426).1; let __k_p2_428 := (__k_p2_426).2; (let s1 := __k_p2_428; (pure (Except.ok ((KExpr.Eq x y), (KType.Bool, s1))))))))))) | (KExpr.Ne a b) => (do let __k_lv_430 ← (do let __k_tr_429 ← ((__kayo_req_elab_pair env a b Option.none s)); KayoBody.err __k_tr_429); (let __k_p1_431 := (__k_lv_430).1; let __k_p2_432 := (__k_lv_430).2; (let x := __k_p1_431; (let __k_p1_433 := (__k_p2_432).1; let __k_p2_434 := (__k_p2_432).2; (let y := __k_p1_433; (let __k_p1_435 := (__k_p2_434).1; let __k_p2_436 := (__k_p2_434).2; (let s1 := __k_p2_436; (pure (Except.ok ((KExpr.Ne x y), (KType.Bool, s1))))))))))) | (KExpr.Lt a b) => (do let __k_lv_438 ← (do let __k_tr_437 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_437); (let __k_p1_439 := (__k_lv_438).1; let __k_p2_440 := (__k_lv_438).2; (let x := __k_p1_439; (let __k_p1_441 := (__k_p2_440).1; let __k_p2_442 := (__k_p2_440).2; (let y := __k_p1_441; (let __k_p1_443 := (__k_p2_442).1; let __k_p2_444 := (__k_p2_442).2; (let s1 := __k_p2_444; (pure (Except.ok ((KExpr.Lt x y), (KType.Bool, s1))))))))))) | (KExpr.Le a b) => (do let __k_lv_446 ← (do let __k_tr_445 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_445); (let __k_p1_447 := (__k_lv_446).1; let __k_p2_448 := (__k_lv_446).2; (let x := __k_p1_447; (let __k_p1_449 := (__k_p2_448).1; let __k_p2_450 := (__k_p2_448).2; (let y := __k_p1_449; (let __k_p1_451 := (__k_p2_450).1; let __k_p2_452 := (__k_p2_450).2; (let s1 := __k_p2_452; (pure (Except.ok ((KExpr.Le x y), (KType.Bool, s1))))))))))) | (KExpr.Gt a b) => (do let __k_lv_454 ← (do let __k_tr_453 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_453); (let __k_p1_455 := (__k_lv_454).1; let __k_p2_456 := (__k_lv_454).2; (let x := __k_p1_455; (let __k_p1_457 := (__k_p2_456).1; let __k_p2_458 := (__k_p2_456).2; (let y := __k_p1_457; (let __k_p1_459 := (__k_p2_458).1; let __k_p2_460 := (__k_p2_458).2; (let s1 := __k_p2_460; (pure (Except.ok ((KExpr.Gt x y), (KType.Bool, s1))))))))))) | (KExpr.Ge a b) => (do let __k_lv_462 ← (do let __k_tr_461 ← ((__kayo_req_elab_pair env a b (Option.some VarKind.Scalar) s)); KayoBody.err __k_tr_461); (let __k_p1_463 := (__k_lv_462).1; let __k_p2_464 := (__k_lv_462).2; (let x := __k_p1_463; (let __k_p1_465 := (__k_p2_464).1; let __k_p2_466 := (__k_p2_464).2; (let y := __k_p1_465; (let __k_p1_467 := (__k_p2_466).1; let __k_p2_468 := (__k_p2_466).2; (let s1 := __k_p2_468; (pure (Except.ok ((KExpr.Ge x y), (KType.Bool, s1))))))))))) | (KExpr.And a b) => (do let __k_lv_470 ← (do let __k_tr_469 ← ((__kayo_req_elab_bools env a b (Option.some true) s)); KayoBody.err __k_tr_469); (let __k_p1_471 := (__k_lv_470).1; let __k_p2_472 := (__k_lv_470).2; (let x := __k_p1_471; (let __k_p1_473 := (__k_p2_472).1; let __k_p2_474 := (__k_p2_472).2; (let y := __k_p1_473; (let s1 := __k_p2_474; (pure (Except.ok ((KExpr.And x y), (KType.Bool, s1)))))))))) | (KExpr.Or a b) => (do let __k_lv_476 ← (do let __k_tr_475 ← ((__kayo_req_elab_bools env a b (Option.some false) s)); KayoBody.err __k_tr_475); (let __k_p1_477 := (__k_lv_476).1; let __k_p2_478 := (__k_lv_476).2; (let x := __k_p1_477; (let __k_p1_479 := (__k_p2_478).1; let __k_p2_480 := (__k_p2_478).2; (let y := __k_p1_479; (let s1 := __k_p2_480; (pure (Except.ok ((KExpr.Or x y), (KType.Bool, s1)))))))))) | (KExpr.Implies a b) => (do let __k_lv_482 ← (do let __k_tr_481 ← ((__kayo_req_elab_bools env a b Option.none s)); KayoBody.err __k_tr_481); (let __k_p1_483 := (__k_lv_482).1; let __k_p2_484 := (__k_lv_482).2; (let x := __k_p1_483; (let __k_p1_485 := (__k_p2_484).1; let __k_p2_486 := (__k_p2_484).2; (let y := __k_p1_485; (let s1 := __k_p2_486; (pure (Except.ok ((KExpr.Implies x y), (KType.Bool, s1)))))))))) | (KExpr.Concat a b) => (do let __k_lv_488 ← (do let __k_tr_487 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_487); (let __k_p1_505 := (__k_lv_488).1; let __k_p2_506 := (__k_lv_488).2; (let x0 := __k_p1_505; (let __k_p1_507 := (__k_p2_506).1; let __k_p2_508 := (__k_p2_506).2; (let t0 := __k_p1_507; (let s1 := __k_p2_508; (do let __k_lv_490 ← (do let __k_tr_489 ← ((__kayo_req_elab env b Option.none s1)); KayoBody.err __k_tr_489); (let __k_p1_501 := (__k_lv_490).1; let __k_p2_502 := (__k_lv_490).2; (let y0 := __k_p1_501; (let __k_p1_503 := (__k_p2_502).1; let __k_p2_504 := (__k_p2_502).2; (let u0 := __k_p1_503; (let s2 := __k_p2_504; (do let __k_lv_491 ← (KayoBody.lift (__kayo_fn_as_list x0 t0 s2)); (let __k_p1_499 := (__k_lv_491).1; let __k_p2_500 := (__k_lv_491).2; (let x := __k_p1_499; (let t := __k_p2_500; (do let __k_lv_492 ← (KayoBody.lift (__kayo_fn_as_list y0 u0 s2)); (let __k_p1_497 := (__k_lv_492).1; let __k_p2_498 := (__k_lv_492).2; (let y := __k_p1_497; (let u := __k_p2_498; (do let __k_lv_494 ← (do let __k_tr_493 ← (KayoBody.lift (__kayo_fn_joined_m9elaborate u t s2)); KayoBody.err __k_tr_493); (let __k_p1_495 := (__k_lv_494).1; let __k_p2_496 := (__k_lv_494).2; (let v := __k_p1_495; (let s3 := __k_p2_496; (pure (Except.ok ((KExpr.Inst [v] (KExpr.Concat x y)), (v, s3)))))))))))))))))))))))))))) | (KExpr.If (KCondExpr.Wrap c) b el) => (do let __k_lv_510 ← (do let __k_tr_509 ← ((__kayo_req_elab env c (Option.some KType.Bool) s)); KayoBody.err __k_tr_509); (let __k_p1_532 := (__k_lv_510).1; let __k_p2_533 := (__k_lv_510).2; (let d := __k_p1_532; (let __k_p1_534 := (__k_p2_533).1; let __k_p2_535 := (__k_p2_533).2; (let s1 := __k_p2_535; (match el with | (Option.some a) => (do let __k_lv_513 ← (do let __k_tr_511 ← (do let __k_arg_512 ← (KayoBody.lift (__kayo_fn_env_where env d true s1)); (__kayo_req_elab_block __k_arg_512 b (__kayo_fn_branch_want want) s1)); KayoBody.err __k_tr_511); (let __k_p1_521 := (__k_lv_513).1; let __k_p2_522 := (__k_lv_513).2; (let x := __k_p1_521; (let __k_p1_523 := (__k_p2_522).1; let __k_p2_524 := (__k_p2_522).2; (let t := __k_p1_523; (let s2 := __k_p2_524; (do let __k_lv_516 ← (do let __k_tr_514 ← (do let __k_arg_515 ← (KayoBody.lift (__kayo_fn_env_where env d false s2)); (__kayo_req_elab_branch __k_arg_515 a (__kayo_fn_branch_want want) (Option.some t) s2)); KayoBody.err __k_tr_514); (let __k_p1_517 := (__k_lv_516).1; let __k_p2_518 := (__k_lv_516).2; (let y := __k_p1_517; (let __k_p1_519 := (__k_p2_518).1; let __k_p2_520 := (__k_p2_518).2; (let u := __k_p1_519; (let s3 := __k_p2_520; (pure (Except.ok ((KExpr.If (KCondExpr.Wrap d) x (Option.some y)), (u, s3)))))))))))))))) | Option.none => (do let __k_lv_527 ← (do let __k_tr_525 ← (do let __k_arg_526 ← (KayoBody.lift (__kayo_fn_env_where env d true s1)); (__kayo_req_elab_block __k_arg_526 b (Option.some KType.Unit) s1)); KayoBody.err __k_tr_525); (let __k_p1_528 := (__k_lv_527).1; let __k_p2_529 := (__k_lv_527).2; (let x := __k_p1_528; (let __k_p1_530 := (__k_p2_529).1; let __k_p2_531 := (__k_p2_529).2; (let s2 := __k_p2_531; (pure (Except.ok ((KExpr.If (KCondExpr.Wrap d) x Option.none), (KType.Unit, s2))))))))))))))) | (KExpr.Match (KCondExpr.Wrap a) arms) => (do let __k_lv_537 ← (do let __k_tr_536 ← ((__kayo_req_elab env a Option.none s)); KayoBody.err __k_tr_536); (let __k_p1_548 := (__k_lv_537).1; let __k_p2_549 := (__k_lv_537).2; (let x := __k_p1_548; (let __k_p1_550 := (__k_p2_549).1; let __k_p2_551 := (__k_p2_549).2; (let t := __k_p1_550; (let s1 := __k_p2_551; (do let __k_lv_539 ← (do let __k_tr_538 ← ((__kayo_req_elab_arms env arms ([] : List (KPat × Bool)) (__kayo_fn_subject_name a) t (__kayo_fn_branch_want want) (__kayo_fn_branch_want want) s1)); KayoBody.err __k_tr_538); (let __k_p1_544 := (__k_lv_539).1; let __k_p2_545 := (__k_lv_539).2; (let bs := __k_p1_544; (let __k_p1_546 := (__k_p2_545).1; let __k_p2_547 := (__k_p2_545).2; (let u := __k_p1_546; (let s2 := __k_p2_547; (do let __k_arg_543 ← (do let __k_t2_542 ← (do let __k_t1_541 ← (do let __k_tr_540 ← (pure (__kayo_fn_needed_m9elaborate u)); KayoBody.err __k_tr_540); pure (__k_t1_541, s2)); pure ((KExpr.Match (KCondExpr.Wrap x) bs), __k_t2_542)); pure (Except.ok __k_arg_543)))))))))))))) | (KExpr.Lambda ps b) => ((__kayo_req_elab_lambda env ps b want s)) | (KExpr.Forall x xs p) => (do let __k_lv_553 ← (do let __k_tr_552 ← ((__kayo_req_elab_quantified env x xs p s)); KayoBody.err __k_tr_552); (let __k_p1_554 := (__k_lv_553).1; let __k_p2_555 := (__k_lv_553).2; (let q := __k_p1_554; (let s1 := __k_p2_555; (pure (Except.ok ((KExpr.Forall x xs q), (KType.Bool, s1)))))))) | (KExpr.Exists x xs p) => (do let __k_lv_557 ← (do let __k_tr_556 ← ((__kayo_req_elab_quantified env x xs p s)); KayoBody.err __k_tr_556); (let __k_p1_558 := (__k_lv_557).1; let __k_p2_559 := (__k_lv_557).2; (let q := __k_p1_558; (let s1 := __k_p2_559; (pure (Except.ok ((KExpr.Exists x xs q), (KType.Bool, s1)))))))) | (KExpr.Let p ann a b) => (do let __k_lv_561 ← (do let __k_tr_560 ← ((__kayo_req_elab env a ann s)); KayoBody.err __k_tr_560); (let __k_p1_572 := (__k_lv_561).1; let __k_p2_573 := (__k_lv_561).2; (let x := __k_p1_572; (let __k_p1_574 := (__k_p2_573).1; let __k_p2_575 := (__k_p2_573).2; (let t := __k_p1_574; (let s1 := __k_p2_575; (do let __k_lv_563 ← (do let __k_tr_562 ← (KayoBody.lift (__kayo_fn_scope_of env p t s1)); KayoBody.err __k_tr_562); (let __k_p1_570 := (__k_lv_563).1; let __k_p2_571 := (__k_lv_563).2; (let scope := __k_p1_570; (let s2 := __k_p2_571; (do let __k_lv_565 ← (do let __k_tr_564 ← ((__kayo_req_elab scope b want s2)); KayoBody.err __k_tr_564); (let __k_p1_566 := (__k_lv_565).1; let __k_p2_567 := (__k_lv_565).2; (let y := __k_p1_566; (let __k_p1_568 := (__k_p2_567).1; let __k_p2_569 := (__k_p2_567).2; (let u := __k_p1_568; (let s3 := __k_p2_569; (pure (Except.ok ((KExpr.Let p ann x y), (u, s3)))))))))))))))))))) | _ => (pure (__kayo_fn_mismatch ))) : KayoBody kayo_elabIn kayo_elabOut String (Except String (KExpr × (KType × Elab)))) Except.error
def kayo_elab_body : kayo_elabIn → KayoBody kayo_elabIn kayo_elabOut Empty kayo_elabOut
  | .call_elab env e want s => do let v ← __kayo_body_elab env e want s; pure (.ret_elab v)
  | .call_elab_args env es ps s => do let v ← __kayo_body_elab_args env es ps s; pure (.ret_elab_args v)
  | .call_elab_arms env arms rows x t want sofar s => do let v ← __kayo_body_elab_arms env arms rows x t want sofar s; pure (.ret_elab_arms v)
  | .call_elab_at env es params ret want same s => do let v ← __kayo_body_elab_at env es params ret want same s; pure (.ret_elab_at v)
  | .call_elab_block env b want s => do let v ← __kayo_body_elab_block env b want s; pure (.ret_elab_block v)
  | .call_elab_bools env a b after s => do let v ← __kayo_body_elab_bools env a b after s; pure (.ret_elab_bools v)
  | .call_elab_branch env e want sofar s => do let v ← __kayo_body_elab_branch env e want sofar s; pure (.ret_elab_branch v)
  | .call_elab_call env sig ts «given» es want s => do let v ← __kayo_body_elab_call env sig ts «given» es want s; pure (.ret_elab_call v)
  | .call_elab_each env es wants s => do let v ← __kayo_body_elab_each env es wants s; pure (.ret_elab_each v)
  | .call_elab_each_init env fs ds whole s => do let v ← __kayo_body_elab_each_init env fs ds whole s; pure (.ret_elab_each_init v)
  | .call_elab_elems env es want sofar s => do let v ← __kayo_body_elab_elems env es want sofar s; pure (.ret_elab_elems v)
  | .call_elab_fold env xs init f want s => do let v ← __kayo_body_elab_fold env xs init f want s; pure (.ret_elab_fold v)
  | .call_elab_handlers env arms m s => do let v ← __kayo_body_elab_handlers env arms m s; pure (.ret_elab_handlers v)
  | .call_elab_inits env fs ds whole spread s => do let v ← __kayo_body_elab_inits env fs ds whole spread s; pure (.ret_elab_inits v)
  | .call_elab_lambda env ps b want s => do let v ← __kayo_body_elab_lambda env ps b want s; pure (.ret_elab_lambda v)
  | .call_elab_machine env n ts fs s => do let v ← __kayo_body_elab_machine env n ts fs s; pure (.ret_elab_machine v)
  | .call_elab_operation env n op «given» es want s => do let v ← __kayo_body_elab_operation env n op «given» es want s; pure (.ret_elab_operation v)
  | .call_elab_opt_where env b ret s => do let v ← __kayo_body_elab_opt_where env b ret s; pure (.ret_elab_opt_where v)
  | .call_elab_pair env a b kind s => do let v ← __kayo_body_elab_pair env a b kind s; pure (.ret_elab_pair v)
  | .call_elab_quantified env x xs p s => do let v ← __kayo_body_elab_quantified env x xs p s; pure (.ret_elab_quantified v)
  | .call_elab_stmt env st s => do let v ← __kayo_body_elab_stmt env st s; pure (.ret_elab_stmt v)
  | .call_elab_where env b ret s => do let v ← __kayo_body_elab_where env b ret s; pure (.ret_elab_where v)
  | .call_fold_type env a acc f s => do let v ← __kayo_body_fold_type env a acc f s; pure (.ret_fold_type v)
  | .call_synth env e «given» want s => do let v ← __kayo_body_synth env e «given» want s; pure (.ret_synth v)
def kayo_elab_step (r : kayo_elabIn → Outcome kayo_elabOut) (s : kayo_elabIn) := (kayo_elab_body s).run r
theorem kayo_elab_fuel_mono : FuelMono (runFuel kayo_elab_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_body)
theorem kayo_elab_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) :
    kayo_elab_step __r (.call_elab env e want s) =
      KayoProg.run (do let v ← __kayo_body_elab env e want s; pure (.ret_elab v)) __r := rfl
abbrev kayo_elab_argsIn := kayo_elabIn
abbrev kayo_elab_argsOut := kayo_elabOut
abbrev kayo_elab_args_step := kayo_elab_step
theorem kayo_elab_args_fuel_mono : FuelMono (runFuel kayo_elab_args_step) := kayo_elab_fuel_mono
theorem kayo_elab_args_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) :
    kayo_elab_args_step __r (.call_elab_args env es ps s) =
      KayoProg.run (do let v ← __kayo_body_elab_args env es ps s; pure (.ret_elab_args v)) __r := rfl
abbrev kayo_elab_armsIn := kayo_elabIn
abbrev kayo_elab_armsOut := kayo_elabOut
abbrev kayo_elab_arms_step := kayo_elab_step
theorem kayo_elab_arms_fuel_mono : FuelMono (runFuel kayo_elab_arms_step) := kayo_elab_fuel_mono
theorem kayo_elab_arms_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    kayo_elab_arms_step __r (.call_elab_arms env arms rows x t want sofar s) =
      KayoProg.run (do let v ← __kayo_body_elab_arms env arms rows x t want sofar s; pure (.ret_elab_arms v)) __r := rfl
abbrev kayo_elab_atIn := kayo_elabIn
abbrev kayo_elab_atOut := kayo_elabOut
abbrev kayo_elab_at_step := kayo_elab_step
theorem kayo_elab_at_fuel_mono : FuelMono (runFuel kayo_elab_at_step) := kayo_elab_fuel_mono
theorem kayo_elab_at_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) :
    kayo_elab_at_step __r (.call_elab_at env es params ret want same s) =
      KayoProg.run (do let v ← __kayo_body_elab_at env es params ret want same s; pure (.ret_elab_at v)) __r := rfl
abbrev kayo_elab_blockIn := kayo_elabIn
abbrev kayo_elab_blockOut := kayo_elabOut
abbrev kayo_elab_block_step := kayo_elab_step
theorem kayo_elab_block_fuel_mono : FuelMono (runFuel kayo_elab_block_step) := kayo_elab_fuel_mono
theorem kayo_elab_block_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) :
    kayo_elab_block_step __r (.call_elab_block env b want s) =
      KayoProg.run (do let v ← __kayo_body_elab_block env b want s; pure (.ret_elab_block v)) __r := rfl
abbrev kayo_elab_boolsIn := kayo_elabIn
abbrev kayo_elab_boolsOut := kayo_elabOut
abbrev kayo_elab_bools_step := kayo_elab_step
theorem kayo_elab_bools_fuel_mono : FuelMono (runFuel kayo_elab_bools_step) := kayo_elab_fuel_mono
theorem kayo_elab_bools_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) :
    kayo_elab_bools_step __r (.call_elab_bools env a b after s) =
      KayoProg.run (do let v ← __kayo_body_elab_bools env a b after s; pure (.ret_elab_bools v)) __r := rfl
abbrev kayo_elab_branchIn := kayo_elabIn
abbrev kayo_elab_branchOut := kayo_elabOut
abbrev kayo_elab_branch_step := kayo_elab_step
theorem kayo_elab_branch_fuel_mono : FuelMono (runFuel kayo_elab_branch_step) := kayo_elab_fuel_mono
theorem kayo_elab_branch_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    kayo_elab_branch_step __r (.call_elab_branch env e want sofar s) =
      KayoProg.run (do let v ← __kayo_body_elab_branch env e want sofar s; pure (.ret_elab_branch v)) __r := rfl
abbrev kayo_elab_callIn := kayo_elabIn
abbrev kayo_elab_callOut := kayo_elabOut
abbrev kayo_elab_call_step := kayo_elab_step
theorem kayo_elab_call_fuel_mono : FuelMono (runFuel kayo_elab_call_step) := kayo_elab_fuel_mono
theorem kayo_elab_call_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    kayo_elab_call_step __r (.call_elab_call env sig ts «given» es want s) =
      KayoProg.run (do let v ← __kayo_body_elab_call env sig ts «given» es want s; pure (.ret_elab_call v)) __r := rfl
abbrev kayo_elab_eachIn := kayo_elabIn
abbrev kayo_elab_eachOut := kayo_elabOut
abbrev kayo_elab_each_step := kayo_elab_step
theorem kayo_elab_each_fuel_mono : FuelMono (runFuel kayo_elab_each_step) := kayo_elab_fuel_mono
theorem kayo_elab_each_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) :
    kayo_elab_each_step __r (.call_elab_each env es wants s) =
      KayoProg.run (do let v ← __kayo_body_elab_each env es wants s; pure (.ret_elab_each v)) __r := rfl
abbrev kayo_elab_each_initIn := kayo_elabIn
abbrev kayo_elab_each_initOut := kayo_elabOut
abbrev kayo_elab_each_init_step := kayo_elab_step
theorem kayo_elab_each_init_fuel_mono : FuelMono (runFuel kayo_elab_each_init_step) := kayo_elab_fuel_mono
theorem kayo_elab_each_init_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) :
    kayo_elab_each_init_step __r (.call_elab_each_init env fs ds whole s) =
      KayoProg.run (do let v ← __kayo_body_elab_each_init env fs ds whole s; pure (.ret_elab_each_init v)) __r := rfl
abbrev kayo_elab_elemsIn := kayo_elabIn
abbrev kayo_elab_elemsOut := kayo_elabOut
abbrev kayo_elab_elems_step := kayo_elab_step
theorem kayo_elab_elems_fuel_mono : FuelMono (runFuel kayo_elab_elems_step) := kayo_elab_fuel_mono
theorem kayo_elab_elems_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) :
    kayo_elab_elems_step __r (.call_elab_elems env es want sofar s) =
      KayoProg.run (do let v ← __kayo_body_elab_elems env es want sofar s; pure (.ret_elab_elems v)) __r := rfl
abbrev kayo_elab_foldIn := kayo_elabIn
abbrev kayo_elab_foldOut := kayo_elabOut
abbrev kayo_elab_fold_step := kayo_elab_step
theorem kayo_elab_fold_fuel_mono : FuelMono (runFuel kayo_elab_fold_step) := kayo_elab_fuel_mono
theorem kayo_elab_fold_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) :
    kayo_elab_fold_step __r (.call_elab_fold env xs init f want s) =
      KayoProg.run (do let v ← __kayo_body_elab_fold env xs init f want s; pure (.ret_elab_fold v)) __r := rfl
abbrev kayo_elab_handlersIn := kayo_elabIn
abbrev kayo_elab_handlersOut := kayo_elabOut
abbrev kayo_elab_handlers_step := kayo_elab_step
theorem kayo_elab_handlers_fuel_mono : FuelMono (runFuel kayo_elab_handlers_step) := kayo_elab_fuel_mono
theorem kayo_elab_handlers_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) :
    kayo_elab_handlers_step __r (.call_elab_handlers env arms m s) =
      KayoProg.run (do let v ← __kayo_body_elab_handlers env arms m s; pure (.ret_elab_handlers v)) __r := rfl
abbrev kayo_elab_initsIn := kayo_elabIn
abbrev kayo_elab_initsOut := kayo_elabOut
abbrev kayo_elab_inits_step := kayo_elab_step
theorem kayo_elab_inits_fuel_mono : FuelMono (runFuel kayo_elab_inits_step) := kayo_elab_fuel_mono
theorem kayo_elab_inits_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) :
    kayo_elab_inits_step __r (.call_elab_inits env fs ds whole spread s) =
      KayoProg.run (do let v ← __kayo_body_elab_inits env fs ds whole spread s; pure (.ret_elab_inits v)) __r := rfl
abbrev kayo_elab_lambdaIn := kayo_elabIn
abbrev kayo_elab_lambdaOut := kayo_elabOut
abbrev kayo_elab_lambda_step := kayo_elab_step
theorem kayo_elab_lambda_fuel_mono : FuelMono (runFuel kayo_elab_lambda_step) := kayo_elab_fuel_mono
theorem kayo_elab_lambda_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) :
    kayo_elab_lambda_step __r (.call_elab_lambda env ps b want s) =
      KayoProg.run (do let v ← __kayo_body_elab_lambda env ps b want s; pure (.ret_elab_lambda v)) __r := rfl
abbrev kayo_elab_machineIn := kayo_elabIn
abbrev kayo_elab_machineOut := kayo_elabOut
abbrev kayo_elab_machine_step := kayo_elab_step
theorem kayo_elab_machine_fuel_mono : FuelMono (runFuel kayo_elab_machine_step) := kayo_elab_fuel_mono
theorem kayo_elab_machine_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) :
    kayo_elab_machine_step __r (.call_elab_machine env n ts fs s) =
      KayoProg.run (do let v ← __kayo_body_elab_machine env n ts fs s; pure (.ret_elab_machine v)) __r := rfl
abbrev kayo_elab_operationIn := kayo_elabIn
abbrev kayo_elab_operationOut := kayo_elabOut
abbrev kayo_elab_operation_step := kayo_elab_step
theorem kayo_elab_operation_fuel_mono : FuelMono (runFuel kayo_elab_operation_step) := kayo_elab_fuel_mono
theorem kayo_elab_operation_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) :
    kayo_elab_operation_step __r (.call_elab_operation env n op «given» es want s) =
      KayoProg.run (do let v ← __kayo_body_elab_operation env n op «given» es want s; pure (.ret_elab_operation v)) __r := rfl
abbrev kayo_elab_opt_whereIn := kayo_elabIn
abbrev kayo_elab_opt_whereOut := kayo_elabOut
abbrev kayo_elab_opt_where_step := kayo_elab_step
theorem kayo_elab_opt_where_fuel_mono : FuelMono (runFuel kayo_elab_opt_where_step) := kayo_elab_fuel_mono
theorem kayo_elab_opt_where_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) :
    kayo_elab_opt_where_step __r (.call_elab_opt_where env b ret s) =
      KayoProg.run (do let v ← __kayo_body_elab_opt_where env b ret s; pure (.ret_elab_opt_where v)) __r := rfl
abbrev kayo_elab_pairIn := kayo_elabIn
abbrev kayo_elab_pairOut := kayo_elabOut
abbrev kayo_elab_pair_step := kayo_elab_step
theorem kayo_elab_pair_fuel_mono : FuelMono (runFuel kayo_elab_pair_step) := kayo_elab_fuel_mono
theorem kayo_elab_pair_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) :
    kayo_elab_pair_step __r (.call_elab_pair env a b kind s) =
      KayoProg.run (do let v ← __kayo_body_elab_pair env a b kind s; pure (.ret_elab_pair v)) __r := rfl
abbrev kayo_elab_quantifiedIn := kayo_elabIn
abbrev kayo_elab_quantifiedOut := kayo_elabOut
abbrev kayo_elab_quantified_step := kayo_elab_step
theorem kayo_elab_quantified_fuel_mono : FuelMono (runFuel kayo_elab_quantified_step) := kayo_elab_fuel_mono
theorem kayo_elab_quantified_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) :
    kayo_elab_quantified_step __r (.call_elab_quantified env x xs p s) =
      KayoProg.run (do let v ← __kayo_body_elab_quantified env x xs p s; pure (.ret_elab_quantified v)) __r := rfl
abbrev kayo_elab_stmtIn := kayo_elabIn
abbrev kayo_elab_stmtOut := kayo_elabOut
abbrev kayo_elab_stmt_step := kayo_elab_step
theorem kayo_elab_stmt_fuel_mono : FuelMono (runFuel kayo_elab_stmt_step) := kayo_elab_fuel_mono
theorem kayo_elab_stmt_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (st : KStmt) (s : Elab) :
    kayo_elab_stmt_step __r (.call_elab_stmt env st s) =
      KayoProg.run (do let v ← __kayo_body_elab_stmt env st s; pure (.ret_elab_stmt v)) __r := rfl
abbrev kayo_elab_whereIn := kayo_elabIn
abbrev kayo_elab_whereOut := kayo_elabOut
abbrev kayo_elab_where_step := kayo_elab_step
theorem kayo_elab_where_fuel_mono : FuelMono (runFuel kayo_elab_where_step) := kayo_elab_fuel_mono
theorem kayo_elab_where_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) :
    kayo_elab_where_step __r (.call_elab_where env b ret s) =
      KayoProg.run (do let v ← __kayo_body_elab_where env b ret s; pure (.ret_elab_where v)) __r := rfl
abbrev kayo_fold_typeIn := kayo_elabIn
abbrev kayo_fold_typeOut := kayo_elabOut
abbrev kayo_fold_type_step := kayo_elab_step
theorem kayo_fold_type_fuel_mono : FuelMono (runFuel kayo_fold_type_step) := kayo_elab_fuel_mono
theorem kayo_fold_type_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) :
    kayo_fold_type_step __r (.call_fold_type env a acc f s) =
      KayoProg.run (do let v ← __kayo_body_fold_type env a acc f s; pure (.ret_fold_type v)) __r := rfl
abbrev kayo_synthIn := kayo_elabIn
abbrev kayo_synthOut := kayo_elabOut
abbrev kayo_synth_step := kayo_elab_step
theorem kayo_synth_fuel_mono : FuelMono (runFuel kayo_synth_step) := kayo_elab_fuel_mono
theorem kayo_synth_step_eq (__r : kayo_elabIn → Outcome kayo_elabOut) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) :
    kayo_synth_step __r (.call_synth env e «given» want s) =
      KayoProg.run (do let v ← __kayo_body_synth env e «given» want s; pure (.ret_synth v)) __r := rfl
def __kayo_fn_elab_fuel (fuel : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab env e want s) with
  | .ret_elab v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab := @__kayo_fn_elab_fuel
def __kayo_fn_elab (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_elab_fuel defaultFuel env e want s
def __kayo_fn_elab_args_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) : Outcome (Except String ((List KExpr) × Elab)) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_args env es ps s) with
  | .ret_elab_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_args := @__kayo_fn_elab_args_fuel
def __kayo_fn_elab_args (env : VerifyEnv) (es : (List KExpr)) (ps : (List KType)) (s : Elab) : Outcome (Except String ((List KExpr) × Elab)) := __kayo_fn_elab_args_fuel defaultFuel env es ps s
def __kayo_fn_elab_arms_fuel (fuel : Nat) (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String ((List KMatchArm) × ((Option KType) × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_arms env arms rows x t want sofar s) with
  | .ret_elab_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_arms := @__kayo_fn_elab_arms_fuel
def __kayo_fn_elab_arms (env : VerifyEnv) (arms : (List KMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String ((List KMatchArm) × ((Option KType) × Elab))) := __kayo_fn_elab_arms_fuel defaultFuel env arms rows x t want sofar s
def __kayo_fn_elab_at_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) : Outcome (Except String ((List KExpr) × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_at env es params ret want same s) with
  | .ret_elab_at v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_at := @__kayo_fn_elab_at_fuel
def __kayo_fn_elab_at (env : VerifyEnv) (es : (List KExpr)) (params : (List KType)) (ret : KType) (want : (Option KType)) (same : (List (KType × KType))) (s : Elab) : Outcome (Except String ((List KExpr) × (KType × Elab))) := __kayo_fn_elab_at_fuel defaultFuel env es params ret want same s
def __kayo_fn_elab_block_fuel (fuel : Nat) (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) : Outcome (Except String (KBlock × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_block env b want s) with
  | .ret_elab_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_block := @__kayo_fn_elab_block_fuel
def __kayo_fn_elab_block (env : VerifyEnv) (b : KBlock) (want : (Option KType)) (s : Elab) : Outcome (Except String (KBlock × (KType × Elab))) := __kayo_fn_elab_block_fuel defaultFuel env b want s
def __kayo_fn_elab_bools_fuel (fuel : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) : Outcome (Except String (KExpr × (KExpr × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_bools env a b after s) with
  | .ret_elab_bools v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_bools := @__kayo_fn_elab_bools_fuel
def __kayo_fn_elab_bools (env : VerifyEnv) (a : KExpr) (b : KExpr) (after : (Option Bool)) (s : Elab) : Outcome (Except String (KExpr × (KExpr × Elab))) := __kayo_fn_elab_bools_fuel defaultFuel env a b after s
def __kayo_fn_elab_branch_fuel (fuel : Nat) (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_branch env e want sofar s) with
  | .ret_elab_branch v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_branch := @__kayo_fn_elab_branch_fuel
def __kayo_fn_elab_branch (env : VerifyEnv) (e : KExpr) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_elab_branch_fuel defaultFuel env e want sofar s
def __kayo_fn_elab_call_fuel (fuel : Nat) (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : Outcome (Except String ((List KExpr) × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_call env sig ts «given» es want s) with
  | .ret_elab_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_call := @__kayo_fn_elab_call_fuel
def __kayo_fn_elab_call (env : VerifyEnv) (sig : FnSig) (ts : (List KType)) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : Outcome (Except String ((List KExpr) × (KType × Elab))) := __kayo_fn_elab_call_fuel defaultFuel env sig ts «given» es want s
def __kayo_fn_elab_each_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) : Outcome (Except String ((List KExpr) × ((List KType) × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_each env es wants s) with
  | .ret_elab_each v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_each := @__kayo_fn_elab_each_fuel
def __kayo_fn_elab_each (env : VerifyEnv) (es : (List KExpr)) (wants : (List (Option KType))) (s : Elab) : Outcome (Except String ((List KExpr) × ((List KType) × Elab))) := __kayo_fn_elab_each_fuel defaultFuel env es wants s
def __kayo_fn_elab_each_init_fuel (fuel : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) : Outcome (Except String ((List KFieldInit) × Elab)) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_each_init env fs ds whole s) with
  | .ret_elab_each_init v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_each_init := @__kayo_fn_elab_each_init_fuel
def __kayo_fn_elab_each_init (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (s : Elab) : Outcome (Except String ((List KFieldInit) × Elab)) := __kayo_fn_elab_each_init_fuel defaultFuel env fs ds whole s
def __kayo_fn_elab_elems_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String ((List KListElem) × ((Option KType) × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_elems env es want sofar s) with
  | .ret_elab_elems v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_elems := @__kayo_fn_elab_elems_fuel
def __kayo_fn_elab_elems (env : VerifyEnv) (es : (List KListElem)) (want : (Option KType)) (sofar : (Option KType)) (s : Elab) : Outcome (Except String ((List KListElem) × ((Option KType) × Elab))) := __kayo_fn_elab_elems_fuel defaultFuel env es want sofar s
def __kayo_fn_elab_fold_fuel (fuel : Nat) (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_fold env xs init f want s) with
  | .ret_elab_fold v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_fold := @__kayo_fn_elab_fold_fuel
def __kayo_fn_elab_fold (env : VerifyEnv) (xs : KExpr) (init : KExpr) (f : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_elab_fold_fuel defaultFuel env xs init f want s
def __kayo_fn_elab_handlers_fuel (fuel : Nat) (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) : Outcome (Except String ((List KHandleArm) × Elab)) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_handlers env arms m s) with
  | .ret_elab_handlers v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_handlers := @__kayo_fn_elab_handlers_fuel
def __kayo_fn_elab_handlers (env : VerifyEnv) (arms : (List KHandleArm)) (m : KType) (s : Elab) : Outcome (Except String ((List KHandleArm) × Elab)) := __kayo_fn_elab_handlers_fuel defaultFuel env arms m s
def __kayo_fn_elab_inits_fuel (fuel : Nat) (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) : Outcome (Except String ((List KFieldInit) × Elab)) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_inits env fs ds whole spread s) with
  | .ret_elab_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_inits := @__kayo_fn_elab_inits_fuel
def __kayo_fn_elab_inits (env : VerifyEnv) (fs : (List KFieldInit)) (ds : (List KFieldDecl)) (whole : KType) (spread : Bool) (s : Elab) : Outcome (Except String ((List KFieldInit) × Elab)) := __kayo_fn_elab_inits_fuel defaultFuel env fs ds whole spread s
def __kayo_fn_elab_lambda_fuel (fuel : Nat) (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_lambda env ps b want s) with
  | .ret_elab_lambda v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_lambda := @__kayo_fn_elab_lambda_fuel
def __kayo_fn_elab_lambda (env : VerifyEnv) (ps : KPatList) (b : KExpr) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_elab_lambda_fuel defaultFuel env ps b want s
def __kayo_fn_elab_machine_fuel (fuel : Nat) (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) : Outcome (Except String (KType × ((List KFieldInit) × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_machine env n ts fs s) with
  | .ret_elab_machine v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_machine := @__kayo_fn_elab_machine_fuel
def __kayo_fn_elab_machine (env : VerifyEnv) (n : String) (ts : (List KType)) (fs : (List KFieldInit)) (s : Elab) : Outcome (Except String (KType × ((List KFieldInit) × Elab))) := __kayo_fn_elab_machine_fuel defaultFuel env n ts fs s
def __kayo_fn_elab_operation_fuel (fuel : Nat) (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_operation env n op «given» es want s) with
  | .ret_elab_operation v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_operation := @__kayo_fn_elab_operation_fuel
def __kayo_fn_elab_operation (env : VerifyEnv) (n : String) (op : String) («given» : (List KType)) (es : (List KExpr)) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_elab_operation_fuel defaultFuel env n op «given» es want s
def __kayo_fn_elab_opt_where_fuel (fuel : Nat) (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) : Outcome (Except String ((Option KBlock) × (VerifyEnv × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_opt_where env b ret s) with
  | .ret_elab_opt_where v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_opt_where := @__kayo_fn_elab_opt_where_fuel
def __kayo_fn_elab_opt_where (env : VerifyEnv) (b : (Option KBlock)) (ret : (Option KType)) (s : Elab) : Outcome (Except String ((Option KBlock) × (VerifyEnv × Elab))) := __kayo_fn_elab_opt_where_fuel defaultFuel env b ret s
def __kayo_fn_elab_pair_fuel (fuel : Nat) (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) : Outcome (Except String (KExpr × (KExpr × (KType × Elab)))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_pair env a b kind s) with
  | .ret_elab_pair v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_pair := @__kayo_fn_elab_pair_fuel
def __kayo_fn_elab_pair (env : VerifyEnv) (a : KExpr) (b : KExpr) (kind : (Option VarKind)) (s : Elab) : Outcome (Except String (KExpr × (KExpr × (KType × Elab)))) := __kayo_fn_elab_pair_fuel defaultFuel env a b kind s
def __kayo_fn_elab_quantified_fuel (fuel : Nat) (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) : Outcome (Except String (KExpr × Elab)) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_quantified env x xs p s) with
  | .ret_elab_quantified v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_quantified := @__kayo_fn_elab_quantified_fuel
def __kayo_fn_elab_quantified (env : VerifyEnv) (x : String) (xs : String) (p : KExpr) (s : Elab) : Outcome (Except String (KExpr × Elab)) := __kayo_fn_elab_quantified_fuel defaultFuel env x xs p s
def __kayo_fn_elab_stmt_fuel (fuel : Nat) (env : VerifyEnv) (st : KStmt) (s : Elab) : Outcome (Except String (KStmt × (VerifyEnv × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_stmt env st s) with
  | .ret_elab_stmt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_stmt := @__kayo_fn_elab_stmt_fuel
def __kayo_fn_elab_stmt (env : VerifyEnv) (st : KStmt) (s : Elab) : Outcome (Except String (KStmt × (VerifyEnv × Elab))) := __kayo_fn_elab_stmt_fuel defaultFuel env st s
def __kayo_fn_elab_where_fuel (fuel : Nat) (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) : Outcome (Except String (KBlock × (VerifyEnv × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_elab_where env b ret s) with
  | .ret_elab_where v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_where := @__kayo_fn_elab_where_fuel
def __kayo_fn_elab_where (env : VerifyEnv) (b : KBlock) (ret : (Option KType)) (s : Elab) : Outcome (Except String (KBlock × (VerifyEnv × Elab))) := __kayo_fn_elab_where_fuel defaultFuel env b ret s
def __kayo_fn_fold_type_fuel (fuel : Nat) (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) : Outcome (Except String KType) := do
  match ← runFuel kayo_elab_step fuel (.call_fold_type env a acc f s) with
  | .ret_fold_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fold_type := @__kayo_fn_fold_type_fuel
def __kayo_fn_fold_type (env : VerifyEnv) (a : KType) (acc : KType) (f : KExpr) (s : Elab) : Outcome (Except String KType) := __kayo_fn_fold_type_fuel defaultFuel env a acc f s
def __kayo_fn_synth_fuel (fuel : Nat) (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := do
  match ← runFuel kayo_elab_step fuel (.call_synth env e «given» want s) with
  | .ret_synth v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_synth := @__kayo_fn_synth_fuel
def __kayo_fn_synth (env : VerifyEnv) (e : KExpr) («given» : (List KType)) (want : (Option KType)) (s : Elab) : Outcome (Except String (KExpr × (KType × Elab))) := __kayo_fn_synth_fuel defaultFuel env e «given» want s
end
@[expose] section
inductive kayo_plain_typeIn where
  | call_plain_type (t : KType)
inductive kayo_plain_typeOut where
  | ret_plain_type : KType → kayo_plain_typeOut
abbrev __kayo_req_plain_type {ε : Type} (t : KType) : KayoBody kayo_plain_typeIn kayo_plain_typeOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_plain_type t)) fun
    | .ret_plain_type v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_plain_type (t : KType) : KayoBody kayo_plain_typeIn kayo_plain_typeOut Empty KType :=
  (match t with | (KType.Generic "#update" (KTypeList.Cons v rest)) => ((__kayo_req_plain_type (KType.Tuple v rest))) | (KType.Generic n ts) => (do let __k_ca_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_plain_type a)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_ty_list __k_arg_4)); pure (KType.Generic n __k_ca_5)) | (KType.Tuple a ts) => (do let __k_ca_6 ← ((__kayo_req_plain_type a)); let __k_ca_12 ← (do let __k_arg_11 ← (do let __k_fl_7 ← (pure (__kayo_fn_type_list_vec ts)); let __k_fi_8 ← (pure ([] : List KType)); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (let b := __fold_el_3; (do let __k_e_10 ← ((__kayo_req_plain_type b)); pure (__fold_acc_2 ++ [__k_e_10])))) __k_fi_8); KayoLift.kLift (__kayo_fn_ty_list __k_arg_11)); pure (KType.Tuple __k_ca_6 __k_ca_12)) | _ => (pure t))
def kayo_plain_type_body : kayo_plain_typeIn → KayoBody kayo_plain_typeIn kayo_plain_typeOut Empty kayo_plain_typeOut
  | .call_plain_type t => do let v ← __kayo_body_plain_type t; pure (.ret_plain_type v)
def kayo_plain_type_step (r : kayo_plain_typeIn → Outcome kayo_plain_typeOut) (s : kayo_plain_typeIn) := (kayo_plain_type_body s).run r
theorem kayo_plain_type_fuel_mono : FuelMono (runFuel kayo_plain_type_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_plain_type_body)
def __kayo_fn_plain_type_fuel (fuel : Nat) (t : KType) : Outcome KType := do
  match ← runFuel kayo_plain_type_step fuel (.call_plain_type t) with
  | .ret_plain_type v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_plain_type := @__kayo_fn_plain_type_fuel
def __kayo_fn_plain_type (t : KType) : Outcome KType := __kayo_fn_plain_type_fuel defaultFuel t
end
@[expose] section
inductive kayo_settleIn where
  | call_settle (e : KExpr) (s : Elab)
  | call_settle_all (es : (List KExpr)) (s : Elab)
  | call_settle_block (b : KBlock) (s : Elab)
  | call_settle_inits (fs : (List KFieldInit)) (s : Elab)
  | call_settle_opt (e : (Option KExpr)) (s : Elab)
  | call_settle_opt_block (b : (Option KBlock)) (s : Elab)
  | call_settle_stmt (st : KStmt) (s : Elab)
inductive kayo_settleOut where
  | ret_settle : KExpr → kayo_settleOut
  | ret_settle_all : (List KExpr) → kayo_settleOut
  | ret_settle_block : KBlock → kayo_settleOut
  | ret_settle_inits : (List KFieldInit) → kayo_settleOut
  | ret_settle_opt : (Option KExpr) → kayo_settleOut
  | ret_settle_opt_block : (Option KBlock) → kayo_settleOut
  | ret_settle_stmt : KStmt → kayo_settleOut
abbrev __kayo_req_settle {ε : Type} (e : KExpr) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε KExpr :=
  KayoBody.bind (KayoBody.request (.call_settle e s)) fun
    | .ret_settle v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_all {ε : Type} (es : (List KExpr)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_settle_all es s)) fun
    | .ret_settle_all v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_block {ε : Type} (b : KBlock) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε KBlock :=
  KayoBody.bind (KayoBody.request (.call_settle_block b s)) fun
    | .ret_settle_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_inits {ε : Type} (fs : (List KFieldInit)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε (List KFieldInit) :=
  KayoBody.bind (KayoBody.request (.call_settle_inits fs s)) fun
    | .ret_settle_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_opt {ε : Type} (e : (Option KExpr)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε (Option KExpr) :=
  KayoBody.bind (KayoBody.request (.call_settle_opt e s)) fun
    | .ret_settle_opt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_opt_block {ε : Type} (b : (Option KBlock)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε (Option KBlock) :=
  KayoBody.bind (KayoBody.request (.call_settle_opt_block b s)) fun
    | .ret_settle_opt_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_settle_stmt {ε : Type} (st : KStmt) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut ε KStmt :=
  KayoBody.bind (KayoBody.request (.call_settle_stmt st s)) fun
    | .ret_settle_stmt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle (e : KExpr) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty KExpr :=
  (match e with | (KExpr.Inst ts x) => (do let __k_ca_5 ← (do let __k_fl_0 ← (pure ts); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoBody.lift (__kayo_fn_plain_type __k_arg_3)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); let __k_ca_6 ← ((__kayo_req_settle x s)); pure (KExpr.Inst __k_ca_5 __k_ca_6)) | (KExpr.Block b) => (do let __k_ca_7 ← ((__kayo_req_settle_block b s)); pure (KExpr.Block __k_ca_7)) | (KExpr.Tuple a es) => (do let __k_ca_8 ← ((__kayo_req_settle a s)); let __k_ca_9 ← ((__kayo_req_settle_all es s)); pure (KExpr.Tuple __k_ca_8 __k_ca_9)) | (KExpr.List es) => (do let __k_ca_16 ← (do let __k_fl_10 ← (pure es); let __k_fi_11 ← (pure ([] : List KListElem)); __k_fl_10.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_15 ← (match x with | (KListElem.Expr a) => (do let __k_ca_13 ← ((__kayo_req_settle a s)); pure (KListElem.Expr __k_ca_13)) | (KListElem.Spread a) => (do let __k_ca_14 ← ((__kayo_req_settle a s)); pure (KListElem.Spread __k_ca_14))); pure (__fold_acc_2 ++ [__k_e_15])))) __k_fi_11); pure (KExpr.List __k_ca_16)) | (KExpr.StructLit n fs) => (do let __k_ca_17 ← ((__kayo_req_settle_inits fs s)); pure (KExpr.StructLit n __k_ca_17)) | (KExpr.QualStruct n tag fs) => (do let __k_ca_18 ← ((__kayo_req_settle_inits fs s)); pure (KExpr.QualStruct n tag __k_ca_18)) | (KExpr.MachineInit n fs) => (do let __k_ca_19 ← ((__kayo_req_settle_inits fs s)); pure (KExpr.MachineInit n __k_ca_19)) | (KExpr.MachineRun n fs) => (do let __k_ca_20 ← ((__kayo_req_settle_inits fs s)); pure (KExpr.MachineRun n __k_ca_20)) | (KExpr.Call f es) => (do let __k_ca_21 ← ((__kayo_req_settle_all es s)); pure (KExpr.Call f __k_ca_21)) | (KExpr.QualCall n op es) => (do let __k_ca_22 ← ((__kayo_req_settle_all es s)); pure (KExpr.QualCall n op __k_ca_22)) | (KExpr.Field a f) => (do let __k_ca_23 ← ((__kayo_req_settle a s)); pure (KExpr.Field __k_ca_23 f)) | (KExpr.Index a i) => (do let __k_ca_24 ← ((__kayo_req_settle a s)); pure (KExpr.Index __k_ca_24 i)) | (KExpr.MethodCall a r es) => (do let __k_ca_25 ← ((__kayo_req_settle a s)); let __k_ca_26 ← ((__kayo_req_settle_all es s)); pure (KExpr.MethodCall __k_ca_25 r __k_ca_26)) | (KExpr.Try a) => (do let __k_ca_27 ← ((__kayo_req_settle a s)); pure (KExpr.Try __k_ca_27)) | (KExpr.Handle a arms) => (do let __k_ca_28 ← ((__kayo_req_settle a s)); let __k_ca_34 ← (do let __k_fl_29 ← (pure arms); let __k_fi_30 ← (pure ([] : List KHandleArm)); __k_fl_29.foldlM (fun __fold_acc_4 __fold_el_5 => (let arm := __fold_el_5; (do let __k_e_33 ← (match arm with | (KHandleArm.Arm p x) => (do let __k_ca_32 ← ((__kayo_req_settle x s)); pure (KHandleArm.Arm p __k_ca_32))); pure (__fold_acc_4 ++ [__k_e_33])))) __k_fi_30); pure (KExpr.Handle __k_ca_28 __k_ca_34)) | (KExpr.HandleEffect a bs) => (do let __k_ca_35 ← ((__kayo_req_settle a s)); pure (KExpr.HandleEffect __k_ca_35 bs)) | (KExpr.IsPat a p) => (do let __k_ca_36 ← ((__kayo_req_settle a s)); pure (KExpr.IsPat __k_ca_36 p)) | (KExpr.Neg a) => (do let __k_ca_37 ← ((__kayo_req_settle a s)); pure (KExpr.Neg __k_ca_37)) | (KExpr.Not a) => (do let __k_ca_38 ← ((__kayo_req_settle a s)); pure (KExpr.Not __k_ca_38)) | (KExpr.Mul a b) => (do let __k_ca_39 ← ((__kayo_req_settle a s)); let __k_ca_40 ← ((__kayo_req_settle b s)); pure (KExpr.Mul __k_ca_39 __k_ca_40)) | (KExpr.Div a b) => (do let __k_ca_41 ← ((__kayo_req_settle a s)); let __k_ca_42 ← ((__kayo_req_settle b s)); pure (KExpr.Div __k_ca_41 __k_ca_42)) | (KExpr.Rem a b) => (do let __k_ca_43 ← ((__kayo_req_settle a s)); let __k_ca_44 ← ((__kayo_req_settle b s)); pure (KExpr.Rem __k_ca_43 __k_ca_44)) | (KExpr.Add a b) => (do let __k_ca_45 ← ((__kayo_req_settle a s)); let __k_ca_46 ← ((__kayo_req_settle b s)); pure (KExpr.Add __k_ca_45 __k_ca_46)) | (KExpr.Sub a b) => (do let __k_ca_47 ← ((__kayo_req_settle a s)); let __k_ca_48 ← ((__kayo_req_settle b s)); pure (KExpr.Sub __k_ca_47 __k_ca_48)) | (KExpr.Concat a b) => (do let __k_ca_49 ← ((__kayo_req_settle a s)); let __k_ca_50 ← ((__kayo_req_settle b s)); pure (KExpr.Concat __k_ca_49 __k_ca_50)) | (KExpr.Shl a b) => (do let __k_ca_51 ← ((__kayo_req_settle a s)); let __k_ca_52 ← ((__kayo_req_settle b s)); pure (KExpr.Shl __k_ca_51 __k_ca_52)) | (KExpr.Shr a b) => (do let __k_ca_53 ← ((__kayo_req_settle a s)); let __k_ca_54 ← ((__kayo_req_settle b s)); pure (KExpr.Shr __k_ca_53 __k_ca_54)) | (KExpr.BitAnd a b) => (do let __k_ca_55 ← ((__kayo_req_settle a s)); let __k_ca_56 ← ((__kayo_req_settle b s)); pure (KExpr.BitAnd __k_ca_55 __k_ca_56)) | (KExpr.BitXor a b) => (do let __k_ca_57 ← ((__kayo_req_settle a s)); let __k_ca_58 ← ((__kayo_req_settle b s)); pure (KExpr.BitXor __k_ca_57 __k_ca_58)) | (KExpr.BitOr a b) => (do let __k_ca_59 ← ((__kayo_req_settle a s)); let __k_ca_60 ← ((__kayo_req_settle b s)); pure (KExpr.BitOr __k_ca_59 __k_ca_60)) | (KExpr.Eq a b) => (do let __k_ca_61 ← ((__kayo_req_settle a s)); let __k_ca_62 ← ((__kayo_req_settle b s)); pure (KExpr.Eq __k_ca_61 __k_ca_62)) | (KExpr.Ne a b) => (do let __k_ca_63 ← ((__kayo_req_settle a s)); let __k_ca_64 ← ((__kayo_req_settle b s)); pure (KExpr.Ne __k_ca_63 __k_ca_64)) | (KExpr.Lt a b) => (do let __k_ca_65 ← ((__kayo_req_settle a s)); let __k_ca_66 ← ((__kayo_req_settle b s)); pure (KExpr.Lt __k_ca_65 __k_ca_66)) | (KExpr.Le a b) => (do let __k_ca_67 ← ((__kayo_req_settle a s)); let __k_ca_68 ← ((__kayo_req_settle b s)); pure (KExpr.Le __k_ca_67 __k_ca_68)) | (KExpr.Gt a b) => (do let __k_ca_69 ← ((__kayo_req_settle a s)); let __k_ca_70 ← ((__kayo_req_settle b s)); pure (KExpr.Gt __k_ca_69 __k_ca_70)) | (KExpr.Ge a b) => (do let __k_ca_71 ← ((__kayo_req_settle a s)); let __k_ca_72 ← ((__kayo_req_settle b s)); pure (KExpr.Ge __k_ca_71 __k_ca_72)) | (KExpr.And a b) => (do let __k_ca_73 ← ((__kayo_req_settle a s)); let __k_ca_74 ← ((__kayo_req_settle b s)); pure (KExpr.And __k_ca_73 __k_ca_74)) | (KExpr.Or a b) => (do let __k_ca_75 ← ((__kayo_req_settle a s)); let __k_ca_76 ← ((__kayo_req_settle b s)); pure (KExpr.Or __k_ca_75 __k_ca_76)) | (KExpr.Implies a b) => (do let __k_ca_77 ← ((__kayo_req_settle a s)); let __k_ca_78 ← ((__kayo_req_settle b s)); pure (KExpr.Implies __k_ca_77 __k_ca_78)) | (KExpr.If (KCondExpr.Wrap c) b el) => (do let __k_ca_80 ← (do let __k_ca_79 ← ((__kayo_req_settle c s)); pure (KCondExpr.Wrap __k_ca_79)); let __k_ca_81 ← ((__kayo_req_settle_block b s)); let __k_ca_82 ← ((__kayo_req_settle_opt el s)); pure (KExpr.If __k_ca_80 __k_ca_81 __k_ca_82)) | (KExpr.Match (KCondExpr.Wrap a) arms) => (do let __k_ca_84 ← (do let __k_ca_83 ← ((__kayo_req_settle a s)); pure (KCondExpr.Wrap __k_ca_83)); let __k_ca_91 ← (do let __k_fl_85 ← (pure arms); let __k_fi_86 ← (pure ([] : List KMatchArm)); __k_fl_85.foldlM (fun __fold_acc_6 __fold_el_7 => (let arm := __fold_el_7; (do let __k_e_90 ← (match arm with | (KMatchArm.Arm p wh x) => (do let __k_ca_88 ← ((__kayo_req_settle_opt_block wh s)); let __k_ca_89 ← ((__kayo_req_settle x s)); pure (KMatchArm.Arm p __k_ca_88 __k_ca_89))); pure (__fold_acc_6 ++ [__k_e_90])))) __k_fi_86); pure (KExpr.Match __k_ca_84 __k_ca_91)) | (KExpr.Lambda ps b) => (do let __k_ca_92 ← ((__kayo_req_settle b s)); pure (KExpr.Lambda ps __k_ca_92)) | (KExpr.Forall x xs p) => (do let __k_ca_93 ← ((__kayo_req_settle p s)); pure (KExpr.Forall x xs __k_ca_93)) | (KExpr.Exists x xs p) => (do let __k_ca_94 ← ((__kayo_req_settle p s)); pure (KExpr.Exists x xs __k_ca_94)) | (KExpr.Let p t a b) => (do let __k_ca_95 ← ((__kayo_req_settle a s)); let __k_ca_96 ← ((__kayo_req_settle b s)); pure (KExpr.Let p t __k_ca_95 __k_ca_96)) | _ => (pure e))
def __kayo_body_settle_all (es : (List KExpr)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty (List KExpr) :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_settle x s)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1)
def __kayo_body_settle_block (b : KBlock) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty KBlock :=
  (match b with | (KBlock.Empty ) => (pure b) | (KBlock.Tail e) => (do let __k_ca_0 ← ((__kayo_req_settle e s)); pure (KBlock.Tail __k_ca_0)) | (KBlock.ExprSeq e rest) => (do let __k_ca_1 ← ((__kayo_req_settle e s)); let __k_ca_2 ← ((__kayo_req_settle_block rest s)); pure (KBlock.ExprSeq __k_ca_1 __k_ca_2)) | (KBlock.StmtSeq st rest) => (do let __k_ca_3 ← ((__kayo_req_settle_stmt st s)); let __k_ca_4 ← ((__kayo_req_settle_block rest s)); pure (KBlock.StmtSeq __k_ca_3 __k_ca_4)))
def __kayo_body_settle_inits (fs : (List KFieldInit)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty (List KFieldInit) :=
  (do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List KFieldInit)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_5 ← (match f with | (KFieldInit.Shorthand _) => (pure f) | (KFieldInit.Init n x) => (do let __k_ca_3 ← ((__kayo_req_settle x s)); pure (KFieldInit.Init n __k_ca_3)) | (KFieldInit.Spread x) => (do let __k_ca_4 ← ((__kayo_req_settle x s)); pure (KFieldInit.Spread __k_ca_4))); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_1)
def __kayo_body_settle_opt (e : (Option KExpr)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty (Option KExpr) :=
  (match e with | (Option.some x) => (do let __k_arg_0 ← ((__kayo_req_settle x s)); pure (Option.some __k_arg_0)) | Option.none => (pure Option.none))
def __kayo_body_settle_opt_block (b : (Option KBlock)) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty (Option KBlock) :=
  (match b with | (Option.some c) => (do let __k_arg_0 ← ((__kayo_req_settle_block c s)); pure (Option.some __k_arg_0)) | Option.none => (pure Option.none))
def __kayo_body_settle_stmt (st : KStmt) (s : Elab) : KayoBody kayo_settleIn kayo_settleOut Empty KStmt :=
  (match st with | (KStmt.Let p t e) => (do let __k_ca_0 ← ((__kayo_req_settle e s)); pure (KStmt.Let p t __k_ca_0)) | (KStmt.Requires e) => (do let __k_ca_1 ← ((__kayo_req_settle e s)); pure (KStmt.Requires __k_ca_1)) | (KStmt.Emit e) => (do let __k_ca_2 ← ((__kayo_req_settle e s)); pure (KStmt.Emit __k_ca_2)) | (KStmt.Discard e) => (do let __k_ca_3 ← ((__kayo_req_settle e s)); pure (KStmt.Discard __k_ca_3)) | (KStmt.Expr e) => (do let __k_ca_4 ← ((__kayo_req_settle e s)); pure (KStmt.Expr __k_ca_4)))
def kayo_settle_body : kayo_settleIn → KayoBody kayo_settleIn kayo_settleOut Empty kayo_settleOut
  | .call_settle e s => do let v ← __kayo_body_settle e s; pure (.ret_settle v)
  | .call_settle_all es s => do let v ← __kayo_body_settle_all es s; pure (.ret_settle_all v)
  | .call_settle_block b s => do let v ← __kayo_body_settle_block b s; pure (.ret_settle_block v)
  | .call_settle_inits fs s => do let v ← __kayo_body_settle_inits fs s; pure (.ret_settle_inits v)
  | .call_settle_opt e s => do let v ← __kayo_body_settle_opt e s; pure (.ret_settle_opt v)
  | .call_settle_opt_block b s => do let v ← __kayo_body_settle_opt_block b s; pure (.ret_settle_opt_block v)
  | .call_settle_stmt st s => do let v ← __kayo_body_settle_stmt st s; pure (.ret_settle_stmt v)
def kayo_settle_step (r : kayo_settleIn → Outcome kayo_settleOut) (s : kayo_settleIn) := (kayo_settle_body s).run r
theorem kayo_settle_fuel_mono : FuelMono (runFuel kayo_settle_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_body)
theorem kayo_settle_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (e : KExpr) (s : Elab) :
    kayo_settle_step __r (.call_settle e s) =
      KayoProg.run (do let v ← __kayo_body_settle e s; pure (.ret_settle v)) __r := rfl
abbrev kayo_settle_allIn := kayo_settleIn
abbrev kayo_settle_allOut := kayo_settleOut
abbrev kayo_settle_all_step := kayo_settle_step
theorem kayo_settle_all_fuel_mono : FuelMono (runFuel kayo_settle_all_step) := kayo_settle_fuel_mono
theorem kayo_settle_all_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (es : (List KExpr)) (s : Elab) :
    kayo_settle_all_step __r (.call_settle_all es s) =
      KayoProg.run (do let v ← __kayo_body_settle_all es s; pure (.ret_settle_all v)) __r := rfl
abbrev kayo_settle_blockIn := kayo_settleIn
abbrev kayo_settle_blockOut := kayo_settleOut
abbrev kayo_settle_block_step := kayo_settle_step
theorem kayo_settle_block_fuel_mono : FuelMono (runFuel kayo_settle_block_step) := kayo_settle_fuel_mono
theorem kayo_settle_block_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (b : KBlock) (s : Elab) :
    kayo_settle_block_step __r (.call_settle_block b s) =
      KayoProg.run (do let v ← __kayo_body_settle_block b s; pure (.ret_settle_block v)) __r := rfl
abbrev kayo_settle_initsIn := kayo_settleIn
abbrev kayo_settle_initsOut := kayo_settleOut
abbrev kayo_settle_inits_step := kayo_settle_step
theorem kayo_settle_inits_fuel_mono : FuelMono (runFuel kayo_settle_inits_step) := kayo_settle_fuel_mono
theorem kayo_settle_inits_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (fs : (List KFieldInit)) (s : Elab) :
    kayo_settle_inits_step __r (.call_settle_inits fs s) =
      KayoProg.run (do let v ← __kayo_body_settle_inits fs s; pure (.ret_settle_inits v)) __r := rfl
abbrev kayo_settle_optIn := kayo_settleIn
abbrev kayo_settle_optOut := kayo_settleOut
abbrev kayo_settle_opt_step := kayo_settle_step
theorem kayo_settle_opt_fuel_mono : FuelMono (runFuel kayo_settle_opt_step) := kayo_settle_fuel_mono
theorem kayo_settle_opt_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (e : (Option KExpr)) (s : Elab) :
    kayo_settle_opt_step __r (.call_settle_opt e s) =
      KayoProg.run (do let v ← __kayo_body_settle_opt e s; pure (.ret_settle_opt v)) __r := rfl
abbrev kayo_settle_opt_blockIn := kayo_settleIn
abbrev kayo_settle_opt_blockOut := kayo_settleOut
abbrev kayo_settle_opt_block_step := kayo_settle_step
theorem kayo_settle_opt_block_fuel_mono : FuelMono (runFuel kayo_settle_opt_block_step) := kayo_settle_fuel_mono
theorem kayo_settle_opt_block_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (b : (Option KBlock)) (s : Elab) :
    kayo_settle_opt_block_step __r (.call_settle_opt_block b s) =
      KayoProg.run (do let v ← __kayo_body_settle_opt_block b s; pure (.ret_settle_opt_block v)) __r := rfl
abbrev kayo_settle_stmtIn := kayo_settleIn
abbrev kayo_settle_stmtOut := kayo_settleOut
abbrev kayo_settle_stmt_step := kayo_settle_step
theorem kayo_settle_stmt_fuel_mono : FuelMono (runFuel kayo_settle_stmt_step) := kayo_settle_fuel_mono
theorem kayo_settle_stmt_step_eq (__r : kayo_settleIn → Outcome kayo_settleOut) (st : KStmt) (s : Elab) :
    kayo_settle_stmt_step __r (.call_settle_stmt st s) =
      KayoProg.run (do let v ← __kayo_body_settle_stmt st s; pure (.ret_settle_stmt v)) __r := rfl
def __kayo_fn_settle_fuel (fuel : Nat) (e : KExpr) (s : Elab) : Outcome KExpr := do
  match ← runFuel kayo_settle_step fuel (.call_settle e s) with
  | .ret_settle v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle := @__kayo_fn_settle_fuel
def __kayo_fn_settle (e : KExpr) (s : Elab) : Outcome KExpr := __kayo_fn_settle_fuel defaultFuel e s
def __kayo_fn_settle_all_fuel (fuel : Nat) (es : (List KExpr)) (s : Elab) : Outcome (List KExpr) := do
  match ← runFuel kayo_settle_step fuel (.call_settle_all es s) with
  | .ret_settle_all v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_all := @__kayo_fn_settle_all_fuel
def __kayo_fn_settle_all (es : (List KExpr)) (s : Elab) : Outcome (List KExpr) := __kayo_fn_settle_all_fuel defaultFuel es s
def __kayo_fn_settle_block_fuel (fuel : Nat) (b : KBlock) (s : Elab) : Outcome KBlock := do
  match ← runFuel kayo_settle_step fuel (.call_settle_block b s) with
  | .ret_settle_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_block := @__kayo_fn_settle_block_fuel
def __kayo_fn_settle_block (b : KBlock) (s : Elab) : Outcome KBlock := __kayo_fn_settle_block_fuel defaultFuel b s
def __kayo_fn_settle_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (s : Elab) : Outcome (List KFieldInit) := do
  match ← runFuel kayo_settle_step fuel (.call_settle_inits fs s) with
  | .ret_settle_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_inits := @__kayo_fn_settle_inits_fuel
def __kayo_fn_settle_inits (fs : (List KFieldInit)) (s : Elab) : Outcome (List KFieldInit) := __kayo_fn_settle_inits_fuel defaultFuel fs s
def __kayo_fn_settle_opt_fuel (fuel : Nat) (e : (Option KExpr)) (s : Elab) : Outcome (Option KExpr) := do
  match ← runFuel kayo_settle_step fuel (.call_settle_opt e s) with
  | .ret_settle_opt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_opt := @__kayo_fn_settle_opt_fuel
def __kayo_fn_settle_opt (e : (Option KExpr)) (s : Elab) : Outcome (Option KExpr) := __kayo_fn_settle_opt_fuel defaultFuel e s
def __kayo_fn_settle_opt_block_fuel (fuel : Nat) (b : (Option KBlock)) (s : Elab) : Outcome (Option KBlock) := do
  match ← runFuel kayo_settle_step fuel (.call_settle_opt_block b s) with
  | .ret_settle_opt_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_opt_block := @__kayo_fn_settle_opt_block_fuel
def __kayo_fn_settle_opt_block (b : (Option KBlock)) (s : Elab) : Outcome (Option KBlock) := __kayo_fn_settle_opt_block_fuel defaultFuel b s
def __kayo_fn_settle_stmt_fuel (fuel : Nat) (st : KStmt) (s : Elab) : Outcome KStmt := do
  match ← runFuel kayo_settle_step fuel (.call_settle_stmt st s) with
  | .ret_settle_stmt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_stmt := @__kayo_fn_settle_stmt_fuel
def __kayo_fn_settle_stmt (st : KStmt) (s : Elab) : Outcome KStmt := __kayo_fn_settle_stmt_fuel defaultFuel st s
end
def __kayo_fn_elab_closed (env : VerifyEnv) (e : KExpr) (want : (Option KType)) : Outcome (Except String KExpr) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_elab env e want (__kayo_fn_new_elab env))); KayoBody.err __k_tr_0); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let x := __k_p1_5; (let __k_p1_7 := (__k_p2_6).1; let __k_p2_8 := (__k_p2_6).2; (let s := __k_p2_8; (do let __k_arg_4 ← (do let __k_arg_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_finished env s)); KayoBody.err __k_tr_2); KayoBody.lift (__kayo_fn_settle x __k_arg_3)); pure (Except.ok __k_arg_4))))))) : KayoBody Unit Unit String (Except String KExpr)) Except.error : KayoBody Unit Unit Empty (Except String KExpr)).run (fun _ => .timeout)
def __kayo_fn_grows (t : KType) (params : (List String)) : Outcome Bool :=
  ((match t with | (KType.Named _) => (pure false) | _ => (do let __k_fl_0 ← (pure params); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found p => (if found then pure true else (KayoBody.lift (__kayo_fn_occurs p t)))) __k_fi_1)) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_nat_open (t : KType) (s : Elab) : Outcome Bool :=
  ((do let __k_fl_0 ← (pure (__kayo_fn_unsolved s)); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found e => (if found then pure true else (if ((e).snd == VarKind.Nat) then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoBody.lift (__kayo_fn_occurs (e).fst __k_arg_2)) else pure false))) __k_fi_1) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_check_recursion (graph : (KayoMap String (List String))) (n : String) (params : (List String)) (s : Elab) : Outcome (Except String Unit) :=
  ((do let __k_lv_3 ← (do let __k_fl_0 ← (pure (s).calls); let __k_fi_1 ← (pure ([] : List KType)); __k_fl_0.foldlM (fun acc c => (do let __k_if_2 ← (if (params != ([] : List String)) then (KayoBody.lift (__kayo_fn_calls_reach graph [(c).fst] n ([] : List String))) else pure false); if __k_if_2 then (pure (KayoConcat.kConcat acc (c).snd)) else (pure acc))) __k_fi_1); (let args := __k_lv_3; (do let __k_if_6 ← (do let __k_fl_4 ← (pure args); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun found t => (if found then pure true else (KayoBody.lift (__kayo_fn_nat_open t s)))) __k_fi_5); if __k_if_6 then (pure (Except.error "ambiguous-type-argument")) else (do let __k_if_10 ← (do let __k_fl_7 ← (pure args); let __k_fi_8 ← (pure false); __k_fl_7.foldlM (fun found t => (if found then pure true else (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_resolve t s)); KayoBody.lift (__kayo_fn_grows __k_arg_9 params)))) __k_fi_8); if __k_if_10 then (pure (Except.error "polymorphic-recursion")) else (pure (Except.ok ())))))) : KayoBody Unit Unit Empty (Except String Unit)).run (fun _ => .timeout)
@[expose] section
inductive kayo_elab_attrsIn where
  | call_elab_attrs (env : VerifyEnv) (xs : (List KAttr)) (s : Elab)
inductive kayo_elab_attrsOut where
  | ret_elab_attrs : (Except String ((List KAttr) × Elab)) → kayo_elab_attrsOut
abbrev __kayo_req_elab_attrs {ε : Type} (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) : KayoBody kayo_elab_attrsIn kayo_elab_attrsOut ε (Except String ((List KAttr) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_attrs env xs s)) fun
    | .ret_elab_attrs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_attrs (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) : KayoBody kayo_elab_attrsIn kayo_elab_attrsOut Empty (Except String ((List KAttr) × Elab)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok (([] : List KAttr), s))) | ((KAttr.Decreases e) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_elab env e Option.none s)); KayoBody.err __k_tr_0); (let __k_p1_10 := (__k_lv_1).1; let __k_p2_11 := (__k_lv_1).2; (let x := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let t := __k_p1_12; (let s1 := __k_p2_13; (do let __k_lv_5 ← (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve t s1)); pure (__kayo_fn_var_name __k_arg_2)); (match __k_scrut_3 with | (Option.some _) => (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_matched_kind t VarKind.Integer s1)); KayoBody.err __k_tr_4) | Option.none => (pure s1))); (let s2 := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_elab_attrs env rest (__kayo_fn_with_due (Due.Measure t) s2))); KayoBody.err __k_tr_6); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let ys := __k_p1_8; (let s3 := __k_p2_9; (pure (Except.ok ((KayoConcat.kConcat [(KAttr.Decreases x)] ys), s3))))))))))))))) | (x :: rest) => (do let __k_lv_15 ← (do let __k_tr_14 ← ((__kayo_req_elab_attrs env rest s)); KayoBody.err __k_tr_14); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let ys := __k_p1_16; (let s1 := __k_p2_17; (pure (Except.ok ((KayoConcat.kConcat [x] ys), s1)))))))) : KayoBody kayo_elab_attrsIn kayo_elab_attrsOut String (Except String ((List KAttr) × Elab))) Except.error
def kayo_elab_attrs_body : kayo_elab_attrsIn → KayoBody kayo_elab_attrsIn kayo_elab_attrsOut Empty kayo_elab_attrsOut
  | .call_elab_attrs env xs s => do let v ← __kayo_body_elab_attrs env xs s; pure (.ret_elab_attrs v)
def kayo_elab_attrs_step (r : kayo_elab_attrsIn → Outcome kayo_elab_attrsOut) (s : kayo_elab_attrsIn) := (kayo_elab_attrs_body s).run r
theorem kayo_elab_attrs_fuel_mono : FuelMono (runFuel kayo_elab_attrs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_attrs_body)
def __kayo_fn_elab_attrs_fuel (fuel : Nat) (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) : Outcome (Except String ((List KAttr) × Elab)) := do
  match ← runFuel kayo_elab_attrs_step fuel (.call_elab_attrs env xs s) with
  | .ret_elab_attrs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_attrs := @__kayo_fn_elab_attrs_fuel
def __kayo_fn_elab_attrs (env : VerifyEnv) (xs : (List KAttr)) (s : Elab) : Outcome (Except String ((List KAttr) × Elab)) := __kayo_fn_elab_attrs_fuel defaultFuel env xs s
end
def __kayo_fn_fn_with (f : KFnDecl) (p : FnParts) : KFnDecl :=
  Id.run ((match f with | (KFnDecl.Fn _ n g ps r _ _) => (pure (KFnDecl.Fn (p).attrs n g ps r (p).guard (p).body)) | (KFnDecl.PartialFn _ n g ps r _ _) => (pure (KFnDecl.PartialFn (p).attrs n g ps r (p).guard (p).body)) | (KFnDecl.TransparentFn _ n g ps r _ _) => (pure (KFnDecl.TransparentFn (p).attrs n g ps r (p).guard (p).body)) | (KFnDecl.TransparentPartialFn _ n g ps r _ _) => (pure (KFnDecl.TransparentPartialFn (p).attrs n g ps r (p).guard (p).body))) : Id KFnDecl)
@[expose] section
inductive kayo_settle_attrsIn where
  | call_settle_attrs (xs : (List KAttr)) (s : Elab)
inductive kayo_settle_attrsOut where
  | ret_settle_attrs : (List KAttr) → kayo_settle_attrsOut
abbrev __kayo_req_settle_attrs {ε : Type} (xs : (List KAttr)) (s : Elab) : KayoBody kayo_settle_attrsIn kayo_settle_attrsOut ε (List KAttr) :=
  KayoBody.bind (KayoBody.request (.call_settle_attrs xs s)) fun
    | .ret_settle_attrs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_attrs (xs : (List KAttr)) (s : Elab) : KayoBody kayo_settle_attrsIn kayo_settle_attrsOut Empty (List KAttr) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KAttr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← (match x with | (KAttr.Decreases e) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_settle e s)); pure (KAttr.Decreases __k_ca_3)) | _ => (pure x)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
def kayo_settle_attrs_body : kayo_settle_attrsIn → KayoBody kayo_settle_attrsIn kayo_settle_attrsOut Empty kayo_settle_attrsOut
  | .call_settle_attrs xs s => do let v ← __kayo_body_settle_attrs xs s; pure (.ret_settle_attrs v)
def kayo_settle_attrs_step (r : kayo_settle_attrsIn → Outcome kayo_settle_attrsOut) (s : kayo_settle_attrsIn) := (kayo_settle_attrs_body s).run r
theorem kayo_settle_attrs_fuel_mono : FuelMono (runFuel kayo_settle_attrs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_attrs_body)
def __kayo_fn_settle_attrs_fuel (fuel : Nat) (xs : (List KAttr)) (s : Elab) : Outcome (List KAttr) := do
  match ← runFuel kayo_settle_attrs_step fuel (.call_settle_attrs xs s) with
  | .ret_settle_attrs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_attrs := @__kayo_fn_settle_attrs_fuel
def __kayo_fn_settle_attrs (xs : (List KAttr)) (s : Elab) : Outcome (List KAttr) := __kayo_fn_settle_attrs_fuel defaultFuel xs s
end
def __kayo_fn_elab_fn (env : VerifyEnv) (graph : (KayoMap String (List String))) (f : KFnDecl) : Outcome (Except String KFnDecl) :=
  (KayoBody.finish ((let p := (__kayo_fn_fn_parts f); (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_with_params env (__kayo_fn_v2_generic_params (p).generics))); pure (__kayo_fn_bind_vars __k_arg_1 (__kayo_fn_param_binds (p).params))); (let scope := __k_lv_2; (do let __k_lv_10 ← (let __k_scrut_3 := (p).guard; (match __k_scrut_3 with | (Option.some e) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab scope e (Option.some KType.Bool) (__kayo_fn_new_elab scope))); KayoBody.err __k_tr_4); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let x := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let s := __k_p2_9; (pure ((Option.some x), s))))))) | Option.none => (pure (Option.none, (__kayo_fn_new_elab scope))))); (let __k_p1_36 := (__k_lv_10).1; let __k_p2_37 := (__k_lv_10).2; (let guard := __k_p1_36; (let s1 := __k_p2_37; (do let __k_lv_12 ← (do let __k_tr_11 ← (KayoBody.lift (__kayo_fn_elab_attrs scope (p).attrs s1)); KayoBody.err __k_tr_11); (let __k_p1_34 := (__k_lv_12).1; let __k_p2_35 := (__k_lv_12).2; (let attrs := __k_p1_34; (let s2 := __k_p2_35; (do let __k_lv_13 ← (match guard with | (Option.some e) => (KayoBody.lift (__kayo_fn_env_where scope e true s2)) | Option.none => (pure scope)); (let inner := __k_lv_13; (do let __k_lv_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_elab_block ({ inner with fn_ret := (Option.some (p).ret) } : VerifyEnv) (p).body (Option.some (p).ret) s2)); KayoBody.err __k_tr_14); (let __k_p1_30 := (__k_lv_15).1; let __k_p2_31 := (__k_lv_15).2; (let body := __k_p1_30; (let __k_p1_32 := (__k_p2_31).1; let __k_p2_33 := (__k_p2_31).2; (let s3 := __k_p2_33; (do let __k_lv_22 ← (do let __k_tr_16 ← (do let __k_arg_21 ← (do let __k_fl_17 ← (pure (__kayo_fn_v2_generic_params (p).generics)); let __k_fi_18 ← (pure ([] : List String)); __k_fl_17.foldlM (fun __fold_acc_0 __fold_el_1 => (let g := __fold_el_1; (do let __k_e_20 ← (KayoLift.kLift (__kayo_fn_param_name g)); pure (__fold_acc_0 ++ [__k_e_20])))) __k_fi_18); KayoBody.lift (__kayo_fn_check_recursion graph (p).name __k_arg_21 s3)); KayoBody.err __k_tr_16); (do let __k_lv_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_finished scope s3)); KayoBody.err __k_tr_23); (let s4 := __k_lv_24; (do let __k_arg_29 ← (do let __k_arg_28 ← (do let __k_sf_25 ← (KayoBody.lift (__kayo_fn_settle_attrs attrs s4)); let __k_sf_26 ← (KayoBody.lift (__kayo_fn_settle_opt guard s4)); let __k_sf_27 ← (KayoBody.lift (__kayo_fn_settle_block body s4)); pure ({ p with attrs := __k_sf_25, guard := __k_sf_26, body := __k_sf_27 } : FnParts)); pure (__kayo_fn_fn_with f __k_arg_28)); pure (Except.ok __k_arg_29))))))))))))))))))))))) : KayoBody Unit Unit String (Except String KFnDecl)) Except.error : KayoBody Unit Unit Empty (Except String KFnDecl)).run (fun _ => .timeout)
@[expose] section
inductive kayo_elab_guardIn where
  | call_elab_guard (env : VerifyEnv) (r : KGrammarRhs) (s : Elab)
inductive kayo_elab_guardOut where
  | ret_elab_guard : (Except String (KGrammarRhs × Elab)) → kayo_elab_guardOut
abbrev __kayo_req_elab_guard {ε : Type} (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) : KayoBody kayo_elab_guardIn kayo_elab_guardOut ε (Except String (KGrammarRhs × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_guard env r s)) fun
    | .ret_elab_guard v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_guard (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) : KayoBody kayo_elab_guardIn kayo_elab_guardOut Empty (Except String (KGrammarRhs × Elab)) :=
  KayoBody.finish ((match r with | (KGrammarRhs.Guarded inner ss) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_stmts_block ss)); KayoBody.lift (__kayo_fn_elab_where env __k_arg_1 Option.none s)); KayoBody.err __k_tr_0); (let __k_p1_10 := (__k_lv_2).1; let __k_p2_11 := (__k_lv_2).2; (let b := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let s1 := __k_p2_13; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_elab_guard env inner s1)); KayoBody.err __k_tr_3); (let __k_p1_8 := (__k_lv_4).1; let __k_p2_9 := (__k_lv_4).2; (let x := __k_p1_8; (let s2 := __k_p2_9; (do let __k_arg_7 ← (do let __k_t1_6 ← (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_block_stmts b)); pure (KGrammarRhs.Guarded x __k_ca_5)); pure (__k_t1_6, s2)); pure (Except.ok __k_arg_7))))))))))) | _ => (pure (Except.ok (r, s)))) : KayoBody kayo_elab_guardIn kayo_elab_guardOut String (Except String (KGrammarRhs × Elab))) Except.error
def kayo_elab_guard_body : kayo_elab_guardIn → KayoBody kayo_elab_guardIn kayo_elab_guardOut Empty kayo_elab_guardOut
  | .call_elab_guard env r s => do let v ← __kayo_body_elab_guard env r s; pure (.ret_elab_guard v)
def kayo_elab_guard_step (r : kayo_elab_guardIn → Outcome kayo_elab_guardOut) (s : kayo_elab_guardIn) := (kayo_elab_guard_body s).run r
theorem kayo_elab_guard_fuel_mono : FuelMono (runFuel kayo_elab_guard_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_guard_body)
def __kayo_fn_elab_guard_fuel (fuel : Nat) (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) : Outcome (Except String (KGrammarRhs × Elab)) := do
  match ← runFuel kayo_elab_guard_step fuel (.call_elab_guard env r s) with
  | .ret_elab_guard v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_guard := @__kayo_fn_elab_guard_fuel
def __kayo_fn_elab_guard (env : VerifyEnv) (r : KGrammarRhs) (s : Elab) : Outcome (Except String (KGrammarRhs × Elab)) := __kayo_fn_elab_guard_fuel defaultFuel env r s
end
@[expose] section
inductive kayo_elab_symsIn where
  | call_elab_syms (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab)
inductive kayo_elab_symsOut where
  | ret_elab_syms : (Except String ((List KGrammarSym) × (VerifyEnv × Elab))) → kayo_elab_symsOut
abbrev __kayo_req_elab_syms {ε : Type} (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) : KayoBody kayo_elab_symsIn kayo_elab_symsOut ε (Except String ((List KGrammarSym) × (VerifyEnv × Elab))) :=
  KayoBody.bind (KayoBody.request (.call_elab_syms env sigs cur ss s)) fun
    | .ret_elab_syms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_syms (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) : KayoBody kayo_elab_symsIn kayo_elab_symsOut Empty (Except String ((List KGrammarSym) × (VerifyEnv × Elab))) :=
  KayoBody.finish ((match ss with | [] => (pure (Except.ok (([] : List KGrammarSym), (env, s)))) | (x :: rest) => (do let __k_lv_25 ← (match x with | (KGrammarSym.TypedCall v nt es) => (do let __k_lv_8 ← (let __k_scrut_0 := (KayoMap.get (sigs).params nt); (match __k_scrut_0 with | (Option.some ps) => (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_elab_args env es ps s)); KayoBody.err __k_tr_1) | Option.none => (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_elab_each env es ([] : List (Option KType)) s)); KayoBody.err __k_tr_2); (let __k_p1_4 := (__k_lv_3).1; let __k_p2_5 := (__k_lv_3).2; (let zs := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let s3 := __k_p2_7; (pure (zs, s3))))))))); (let __k_p1_9 := (__k_lv_8).1; let __k_p2_10 := (__k_lv_8).2; (let xs := __k_p1_9; (let s2 := __k_p2_10; (pure ((KGrammarSym.TypedCall v nt xs), s2)))))) | (KGrammarSym.ByteRead v b op (KOptCallArgs.Some es)) => (do let __k_lv_18 ← (do let __k_fl_11 ← (pure es); let __k_fi_12 ← (pure (([] : List KType), s)); __k_fl_11.foldlM (fun __fold_acc __fold_elem => (let acc := __fold_acc; (do let __k_lv_14 ← (pure __fold_elem); (do let __k_lv_15 ← (KayoLift.kLift (__kayo_checked_fresh VarKind.Integer (acc).snd)); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let t := __k_p1_16; (let s3 := __k_p2_17; (pure ((KayoConcat.kConcat (acc).fst [t]), s3))))))))) __k_fi_12); (let __k_p1_23 := (__k_lv_18).1; let __k_p2_24 := (__k_lv_18).2; (let ps := __k_p1_23; (let s2 := __k_p2_24; (do let __k_lv_20 ← (do let __k_tr_19 ← (KayoBody.lift (__kayo_fn_elab_args env es ps s2)); KayoBody.err __k_tr_19); (let __k_p1_21 := (__k_lv_20).1; let __k_p2_22 := (__k_lv_20).2; (let xs := __k_p1_21; (let s4 := __k_p2_22; (pure ((KGrammarSym.ByteRead v b op (KOptCallArgs.Some xs)), s4)))))))))) | _ => (pure (x, s))); (let __k_p1_36 := (__k_lv_25).1; let __k_p2_37 := (__k_lv_25).2; (let y := __k_p1_36; (let s1 := __k_p2_37; (do let __k_lv_29 ← (do let __k_sf_28 ← (do let __k_fl_26 ← (KayoLift.kLift (__kayo_fn_sym_binds env sigs cur x)); let __k_fi_27 ← (pure (env).vars); __k_fl_26.foldlM (fun acc b => (pure (KayoMap.insert acc (b).fst (b).snd))) __k_fi_27); pure ({ env with vars := __k_sf_28 } : VerifyEnv)); (let scope := __k_lv_29; (do let __k_lv_31 ← (do let __k_tr_30 ← ((__kayo_req_elab_syms scope sigs cur rest s1)); KayoBody.err __k_tr_30); (let __k_p1_32 := (__k_lv_31).1; let __k_p2_33 := (__k_lv_31).2; (let ys := __k_p1_32; (let __k_p1_34 := (__k_p2_33).1; let __k_p2_35 := (__k_p2_33).2; (let inner := __k_p1_34; (let s5 := __k_p2_35; (pure (Except.ok ((KayoConcat.kConcat [y] ys), (inner, s5))))))))))))))))) : KayoBody kayo_elab_symsIn kayo_elab_symsOut String (Except String ((List KGrammarSym) × (VerifyEnv × Elab)))) Except.error
def kayo_elab_syms_body : kayo_elab_symsIn → KayoBody kayo_elab_symsIn kayo_elab_symsOut Empty kayo_elab_symsOut
  | .call_elab_syms env sigs cur ss s => do let v ← __kayo_body_elab_syms env sigs cur ss s; pure (.ret_elab_syms v)
def kayo_elab_syms_step (r : kayo_elab_symsIn → Outcome kayo_elab_symsOut) (s : kayo_elab_symsIn) := (kayo_elab_syms_body s).run r
theorem kayo_elab_syms_fuel_mono : FuelMono (runFuel kayo_elab_syms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_syms_body)
def __kayo_fn_elab_syms_fuel (fuel : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) : Outcome (Except String ((List KGrammarSym) × (VerifyEnv × Elab))) := do
  match ← runFuel kayo_elab_syms_step fuel (.call_elab_syms env sigs cur ss s) with
  | .ret_elab_syms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_syms := @__kayo_fn_elab_syms_fuel
def __kayo_fn_elab_syms (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (s : Elab) : Outcome (Except String ((List KGrammarSym) × (VerifyEnv × Elab))) := __kayo_fn_elab_syms_fuel defaultFuel env sigs cur ss s
end
@[expose] section
inductive kayo_settle_rhsIn where
  | call_settle_rhs (r : KGrammarRhs) (s : Elab)
inductive kayo_settle_rhsOut where
  | ret_settle_rhs : KGrammarRhs → kayo_settle_rhsOut
abbrev __kayo_req_settle_rhs {ε : Type} (r : KGrammarRhs) (s : Elab) : KayoBody kayo_settle_rhsIn kayo_settle_rhsOut ε KGrammarRhs :=
  KayoBody.bind (KayoBody.request (.call_settle_rhs r s)) fun
    | .ret_settle_rhs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_rhs (r : KGrammarRhs) (s : Elab) : KayoBody kayo_settle_rhsIn kayo_settle_rhsOut Empty KGrammarRhs :=
  (match r with | (KGrammarRhs.Guarded inner ss) => (do let __k_ca_0 ← ((__kayo_req_settle_rhs inner s)); let __k_ca_5 ← (do let __k_fl_1 ← (pure ss); let __k_fi_2 ← (pure ([] : List KStmt)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let st := __fold_el_1; (do let __k_e_4 ← (KayoBody.lift (__kayo_fn_settle_stmt st s)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_2); pure (KGrammarRhs.Guarded __k_ca_0 __k_ca_5)) | _ => (pure r))
def kayo_settle_rhs_body : kayo_settle_rhsIn → KayoBody kayo_settle_rhsIn kayo_settle_rhsOut Empty kayo_settle_rhsOut
  | .call_settle_rhs r s => do let v ← __kayo_body_settle_rhs r s; pure (.ret_settle_rhs v)
def kayo_settle_rhs_step (r : kayo_settle_rhsIn → Outcome kayo_settle_rhsOut) (s : kayo_settle_rhsIn) := (kayo_settle_rhs_body s).run r
theorem kayo_settle_rhs_fuel_mono : FuelMono (runFuel kayo_settle_rhs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_rhs_body)
def __kayo_fn_settle_rhs_fuel (fuel : Nat) (r : KGrammarRhs) (s : Elab) : Outcome KGrammarRhs := do
  match ← runFuel kayo_settle_rhs_step fuel (.call_settle_rhs r s) with
  | .ret_settle_rhs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_rhs := @__kayo_fn_settle_rhs_fuel
def __kayo_fn_settle_rhs (r : KGrammarRhs) (s : Elab) : Outcome KGrammarRhs := __kayo_fn_settle_rhs_fuel defaultFuel r s
end
@[expose] section
inductive kayo_settle_symsIn where
  | call_settle_syms (ss : (List KGrammarSym)) (s : Elab)
inductive kayo_settle_symsOut where
  | ret_settle_syms : (List KGrammarSym) → kayo_settle_symsOut
abbrev __kayo_req_settle_syms {ε : Type} (ss : (List KGrammarSym)) (s : Elab) : KayoBody kayo_settle_symsIn kayo_settle_symsOut ε (List KGrammarSym) :=
  KayoBody.bind (KayoBody.request (.call_settle_syms ss s)) fun
    | .ret_settle_syms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_syms (ss : (List KGrammarSym)) (s : Elab) : KayoBody kayo_settle_symsIn kayo_settle_symsOut Empty (List KGrammarSym) :=
  (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KGrammarSym)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← (match x with | (KGrammarSym.TypedCall v nt es) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_settle_all es s)); pure (KGrammarSym.TypedCall v nt __k_ca_3)) | (KGrammarSym.ByteRead v b op (KOptCallArgs.Some es)) => (do let __k_ca_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_settle_all es s)); pure (KOptCallArgs.Some __k_ca_4)); pure (KGrammarSym.ByteRead v b op __k_ca_5)) | _ => (pure x)); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_1)
def kayo_settle_syms_body : kayo_settle_symsIn → KayoBody kayo_settle_symsIn kayo_settle_symsOut Empty kayo_settle_symsOut
  | .call_settle_syms ss s => do let v ← __kayo_body_settle_syms ss s; pure (.ret_settle_syms v)
def kayo_settle_syms_step (r : kayo_settle_symsIn → Outcome kayo_settle_symsOut) (s : kayo_settle_symsIn) := (kayo_settle_syms_body s).run r
theorem kayo_settle_syms_fuel_mono : FuelMono (runFuel kayo_settle_syms_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_syms_body)
def __kayo_fn_settle_syms_fuel (fuel : Nat) (ss : (List KGrammarSym)) (s : Elab) : Outcome (List KGrammarSym) := do
  match ← runFuel kayo_settle_syms_step fuel (.call_settle_syms ss s) with
  | .ret_settle_syms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_syms := @__kayo_fn_settle_syms_fuel
def __kayo_fn_settle_syms (ss : (List KGrammarSym)) (s : Elab) : Outcome (List KGrammarSym) := __kayo_fn_settle_syms_fuel defaultFuel ss s
end
def __kayo_fn_elab_production (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ss : (List KGrammarSym)) (r : KGrammarRhs) : Outcome (Except String ((List KGrammarSym) × KGrammarRhs)) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_elab_syms env sigs cur ss (__kayo_fn_new_elab env))); KayoBody.err __k_tr_0); (let __k_p1_12 := (__k_lv_1).1; let __k_p2_13 := (__k_lv_1).2; (let xs := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let scope := __k_p1_14; (let s1 := __k_p2_15; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_elab_guard scope r s1)); KayoBody.err __k_tr_2); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let x := __k_p1_10; (let s2 := __k_p2_11; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_finished env s2)); KayoBody.err __k_tr_4); (let s3 := __k_lv_5; (do let __k_if_6 ← (KayoLift.kLift (__kayo_fn_production_fits scope r)); if __k_if_6 then (do let __k_arg_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_settle_syms xs s3)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_settle_rhs x s3)); pure (__k_t1_7, __k_t2_8)); pure (Except.ok __k_arg_9)) else (pure (__kayo_fn_mismatch ))))))))))))))) : KayoBody Unit Unit String (Except String ((List KGrammarSym) × KGrammarRhs))) Except.error : KayoBody Unit Unit Empty (Except String ((List KGrammarSym) × KGrammarRhs))).run (fun _ => .timeout)
def __kayo_fn_tail_with (tail : KGrammarIdentTail) (lead : KGrammarSym) (ss : (List KGrammarSym)) (r : KGrammarRhs) : KayoRes KGrammarIdentTail :=
  (match tail with | (KGrammarIdentTail.NonTermBlock _ _) | (KGrammarIdentTail.NonTermBlockSelf _) | (KGrammarIdentTail.ParamNonTermBlock _ _ _) => (pure tail) | (KGrammarIdentTail.TokCapRule v _ _) => (pure (KGrammarIdentTail.TokCapRule v ss r)) | (KGrammarIdentTail.TokVariantRule tag vs _ _) => (pure (KGrammarIdentTail.TokVariantRule tag vs ss r)) | (KGrammarIdentTail.TypedOneRule nt _ _) => (pure (KGrammarIdentTail.TypedOneRule nt ss r)) | (KGrammarIdentTail.TypedOptRule nt _ _) => (pure (KGrammarIdentTail.TypedOptRule nt ss r)) | (KGrammarIdentTail.TypedMany0Rule nt _ _) => (pure (KGrammarIdentTail.TypedMany0Rule nt ss r)) | (KGrammarIdentTail.TypedMany1Rule nt _ _) => (pure (KGrammarIdentTail.TypedMany1Rule nt ss r)) | (KGrammarIdentTail.TypedSep0Rule nt sep _ _) => (pure (KGrammarIdentTail.TypedSep0Rule nt sep ss r)) | (KGrammarIdentTail.TypedSep1Rule nt sep _ _) => (pure (KGrammarIdentTail.TypedSep1Rule nt sep ss r)) | (KGrammarIdentTail.TypedSep0TrailingRule nt sep _ _) => (pure (KGrammarIdentTail.TypedSep0TrailingRule nt sep ss r)) | (KGrammarIdentTail.TypedSep1TrailingRule nt sep _ _) => (pure (KGrammarIdentTail.TypedSep1TrailingRule nt sep ss r)) | (KGrammarIdentTail.TypedCallRule nt es _ _) => (match lead with | (KGrammarSym.TypedCall _ _ xs) => (pure (KGrammarIdentTail.TypedCallRule nt xs ss r)) | _ => (pure (KGrammarIdentTail.TypedCallRule nt es ss r))) | (KGrammarIdentTail.ByteReadRule b op es _ _) => (match lead with | (KGrammarSym.ByteRead _ _ _ xs) => (pure (KGrammarIdentTail.ByteReadRule b op xs ss r)) | _ => (pure (KGrammarIdentTail.ByteReadRule b op es ss r))) | (KGrammarIdentTail.NonTermRule _ _) => (pure (KGrammarIdentTail.NonTermRule ss r)))
@[expose] section
inductive kayo_elab_grammarIn where
  | call_elab_grammar (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl))
  | call_elab_grammar_item (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl)
inductive kayo_elab_grammarOut where
  | ret_elab_grammar : (Except String (List KGrammarItemDecl)) → kayo_elab_grammarOut
  | ret_elab_grammar_item : (Except String KGrammarItemDecl) → kayo_elab_grammarOut
abbrev __kayo_req_elab_grammar {ε : Type} (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut ε (Except String (List KGrammarItemDecl)) :=
  KayoBody.bind (KayoBody.request (.call_elab_grammar env sigs cur ds)) fun
    | .ret_elab_grammar v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_grammar_item {ε : Type} (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut ε (Except String KGrammarItemDecl) :=
  KayoBody.bind (KayoBody.request (.call_elab_grammar_item env sigs cur d)) fun
    | .ret_elab_grammar_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_grammar (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut Empty (Except String (List KGrammarItemDecl)) :=
  KayoBody.finish ((do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure (Except.ok ([] : List KGrammarItemDecl))); __k_fl_0.foldlM (fun acc d => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure acc); KayoBody.err __k_tr_2); (let out := __k_lv_3; (do let __k_arg_7 ← (do let __k_b_6 ← (do let __k_el_5 ← (do let __k_tr_4 ← ((__kayo_req_elab_grammar_item env sigs cur d)); KayoBody.err __k_tr_4); pure [__k_el_5]); pure (KayoConcat.kConcat out __k_b_6)); pure (Except.ok __k_arg_7))))) __k_fi_1) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut String (Except String (List KGrammarItemDecl))) Except.error
def __kayo_body_elab_grammar_item (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut Empty (Except String KGrammarItemDecl) :=
  KayoBody.finish ((match d with | (KGrammarItemDecl.RuleEmpty r) => (do let __k_arg_3 ← (do let __k_ca_2 ← (do let __k_fb_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_elab_production env sigs cur ([] : List KGrammarSym) r)); KayoBody.err __k_tr_0); pure (__k_fb_1).snd); pure (KGrammarItemDecl.RuleEmpty __k_ca_2)); pure (Except.ok __k_arg_3)) | (KGrammarItemDecl.RuleLead x ss r) => (do let __k_scrut_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab_production env sigs cur (KayoConcat.kConcat [x] ss) r)); KayoBody.err __k_tr_4); (match __k_scrut_5 with | ((y :: ys), q) => (pure (Except.ok (KGrammarItemDecl.RuleLead y ys q))) | _ => (pure (__kayo_fn_mismatch )))) | (KGrammarItemDecl.IdentRule id tail) => (match tail with | (KGrammarIdentTail.NonTermBlock ast es) => (do let __k_arg_9 ← (do let __k_ca_8 ← (do let __k_ca_7 ← (do let __k_tr_6 ← ((__kayo_req_elab_grammar env sigs (__kayo_fn_grammar_type ast) es)); KayoBody.err __k_tr_6); pure (KGrammarIdentTail.NonTermBlock ast __k_ca_7)); pure (KGrammarItemDecl.IdentRule id __k_ca_8)); pure (Except.ok __k_arg_9)) | (KGrammarIdentTail.NonTermBlockSelf es) => (do let __k_arg_13 ← (do let __k_ca_12 ← (do let __k_ca_11 ← (do let __k_tr_10 ← ((__kayo_req_elab_grammar env sigs (__kayo_fn_grammar_type id) es)); KayoBody.err __k_tr_10); pure (KGrammarIdentTail.NonTermBlockSelf __k_ca_11)); pure (KGrammarItemDecl.IdentRule id __k_ca_12)); pure (Except.ok __k_arg_13)) | (KGrammarIdentTail.ParamNonTermBlock ps ast es) => (do let __k_arg_17 ← (do let __k_ca_16 ← (do let __k_ca_15 ← (do let __k_tr_14 ← ((__kayo_req_elab_grammar (__kayo_fn_bind_vars env (__kayo_fn_param_binds ps)) sigs (__kayo_fn_grammar_type ast) es)); KayoBody.err __k_tr_14); pure (KGrammarIdentTail.ParamNonTermBlock ps ast __k_ca_15)); pure (KGrammarItemDecl.IdentRule id __k_ca_16)); pure (Except.ok __k_arg_17)) | _ => (do let __k_lv_20 ← (do let __k_tr_18 ← (do let __k_arg_19 ← (KayoLift.kLift (__kayo_fn_ident_rule id tail)); pure (__kayo_fn_needed_m9elaborate __k_arg_19)); KayoBody.err __k_tr_18); (let __k_p1_25 := (__k_lv_20).1; let __k_p2_26 := (__k_lv_20).2; (let x := __k_p1_25; (let __k_p1_27 := (__k_p2_26).1; let __k_p2_28 := (__k_p2_26).2; (let ss := __k_p1_27; (let r := __k_p2_28; (do let __k_scrut_22 ← (do let __k_tr_21 ← (KayoBody.lift (__kayo_fn_elab_production env sigs cur (KayoConcat.kConcat [x] ss) r)); KayoBody.err __k_tr_21); (match __k_scrut_22 with | ((y :: ys), q) => (do let __k_arg_24 ← (do let __k_ca_23 ← (KayoLift.kLift (__kayo_fn_tail_with tail y ys q)); pure (KGrammarItemDecl.IdentRule id __k_ca_23)); pure (Except.ok __k_arg_24)) | _ => (pure (__kayo_fn_mismatch ))))))))))) | _ => (pure (Except.ok d))) : KayoBody kayo_elab_grammarIn kayo_elab_grammarOut String (Except String KGrammarItemDecl)) Except.error
def kayo_elab_grammar_body : kayo_elab_grammarIn → KayoBody kayo_elab_grammarIn kayo_elab_grammarOut Empty kayo_elab_grammarOut
  | .call_elab_grammar env sigs cur ds => do let v ← __kayo_body_elab_grammar env sigs cur ds; pure (.ret_elab_grammar v)
  | .call_elab_grammar_item env sigs cur d => do let v ← __kayo_body_elab_grammar_item env sigs cur d; pure (.ret_elab_grammar_item v)
def kayo_elab_grammar_step (r : kayo_elab_grammarIn → Outcome kayo_elab_grammarOut) (s : kayo_elab_grammarIn) := (kayo_elab_grammar_body s).run r
theorem kayo_elab_grammar_fuel_mono : FuelMono (runFuel kayo_elab_grammar_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_grammar_body)
theorem kayo_elab_grammar_step_eq (__r : kayo_elab_grammarIn → Outcome kayo_elab_grammarOut) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) :
    kayo_elab_grammar_step __r (.call_elab_grammar env sigs cur ds) =
      KayoProg.run (do let v ← __kayo_body_elab_grammar env sigs cur ds; pure (.ret_elab_grammar v)) __r := rfl
abbrev kayo_elab_grammar_itemIn := kayo_elab_grammarIn
abbrev kayo_elab_grammar_itemOut := kayo_elab_grammarOut
abbrev kayo_elab_grammar_item_step := kayo_elab_grammar_step
theorem kayo_elab_grammar_item_fuel_mono : FuelMono (runFuel kayo_elab_grammar_item_step) := kayo_elab_grammar_fuel_mono
theorem kayo_elab_grammar_item_step_eq (__r : kayo_elab_grammarIn → Outcome kayo_elab_grammarOut) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) :
    kayo_elab_grammar_item_step __r (.call_elab_grammar_item env sigs cur d) =
      KayoProg.run (do let v ← __kayo_body_elab_grammar_item env sigs cur d; pure (.ret_elab_grammar_item v)) __r := rfl
def __kayo_fn_elab_grammar_fuel (fuel : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) : Outcome (Except String (List KGrammarItemDecl)) := do
  match ← runFuel kayo_elab_grammar_step fuel (.call_elab_grammar env sigs cur ds) with
  | .ret_elab_grammar v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_grammar := @__kayo_fn_elab_grammar_fuel
def __kayo_fn_elab_grammar (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (ds : (List KGrammarItemDecl)) : Outcome (Except String (List KGrammarItemDecl)) := __kayo_fn_elab_grammar_fuel defaultFuel env sigs cur ds
def __kayo_fn_elab_grammar_item_fuel (fuel : Nat) (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) : Outcome (Except String KGrammarItemDecl) := do
  match ← runFuel kayo_elab_grammar_step fuel (.call_elab_grammar_item env sigs cur d) with
  | .ret_elab_grammar_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_grammar_item := @__kayo_fn_elab_grammar_item_fuel
def __kayo_fn_elab_grammar_item (env : VerifyEnv) (sigs : GrammarSigs) (cur : KType) (d : KGrammarItemDecl) : Outcome (Except String KGrammarItemDecl) := __kayo_fn_elab_grammar_item_fuel defaultFuel env sigs cur d
end
def __kayo_fn_elab_law (env : VerifyEnv) (l : KLawDecl) : Outcome (Except String KLawDecl) :=
  (KayoBody.finish ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_law_parts l)); (let __k_p1_29 := (__k_lv_0).1; let __k_p2_30 := (__k_lv_0).2; (let body := __k_p2_30; (do let __k_lv_15 ← (match body with | (KLawBody.Expr _) => (pure (env, (__kayo_fn_new_elab env))) | (KLawBody.ForallVals ps _) => (pure ((__kayo_fn_bind_vars env (__kayo_fn_param_binds ps)), (__kayo_fn_new_elab env))) | (KLawBody.ForallSlice es m _ _) | (KLawBody.ForallSliceInst es m _ _ _) => (let gps := (KayoMap.getOr (env).generics m ([] : List KGenericParam)); (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_own_type m gps)); (let whole := __k_lv_2; (do let __k_lv_9 ← (do let __k_arg_8 ← (do let __k_fl_3 ← (pure gps); let __k_fi_4 ← (pure ([] : List KGenericParam)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_if_7 ← (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_fn_param_least p)); pure (__k_cmp_6 != Option.none)); if __k_if_7 then (pure (__fold_acc_0 ++ [__fold_el_1])) else (pure __fold_acc_0)))) __k_fi_4); KayoLift.kLift (__kayo_fn_with_params env __k_arg_8)); (let inner := __k_lv_9; (do let __k_lv_12 ← (do let __k_tr_10 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_ty_generic "Trace" [whole])); KayoBody.lift (__kayo_fn_elem_patterns inner es (KType.MachineStep whole) __k_arg_11 (KayoMap.empty : KayoMap String KType) (__kayo_fn_new_elab inner))); KayoBody.err __k_tr_10); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let binds := __k_p1_13; (let s1 := __k_p2_14; (pure ((__kayo_fn_bind_vars inner binds), s1)))))))))))); (let __k_p1_27 := (__k_lv_15).1; let __k_p2_28 := (__k_lv_15).2; (let scope := __k_p1_27; (let s := __k_p2_28; (do let __k_lv_18 ← (do let __k_tr_16 ← (do let __k_arg_17 ← (KayoLift.kLift (__kayo_fn_law_pred body)); KayoBody.lift (__kayo_fn_elab scope __k_arg_17 (Option.some KType.Bool) s)); KayoBody.err __k_tr_16); (let __k_p1_23 := (__k_lv_18).1; let __k_p2_24 := (__k_lv_18).2; (let x := __k_p1_23; (let __k_p1_25 := (__k_p2_24).1; let __k_p2_26 := (__k_p2_24).2; (let s2 := __k_p2_26; (do let __k_arg_22 ← (do let __k_arg_21 ← (do let __k_arg_20 ← (do let __k_tr_19 ← (KayoBody.lift (__kayo_fn_finished scope s2)); KayoBody.err __k_tr_19); KayoBody.lift (__kayo_fn_settle x __k_arg_20)); KayoLift.kLift (__kayo_fn_law_with l __k_arg_21)); pure (Except.ok __k_arg_22)))))))))))))) : KayoBody Unit Unit String (Except String KLawDecl)) Except.error : KayoBody Unit Unit Empty (Except String KLawDecl)).run (fun _ => .timeout)
def __kayo_fn_elab_laws (env : VerifyEnv) (ls : (List KLawDecl)) : Outcome (Except String (List KLawDecl)) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure ls); let __k_fi_1 ← (pure (Except.ok ([] : List KLawDecl))); __k_fl_0.foldlM (fun acc l => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure acc); KayoBody.err __k_tr_2); (let out := __k_lv_3; (do let __k_arg_7 ← (do let __k_b_6 ← (do let __k_el_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab_law env l)); KayoBody.err __k_tr_4); pure [__k_el_5]); pure (KayoConcat.kConcat out __k_b_6)); pure (Except.ok __k_arg_7))))) __k_fi_1) : KayoBody Unit Unit String (Except String (List KLawDecl))) Except.error : KayoBody Unit Unit Empty (Except String (List KLawDecl))).run (fun _ => .timeout)
@[expose] section
inductive kayo_elab_diffsIn where
  | call_elab_diffs (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab)
inductive kayo_elab_diffsOut where
  | ret_elab_diffs : (Except String ((List KTapeDiff) × Elab)) → kayo_elab_diffsOut
abbrev __kayo_req_elab_diffs {ε : Type} (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) : KayoBody kayo_elab_diffsIn kayo_elab_diffsOut ε (Except String ((List KTapeDiff) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_diffs env ds decls s)) fun
    | .ret_elab_diffs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_diffs (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) : KayoBody kayo_elab_diffsIn kayo_elab_diffsOut Empty (Except String ((List KTapeDiff) × Elab)) :=
  KayoBody.finish ((match ds with | [] => (pure (Except.ok (([] : List KTapeDiff), s))) | ((KTapeDiff.Write n p e) :: rest) => (do let __k_lv_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); KayoBody.lift (__kayo_fn_elab env e __k_arg_1 s)); KayoBody.err __k_tr_0); (let __k_p1_7 := (__k_lv_2).1; let __k_p2_8 := (__k_lv_2).2; (let x := __k_p1_7; (let __k_p1_9 := (__k_p2_8).1; let __k_p2_10 := (__k_p2_8).2; (let s1 := __k_p2_10; (do let __k_lv_4 ← (do let __k_tr_3 ← ((__kayo_req_elab_diffs env rest decls s1)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let xs := __k_p1_5; (let s2 := __k_p2_6; (pure (Except.ok ((KayoConcat.kConcat [(KTapeDiff.Write n p x)] xs), s2)))))))))))) | (d :: rest) => (do let __k_lv_12 ← (do let __k_tr_11 ← ((__kayo_req_elab_diffs env rest decls s)); KayoBody.err __k_tr_11); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let xs := __k_p1_13; (let s1 := __k_p2_14; (pure (Except.ok ((KayoConcat.kConcat [d] xs), s1)))))))) : KayoBody kayo_elab_diffsIn kayo_elab_diffsOut String (Except String ((List KTapeDiff) × Elab))) Except.error
def kayo_elab_diffs_body : kayo_elab_diffsIn → KayoBody kayo_elab_diffsIn kayo_elab_diffsOut Empty kayo_elab_diffsOut
  | .call_elab_diffs env ds decls s => do let v ← __kayo_body_elab_diffs env ds decls s; pure (.ret_elab_diffs v)
def kayo_elab_diffs_step (r : kayo_elab_diffsIn → Outcome kayo_elab_diffsOut) (s : kayo_elab_diffsIn) := (kayo_elab_diffs_body s).run r
theorem kayo_elab_diffs_fuel_mono : FuelMono (runFuel kayo_elab_diffs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_diffs_body)
def __kayo_fn_elab_diffs_fuel (fuel : Nat) (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) : Outcome (Except String ((List KTapeDiff) × Elab)) := do
  match ← runFuel kayo_elab_diffs_step fuel (.call_elab_diffs env ds decls s) with
  | .ret_elab_diffs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_diffs := @__kayo_fn_elab_diffs_fuel
def __kayo_fn_elab_diffs (env : VerifyEnv) (ds : (List KTapeDiff)) (decls : (List KFieldDecl)) (s : Elab) : Outcome (Except String ((List KTapeDiff) × Elab)) := __kayo_fn_elab_diffs_fuel defaultFuel env ds decls s
end
@[expose] section
inductive kayo_elab_entriesIn where
  | call_elab_entries (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab)
inductive kayo_elab_entriesOut where
  | ret_elab_entries : (Except String ((List KTapeOrInit) × Elab)) → kayo_elab_entriesOut
abbrev __kayo_req_elab_entries {ε : Type} (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) : KayoBody kayo_elab_entriesIn kayo_elab_entriesOut ε (Except String ((List KTapeOrInit) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_entries env init xs decls s)) fun
    | .ret_elab_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_entries (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) : KayoBody kayo_elab_entriesIn kayo_elab_entriesOut Empty (Except String ((List KTapeOrInit) × Elab)) :=
  KayoBody.finish ((match xs with | [] => (pure (Except.ok (([] : List KTapeOrInit), s))) | (x :: rest) => (do let __k_lv_24 ← (match x with | (KTapeOrInit.ReadOrInit n e) => (if init then (do let __k_lv_5 ← (do let __k_tr_0 ← (do let __k_arg_4 ← (do let __k_arg_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); pure (__kayo_fn_needed_m9elaborate __k_arg_2)); KayoBody.err __k_tr_1); pure (Option.some __k_arg_3)); KayoBody.lift (__kayo_fn_elab env e __k_arg_4 s)); KayoBody.err __k_tr_0); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let z := __k_p1_6; (let __k_p1_8 := (__k_p2_7).1; let __k_p2_9 := (__k_p2_7).2; (let s2 := __k_p2_9; (pure ((KTapeOrInit.ReadOrInit n z), s2))))))) else (pure (x, s))) | (KTapeOrInit.ReadWild _) => (pure (x, s)) | (KTapeOrInit.WriteExpr n p e) => (do let __k_lv_12 ← (do let __k_tr_10 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); KayoBody.lift (__kayo_fn_elab env e __k_arg_11 s)); KayoBody.err __k_tr_10); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let z := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let s2 := __k_p2_16; (pure ((KTapeOrInit.WriteExpr n p z), s2))))))) | (KTapeOrInit.WriteWild n e) => (do let __k_lv_19 ← (do let __k_tr_17 ← (do let __k_arg_18 ← (KayoLift.kLift (__kayo_fn_find_field decls n)); KayoBody.lift (__kayo_fn_elab env e __k_arg_18 s)); KayoBody.err __k_tr_17); (let __k_p1_20 := (__k_lv_19).1; let __k_p2_21 := (__k_lv_19).2; (let z := __k_p1_20; (let __k_p1_22 := (__k_p2_21).1; let __k_p2_23 := (__k_p2_21).2; (let s2 := __k_p2_23; (pure ((KTapeOrInit.WriteWild n z), s2)))))))); (let __k_p1_29 := (__k_lv_24).1; let __k_p2_30 := (__k_lv_24).2; (let y := __k_p1_29; (let s1 := __k_p2_30; (do let __k_lv_26 ← (do let __k_tr_25 ← ((__kayo_req_elab_entries env init rest decls s1)); KayoBody.err __k_tr_25); (let __k_p1_27 := (__k_lv_26).1; let __k_p2_28 := (__k_lv_26).2; (let ys := __k_p1_27; (let s3 := __k_p2_28; (pure (Except.ok ((KayoConcat.kConcat [y] ys), s3)))))))))))) : KayoBody kayo_elab_entriesIn kayo_elab_entriesOut String (Except String ((List KTapeOrInit) × Elab))) Except.error
def kayo_elab_entries_body : kayo_elab_entriesIn → KayoBody kayo_elab_entriesIn kayo_elab_entriesOut Empty kayo_elab_entriesOut
  | .call_elab_entries env init xs decls s => do let v ← __kayo_body_elab_entries env init xs decls s; pure (.ret_elab_entries v)
def kayo_elab_entries_step (r : kayo_elab_entriesIn → Outcome kayo_elab_entriesOut) (s : kayo_elab_entriesIn) := (kayo_elab_entries_body s).run r
theorem kayo_elab_entries_fuel_mono : FuelMono (runFuel kayo_elab_entries_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_entries_body)
def __kayo_fn_elab_entries_fuel (fuel : Nat) (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) : Outcome (Except String ((List KTapeOrInit) × Elab)) := do
  match ← runFuel kayo_elab_entries_step fuel (.call_elab_entries env init xs decls s) with
  | .ret_elab_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_entries := @__kayo_fn_elab_entries_fuel
def __kayo_fn_elab_entries (env : VerifyEnv) (init : Bool) (xs : (List KTapeOrInit)) (decls : (List KFieldDecl)) (s : Elab) : Outcome (Except String ((List KTapeOrInit) × Elab)) := __kayo_fn_elab_entries_fuel defaultFuel env init xs decls s
end
@[expose] section
inductive kayo_elab_stateIn where
  | call_elab_state (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab)
  | call_elab_state_arms (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab)
inductive kayo_elab_stateOut where
  | ret_elab_state : (Except String (KStateExpr × Elab)) → kayo_elab_stateOut
  | ret_elab_state_arms : (Except String ((List KStateMatchArm) × Elab)) → kayo_elab_stateOut
abbrev __kayo_req_elab_state {ε : Type} (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) : KayoBody kayo_elab_stateIn kayo_elab_stateOut ε (Except String (KStateExpr × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_state env m st s)) fun
    | .ret_elab_state v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_elab_state_arms {ε : Type} (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) : KayoBody kayo_elab_stateIn kayo_elab_stateOut ε (Except String ((List KStateMatchArm) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_state_arms env m arms rows x t s)) fun
    | .ret_elab_state_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_state (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) : KayoBody kayo_elab_stateIn kayo_elab_stateOut Empty (Except String (KStateExpr × Elab)) :=
  KayoBody.finish ((match st with | (KStateExpr.Unit _) => (pure (Except.ok (st, s))) | (KStateExpr.Tuple tag es) => (do let __k_scrut_2 ← (do let __k_tr_0 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_payload_at env m ((__kayo_fn_ty_head m)).fst tag)); pure (__kayo_fn_needed_m9elaborate __k_arg_1)); KayoBody.err __k_tr_0); (match __k_scrut_2 with | (Payload.Tuple ts) => (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_elab_args env es ts s)); KayoBody.err __k_tr_3); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let xs := __k_p1_5; (let s1 := __k_p2_6; (pure (Except.ok ((KStateExpr.Tuple tag xs), s1))))))) | _ => (pure (__kayo_fn_mismatch )))) | (KStateExpr.Struct tag fs) => (do let __k_scrut_9 ← (do let __k_tr_7 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_payload_at env m ((__kayo_fn_ty_head m)).fst tag)); pure (__kayo_fn_needed_m9elaborate __k_arg_8)); KayoBody.err __k_tr_7); (match __k_scrut_9 with | (Payload.Record ds) => (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_elab_inits env fs ds m false s)); KayoBody.err __k_tr_10); (let __k_p1_12 := (__k_lv_11).1; let __k_p2_13 := (__k_lv_11).2; (let gs := __k_p1_12; (let s1 := __k_p2_13; (pure (Except.ok ((KStateExpr.Struct tag gs), s1))))))) | _ => (pure (__kayo_fn_mismatch )))) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_lv_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_elab env c (Option.some KType.Bool) s)); KayoBody.err __k_tr_14); (let __k_p1_26 := (__k_lv_15).1; let __k_p2_27 := (__k_lv_15).2; (let d := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let s1 := __k_p2_29; (do let __k_lv_18 ← (do let __k_tr_16 ← (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_env_where env d true s1)); (__kayo_req_elab_state __k_arg_17 m a s1)); KayoBody.err __k_tr_16); (let __k_p1_24 := (__k_lv_18).1; let __k_p2_25 := (__k_lv_18).2; (let x := __k_p1_24; (let s2 := __k_p2_25; (do let __k_lv_21 ← (do let __k_tr_19 ← (do let __k_arg_20 ← (KayoBody.lift (__kayo_fn_env_where env d false s2)); (__kayo_req_elab_state __k_arg_20 m b s2)); KayoBody.err __k_tr_19); (let __k_p1_22 := (__k_lv_21).1; let __k_p2_23 := (__k_lv_21).2; (let y := __k_p1_22; (let s3 := __k_p2_23; (pure (Except.ok ((KStateExpr.If (KCondExpr.Wrap d) x y), s3)))))))))))))))) | (KStateExpr.Match (KCondExpr.Wrap a) arms) => (do let __k_lv_31 ← (do let __k_tr_30 ← (KayoBody.lift (__kayo_fn_elab env a Option.none s)); KayoBody.err __k_tr_30); (let __k_p1_36 := (__k_lv_31).1; let __k_p2_37 := (__k_lv_31).2; (let x := __k_p1_36; (let __k_p1_38 := (__k_p2_37).1; let __k_p2_39 := (__k_p2_37).2; (let t := __k_p1_38; (let s1 := __k_p2_39; (do let __k_lv_33 ← (do let __k_tr_32 ← ((__kayo_req_elab_state_arms env m arms ([] : List (KPat × Bool)) (__kayo_fn_subject_name a) t s1)); KayoBody.err __k_tr_32); (let __k_p1_34 := (__k_lv_33).1; let __k_p2_35 := (__k_lv_33).2; (let bs := __k_p1_34; (let s2 := __k_p2_35; (pure (Except.ok ((KStateExpr.Match (KCondExpr.Wrap x) bs), s2)))))))))))))) : KayoBody kayo_elab_stateIn kayo_elab_stateOut String (Except String (KStateExpr × Elab))) Except.error
def __kayo_body_elab_state_arms (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) : KayoBody kayo_elab_stateIn kayo_elab_stateOut Empty (Except String ((List KStateMatchArm) × Elab)) :=
  KayoBody.finish ((match arms with | [] => (pure (Except.ok (([] : List KStateMatchArm), (__kayo_fn_with_due (Due.Covered rows) s)))) | ((KStateMatchArm.Arm p st) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_arm_scope_m9elaborate env x p t s)); KayoBody.err __k_tr_0); (let __k_p1_12 := (__k_lv_1).1; let __k_p2_13 := (__k_lv_1).2; (let scope := __k_p1_12; (let s1 := __k_p2_13; (do let __k_lv_3 ← (do let __k_tr_2 ← ((__kayo_req_elab_state scope m st s1)); KayoBody.err __k_tr_2); (let __k_p1_10 := (__k_lv_3).1; let __k_p2_11 := (__k_lv_3).2; (let y := __k_p1_10; (let s2 := __k_p2_11; (do let __k_lv_7 ← (do let __k_tr_4 ← (do let __k_arg_6 ← (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_resolve t s2)); KayoLift.kLift (__kayo_fn_after_arm env p false __k_arg_5)); (__kayo_req_elab_state_arms env m rest (__kayo_fn_with_row rows p false s1) x __k_arg_6 s2)); KayoBody.err __k_tr_4); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let ys := __k_p1_8; (let s3 := __k_p2_9; (pure (Except.ok ((KayoConcat.kConcat [(KStateMatchArm.Arm p y)] ys), s3)))))))))))))))) : KayoBody kayo_elab_stateIn kayo_elab_stateOut String (Except String ((List KStateMatchArm) × Elab))) Except.error
def kayo_elab_state_body : kayo_elab_stateIn → KayoBody kayo_elab_stateIn kayo_elab_stateOut Empty kayo_elab_stateOut
  | .call_elab_state env m st s => do let v ← __kayo_body_elab_state env m st s; pure (.ret_elab_state v)
  | .call_elab_state_arms env m arms rows x t s => do let v ← __kayo_body_elab_state_arms env m arms rows x t s; pure (.ret_elab_state_arms v)
def kayo_elab_state_step (r : kayo_elab_stateIn → Outcome kayo_elab_stateOut) (s : kayo_elab_stateIn) := (kayo_elab_state_body s).run r
theorem kayo_elab_state_fuel_mono : FuelMono (runFuel kayo_elab_state_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_state_body)
theorem kayo_elab_state_step_eq (__r : kayo_elab_stateIn → Outcome kayo_elab_stateOut) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) :
    kayo_elab_state_step __r (.call_elab_state env m st s) =
      KayoProg.run (do let v ← __kayo_body_elab_state env m st s; pure (.ret_elab_state v)) __r := rfl
abbrev kayo_elab_state_armsIn := kayo_elab_stateIn
abbrev kayo_elab_state_armsOut := kayo_elab_stateOut
abbrev kayo_elab_state_arms_step := kayo_elab_state_step
theorem kayo_elab_state_arms_fuel_mono : FuelMono (runFuel kayo_elab_state_arms_step) := kayo_elab_state_fuel_mono
theorem kayo_elab_state_arms_step_eq (__r : kayo_elab_stateIn → Outcome kayo_elab_stateOut) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) :
    kayo_elab_state_arms_step __r (.call_elab_state_arms env m arms rows x t s) =
      KayoProg.run (do let v ← __kayo_body_elab_state_arms env m arms rows x t s; pure (.ret_elab_state_arms v)) __r := rfl
def __kayo_fn_elab_state_fuel (fuel : Nat) (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) : Outcome (Except String (KStateExpr × Elab)) := do
  match ← runFuel kayo_elab_state_step fuel (.call_elab_state env m st s) with
  | .ret_elab_state v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_state := @__kayo_fn_elab_state_fuel
def __kayo_fn_elab_state (env : VerifyEnv) (m : KType) (st : KStateExpr) (s : Elab) : Outcome (Except String (KStateExpr × Elab)) := __kayo_fn_elab_state_fuel defaultFuel env m st s
def __kayo_fn_elab_state_arms_fuel (fuel : Nat) (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) : Outcome (Except String ((List KStateMatchArm) × Elab)) := do
  match ← runFuel kayo_elab_state_step fuel (.call_elab_state_arms env m arms rows x t s) with
  | .ret_elab_state_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_state_arms := @__kayo_fn_elab_state_arms_fuel
def __kayo_fn_elab_state_arms (env : VerifyEnv) (m : KType) (arms : (List KStateMatchArm)) (rows : (List (KPat × Bool))) (x : (Option String)) (t : KType) (s : Elab) : Outcome (Except String ((List KStateMatchArm) × Elab)) := __kayo_fn_elab_state_arms_fuel defaultFuel env m arms rows x t s
end
def __kayo_fn_state_fields (env : VerifyEnv) (m : KType) (tag : String) : KayoRes (List KFieldDecl) :=
  (do let __k_scrut_0 ← (KayoLift.kLift (__kayo_fn_payload_at env m ((__kayo_fn_ty_head m)).fst tag)); (match __k_scrut_0 with | (Option.some (Payload.Record ds)) => (pure ds) | _ => (pure ([] : List KFieldDecl))))
def __kayo_fn_elab_body (env : VerifyEnv) (m : KType) (decls : (List KFieldDecl)) (b : KRuleBody) (s : Elab) : Outcome (Except String (KRuleBody × Elab)) :=
  (KayoBody.finish ((match b with | (KRuleBody.Plain ds) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_elab_diffs env ds decls s)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let xs := __k_p1_2; (let s1 := __k_p2_3; (pure (Except.ok ((KRuleBody.Plain xs), s1))))))) | (KRuleBody.TransTuple p n es ds) => (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab_diffs env ds decls s)); KayoBody.err __k_tr_4); (let __k_p1_8 := (__k_lv_5).1; let __k_p2_9 := (__k_lv_5).2; (let xs := __k_p1_8; (let s1 := __k_p2_9; (do let __k_scrut_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_elab_state env m (KStateExpr.Tuple n es) s1)); KayoBody.err __k_tr_6); (match __k_scrut_7 with | ((KStateExpr.Tuple _ ys), s2) => (pure (Except.ok ((KRuleBody.TransTuple p n ys xs), s2))) | _ => (pure (__kayo_fn_mismatch )))))))) | (KRuleBody.TransIf p c x y ds) => (do let __k_lv_11 ← (do let __k_tr_10 ← (KayoBody.lift (__kayo_fn_elab_diffs env ds decls s)); KayoBody.err __k_tr_10); (let __k_p1_14 := (__k_lv_11).1; let __k_p2_15 := (__k_lv_11).2; (let xs := __k_p1_14; (let s1 := __k_p2_15; (do let __k_scrut_13 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_elab_state env m (KStateExpr.If c x y) s1)); KayoBody.err __k_tr_12); (match __k_scrut_13 with | ((KStateExpr.If d v w), s2) => (pure (Except.ok ((KRuleBody.TransIf p d v w xs), s2))) | _ => (pure (__kayo_fn_mismatch )))))))) | (KRuleBody.TransMatch p c arms ds) => (do let __k_lv_17 ← (do let __k_tr_16 ← (KayoBody.lift (__kayo_fn_elab_diffs env ds decls s)); KayoBody.err __k_tr_16); (let __k_p1_20 := (__k_lv_17).1; let __k_p2_21 := (__k_lv_17).2; (let xs := __k_p1_20; (let s1 := __k_p2_21; (do let __k_scrut_19 ← (do let __k_tr_18 ← (KayoBody.lift (__kayo_fn_elab_state env m (KStateExpr.Match c arms) s1)); KayoBody.err __k_tr_18); (match __k_scrut_19 with | ((KStateExpr.Match d others), s2) => (pure (Except.ok ((KRuleBody.TransMatch p d others xs), s2))) | _ => (pure (__kayo_fn_mismatch )))))))) | (KRuleBody.TransBrace p n xs (KRuleSecondBrace.None )) => (do let __k_lv_23 ← (do let __k_tr_22 ← (KayoBody.lift (__kayo_fn_elab_entries env false xs decls s)); KayoBody.err __k_tr_22); (let __k_p1_24 := (__k_lv_23).1; let __k_p2_25 := (__k_lv_23).2; (let ys := __k_p1_24; (let s1 := __k_p2_25; (pure (Except.ok ((KRuleBody.TransBrace p n ys KRuleSecondBrace.None), s1))))))) | (KRuleBody.TransBrace p n xs (KRuleSecondBrace.Diffs ds)) => (do let __k_lv_27 ← (do let __k_tr_26 ← (KayoBody.lift (__kayo_fn_elab_diffs env ds decls s)); KayoBody.err __k_tr_26); (let __k_p1_35 := (__k_lv_27).1; let __k_p2_36 := (__k_lv_27).2; (let es := __k_p1_35; (let s1 := __k_p2_36; (do let __k_lv_28 ← (KayoLift.kLift (__kayo_fn_state_fields env m n)); (let fields := __k_lv_28; (do let __k_lv_30 ← (do let __k_tr_29 ← (KayoBody.lift (__kayo_fn_elab_entries env true xs fields s1)); KayoBody.err __k_tr_29); (let __k_p1_33 := (__k_lv_30).1; let __k_p2_34 := (__k_lv_30).2; (let ys := __k_p1_33; (let s2 := __k_p2_34; (do let __k_lv_32 ← (do let __k_tr_31 ← (if ((UInt64.ofNat (xs).length) == (UInt64.ofNat (fields).length)) then (pure (Except.ok ())) else (pure (__kayo_fn_mismatch ))); KayoBody.err __k_tr_31); (pure (Except.ok ((KRuleBody.TransBrace p n ys (KRuleSecondBrace.Diffs es)), s2))))))))))))))) : KayoBody Unit Unit String (Except String (KRuleBody × Elab))) Except.error : KayoBody Unit Unit Empty (Except String (KRuleBody × Elab))).run (fun _ => .timeout)
@[expose] section
inductive kayo_settle_diffsIn where
  | call_settle_diffs (ds : (List KTapeDiff)) (s : Elab)
inductive kayo_settle_diffsOut where
  | ret_settle_diffs : (List KTapeDiff) → kayo_settle_diffsOut
abbrev __kayo_req_settle_diffs {ε : Type} (ds : (List KTapeDiff)) (s : Elab) : KayoBody kayo_settle_diffsIn kayo_settle_diffsOut ε (List KTapeDiff) :=
  KayoBody.bind (KayoBody.request (.call_settle_diffs ds s)) fun
    | .ret_settle_diffs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_diffs (ds : (List KTapeDiff)) (s : Elab) : KayoBody kayo_settle_diffsIn kayo_settle_diffsOut Empty (List KTapeDiff) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure ([] : List KTapeDiff)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_e_4 ← (match d with | (KTapeDiff.Read _ _) => (pure d) | (KTapeDiff.Write n p e) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_settle e s)); pure (KTapeDiff.Write n p __k_ca_3))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
def kayo_settle_diffs_body : kayo_settle_diffsIn → KayoBody kayo_settle_diffsIn kayo_settle_diffsOut Empty kayo_settle_diffsOut
  | .call_settle_diffs ds s => do let v ← __kayo_body_settle_diffs ds s; pure (.ret_settle_diffs v)
def kayo_settle_diffs_step (r : kayo_settle_diffsIn → Outcome kayo_settle_diffsOut) (s : kayo_settle_diffsIn) := (kayo_settle_diffs_body s).run r
theorem kayo_settle_diffs_fuel_mono : FuelMono (runFuel kayo_settle_diffs_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_diffs_body)
def __kayo_fn_settle_diffs_fuel (fuel : Nat) (ds : (List KTapeDiff)) (s : Elab) : Outcome (List KTapeDiff) := do
  match ← runFuel kayo_settle_diffs_step fuel (.call_settle_diffs ds s) with
  | .ret_settle_diffs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_diffs := @__kayo_fn_settle_diffs_fuel
def __kayo_fn_settle_diffs (ds : (List KTapeDiff)) (s : Elab) : Outcome (List KTapeDiff) := __kayo_fn_settle_diffs_fuel defaultFuel ds s
end
@[expose] section
inductive kayo_settle_entriesIn where
  | call_settle_entries (xs : (List KTapeOrInit)) (s : Elab)
inductive kayo_settle_entriesOut where
  | ret_settle_entries : (List KTapeOrInit) → kayo_settle_entriesOut
abbrev __kayo_req_settle_entries {ε : Type} (xs : (List KTapeOrInit)) (s : Elab) : KayoBody kayo_settle_entriesIn kayo_settle_entriesOut ε (List KTapeOrInit) :=
  KayoBody.bind (KayoBody.request (.call_settle_entries xs s)) fun
    | .ret_settle_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_entries (xs : (List KTapeOrInit)) (s : Elab) : KayoBody kayo_settle_entriesIn kayo_settle_entriesOut Empty (List KTapeOrInit) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KTapeOrInit)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_6 ← (match x with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_settle e s)); pure (KTapeOrInit.ReadOrInit n __k_ca_3)) | (KTapeOrInit.ReadWild _) => (pure x) | (KTapeOrInit.WriteExpr n p e) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_settle e s)); pure (KTapeOrInit.WriteExpr n p __k_ca_4)) | (KTapeOrInit.WriteWild n e) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_settle e s)); pure (KTapeOrInit.WriteWild n __k_ca_5))); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_1)
def kayo_settle_entries_body : kayo_settle_entriesIn → KayoBody kayo_settle_entriesIn kayo_settle_entriesOut Empty kayo_settle_entriesOut
  | .call_settle_entries xs s => do let v ← __kayo_body_settle_entries xs s; pure (.ret_settle_entries v)
def kayo_settle_entries_step (r : kayo_settle_entriesIn → Outcome kayo_settle_entriesOut) (s : kayo_settle_entriesIn) := (kayo_settle_entries_body s).run r
theorem kayo_settle_entries_fuel_mono : FuelMono (runFuel kayo_settle_entries_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_entries_body)
def __kayo_fn_settle_entries_fuel (fuel : Nat) (xs : (List KTapeOrInit)) (s : Elab) : Outcome (List KTapeOrInit) := do
  match ← runFuel kayo_settle_entries_step fuel (.call_settle_entries xs s) with
  | .ret_settle_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_entries := @__kayo_fn_settle_entries_fuel
def __kayo_fn_settle_entries (xs : (List KTapeOrInit)) (s : Elab) : Outcome (List KTapeOrInit) := __kayo_fn_settle_entries_fuel defaultFuel xs s
end
@[expose] section
inductive kayo_settle_stateIn where
  | call_settle_state (st : KStateExpr) (s : Elab)
inductive kayo_settle_stateOut where
  | ret_settle_state : KStateExpr → kayo_settle_stateOut
abbrev __kayo_req_settle_state {ε : Type} (st : KStateExpr) (s : Elab) : KayoBody kayo_settle_stateIn kayo_settle_stateOut ε KStateExpr :=
  KayoBody.bind (KayoBody.request (.call_settle_state st s)) fun
    | .ret_settle_state v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_state (st : KStateExpr) (s : Elab) : KayoBody kayo_settle_stateIn kayo_settle_stateOut Empty KStateExpr :=
  (match st with | (KStateExpr.Unit _) => (pure st) | (KStateExpr.Tuple tag es) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_settle_all es s)); pure (KStateExpr.Tuple tag __k_ca_0)) | (KStateExpr.Struct tag fs) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_settle_inits fs s)); pure (KStateExpr.Struct tag __k_ca_1)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_settle c s)); pure (KCondExpr.Wrap __k_ca_2)); let __k_ca_4 ← ((__kayo_req_settle_state a s)); let __k_ca_5 ← ((__kayo_req_settle_state b s)); pure (KStateExpr.If __k_ca_3 __k_ca_4 __k_ca_5)) | (KStateExpr.Match (KCondExpr.Wrap x) arms) => (do let __k_ca_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_settle x s)); pure (KCondExpr.Wrap __k_ca_6)); let __k_ca_13 ← (do let __k_fl_8 ← (pure arms); let __k_fi_9 ← (pure ([] : List KStateMatchArm)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let arm := __fold_el_1; (do let __k_e_12 ← (match arm with | (KStateMatchArm.Arm p t) => (do let __k_ca_11 ← ((__kayo_req_settle_state t s)); pure (KStateMatchArm.Arm p __k_ca_11))); pure (__fold_acc_0 ++ [__k_e_12])))) __k_fi_9); pure (KStateExpr.Match __k_ca_7 __k_ca_13)))
def kayo_settle_state_body : kayo_settle_stateIn → KayoBody kayo_settle_stateIn kayo_settle_stateOut Empty kayo_settle_stateOut
  | .call_settle_state st s => do let v ← __kayo_body_settle_state st s; pure (.ret_settle_state v)
def kayo_settle_state_step (r : kayo_settle_stateIn → Outcome kayo_settle_stateOut) (s : kayo_settle_stateIn) := (kayo_settle_state_body s).run r
theorem kayo_settle_state_fuel_mono : FuelMono (runFuel kayo_settle_state_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_state_body)
def __kayo_fn_settle_state_fuel (fuel : Nat) (st : KStateExpr) (s : Elab) : Outcome KStateExpr := do
  match ← runFuel kayo_settle_state_step fuel (.call_settle_state st s) with
  | .ret_settle_state v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_state := @__kayo_fn_settle_state_fuel
def __kayo_fn_settle_state (st : KStateExpr) (s : Elab) : Outcome KStateExpr := __kayo_fn_settle_state_fuel defaultFuel st s
end
@[expose] section
inductive kayo_settle_bodyIn where
  | call_settle_body (b : KRuleBody) (s : Elab)
inductive kayo_settle_bodyOut where
  | ret_settle_body : KRuleBody → kayo_settle_bodyOut
abbrev __kayo_req_settle_body {ε : Type} (b : KRuleBody) (s : Elab) : KayoBody kayo_settle_bodyIn kayo_settle_bodyOut ε KRuleBody :=
  KayoBody.bind (KayoBody.request (.call_settle_body b s)) fun
    | .ret_settle_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_settle_body (b : KRuleBody) (s : Elab) : KayoBody kayo_settle_bodyIn kayo_settle_bodyOut Empty KRuleBody :=
  (match b with | (KRuleBody.Plain ds) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_settle_diffs ds s)); pure (KRuleBody.Plain __k_ca_0)) | (KRuleBody.TransTuple p n es ds) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_settle_all es s)); let __k_ca_2 ← (KayoBody.lift (__kayo_fn_settle_diffs ds s)); pure (KRuleBody.TransTuple p n __k_ca_1 __k_ca_2)) | (KRuleBody.TransIf p (KCondExpr.Wrap c) x y ds) => (do let __k_ca_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_settle c s)); pure (KCondExpr.Wrap __k_ca_3)); let __k_ca_5 ← (KayoBody.lift (__kayo_fn_settle_state x s)); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_settle_state y s)); let __k_ca_7 ← (KayoBody.lift (__kayo_fn_settle_diffs ds s)); pure (KRuleBody.TransIf p __k_ca_4 __k_ca_5 __k_ca_6 __k_ca_7)) | (KRuleBody.TransMatch p c arms ds) => (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_settle_state (KStateExpr.Match c arms) s)); (match __k_scrut_8 with | (KStateExpr.Match d others) => (do let __k_ca_9 ← (KayoBody.lift (__kayo_fn_settle_diffs ds s)); pure (KRuleBody.TransMatch p d others __k_ca_9)) | _ => (pure b))) | (KRuleBody.TransBrace p n xs (KRuleSecondBrace.None )) => (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_settle_entries xs s)); pure (KRuleBody.TransBrace p n __k_ca_10 KRuleSecondBrace.None)) | (KRuleBody.TransBrace p n xs (KRuleSecondBrace.Diffs ds)) => (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_settle_entries xs s)); let __k_ca_13 ← (do let __k_ca_12 ← (KayoBody.lift (__kayo_fn_settle_diffs ds s)); pure (KRuleSecondBrace.Diffs __k_ca_12)); pure (KRuleBody.TransBrace p n __k_ca_11 __k_ca_13)))
def kayo_settle_body_body : kayo_settle_bodyIn → KayoBody kayo_settle_bodyIn kayo_settle_bodyOut Empty kayo_settle_bodyOut
  | .call_settle_body b s => do let v ← __kayo_body_settle_body b s; pure (.ret_settle_body v)
def kayo_settle_body_step (r : kayo_settle_bodyIn → Outcome kayo_settle_bodyOut) (s : kayo_settle_bodyIn) := (kayo_settle_body_body s).run r
theorem kayo_settle_body_fuel_mono : FuelMono (runFuel kayo_settle_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_settle_body_body)
def __kayo_fn_settle_body_fuel (fuel : Nat) (b : KRuleBody) (s : Elab) : Outcome KRuleBody := do
  match ← runFuel kayo_settle_body_step fuel (.call_settle_body b s) with
  | .ret_settle_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_settle_body := @__kayo_fn_settle_body_fuel
def __kayo_fn_settle_body (b : KRuleBody) (s : Elab) : Outcome KRuleBody := __kayo_fn_settle_body_fuel defaultFuel b s
end
def __kayo_fn_elab_rule (env : VerifyEnv) (m : KType) (rd : KRuleDecl) : Outcome (Except String KRuleDecl) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure rd); (match __k_lv_0 with | KRuleDecl.Rule __k_cv_49 __k_cv_50 __k_cv_51 __k_cv_52 __k_cv_53 => (let n := __k_cv_49; (let ps := __k_cv_50; (let rt := __k_cv_51; (let body := __k_cv_52; (let wh := __k_cv_53; (let decls := (KayoMap.getOr (env).machines ((__kayo_fn_ty_head m)).fst ([] : List KFieldDecl)); (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_rule_source rd)); pure (__kayo_fn_entry_tapes env m __k_arg_2)); (let owned := __k_lv_3; (do let __k_lv_6 ← (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_4 with | (Option.some (p, _)) => (do let __k_tr_5 ← (KayoBody.lift (__kayo_fn_state_scope_m9elaborate env p m (__kayo_fn_new_elab env))); KayoBody.err __k_tr_5) | Option.none => (pure ((KayoMap.empty : KayoMap String KType), (__kayo_fn_new_elab env))))); (let «from» := __k_lv_6; (do let __k_lv_24 ← (do let __k_tr_7 ← (do let __k_fl_8 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); let __k_fi_9 ← (pure (Except.ok «from»)); __k_fl_8.foldlM (fun acc d => (do let __k_lv_11 ← (do let __k_tr_10 ← (pure acc); KayoBody.err __k_tr_10); (let __k_p1_22 := (__k_lv_11).1; let __k_p2_23 := (__k_lv_11).2; (let binds := __k_p1_22; (let s := __k_p2_23; (do let __k_lv_12 ← (match d with | (KTapeDiff.Read t p) | (KTapeDiff.Write t p _) => (pure (t, p))); (let __k_p1_20 := (__k_lv_12).1; let __k_p2_21 := (__k_lv_12).2; (let tape := __k_p1_20; (let p := __k_p2_21; (do let __k_lv_17 ← (do let __k_tr_13 ← (do let __k_arg_16 ← (do let __k_arg_15 ← (do let __k_tr_14 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get owned tape))); KayoBody.err __k_tr_14); KayoLift.kLift (__kayo_fn_matched_type env p __k_arg_15)); KayoBody.lift (__kayo_fn_pattern env p __k_arg_16 (KayoMap.empty : KayoMap String KType) s)); KayoBody.err __k_tr_13); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let own := __k_p1_18; (let s2 := __k_p2_19; (KayoBody.lift (__kayo_fn_join_binds_m9elaborate own binds s2))))))))))))))) __k_fi_9); KayoBody.err __k_tr_7); (let __k_p1_47 := (__k_lv_24).1; let __k_p2_48 := (__k_lv_24).2; (let head := __k_p1_47; (let s1 := __k_p2_48; (do let __k_lv_31 ← (do let __k_arg_28 ← (do let __k_arg_27 ← (do let __k_arg_26 ← (do let __k_arg_25 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); KayoLift.kLift (__kayo_fn_head_tapes env __k_arg_25 owned)); pure (__kayo_fn_bind_vars env __k_arg_26)); pure (__kayo_fn_bind_vars __k_arg_27 head)); let __k_arg_30 ← (do let __k_arg_29 ← (KayoLift.kLift (__kayo_fn_rule_params_vec ps)); pure (__kayo_fn_param_binds __k_arg_29)); pure (__kayo_fn_bind_vars __k_arg_28 __k_arg_30)); (let scope := __k_lv_31; (do let __k_lv_33 ← (do let __k_tr_32 ← (KayoBody.lift (__kayo_fn_elab_opt_where scope wh rt s1)); KayoBody.err __k_tr_32); (let __k_p1_43 := (__k_lv_33).1; let __k_p2_44 := (__k_lv_33).2; (let clauses := __k_p1_43; (let __k_p1_45 := (__k_p2_44).1; let __k_p2_46 := (__k_p2_44).2; (let inner := __k_p1_45; (let s3 := __k_p2_46; (do let __k_lv_35 ← (do let __k_tr_34 ← (KayoBody.lift (__kayo_fn_elab_body inner m decls body s3)); KayoBody.err __k_tr_34); (let __k_p1_41 := (__k_lv_35).1; let __k_p2_42 := (__k_lv_35).2; (let out := __k_p1_41; (let s4 := __k_p2_42; (do let __k_lv_37 ← (do let __k_tr_36 ← (KayoBody.lift (__kayo_fn_finished env s4)); KayoBody.err __k_tr_36); (let s5 := __k_lv_37; (do let __k_arg_40 ← (do let __k_ca_38 ← (KayoBody.lift (__kayo_fn_settle_body out s5)); let __k_ca_39 ← (KayoBody.lift (__kayo_fn_settle_opt_block clauses s5)); pure (KRuleDecl.Rule n ps rt __k_ca_38 __k_ca_39)); pure (Except.ok __k_arg_40)))))))))))))))))))))))))))))))) : KayoBody Unit Unit String (Except String KRuleDecl)) Except.error : KayoBody Unit Unit Empty (Except String KRuleDecl)).run (fun _ => .timeout)
def __kayo_fn_elab_machine_items (env : VerifyEnv) (m : KType) (items : (List KMachineItem)) : Outcome (Except String (List KMachineItem)) :=
  (KayoBody.finish ((do let __k_fl_0 ← (pure items); let __k_fi_1 ← (pure (Except.ok ([] : List KMachineItem))); __k_fl_0.foldlM (fun acc it => (do let __k_lv_3 ← (do let __k_tr_2 ← (pure acc); KayoBody.err __k_tr_2); (let out := __k_lv_3; (match it with | (KMachineItem.Rule rd) => (do let __k_arg_8 ← (do let __k_b_7 ← (do let __k_el_6 ← (do let __k_ca_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab_rule env m rd)); KayoBody.err __k_tr_4); pure (KMachineItem.Rule __k_ca_5)); pure [__k_el_6]); pure (KayoConcat.kConcat out __k_b_7)); pure (Except.ok __k_arg_8)) | _ => (pure (Except.ok (KayoConcat.kConcat out [it]))))))) __k_fi_1) : KayoBody Unit Unit String (Except String (List KMachineItem))) Except.error : KayoBody Unit Unit Empty (Except String (List KMachineItem))).run (fun _ => .timeout)
@[expose] section
inductive kayo_elab_itemIn where
  | call_elab_item (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem)
inductive kayo_elab_itemOut where
  | ret_elab_item : (Except String KTopItem) → kayo_elab_itemOut
abbrev __kayo_req_elab_item {ε : Type} (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) : KayoBody kayo_elab_itemIn kayo_elab_itemOut ε (Except String KTopItem) :=
  KayoBody.bind (KayoBody.request (.call_elab_item env graph it)) fun
    | .ret_elab_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_item (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) : KayoBody kayo_elab_itemIn kayo_elab_itemOut Empty (Except String KTopItem) :=
  KayoBody.finish ((match it with | (KTopItem.Pub d) => (do let __k_arg_2 ← (do let __k_ca_1 ← (do let __k_tr_0 ← ((__kayo_req_elab_item env graph d)); KayoBody.err __k_tr_0); pure (KTopItem.Pub __k_ca_1)); pure (Except.ok __k_arg_2)) | (KTopItem.Const n t e) => (do let __k_arg_5 ← (do let __k_ca_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_elab_closed env e (Option.some t))); KayoBody.err __k_tr_3); pure (KTopItem.Const n t __k_ca_4)); pure (Except.ok __k_arg_5)) | (KTopItem.Fn f) => (do let __k_arg_8 ← (do let __k_ca_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_elab_fn env graph f)); KayoBody.err __k_tr_6); pure (KTopItem.Fn __k_ca_7)); pure (Except.ok __k_arg_8)) | (KTopItem.Mapping _ src dst arms) => (do let __k_lv_10 ← (do let __k_tr_9 ← (KayoBody.lift (__kayo_fn_check_mapping_arms env src dst arms)); KayoBody.err __k_tr_9); (pure (Except.ok it))) | (KTopItem.Query n ps ret b) => (let scope := ({ (__kayo_fn_bind_vars env (__kayo_fn_param_binds ps)) with fn_ret := (Option.some ret) } : VerifyEnv); (do let __k_lv_13 ← (do let __k_tr_12 ← (KayoBody.lift (__kayo_fn_elab_block scope b (Option.some ret) (__kayo_fn_new_elab scope))); KayoBody.err __k_tr_12); (let __k_p1_18 := (__k_lv_13).1; let __k_p2_19 := (__k_lv_13).2; (let x := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let s := __k_p2_21; (do let __k_arg_17 ← (do let __k_ca_16 ← (do let __k_arg_15 ← (do let __k_tr_14 ← (KayoBody.lift (__kayo_fn_finished scope s)); KayoBody.err __k_tr_14); KayoBody.lift (__kayo_fn_settle_block x __k_arg_15)); pure (KTopItem.Query n ps ret __k_ca_16)); pure (Except.ok __k_arg_17)))))))) | (KTopItem.Machine md) => (do let __k_lv_22 ← (KayoLift.kLift (__kayo_fn_machine_scope env md)); (let __k_p1_29 := (__k_lv_22).1; let __k_p2_30 := (__k_lv_22).2; (let scope := __k_p1_29; (let whole := __k_p2_30; (do let __k_arg_28 ← (do let __k_ca_27 ← (match md with | (KMachineDecl.Machine «at» m sees ev items) => (do let __k_ca_24 ← (do let __k_tr_23 ← (KayoBody.lift (__kayo_fn_elab_machine_items scope whole items)); KayoBody.err __k_tr_23); pure (KMachineDecl.Machine «at» m sees ev __k_ca_24)) | (KMachineDecl.Typed «at» m sg sees ev items) => (do let __k_ca_26 ← (do let __k_tr_25 ← (KayoBody.lift (__kayo_fn_elab_machine_items scope whole items)); KayoBody.err __k_tr_25); pure (KMachineDecl.Typed «at» m sg sees ev __k_ca_26))); pure (KTopItem.Machine __k_ca_27)); pure (Except.ok __k_arg_28)))))) | (KTopItem.Effect n hs) => (let scope := ({ env with effect_scope := n } : VerifyEnv); (do let __k_arg_43 ← (do let __k_ca_42 ← (do let __k_tr_32 ← (do let __k_fl_33 ← (pure hs); let __k_fi_34 ← (pure (Except.ok ([] : List KHookItem))); __k_fl_33.foldlM (fun acc h => (do let __k_lv_36 ← (do let __k_tr_35 ← (pure acc); KayoBody.err __k_tr_35); (let out := __k_lv_36; (match h with | (KHookItem.Law l) => (do let __k_arg_41 ← (do let __k_b_40 ← (do let __k_el_39 ← (do let __k_ca_38 ← (do let __k_tr_37 ← (KayoBody.lift (__kayo_fn_elab_law scope l)); KayoBody.err __k_tr_37); pure (KHookItem.Law __k_ca_38)); pure [__k_el_39]); pure (KayoConcat.kConcat out __k_b_40)); pure (Except.ok __k_arg_41)) | _ => (pure (Except.ok (KayoConcat.kConcat out [h]))))))) __k_fi_34); KayoBody.err __k_tr_32); pure (KTopItem.Effect n __k_ca_42)); pure (Except.ok __k_arg_43))) | (KTopItem.Law l) => (do let __k_arg_46 ← (do let __k_ca_45 ← (do let __k_tr_44 ← (KayoBody.lift (__kayo_fn_elab_law env l)); KayoBody.err __k_tr_44); pure (KTopItem.Law __k_ca_45)); pure (Except.ok __k_arg_46)) | (KTopItem.LawGroup n d ls) => (do let __k_arg_49 ← (do let __k_ca_48 ← (do let __k_tr_47 ← (KayoBody.lift (__kayo_fn_elab_laws env ls)); KayoBody.err __k_tr_47); pure (KTopItem.LawGroup n d __k_ca_48)); pure (Except.ok __k_arg_49)) | (KTopItem.Abi n gps ds) => (do let __k_arg_61 ← (do let __k_ca_60 ← (do let __k_tr_50 ← (do let __k_fl_51 ← (pure ds); let __k_fi_52 ← (pure (Except.ok ([] : List KAbiItem))); __k_fl_51.foldlM (fun acc d => (do let __k_lv_54 ← (do let __k_tr_53 ← (pure acc); KayoBody.err __k_tr_53); (let out := __k_lv_54; (match d with | (KAbiItem.Law l) => (do let __k_arg_59 ← (do let __k_b_58 ← (do let __k_el_57 ← (do let __k_ca_56 ← (do let __k_tr_55 ← (KayoBody.lift (__kayo_fn_elab_law env l)); KayoBody.err __k_tr_55); pure (KAbiItem.Law __k_ca_56)); pure [__k_el_57]); pure (KayoConcat.kConcat out __k_b_58)); pure (Except.ok __k_arg_59)) | _ => (pure (Except.ok (KayoConcat.kConcat out [d]))))))) __k_fi_52); KayoBody.err __k_tr_50); pure (KTopItem.Abi n gps __k_ca_60)); pure (Except.ok __k_arg_61)) | (KTopItem.Grammar n source ast ds) => (do let __k_arg_65 ← (do let __k_ca_64 ← (do let __k_tr_62 ← (do let __k_arg_63 ← (KayoLift.kLift (__kayo_fn_grammar_sigs ds (__kayo_fn_source_sigs env source))); KayoBody.lift (__kayo_fn_elab_grammar env __k_arg_63 (__kayo_fn_grammar_type ast) ds)); KayoBody.err __k_tr_62); pure (KTopItem.Grammar n source ast __k_ca_64)); pure (Except.ok __k_arg_65)) | _ => (pure (Except.ok it))) : KayoBody kayo_elab_itemIn kayo_elab_itemOut String (Except String KTopItem)) Except.error
def kayo_elab_item_body : kayo_elab_itemIn → KayoBody kayo_elab_itemIn kayo_elab_itemOut Empty kayo_elab_itemOut
  | .call_elab_item env graph it => do let v ← __kayo_body_elab_item env graph it; pure (.ret_elab_item v)
def kayo_elab_item_step (r : kayo_elab_itemIn → Outcome kayo_elab_itemOut) (s : kayo_elab_itemIn) := (kayo_elab_item_body s).run r
theorem kayo_elab_item_fuel_mono : FuelMono (runFuel kayo_elab_item_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_item_body)
def __kayo_fn_elab_item_fuel (fuel : Nat) (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) : Outcome (Except String KTopItem) := do
  match ← runFuel kayo_elab_item_step fuel (.call_elab_item env graph it) with
  | .ret_elab_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_item := @__kayo_fn_elab_item_fuel
def __kayo_fn_elab_item (env : VerifyEnv) (graph : (KayoMap String (List String))) (it : KTopItem) : Outcome (Except String KTopItem) := __kayo_fn_elab_item_fuel defaultFuel env graph it
end
@[expose] section
inductive kayo_elab_bindsIn where
  | call_elab_binds (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab)
inductive kayo_elab_bindsOut where
  | ret_elab_binds : (Except String ((List KHookBind) × Elab)) → kayo_elab_bindsOut
abbrev __kayo_req_elab_binds {ε : Type} (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) : KayoBody kayo_elab_bindsIn kayo_elab_bindsOut ε (Except String ((List KHookBind) × Elab)) :=
  KayoBody.bind (KayoBody.request (.call_elab_binds env bs s)) fun
    | .ret_elab_binds v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_elab_binds (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) : KayoBody kayo_elab_bindsIn kayo_elab_bindsOut Empty (Except String ((List KHookBind) × Elab)) :=
  KayoBody.finish ((match bs with | [] => (pure (Except.ok (([] : List KHookBind), s))) | ((KHookBind.Bind h op es r) :: rest) => (do let __k_lv_1 ← (do let __k_tr_0 ← (pure (__kayo_fn_needed_m9elaborate (KayoMap.get (env).ops (KayoConcat.kConcat (KayoConcat.kConcat h "::") op)))); KayoBody.err __k_tr_0); (let sig := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (KayoBody.lift (__kayo_fn_elab_args env es (sig).params s)); KayoBody.err __k_tr_2); (let __k_p1_14 := (__k_lv_3).1; let __k_p2_15 := (__k_lv_3).2; (let xs := __k_p1_14; (let s1 := __k_p2_15; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab env r (Option.some (sig).ret) s1)); KayoBody.err __k_tr_4); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let x := __k_p1_10; (let __k_p1_12 := (__k_p2_11).1; let __k_p2_13 := (__k_p2_11).2; (let s2 := __k_p2_13; (do let __k_lv_7 ← (do let __k_tr_6 ← ((__kayo_req_elab_binds env rest s2)); KayoBody.err __k_tr_6); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let cs := __k_p1_8; (let s3 := __k_p2_9; (pure (Except.ok ((KayoConcat.kConcat [(KHookBind.Bind h op xs x)] cs), s3))))))))))))))))))) : KayoBody kayo_elab_bindsIn kayo_elab_bindsOut String (Except String ((List KHookBind) × Elab))) Except.error
def kayo_elab_binds_body : kayo_elab_bindsIn → KayoBody kayo_elab_bindsIn kayo_elab_bindsOut Empty kayo_elab_bindsOut
  | .call_elab_binds env bs s => do let v ← __kayo_body_elab_binds env bs s; pure (.ret_elab_binds v)
def kayo_elab_binds_step (r : kayo_elab_bindsIn → Outcome kayo_elab_bindsOut) (s : kayo_elab_bindsIn) := (kayo_elab_binds_body s).run r
theorem kayo_elab_binds_fuel_mono : FuelMono (runFuel kayo_elab_binds_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_elab_binds_body)
def __kayo_fn_elab_binds_fuel (fuel : Nat) (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) : Outcome (Except String ((List KHookBind) × Elab)) := do
  match ← runFuel kayo_elab_binds_step fuel (.call_elab_binds env bs s) with
  | .ret_elab_binds v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_elab_binds := @__kayo_fn_elab_binds_fuel
def __kayo_fn_elab_binds (env : VerifyEnv) (bs : (List KHookBind)) (s : Elab) : Outcome (Except String ((List KHookBind) × Elab)) := __kayo_fn_elab_binds_fuel defaultFuel env bs s
end
def __kayo_fn_elab_test (env : VerifyEnv) (t : KTestDecl) : Outcome (Except String KTestDecl) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure t); (match __k_lv_0 with | KTestDecl.Test __k_cv_24 __k_cv_25 __k_cv_26 => (let n := __k_cv_24; (let wh := __k_cv_25; (let b := __k_cv_26; (do let __k_lv_3 ← (do let __k_tr_1 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_hook_binds wh)); KayoBody.lift (__kayo_fn_elab_binds env __k_arg_2 (__kayo_fn_new_elab env))); KayoBody.err __k_tr_1); (let __k_p1_22 := (__k_lv_3).1; let __k_p2_23 := (__k_lv_3).2; (let bs := __k_p1_22; (let s1 := __k_p2_23; (do let __k_lv_5 ← (do let __k_tr_4 ← (KayoBody.lift (__kayo_fn_elab_block env b Option.none s1)); KayoBody.err __k_tr_4); (let __k_p1_18 := (__k_lv_5).1; let __k_p2_19 := (__k_lv_5).2; (let x := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let s2 := __k_p2_21; (do let __k_lv_7 ← (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_finished env s2)); KayoBody.err __k_tr_6); (let s3 := __k_lv_7; (do let __k_lv_14 ← (do let __k_fl_8 ← (pure bs); let __k_fi_9 ← (pure ([] : List KHookBind)); __k_fl_8.foldlM (fun __fold_acc_0 __fold_el_1 => (let h := __fold_el_1; (do let __k_e_13 ← (match h with | (KHookBind.Bind e op es r) => (do let __k_ca_11 ← (KayoBody.lift (__kayo_fn_settle_all es s3)); let __k_ca_12 ← (KayoBody.lift (__kayo_fn_settle r s3)); pure (KHookBind.Bind e op __k_ca_11 __k_ca_12))); pure (__fold_acc_0 ++ [__k_e_13])))) __k_fi_9); (let hooks := __k_lv_14; (do let __k_arg_17 ← (do let __k_ca_15 ← (match wh with | (Option.some _) => (pure (Option.some (KOptWith.With hooks))) | Option.none => (pure Option.none)); let __k_ca_16 ← (KayoBody.lift (__kayo_fn_settle_block x s3)); pure (KTestDecl.Test n __k_ca_15 __k_ca_16)); pure (Except.ok __k_arg_17)))))))))))))))))))) : KayoBody Unit Unit String (Except String KTestDecl)) Except.error : KayoBody Unit Unit Empty (Except String KTestDecl)).run (fun _ => .timeout)
@[expose] section
inductive kayo_joined_entriesIn where
  | call_joined_entries (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType)))
inductive kayo_joined_entriesOut where
  | ret_joined_entries : (Except String (KayoMap String (KayoMap String KType))) → kayo_joined_entriesOut
abbrev __kayo_req_joined_entries {ε : Type} (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) : KayoBody kayo_joined_entriesIn kayo_joined_entriesOut ε (Except String (KayoMap String (KayoMap String KType))) :=
  KayoBody.bind (KayoBody.request (.call_joined_entries env ss ts acc)) fun
    | .ret_joined_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_joined_entries (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) : KayoBody kayo_joined_entriesIn kayo_joined_entriesOut Empty (Except String (KayoMap String (KayoMap String KType))) :=
  KayoBody.finish ((match ss with | [] => (pure (Except.ok acc)) | (st :: rest) => (let old := (KayoMap.getOr acc st ts); (do let __k_lv_10 ← (do let __k_tr_1 ← (do let __k_fl_2 ← (pure (ts).entries); let __k_fi_3 ← (pure (Except.ok old)); __k_fl_2.foldlM (fun prev e => (do let __k_lv_5 ← (do let __k_tr_4 ← (pure prev); KayoBody.err __k_tr_4); (let out := __k_lv_5; (do let __k_arg_9 ← (do let __k_v_8 ← (do let __k_tr_6 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_fn_ty_join (env).machine_states (KayoMap.getOr out (e).fst (e).snd) (e).snd)); pure (__kayo_fn_needed_m9elaborate __k_arg_7)); KayoBody.err __k_tr_6); pure (KayoMap.insert out (e).fst __k_v_8)); pure (Except.ok __k_arg_9))))) __k_fi_3); KayoBody.err __k_tr_1); (let new_tapes := __k_lv_10; ((__kayo_req_joined_entries env rest ts (KayoMap.insert acc st new_tapes))))))) : KayoBody kayo_joined_entriesIn kayo_joined_entriesOut String (Except String (KayoMap String (KayoMap String KType)))) Except.error
def kayo_joined_entries_body : kayo_joined_entriesIn → KayoBody kayo_joined_entriesIn kayo_joined_entriesOut Empty kayo_joined_entriesOut
  | .call_joined_entries env ss ts acc => do let v ← __kayo_body_joined_entries env ss ts acc; pure (.ret_joined_entries v)
def kayo_joined_entries_step (r : kayo_joined_entriesIn → Outcome kayo_joined_entriesOut) (s : kayo_joined_entriesIn) := (kayo_joined_entries_body s).run r
theorem kayo_joined_entries_fuel_mono : FuelMono (runFuel kayo_joined_entries_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_joined_entries_body)
def __kayo_fn_joined_entries_fuel (fuel : Nat) (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) : Outcome (Except String (KayoMap String (KayoMap String KType))) := do
  match ← runFuel kayo_joined_entries_step fuel (.call_joined_entries env ss ts acc) with
  | .ret_joined_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_joined_entries := @__kayo_fn_joined_entries_fuel
def __kayo_fn_joined_entries (env : VerifyEnv) (ss : (List String)) (ts : (KayoMap String KType)) (acc : (KayoMap String (KayoMap String KType))) : Outcome (Except String (KayoMap String (KayoMap String KType))) := __kayo_fn_joined_entries_fuel defaultFuel env ss ts acc
end
def __kayo_fn_entries_after (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) : Outcome (Except String (KayoMap String (KayoMap String KType))) :=
  (KayoBody.finish ((let scope := ({ env with entries := (KayoMap.insert (env).entries ((__kayo_fn_ty_head m)).fst cur) } : VerifyEnv); (do let __k_fl_1 ← (pure rds); let __k_fi_2 ← (pure (Except.ok cur)); __k_fl_1.foldlM (fun acc rd => (do let __k_lv_4 ← (do let __k_tr_3 ← (pure acc); KayoBody.err __k_tr_3); (let out := __k_lv_4; (do let __k_if_6 ← (do let __k_k_5 ← (KayoLift.kLift (__kayo_fn_rule_source rd)); pure (KayoMap.contains cur __k_k_5)); if __k_if_6 then (do let __k_lv_10 ← (do let __k_tr_7 ← (do let __k_arg_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_elab_rule scope m rd)); KayoBody.err __k_tr_8); KayoLift.kLift (__kayo_fn_rule_edge scope m __k_arg_9)); KayoBody.err __k_tr_7); (let __k_p1_11 := (__k_lv_10).1; let __k_p2_12 := (__k_lv_10).2; (let ss := __k_p1_11; (let post := __k_p2_12; (KayoBody.lift (__kayo_fn_joined_entries env ss post out)))))) else (pure (Except.ok out)))))) __k_fi_2)) : KayoBody Unit Unit String (Except String (KayoMap String (KayoMap String KType)))) Except.error : KayoBody Unit Unit Empty (Except String (KayoMap String (KayoMap String KType)))).run (fun _ => .timeout)
@[expose] section
inductive kayo_stable_entriesIn where
  | call_stable_entries (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType)))
inductive kayo_stable_entriesOut where
  | ret_stable_entries : (KayoMap String (KayoMap String KType)) → kayo_stable_entriesOut
abbrev __kayo_req_stable_entries {ε : Type} (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) : KayoBody kayo_stable_entriesIn kayo_stable_entriesOut ε (KayoMap String (KayoMap String KType)) :=
  KayoBody.bind (KayoBody.request (.call_stable_entries env m rds cur)) fun
    | .ret_stable_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_stable_entries (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) : KayoBody kayo_stable_entriesIn kayo_stable_entriesOut Empty (KayoMap String (KayoMap String KType)) :=
  (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_entries_after env m rds cur)); (match __k_scrut_0 with | (Except.ok next) => (if (next == cur) then (pure cur) else ((__kayo_req_stable_entries env m rds next))) | (Except.error _) => (pure cur)))
def kayo_stable_entries_body : kayo_stable_entriesIn → KayoBody kayo_stable_entriesIn kayo_stable_entriesOut Empty kayo_stable_entriesOut
  | .call_stable_entries env m rds cur => do let v ← __kayo_body_stable_entries env m rds cur; pure (.ret_stable_entries v)
def kayo_stable_entries_step (r : kayo_stable_entriesIn → Outcome kayo_stable_entriesOut) (s : kayo_stable_entriesIn) := (kayo_stable_entries_body s).run r
theorem kayo_stable_entries_fuel_mono : FuelMono (runFuel kayo_stable_entries_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_stable_entries_body)
def __kayo_fn_stable_entries_fuel (fuel : Nat) (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) : Outcome (KayoMap String (KayoMap String KType)) := do
  match ← runFuel kayo_stable_entries_step fuel (.call_stable_entries env m rds cur) with
  | .ret_stable_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_stable_entries := @__kayo_fn_stable_entries_fuel
def __kayo_fn_stable_entries (env : VerifyEnv) (m : KType) (rds : (List KRuleDecl)) (cur : (KayoMap String (KayoMap String KType))) : Outcome (KayoMap String (KayoMap String KType)) := __kayo_fn_stable_entries_fuel defaultFuel env m rds cur
end
def __kayo_fn_with_entries (env : VerifyEnv) (it : KTopItem) : Outcome VerifyEnv :=
  ((let __k_scrut_0 := (__kayo_fn_unwrapped_pub it); (match __k_scrut_0 with | (KTopItem.Machine md) => (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_machine_scope env md)); (let __k_p1_22 := (__k_lv_1).1; let __k_p2_23 := (__k_lv_1).2; (let scope := __k_p1_22; (let m := __k_p2_23; (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); (let __k_p1_18 := (__k_lv_2).1; let __k_p2_19 := (__k_lv_2).2; (let n := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let items := __k_p2_21; (let decls := (KayoMap.getOr (env).machines n ([] : List KFieldDecl)); (do let __k_if_6 ← (do let __k_fl_4 ← (pure ((__kayo_fn_field_binds decls)).entries); let __k_fi_5 ← (pure false); __k_fl_4.foldlM (fun found d => (if found then pure true else (pure ((KayoMap.getOr (env).machine_states ((__kayo_fn_ty_head (d).snd)).fst ([] : List String)) != ([] : List String))))) __k_fi_5); if __k_if_6 then (do let __k_lv_10 ← (do let __k_k_7 ← (KayoLift.kLift (__kayo_fn_initial_state env m)); let __k_v_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_fn_starting_fields scope decls)); pure (__kayo_fn_field_binds __k_arg_8)); pure (KayoMap.insert (KayoMap.empty : KayoMap String (KayoMap String KType)) __k_k_7 __k_v_9)); (let start := __k_lv_10; (do let __k_lv_15 ← (do let __k_fl_11 ← (pure items); let __k_fi_12 ← (pure ([] : List KRuleDecl)); __k_fl_11.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_scrut_14 ← (match x with | (KMachineItem.Rule rd) => (pure (Option.some rd)) | _ => (pure Option.none)); (match __k_scrut_14 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_12); (let rds := __k_lv_15; (do let __k_sf_17 ← (do let __k_v_16 ← (KayoBody.lift (__kayo_fn_stable_entries scope m rds start)); pure (KayoMap.insert (env).entries n __k_v_16)); pure ({ env with entries := __k_sf_17 } : VerifyEnv)))))) else (pure env)))))))))))) | _ => (pure env))) : KayoBody Unit Unit Empty VerifyEnv).run (fun _ => .timeout)
@[expose] def __kayo_fn_elaborate_program (scope : VerifyEnv) (graph : (KayoMap String (List String))) (p : KProgram) : Outcome (Except String Elaboration) :=
  (KayoBody.finish ((do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_22 __k_cv_23 => (let items := __k_cv_22; (let tests := __k_cv_23; (do let __k_lv_3 ← (do let __k_fl_1 ← (pure items); let __k_fi_2 ← (pure scope); __k_fl_1.foldlM (fun acc it => (KayoBody.lift (__kayo_fn_with_entries acc it))) __k_fi_2); (let env := __k_lv_3; (do let __k_lv_10 ← (do let __k_tr_4 ← (do let __k_fl_5 ← (pure items); let __k_fi_6 ← (pure (Except.ok (([] : List KTopItem), Option.none))); __k_fl_5.foldlM (fun acc it => (do let __k_arg_8 ← (do let __k_tr_7 ← (pure acc); KayoBody.err __k_tr_7); let __k_arg_9 ← (KayoBody.lift (__kayo_fn_elab_item env graph it)); pure (__kayo_fn_collected __k_arg_8 __k_arg_9))) __k_fi_6); KayoBody.err __k_tr_4); (let __k_p1_20 := (__k_lv_10).1; let __k_p2_21 := (__k_lv_10).2; (let xs := __k_p1_20; (let late := __k_p2_21; (do let __k_lv_17 ← (do let __k_tr_11 ← (do let __k_fl_12 ← (pure tests); let __k_fi_13 ← (pure (Except.ok (([] : List KTestDecl), late))); __k_fl_12.foldlM (fun acc t => (do let __k_arg_15 ← (do let __k_tr_14 ← (pure acc); KayoBody.err __k_tr_14); let __k_arg_16 ← (KayoBody.lift (__kayo_fn_elab_test env t)); pure (__kayo_fn_collected __k_arg_15 __k_arg_16))) __k_fi_13); KayoBody.err __k_tr_11); (let __k_p1_18 := (__k_lv_17).1; let __k_p2_19 := (__k_lv_17).2; (let ts := __k_p1_18; (let refused := __k_p2_19; (match refused with | (Option.some code) => (pure (Except.error code)) | Option.none => (pure (Except.ok ({ prog := (KProgram.Program xs ts), entries := (env).entries } : Elaboration)))))))))))))))))) : KayoBody Unit Unit String (Except String Elaboration)) Except.error : KayoBody Unit Unit Empty (Except String Elaboration)).run (fun _ => .timeout)
@[expose] section
inductive kayo_operand_varsIn where
  | call_operand_vars (arity : UInt64)
inductive kayo_operand_varsOut where
  | ret_operand_vars : (List KType) → kayo_operand_varsOut
abbrev __kayo_req_operand_vars {ε : Type} (arity : UInt64) : KayoBody kayo_operand_varsIn kayo_operand_varsOut ε (List KType) :=
  KayoBody.bind (KayoBody.request (.call_operand_vars arity)) fun
    | .ret_operand_vars v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_operand_vars (arity : UInt64) : KayoBody kayo_operand_varsIn kayo_operand_varsOut Empty (List KType) :=
  (if (arity == (0 : UInt64)) then (pure ([] : List KType)) else (do let __k_a_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub arity (1 : UInt64))); (__kayo_req_operand_vars __k_arg_0)); pure (KayoConcat.kConcat __k_a_1 [(KType.Named (KayoConcat.kConcat "#" (toString (arity : UInt64))))])))
def kayo_operand_vars_body : kayo_operand_varsIn → KayoBody kayo_operand_varsIn kayo_operand_varsOut Empty kayo_operand_varsOut
  | .call_operand_vars arity => do let v ← __kayo_body_operand_vars arity; pure (.ret_operand_vars v)
def kayo_operand_vars_step (r : kayo_operand_varsIn → Outcome kayo_operand_varsOut) (s : kayo_operand_varsIn) := (kayo_operand_vars_body s).run r
theorem kayo_operand_vars_fuel_mono : FuelMono (runFuel kayo_operand_vars_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_operand_vars_body)
def __kayo_fn_operand_vars_fuel (fuel : Nat) (arity : UInt64) : Outcome (List KType) := do
  match ← runFuel kayo_operand_vars_step fuel (.call_operand_vars arity) with
  | .ret_operand_vars v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_operand_vars := @__kayo_fn_operand_vars_fuel
def __kayo_fn_operand_vars (arity : UInt64) : Outcome (List KType) := __kayo_fn_operand_vars_fuel defaultFuel arity
end
def __kayo_fn_unsupported_sig (ns : String) (op : String) (arity : UInt64) : Outcome FnSig :=
  ((let a := (KType.Named "#a"); (let b := (KType.Named "#b"); (let c := (KType.Named "#c"); (do let __k_lv_39 ← (let __k_scrut_3 := (ns, op); (match __k_scrut_3 with | ("List", "flat_map") => (do let __k_t1_7 ← (do let __k_el_4 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b])); KayoLift.kLift (__kayo_fn_ty_fn [a] __k_arg_5)); pure [__k_el_4, __k_el_6]); let __k_t2_8 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b])); pure (__k_t1_7, __k_t2_8)) | ("List", "all") | ("List", "any") => (do let __k_t1_11 ← (do let __k_el_9 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_10 ← (KayoLift.kLift (__kayo_fn_ty_fn [a] KType.Bool)); pure [__k_el_9, __k_el_10]); pure (__k_t1_11, KType.Bool)) | ("List", "find") => (do let __k_t1_14 ← (do let __k_el_12 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_13 ← (KayoLift.kLift (__kayo_fn_ty_fn [a] KType.Bool)); pure [__k_el_12, __k_el_13]); let __k_t2_15 ← (KayoLift.kLift (__kayo_fn_ty_generic "Option" [a])); pure (__k_t1_14, __k_t2_15)) | ("List", "sort_by") => (do let __k_t1_18 ← (do let __k_el_16 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_17 ← (KayoLift.kLift (__kayo_fn_ty_fn [a, a] KType.Bool)); pure [__k_el_16, __k_el_17]); let __k_t2_19 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); pure (__k_t1_18, __k_t2_19)) | ("Option", "map") => (do let __k_t1_22 ← (do let __k_el_20 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_21 ← (KayoLift.kLift (__kayo_fn_ty_fn [a] b)); pure [__k_el_20, __k_el_21]); let __k_t2_23 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b])); pure (__k_t1_22, __k_t2_23)) | ("Option", "and_then") => (do let __k_t1_27 ← (do let __k_el_24 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a])); let __k_el_26 ← (do let __k_arg_25 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b])); KayoLift.kLift (__kayo_fn_ty_fn [a] __k_arg_25)); pure [__k_el_24, __k_el_26]); let __k_t2_28 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b])); pure (__k_t1_27, __k_t2_28)) | ("Result", "map") => (do let __k_t1_31 ← (do let __k_el_29 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a, c])); let __k_el_30 ← (KayoLift.kLift (__kayo_fn_ty_fn [a] b)); pure [__k_el_29, __k_el_30]); let __k_t2_32 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b, c])); pure (__k_t1_31, __k_t2_32)) | ("Result", "and_then") => (do let __k_t1_36 ← (do let __k_el_33 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [a, c])); let __k_el_35 ← (do let __k_arg_34 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b, c])); KayoLift.kLift (__kayo_fn_ty_fn [a] __k_arg_34)); pure [__k_el_33, __k_el_35]); let __k_t2_37 ← (KayoLift.kLift (__kayo_fn_ty_generic ns [b, c])); pure (__k_t1_36, __k_t2_37)) | _ => (do let __k_t1_38 ← (KayoBody.lift (__kayo_fn_operand_vars arity)); pure (__k_t1_38, (KType.Named "#r"))))); (let __k_p1_45 := (__k_lv_39).1; let __k_p2_46 := (__k_lv_39).2; (let params := __k_p1_45; (let ret := __k_p2_46; (do let __k_sf_44 ← (do let __k_fl_40 ← (do let __k_b_42 ← (KayoBody.lift (__kayo_fn_operand_vars arity)); pure (KayoConcat.kConcat [a, b, c, (KType.Named "#r")] __k_b_42)); let __k_fi_41 ← (pure ([] : List KGenericParam)); __k_fl_40.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (pure (__fold_acc_0 ++ [(KGenericParam.Type ((__kayo_fn_ty_head t)).fst)])))) __k_fi_41); pure ({ generics := __k_sf_44, params := params, ret := ret, is_fn := false } : FnSig))))))))) : KayoBody Unit Unit Empty FnSig).run (fun _ => .timeout)
@[expose] section
inductive kayo_declare_unsupportedIn where
  | call_declare_unsupported (env : VerifyEnv) (es : (List KExpr))
inductive kayo_declare_unsupportedOut where
  | ret_declare_unsupported : VerifyEnv → kayo_declare_unsupportedOut
abbrev __kayo_req_declare_unsupported {ε : Type} (env : VerifyEnv) (es : (List KExpr)) : KayoBody kayo_declare_unsupportedIn kayo_declare_unsupportedOut ε VerifyEnv :=
  KayoBody.bind (KayoBody.request (.call_declare_unsupported env es)) fun
    | .ret_declare_unsupported v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_declare_unsupported (env : VerifyEnv) (es : (List KExpr)) : KayoBody kayo_declare_unsupportedIn kayo_declare_unsupportedOut Empty VerifyEnv :=
  (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure env); __k_fl_0.foldlM (fun acc e => (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_parts e)); (__kayo_req_declare_unsupported acc __k_arg_2)); (let inner := __k_lv_3; (match e with | (KExpr.QualCall n op xs) => (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_fn_qualified env n op (UInt64.ofNat (xs).length) (__kayo_fn_new_elab env))); pure (__k_cmp_4 == (Except.error "unsupported-operation"))); if __k_if_5 then (do let __k_sf_7 ← (do let __k_v_6 ← (KayoBody.lift (__kayo_fn_unsupported_sig n op (UInt64.ofNat (xs).length))); pure (KayoMap.insert (inner).fns (KayoConcat.kConcat (KayoConcat.kConcat n "::") op) __k_v_6)); pure ({ inner with fns := __k_sf_7 } : VerifyEnv)) else (pure inner)) | _ => (pure inner))))) __k_fi_1)
def kayo_declare_unsupported_body : kayo_declare_unsupportedIn → KayoBody kayo_declare_unsupportedIn kayo_declare_unsupportedOut Empty kayo_declare_unsupportedOut
  | .call_declare_unsupported env es => do let v ← __kayo_body_declare_unsupported env es; pure (.ret_declare_unsupported v)
def kayo_declare_unsupported_step (r : kayo_declare_unsupportedIn → Outcome kayo_declare_unsupportedOut) (s : kayo_declare_unsupportedIn) := (kayo_declare_unsupported_body s).run r
theorem kayo_declare_unsupported_fuel_mono : FuelMono (runFuel kayo_declare_unsupported_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_declare_unsupported_body)
def __kayo_fn_declare_unsupported_fuel (fuel : Nat) (env : VerifyEnv) (es : (List KExpr)) : Outcome VerifyEnv := do
  match ← runFuel kayo_declare_unsupported_step fuel (.call_declare_unsupported env es) with
  | .ret_declare_unsupported v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_declare_unsupported := @__kayo_fn_declare_unsupported_fuel
def __kayo_fn_declare_unsupported (env : VerifyEnv) (es : (List KExpr)) : Outcome VerifyEnv := __kayo_fn_declare_unsupported_fuel defaultFuel env es
end
@[expose] section
inductive kayo_rhs_partsIn where
  | call_rhs_parts (r : KGrammarRhs)
inductive kayo_rhs_partsOut where
  | ret_rhs_parts : (List KExpr) → kayo_rhs_partsOut
abbrev __kayo_req_rhs_parts {ε : Type} (r : KGrammarRhs) : KayoBody kayo_rhs_partsIn kayo_rhs_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_rhs_parts r)) fun
    | .ret_rhs_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_rhs_parts (r : KGrammarRhs) : KayoBody kayo_rhs_partsIn kayo_rhs_partsOut Empty (List KExpr) :=
  (match r with | (KGrammarRhs.Guarded inner ss) => (do let __k_a_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let st := __fold_el_1; (do let __k_e_3 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); let __k_b_5 ← ((__kayo_req_rhs_parts inner)); pure (KayoConcat.kConcat __k_a_4 __k_b_5)) | _ => (pure ([] : List KExpr)))
def kayo_rhs_parts_body : kayo_rhs_partsIn → KayoBody kayo_rhs_partsIn kayo_rhs_partsOut Empty kayo_rhs_partsOut
  | .call_rhs_parts r => do let v ← __kayo_body_rhs_parts r; pure (.ret_rhs_parts v)
def kayo_rhs_parts_step (r : kayo_rhs_partsIn → Outcome kayo_rhs_partsOut) (s : kayo_rhs_partsIn) := (kayo_rhs_parts_body s).run r
theorem kayo_rhs_parts_fuel_mono : FuelMono (runFuel kayo_rhs_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_rhs_parts_body)
def __kayo_fn_rhs_parts_fuel (fuel : Nat) (r : KGrammarRhs) : Outcome (List KExpr) := do
  match ← runFuel kayo_rhs_parts_step fuel (.call_rhs_parts r) with
  | .ret_rhs_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_rhs_parts := @__kayo_fn_rhs_parts_fuel
def __kayo_fn_rhs_parts (r : KGrammarRhs) : Outcome (List KExpr) := __kayo_fn_rhs_parts_fuel defaultFuel r
end
def __kayo_fn_sym_parts (ss : (List KGrammarSym)) : (List KExpr) :=
  Id.run ((do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun acc x => (match x with | (KGrammarSym.TypedCall _ _ es) | (KGrammarSym.ByteRead _ _ _ (KOptCallArgs.Some es)) => (pure (KayoConcat.kConcat acc es)) | _ => (pure acc))) __k_fi_1) : Id (List KExpr))
@[expose] section
inductive kayo_grammar_partsIn where
  | call_grammar_parts (ds : (List KGrammarItemDecl))
inductive kayo_grammar_partsOut where
  | ret_grammar_parts : (List KExpr) → kayo_grammar_partsOut
abbrev __kayo_req_grammar_parts {ε : Type} (ds : (List KGrammarItemDecl)) : KayoBody kayo_grammar_partsIn kayo_grammar_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_grammar_parts ds)) fun
    | .ret_grammar_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_grammar_parts (ds : (List KGrammarItemDecl)) : KayoBody kayo_grammar_partsIn kayo_grammar_partsOut Empty (List KExpr) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure ([] : List KExpr)); __k_fl_0.foldlM (fun acc d => (do let __k_b_5 ← (match d with | (KGrammarItemDecl.RuleEmpty r) => (KayoBody.lift (__kayo_fn_rhs_parts r)) | (KGrammarItemDecl.RuleLead x ss r) => (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_rhs_parts r)); pure (KayoConcat.kConcat (__kayo_fn_sym_parts (KayoConcat.kConcat [x] ss)) __k_b_2)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlock _ es)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.NonTermBlockSelf es)) | (KGrammarItemDecl.IdentRule _ (KGrammarIdentTail.ParamNonTermBlock _ _ es)) => ((__kayo_req_grammar_parts es)) | (KGrammarItemDecl.IdentRule id tail) => (do let __k_scrut_3 ← (KayoLift.kLift (__kayo_fn_ident_rule id tail)); (match __k_scrut_3 with | (Option.some (x, (ss, r))) => (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_rhs_parts r)); pure (KayoConcat.kConcat (__kayo_fn_sym_parts (KayoConcat.kConcat [x] ss)) __k_b_4)) | Option.none => (pure ([] : List KExpr)))) | _ => (pure ([] : List KExpr))); pure (KayoConcat.kConcat acc __k_b_5))) __k_fi_1)
def kayo_grammar_parts_body : kayo_grammar_partsIn → KayoBody kayo_grammar_partsIn kayo_grammar_partsOut Empty kayo_grammar_partsOut
  | .call_grammar_parts ds => do let v ← __kayo_body_grammar_parts ds; pure (.ret_grammar_parts v)
def kayo_grammar_parts_step (r : kayo_grammar_partsIn → Outcome kayo_grammar_partsOut) (s : kayo_grammar_partsIn) := (kayo_grammar_parts_body s).run r
theorem kayo_grammar_parts_fuel_mono : FuelMono (runFuel kayo_grammar_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_grammar_parts_body)
def __kayo_fn_grammar_parts_fuel (fuel : Nat) (ds : (List KGrammarItemDecl)) : Outcome (List KExpr) := do
  match ← runFuel kayo_grammar_parts_step fuel (.call_grammar_parts ds) with
  | .ret_grammar_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_grammar_parts := @__kayo_fn_grammar_parts_fuel
def __kayo_fn_grammar_parts (ds : (List KGrammarItemDecl)) : Outcome (List KExpr) := __kayo_fn_grammar_parts_fuel defaultFuel ds
end
def __kayo_fn_law_group_parts (n : String) (l : KLawDecl) : KayoRes (String × (List KExpr)) :=
  (do let __k_t1_2 ← (do let __k_b_1 ← (do let __k_fb_0 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_0).fst); pure (KayoConcat.kConcat (KayoConcat.kConcat n "::") __k_b_1)); let __k_t2_6 ← (do let __k_el_5 ← (do let __k_arg_4 ← (do let __k_fb_3 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_3).snd); KayoLift.kLift (__kayo_fn_law_pred __k_arg_4)); pure [__k_el_5]); pure (__k_t1_2, __k_t2_6))
def __kayo_fn_rule_result (b : KBlock) : Outcome ((List KExpr) × (List KExpr)) :=
  ((match b with | (KBlock.ExprSeq e rest) => (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_block_parts rest)); pure ([e], __k_t2_0)) | (KBlock.Tail e) => (pure ([e], ([] : List KExpr))) | (KBlock.StmtSeq st rest) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_rule_result rest)); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let ret := __k_p1_5; (let clauses := __k_p2_6; (do let __k_t2_4 ← (do let __k_a_3 ← (do let __k_el_2 ← (KayoLift.kLift (__kayo_fn_stmt_expr st)); pure [__k_el_2]); pure (KayoConcat.kConcat __k_a_3 clauses)); pure (ret, __k_t2_4)))))) | (KBlock.Empty ) => (pure (([] : List KExpr), ([] : List KExpr)))) : KayoBody Unit Unit Empty ((List KExpr) × (List KExpr))).run (fun _ => .timeout)
termination_by structural b
@[expose] section
inductive kayo_state_partsIn where
  | call_state_parts (st : KStateExpr)
inductive kayo_state_partsOut where
  | ret_state_parts : (List KExpr) → kayo_state_partsOut
abbrev __kayo_req_state_parts {ε : Type} (st : KStateExpr) : KayoBody kayo_state_partsIn kayo_state_partsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_state_parts st)) fun
    | .ret_state_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_state_parts (st : KStateExpr) : KayoBody kayo_state_partsIn kayo_state_partsOut Empty (List KExpr) :=
  (match st with | (KStateExpr.Unit _) => (pure ([] : List KExpr)) | (KStateExpr.Tuple _ es) => (pure es) | (KStateExpr.Struct _ fs) => (KayoLift.kLift (__kayo_fn_init_parts fs)) | (KStateExpr.If (KCondExpr.Wrap c) a b) => (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_state_parts a)); pure (KayoConcat.kConcat [c] __k_b_0)); let __k_b_2 ← ((__kayo_req_state_parts b)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)) | (KStateExpr.Match (KCondExpr.Wrap x) arms) => (do let __k_fl_3 ← (pure arms); let __k_fi_4 ← (pure [x]); __k_fl_3.foldlM (fun acc arm => (match arm with | (KStateMatchArm.Arm _ t) => (do let __k_b_5 ← ((__kayo_req_state_parts t)); pure (KayoConcat.kConcat acc __k_b_5)))) __k_fi_4))
def kayo_state_parts_body : kayo_state_partsIn → KayoBody kayo_state_partsIn kayo_state_partsOut Empty kayo_state_partsOut
  | .call_state_parts st => do let v ← __kayo_body_state_parts st; pure (.ret_state_parts v)
def kayo_state_parts_step (r : kayo_state_partsIn → Outcome kayo_state_partsOut) (s : kayo_state_partsIn) := (kayo_state_parts_body s).run r
theorem kayo_state_parts_fuel_mono : FuelMono (runFuel kayo_state_parts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_state_parts_body)
def __kayo_fn_state_parts_fuel (fuel : Nat) (st : KStateExpr) : Outcome (List KExpr) := do
  match ← runFuel kayo_state_parts_step fuel (.call_state_parts st) with
  | .ret_state_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_state_parts := @__kayo_fn_state_parts_fuel
def __kayo_fn_state_parts (st : KStateExpr) : Outcome (List KExpr) := __kayo_fn_state_parts_fuel defaultFuel st
end
def __kayo_fn_rule_parts (rd : KRuleDecl) : Outcome (List KExpr) :=
  ((do let __k_lv_0 ← (pure rd); (match __k_lv_0 with | KRuleDecl.Rule __k_cv_12 __k_cv_13 __k_cv_14 __k_cv_15 __k_cv_16 => (let body := __k_cv_15; (let wh := __k_cv_16; (do let __k_lv_5 ← (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs body)); let __k_fi_2 ← (pure ([] : List KExpr)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let d := __fold_el_1; (do let __k_scrut_4 ← (match d with | (KTapeDiff.Write _ _ e) => (pure (Option.some e)) | (KTapeDiff.Read _ _) => (pure Option.none)); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2); (let writes := __k_lv_5; (do let __k_lv_6 ← (match wh with | (Option.some b) => (KayoBody.lift (__kayo_fn_rule_result b)) | Option.none => (pure (([] : List KExpr), ([] : List KExpr)))); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let ret := __k_p1_10; (let clauses := __k_p2_11; (do let __k_a_9 ← (do let __k_b_8 ← (do let __k_scrut_7 ← (KayoLift.kLift (__kayo_fn_rule_body_trans body)); (match __k_scrut_7 with | (Option.some (_, «to»)) => (KayoBody.lift (__kayo_fn_state_parts «to»)) | Option.none => (pure ([] : List KExpr)))); pure (KayoConcat.kConcat (KayoConcat.kConcat writes clauses) __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ret)))))))))))) : KayoBody Unit Unit Empty (List KExpr)).run (fun _ => .timeout)
@[expose] def __kayo_fn_item_parts (it : KTopItem) : Outcome (List (String × (List KExpr))) :=
  ((let __k_scrut_0 := (__kayo_fn_unwrapped_pub it); (match __k_scrut_0 with | (KTopItem.Const n _ e) => (pure [(n, [e])]) | (KTopItem.Fn f) => (let p := (__kayo_fn_fn_parts f); (do let __k_lv_3 ← (let __k_scrut_2 := (p).guard; (match __k_scrut_2 with | (Option.some e) => (pure [e]) | Option.none => (pure ([] : List KExpr)))); (let guard := __k_lv_3; (do let __k_lv_8 ← (do let __k_fl_4 ← (pure (p).attrs); let __k_fi_5 ← (pure ([] : List KExpr)); __k_fl_4.foldlM (fun __fold_acc_0 __fold_el_1 => (let a := __fold_el_1; (do let __k_scrut_7 ← (match a with | (KAttr.Decreases e) => (pure (Option.some e)) | _ => (pure Option.none)); (match __k_scrut_7 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_5); (let measure := __k_lv_8; (do let __k_el_11 ← (do let __k_t2_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_block_parts (p).body)); pure (KayoConcat.kConcat (KayoConcat.kConcat guard measure) __k_b_9)); pure ((p).name, __k_t2_10)); pure [__k_el_11])))))) | (KTopItem.Query n _ _ b) => (do let __k_el_13 ← (do let __k_t2_12 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (n, __k_t2_12)); pure [__k_el_13]) | (KTopItem.Machine md) => (do let __k_lv_14 ← (KayoLift.kLift (__kayo_fn_machine_parts md)); (let __k_p1_21 := (__k_lv_14).1; let __k_p2_22 := (__k_lv_14).2; (let n := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let items := __k_p2_24; (do let __k_fl_15 ← (pure items); let __k_fi_16 ← (pure ([] : List (String × (List KExpr)))); __k_fl_15.foldlM (fun __fold_acc_3 __fold_el_4 => (let i := __fold_el_4; (do let __k_scrut_20 ← (match i with | (KMachineItem.Rule (KRuleDecl.Rule r ps rt b wh)) => (do let __k_arg_19 ← (do let __k_t2_18 ← (KayoBody.lift (__kayo_fn_rule_parts (KRuleDecl.Rule r ps rt b wh))); pure ((KayoConcat.kConcat (KayoConcat.kConcat n "::") r), __k_t2_18)); pure (Option.some __k_arg_19)) | _ => (pure Option.none)); (match __k_scrut_20 with | (Option.some __fm_val_5) => (pure (__fold_acc_3 ++ [__fm_val_5])) | Option.none => (pure __fold_acc_3))))) __k_fi_16)))))) | (KTopItem.Effect n hs) => (do let __k_fl_25 ← (pure hs); let __k_fi_26 ← (pure ([] : List (String × (List KExpr)))); __k_fl_25.foldlM (fun __fold_acc_6 __fold_el_7 => (let h := __fold_el_7; (do let __k_scrut_29 ← (match h with | (KHookItem.Law l) => (do let __k_arg_28 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (Option.some __k_arg_28)) | _ => (pure Option.none)); (match __k_scrut_29 with | (Option.some __fm_val_8) => (pure (__fold_acc_6 ++ [__fm_val_8])) | Option.none => (pure __fold_acc_6))))) __k_fi_26) | (KTopItem.Abi n _ ds) => (do let __k_fl_30 ← (pure ds); let __k_fi_31 ← (pure ([] : List (String × (List KExpr)))); __k_fl_30.foldlM (fun __fold_acc_9 __fold_el_10 => (let d := __fold_el_10; (do let __k_scrut_34 ← (match d with | (KAbiItem.Law l) => (do let __k_arg_33 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (Option.some __k_arg_33)) | _ => (pure Option.none)); (match __k_scrut_34 with | (Option.some __fm_val_11) => (pure (__fold_acc_9 ++ [__fm_val_11])) | Option.none => (pure __fold_acc_9))))) __k_fi_31) | (KTopItem.LawGroup n _ ls) => (do let __k_fl_35 ← (pure ls); let __k_fi_36 ← (pure ([] : List (String × (List KExpr)))); __k_fl_35.foldlM (fun __fold_acc_12 __fold_el_13 => (let l := __fold_el_13; (do let __k_e_38 ← (KayoLift.kLift (__kayo_fn_law_group_parts n l)); pure (__fold_acc_12 ++ [__k_e_38])))) __k_fi_36) | (KTopItem.Law l) => (do let __k_el_45 ← (do let __k_t1_40 ← (do let __k_fb_39 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_39).fst); let __k_t2_44 ← (do let __k_el_43 ← (do let __k_arg_42 ← (do let __k_fb_41 ← (KayoLift.kLift (__kayo_fn_law_parts l)); pure (__k_fb_41).snd); KayoLift.kLift (__kayo_fn_law_pred __k_arg_42)); pure [__k_el_43]); pure (__k_t1_40, __k_t2_44)); pure [__k_el_45]) | (KTopItem.Grammar n _ _ ds) => (do let __k_el_47 ← (do let __k_t2_46 ← (KayoBody.lift (__kayo_fn_grammar_parts ds)); pure (n, __k_t2_46)); pure [__k_el_47]) | _ => (pure ([] : List (String × (List KExpr)))))) : KayoBody Unit Unit Empty (List (String × (List KExpr)))).run (fun _ => .timeout)
@[expose] def __kayo_fn_test_parts (t : KTestDecl) : Outcome (String × (List KExpr)) :=
  ((do let __k_lv_0 ← (pure t); (match __k_lv_0 with | KTestDecl.Test __k_cv_6 __k_cv_7 __k_cv_8 => (let n := __k_cv_6; (let wh := __k_cv_7; (let b := __k_cv_8; (do let __k_lv_3 ← (do let __k_fl_1 ← (KayoLift.kLift (__kayo_fn_hook_binds wh)); let __k_fi_2 ← (pure ([] : List KExpr)); __k_fl_1.foldlM (fun acc h => (match h with | (KHookBind.Bind _ _ es r) => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc es) [r])))) __k_fi_2); (let hooks := __k_lv_3; (do let __k_t2_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_block_parts b)); pure (KayoConcat.kConcat hooks __k_b_4)); pure ((KayoConcat.kConcat "test " n), __k_t2_5))))))))) : KayoBody Unit Unit Empty (String × (List KExpr))).run (fun _ => .timeout)
@[expose] def __kayo_fn_recovery_env (env : VerifyEnv) (p : KProgram) : Outcome VerifyEnv :=
  ((do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_11 __k_cv_12 => (let items := __k_cv_11; (let tests := __k_cv_12; (let marked := ({ env with fns := (KayoMap.insert (env).fns "" ({ generics := ([] : List KGenericParam), params := ([] : List KType), ret := KType.Unit, is_fn := false } : FnSig)) } : VerifyEnv); (do let __k_lv_6 ← (do let __k_fl_2 ← (pure items); let __k_fi_3 ← (pure marked); __k_fl_2.foldlM (fun acc it => (do let __k_fl_4 ← (KayoBody.lift (__kayo_fn_item_parts (__kayo_fn_unwrapped_pub it))); let __k_fi_5 ← (pure acc); __k_fl_4.foldlM (fun inner d => (KayoBody.lift (__kayo_fn_declare_unsupported inner (d).snd))) __k_fi_5)) __k_fi_3); (let own := __k_lv_6; (do let __k_fl_7 ← (pure tests); let __k_fi_8 ← (pure own); __k_fl_7.foldlM (fun acc t => (do let __k_arg_10 ← (do let __k_fb_9 ← (KayoBody.lift (__kayo_fn_test_parts t)); pure (__k_fb_9).snd); KayoBody.lift (__kayo_fn_declare_unsupported acc __k_arg_10))) __k_fi_8)))))))) : KayoBody Unit Unit Empty VerifyEnv).run (fun _ => .timeout)
@[expose] def __kayo_fn_elab_calls_in (decls : (List KTopItem)) (p : KProgram) : Outcome (List ElabCall) :=
  ((do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_15 __k_cv_16 => (let items := __k_cv_15; (let tests := __k_cv_16; (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_verify_env decls)); (let env := __k_lv_1; (do let __k_lv_11 ← (do let __k_a_5 ← (do let __k_fl_2 ← (pure items); let __k_fi_3 ← (pure ([] : List (String × (List KExpr)))); __k_fl_2.foldlM (fun acc it => (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_item_parts it)); pure (KayoConcat.kConcat acc __k_b_4))) __k_fi_3); let __k_b_10 ← (do let __k_fl_6 ← (pure tests); let __k_fi_7 ← (pure ([] : List (String × (List KExpr)))); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (do let __k_e_9 ← (KayoBody.lift (__kayo_fn_test_parts t)); pure (__fold_acc_0 ++ [__k_e_9])))) __k_fi_7); pure (KayoConcat.kConcat __k_a_5 __k_b_10)); (let groups := __k_lv_11; (do let __k_fl_12 ← (pure groups); let __k_fi_13 ← (pure ([] : List ElabCall)); __k_fl_12.foldlM (fun acc d => (do let __k_b_14 ← (KayoBody.lift (__kayo_fn_calls_of env (d).fst (d).snd)); pure (KayoConcat.kConcat acc __k_b_14))) __k_fi_13))))))))) : KayoBody Unit Unit Empty (List ElabCall)).run (fun _ => .timeout)
@[expose] def __kayo_fn_elab_calls (p : KProgram) : Outcome (List ElabCall) :=
  ((do let __k_lv_0 ← (pure p); (match __k_lv_0 with | KProgram.Program __k_cv_1 __k_cv_2 => (let items := __k_cv_1; (KayoBody.lift (__kayo_fn_elab_calls_in items p))))) : KayoBody Unit Unit Empty (List ElabCall)).run (fun _ => .timeout)
def __kayo_fn_nat_text (form : NatForm_m7tyforms) : String :=
  Id.run ((do let __k_fl_0 ← (pure (form).terms); let __k_fi_1 ← (pure (toString ((form).constant : Int))); __k_fl_0.foldlM (fun acc t => (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat acc "+") (toString ((t).snd : Int))) "*") (t).fst))) __k_fi_1) : Id String)
@[expose] section
inductive kayo_type_textIn where
  | call_type_text (t : KType)
  | call_types_text (ts : (List KType))
inductive kayo_type_textOut where
  | ret_type_text : String → kayo_type_textOut
  | ret_types_text : String → kayo_type_textOut
abbrev __kayo_req_type_text {ε : Type} (t : KType) : KayoBody kayo_type_textIn kayo_type_textOut ε String :=
  KayoBody.bind (KayoBody.request (.call_type_text t)) fun
    | .ret_type_text v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_types_text {ε : Type} (ts : (List KType)) : KayoBody kayo_type_textIn kayo_type_textOut ε String :=
  KayoBody.bind (KayoBody.request (.call_types_text ts)) fun
    | .ret_types_text v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_type_text (t : KType) : KayoBody kayo_type_textIn kayo_type_textOut Empty String :=
  (match t with | (KType.Unit ) => (pure "Unit") | (KType.Bool ) => (pure "Bool") | (KType.Str ) => (pure "Str") | (KType.Bytes ) => (pure "Bytes") | (KType.U8 ) => (pure "U8") | (KType.U16 ) => (pure "U16") | (KType.U32 ) => (pure "U32") | (KType.U64 ) => (pure "U64") | (KType.I64 ) => (pure "I64") | (KType.U256 ) => (pure "U256") | (KType.Int ) => (pure "Int") | (KType.F32 ) => (pure "F32") | (KType.F64 ) => (pure "F64") | (KType.Named n) => (pure n) | (KType.Generic "#state" (KTypeList.Single m)) => ((__kayo_req_type_text m)) | (KType.Generic n ts) => (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_types_text (__kayo_fn_type_list_vec ts))); pure (KayoConcat.kConcat (KayoConcat.kConcat n "<") __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ">")) | (KType.Tuple a (KTypeList.Cons b rest)) => (do let __k_a_6 ← (do let __k_a_4 ← (do let __k_a_3 ← (do let __k_b_2 ← ((__kayo_req_type_text a)); pure (KayoConcat.kConcat "(" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ",")); let __k_b_5 ← ((__kayo_req_type_text (KType.Tuple b rest))); pure (KayoConcat.kConcat __k_a_4 __k_b_5)); pure (KayoConcat.kConcat __k_a_6 ")")) | (KType.Tuple a ts) => (do let __k_a_8 ← (do let __k_b_7 ← ((__kayo_req_types_text (KayoConcat.kConcat [a] (__kayo_fn_type_list_vec ts)))); pure (KayoConcat.kConcat "(" __k_b_7)); pure (KayoConcat.kConcat __k_a_8 ")")) | (KType.MachineStep m) => (do let __k_a_10 ← (do let __k_b_9 ← ((__kayo_req_type_text m)); pure (KayoConcat.kConcat "Step<" __k_b_9)); pure (KayoConcat.kConcat __k_a_10 ">")) | (KType.MachineTapes m) => (do let __k_a_12 ← (do let __k_b_11 ← ((__kayo_req_type_text m)); pure (KayoConcat.kConcat "Tapes<" __k_b_11)); pure (KayoConcat.kConcat __k_a_12 ">")) | (KType.MachineStates m _) => ((__kayo_req_type_text m)) | _ => (do let __k_scrut_13 ← (KayoLift.kLift (__kayo_fn_nat_form t)); (match __k_scrut_13 with | (Option.some form) => (pure (__kayo_fn_nat_text form)) | Option.none => (pure "?"))))
def __kayo_body_types_text (ts : (List KType)) : KayoBody kayo_type_textIn kayo_type_textOut Empty String :=
  (match ts with | [] => (pure "") | [t] => ((__kayo_req_type_text t)) | (t :: rest) => (do let __k_a_1 ← (do let __k_a_0 ← ((__kayo_req_type_text t)); pure (KayoConcat.kConcat __k_a_0 ",")); let __k_b_2 ← ((__kayo_req_types_text rest)); pure (KayoConcat.kConcat __k_a_1 __k_b_2)))
def kayo_type_text_body : kayo_type_textIn → KayoBody kayo_type_textIn kayo_type_textOut Empty kayo_type_textOut
  | .call_type_text t => do let v ← __kayo_body_type_text t; pure (.ret_type_text v)
  | .call_types_text ts => do let v ← __kayo_body_types_text ts; pure (.ret_types_text v)
def kayo_type_text_step (r : kayo_type_textIn → Outcome kayo_type_textOut) (s : kayo_type_textIn) := (kayo_type_text_body s).run r
theorem kayo_type_text_fuel_mono : FuelMono (runFuel kayo_type_text_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_type_text_body)
theorem kayo_type_text_step_eq (__r : kayo_type_textIn → Outcome kayo_type_textOut) (t : KType) :
    kayo_type_text_step __r (.call_type_text t) =
      KayoProg.run (do let v ← __kayo_body_type_text t; pure (.ret_type_text v)) __r := rfl
abbrev kayo_types_textIn := kayo_type_textIn
abbrev kayo_types_textOut := kayo_type_textOut
abbrev kayo_types_text_step := kayo_type_text_step
theorem kayo_types_text_fuel_mono : FuelMono (runFuel kayo_types_text_step) := kayo_type_text_fuel_mono
theorem kayo_types_text_step_eq (__r : kayo_type_textIn → Outcome kayo_type_textOut) (ts : (List KType)) :
    kayo_types_text_step __r (.call_types_text ts) =
      KayoProg.run (do let v ← __kayo_body_types_text ts; pure (.ret_types_text v)) __r := rfl
def __kayo_fn_type_text_fuel (fuel : Nat) (t : KType) : Outcome String := do
  match ← runFuel kayo_type_text_step fuel (.call_type_text t) with
  | .ret_type_text v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_type_text := @__kayo_fn_type_text_fuel
def __kayo_fn_type_text (t : KType) : Outcome String := __kayo_fn_type_text_fuel defaultFuel t
def __kayo_fn_types_text_fuel (fuel : Nat) (ts : (List KType)) : Outcome String := do
  match ← runFuel kayo_type_text_step fuel (.call_types_text ts) with
  | .ret_types_text v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_types_text := @__kayo_fn_types_text_fuel
def __kayo_fn_types_text (ts : (List KType)) : Outcome String := __kayo_fn_types_text_fuel defaultFuel ts
end
@[expose] def __kayo_fn_elab_calls_text (cs : (List ElabCall)) : Outcome String :=
  ((do let __k_lv_8 ← (do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String (List String))); __k_fl_0.foldlM (fun acc c => (let key := (KayoConcat.kConcat (KayoConcat.kConcat (c).decl "#") (c).callee); (do let __k_v_7 ← (do let __k_b_6 ← (do let __k_el_5 ← (do let __k_a_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_types_text (c).args)); pure (KayoConcat.kConcat "<" __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ">\n")); pure [__k_el_5]); pure (KayoConcat.kConcat (KayoMap.getOr acc key ([] : List String)) __k_b_6)); pure (KayoMap.insert acc key __k_v_7)))) __k_fi_1); (let calls := __k_lv_8; (do let __k_fl_9 ← (pure (calls).entries); let __k_fi_10 ← (pure ""); __k_fl_9.foldlM (fun acc group => (do let __k_fb_14 ← (do let __k_fl_11 ← (pure (group).snd); let __k_fi_12 ← (pure (acc, (0 : Int))); __k_fl_11.foldlM (fun line args => (do let __k_t2_13 ← (KayoLift.kLift (KayoInt.kAdd (line).snd (1 : Int))); pure ((KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (line).fst (group).fst) "#") (toString ((line).snd : Int))) args), __k_t2_13))) __k_fi_12); pure (__k_fb_14).fst)) __k_fi_10))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)

end KayoSpec
