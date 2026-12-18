module
public import Spec.Types
public import Spec.Ast
meta import Lean.Elab.Command

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec
def __kayo_fn_list_contains_str (xs : (List String)) (target : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (h :: t) => (do let __k_if_0 ← (do let __k_l_1 ← (pure h); let __k_r_2 ← (pure target); pure (__k_l_1 == __k_r_2)); if __k_if_0 then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str t target))))
def __kayo_fn_type_list_vec (xs : KTypeList) : (List KType) :=
  (match xs with | (KTypeList.Nil ) => [] | (KTypeList.Single x) => [x] | (KTypeList.Cons x rest) => (x :: (__kayo_fn_type_list_vec rest)))
termination_by structural xs
def __kayo_fn_effect_bind_list_vec (xs : KEffectBindList) : KayoRes (List (String × String)) :=
  (match xs with | (KEffectBindList.Nil ) => (pure ([] : List (String × String))) | (KEffectBindList.One e h) => (do let __k_el_0 ← (do let __k_t1_1 ← (pure e); let __k_t2_2 ← (pure h); pure (__k_t1_1, __k_t2_2)); pure [__k_el_0]) | (KEffectBindList.Single (KEffectBind.Bind e h)) => (do let __k_el_3 ← (do let __k_t1_4 ← (pure e); let __k_t2_5 ← (pure h); pure (__k_t1_4, __k_t2_5)); pure [__k_el_3]) | (KEffectBindList.Cons (KEffectBind.Bind e h) rest) => (do let __k_a_6 ← (do let __k_el_8 ← (do let __k_t1_9 ← (pure e); let __k_t2_10 ← (pure h); pure (__k_t1_9, __k_t2_10)); pure [__k_el_8]); let __k_b_7 ← (KayoLift.kLift (__kayo_fn_effect_bind_list_vec rest)); pure (__k_a_6 ++ __k_b_7)))
termination_by structural xs
def __kayo_fn_bit_field_list_vec (xs : KBitFieldList) : (List KBitField) :=
  (match xs with | (KBitFieldList.Nil ) => [] | (KBitFieldList.Single x) => [x] | (KBitFieldList.Cons x rest) => (x :: (__kayo_fn_bit_field_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_pat_list_unpack (xs : KFieldPatList) : ((List KFieldPat) × Bool) :=
  (match xs with | (KFieldPatList.Nil ) => ([], false) | (KFieldPatList.Rest ) => ([], true) | (KFieldPatList.Single x) => ([x], false) | (KFieldPatList.Cons x rest) => (match (__kayo_fn_field_pat_list_unpack rest) with | (ys, has_rest) => ((x :: ys), has_rest)))
termination_by structural xs
def __kayo_fn_list_pat_elem_list_vec (xs : KListPatElemList) : (List KListPatElem) :=
  (match xs with | (KListPatElemList.Nil ) => [] | (KListPatElemList.Single x) => [x] | (KListPatElemList.Cons x rest) => (x :: (__kayo_fn_list_pat_elem_list_vec rest)))
termination_by structural xs
def __kayo_fn_pat_list_vec (xs : KPatList) : (List KPat) :=
  (match xs with | (KPatList.Nil ) => [] | (KPatList.Single x) => [x] | (KPatList.Cons x rest) => (x :: (__kayo_fn_pat_list_vec rest)))
termination_by structural xs
inductive kayo_escape_canon_str_loopIn where
  | call_escape_canon_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : String)
inductive kayo_escape_canon_str_loopOut where
  | ret_escape_canon_str_loop : String → kayo_escape_canon_str_loopOut
def __kayo_body_escape_canon_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : String) : KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty String :=
  (do let __k_if_0 ← (do let __k_l_1 ← (pure idx); let __k_r_2 ← (pure len); pure (decide (__k_l_1 >= __k_r_2))); if __k_if_0 then (pure acc) else (do let __k_lv_11 ← (do let __k_scrut_5 ← (do let __k_s_3 ← (pure s); let __k_i_4 ← (pure idx); pure (kayoStrByteAt __k_s_3 __k_i_4)); (match __k_scrut_5 with | (Option.some 92) => (pure "\\\\") | (Option.some 34) => (pure "\\\"") | (Option.some 10) => (pure "\\n") | (Option.some 13) => (pure "\\r") | (Option.some 9) => (pure "\\t") | _ => (do let __k_s_6 ← (pure s); let __k_a_7 ← (pure idx); let __k_b_8 ← (do let __k_a_9 ← (pure idx); let __k_b_10 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_9 __k_b_10)); pure (kayoStrSlice __k_s_6 __k_a_7 __k_b_8)))); (let piece := __k_lv_11; (do let __k_arg_13 ← (do let __k_a_14 ← (pure idx); let __k_b_15 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_14 __k_b_15)); let __k_arg_17 ← (do let __k_c1_18 ← (pure acc); let __k_c2_19 ← (pure piece); pure (KayoConcat.kConcat __k_c1_18 __k_c2_19)); (do let __ans ← KayoBody.request (.call_escape_canon_str_loop s __k_arg_13 len __k_arg_17); match __ans with | .ret_escape_canon_str_loop v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))))
def kayo_escape_canon_str_loop_body : kayo_escape_canon_str_loopIn → KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty kayo_escape_canon_str_loopOut
  | .call_escape_canon_str_loop s idx len acc => do let v ← __kayo_body_escape_canon_str_loop s idx len acc; pure (.ret_escape_canon_str_loop v)
def kayo_escape_canon_str_loop_step (r : kayo_escape_canon_str_loopIn → Outcome kayo_escape_canon_str_loopOut) (s : kayo_escape_canon_str_loopIn) := (kayo_escape_canon_str_loop_body s).run r
theorem kayo_escape_canon_str_loop_fuel_mono : FuelMono (runFuel kayo_escape_canon_str_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_escape_canon_str_loop_body)
def __kayo_fn_escape_canon_str_loop_fuel (fuel : Nat) (s : String) (idx : UInt64) (len : UInt64) (acc : String) : Outcome String := do
  match ← runFuel kayo_escape_canon_str_loop_step fuel (.call_escape_canon_str_loop s idx len acc) with
  | .ret_escape_canon_str_loop v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_escape_canon_str_loop (s : String) (idx : UInt64) (len : UInt64) (acc : String) : Outcome String := __kayo_fn_escape_canon_str_loop_fuel defaultFuel s idx len acc
def __kayo_fn_join_strs (xs : (List String)) (sep : String) : KayoRes String :=
  (match xs with | [] => (pure "") | [x] => (pure x) | (x :: rest) => (do let __k_c1_0 ← (do let __k_c1_2 ← (pure x); let __k_c2_3 ← (pure sep); pure (KayoConcat.kConcat __k_c1_2 __k_c2_3)); let __k_c2_1 ← (KayoLift.kLift (__kayo_fn_join_strs rest sep)); pure (KayoConcat.kConcat __k_c1_0 __k_c2_1)))
inductive kayo_format_bytes_decIn where
  | call_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String))
inductive kayo_format_bytes_decOut where
  | ret_format_bytes_dec : String → kayo_format_bytes_decOut
def __kayo_body_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty String :=
  (do let __k_if_0 ← (do let __k_l_1 ← (pure idx); let __k_r_2 ← (pure len); pure (decide (__k_l_1 >= __k_r_2))); if __k_if_0 then (do let __k_arg_4 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs acc __k_arg_4)) else (do let __k_lv_8 ← (do let __k_b_5 ← (pure bs); let __k_i_6 ← (pure idx); let __k_d_7 ← (pure (0 : UInt8)); pure (KayoBytes.getOr __k_b_5 __k_i_6 __k_d_7)); (let b := __k_lv_8; (do let __k_arg_10 ← (do let __k_a_11 ← (pure idx); let __k_b_12 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_11 __k_b_12)); let __k_arg_14 ← (do let __k_l_15 ← (pure acc); let __k_e_16 ← (do let __k_w0_17 ← (pure b); pure (toString (__k_w0_17 : UInt8))); pure (__k_l_15 ++ [__k_e_16])); (do let __ans ← KayoBody.request (.call_format_bytes_dec bs __k_arg_10 len __k_arg_14); match __ans with | .ret_format_bytes_dec v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))))
def kayo_format_bytes_dec_body : kayo_format_bytes_decIn → KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty kayo_format_bytes_decOut
  | .call_format_bytes_dec bs idx len acc => do let v ← __kayo_body_format_bytes_dec bs idx len acc; pure (.ret_format_bytes_dec v)
def kayo_format_bytes_dec_step (r : kayo_format_bytes_decIn → Outcome kayo_format_bytes_decOut) (s : kayo_format_bytes_decIn) := (kayo_format_bytes_dec_body s).run r
theorem kayo_format_bytes_dec_fuel_mono : FuelMono (runFuel kayo_format_bytes_dec_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_bytes_dec_body)
def __kayo_fn_format_bytes_dec_fuel (fuel : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := do
  match ← runFuel kayo_format_bytes_dec_step fuel (.call_format_bytes_dec bs idx len acc) with
  | .ret_format_bytes_dec v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := __kayo_fn_format_bytes_dec_fuel defaultFuel bs idx len acc
inductive kayo_format_val_listIn where
  | call_format_val_list (xs : (List KVal))
  | call_format_set_entries (entries : (List (KVal × Bool)))
  | call_format_struct_fields (entries : (List (String × KVal)))
  | call_format_pool_item (v : KVal)
  | call_format_pool_entries (entries : (List (Int × KVal)))
  | call_format_ntuple (xs : (List KVal))
  | call_format_map_entries (entries : (List (KVal × KVal)))
  | call_format_val (v : KVal)
inductive kayo_format_val_listOut where
  | ret_format_val_list : String → kayo_format_val_listOut
  | ret_format_set_entries : String → kayo_format_val_listOut
  | ret_format_struct_fields : String → kayo_format_val_listOut
  | ret_format_pool_item : String → kayo_format_val_listOut
  | ret_format_pool_entries : String → kayo_format_val_listOut
  | ret_format_ntuple : String → kayo_format_val_listOut
  | ret_format_map_entries : String → kayo_format_val_listOut
  | ret_format_val : String → kayo_format_val_listOut
def __kayo_body_format_val_list (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure xs); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __map_acc_0 __map_el_1 => (do let __k_lv_3 ← (pure __map_el_1); (let v := __k_lv_3; (do let __k_l_4 ← (pure __map_acc_0); let __k_e_5 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_7 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_7))
def __kayo_body_format_set_entries (entries : (List (KVal × Bool))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __map_acc_6 __map_el_7 => (do let __k_lv_3 ← (pure __map_el_7); (let p := __k_lv_3; (do let __k_l_4 ← (pure __map_acc_6); let __k_e_5 ← (match p with | (k, _) => ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_7 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_7))
def __kayo_body_format_struct_fields (entries : (List (String × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __map_acc_2 __map_el_3 => (do let __k_lv_3 ← (pure __map_el_3); (let p := __k_lv_3; (do let __k_l_4 ← (pure __map_acc_2); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← (pure k); let __k_c2_9 ← (pure ": "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_11 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_11))
def __kayo_body_format_pool_item (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.List steps) => (do let __k_scrut_1 ← (do let __k_l_0 ← (pure steps); pure __k_l_0.reverse); (match __k_scrut_1 with | ((KVal.Step mname tps st _) :: _) => (match st with | (KVal.Unit ) => (do let __k_c1_2 ← (do let __k_c1_4 ← (do let __k_c1_6 ← (do let __k_c1_8 ← (pure "struct("); let __k_c2_9 ← (pure mname); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← (pure "__Inst{"); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7)); let __k_c2_5 ← (do let __k_arg_10 ← (do let __k_m_11 ← (pure tps); pure __k_m_11.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_10); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_4 __k_c2_5)); let __k_c2_3 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_2 __k_c2_3)) | (KVal.Ctor en vn _) => (do let __k_lv_20 ← (do let __k_m_12 ← (pure tps); let __k_k_13 ← (pure "__state"); let __k_v_14 ← (do let __k_ca_15 ← (do let __k_c1_16 ← (pure en); let __k_c2_17 ← (pure "__State"); pure (KayoConcat.kConcat __k_c1_16 __k_c2_17)); let __k_ca_18 ← (pure vn); let __k_ca_19 ← (pure ([] : List KVal)); pure (KVal.Ctor __k_ca_15 __k_ca_18 __k_ca_19)); pure (KayoMap.insert __k_m_12 __k_k_13 __k_v_14)); (let with_st := __k_lv_20; (do let __k_c1_21 ← (do let __k_c1_23 ← (do let __k_c1_25 ← (do let __k_c1_27 ← (pure "struct("); let __k_c2_28 ← (pure mname); pure (KayoConcat.kConcat __k_c1_27 __k_c2_28)); let __k_c2_26 ← (pure "__Inst{"); pure (KayoConcat.kConcat __k_c1_25 __k_c2_26)); let __k_c2_24 ← (do let __k_arg_29 ← (do let __k_m_30 ← (pure with_st); pure __k_m_30.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_29); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_23 __k_c2_24)); let __k_c2_22 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_21 __k_c2_22)))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch"))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))) | _ => ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")))
def __kayo_body_format_pool_entries (entries : (List (Int × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __map_acc_8 __map_el_9 => (do let __k_lv_3 ← (pure __map_el_9); (let p := __k_lv_3; (do let __k_l_4 ← (pure __map_acc_8); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← (do let __k_c1_10 ← (pure "int("); let __k_c2_11 ← (do let __k_iv_12 ← (pure k); pure (toString (__k_iv_12 : Int))); pure (KayoConcat.kConcat __k_c1_10 __k_c2_11)); let __k_c2_9 ← (pure ") => "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_pool_item v); match __ans with | .ret_format_pool_item v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_14 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_14))
def __kayo_body_format_ntuple (xs : (List KVal)) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match xs with | [] => (pure "unit") | [x] => ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (x :: rest) => (do let __k_c1_1 ← (do let __k_c1_3 ← (do let __k_c1_5 ← (do let __k_c1_7 ← (pure "tuple("); let __k_c2_8 ← ((do let __ans ← KayoBody.request (.call_format_val x); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_7 __k_c2_8)); let __k_c2_6 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_5 __k_c2_6)); let __k_c2_4 ← ((do let __ans ← KayoBody.request (.call_format_ntuple rest); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_3 __k_c2_4)); let __k_c2_2 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_1 __k_c2_2)))
def __kayo_body_format_map_entries (entries : (List (KVal × KVal))) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (do let __k_arg_0 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (pure ([] : List String)); __k_fl_1.foldlM (fun __map_acc_4 __map_el_5 => (do let __k_lv_3 ← (pure __map_el_5); (let p := __k_lv_3; (do let __k_l_4 ← (pure __map_acc_4); let __k_e_5 ← (match p with | (k, v) => (do let __k_c1_6 ← (do let __k_c1_8 ← ((do let __ans ← KayoBody.request (.call_format_val k); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_c2_9 ← (pure " => "); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← ((do let __ans ← KayoBody.request (.call_format_val v); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7))); pure (__k_l_4 ++ [__k_e_5]))))) __k_fi_2); let __k_arg_12 ← (pure ", "); KayoLift.kLift (__kayo_fn_join_strs __k_arg_0 __k_arg_12))
def __kayo_body_format_val (v : KVal) : KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty String :=
  (match v with | (KVal.Unit ) => (pure "unit") | (KVal.Bool b) => (do let __k_if_0 ← (pure b); if __k_if_0 then (pure "bool(true)") else (pure "bool(false)")) | (KVal.Int _ n) => (do let __k_c1_1 ← (do let __k_c1_3 ← (pure "int("); let __k_c2_4 ← (do let __k_iv_5 ← (pure n); pure (toString (__k_iv_5 : Int))); pure (KayoConcat.kConcat __k_c1_3 __k_c2_4)); let __k_c2_2 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_1 __k_c2_2)) | (KVal.U256Val u) => (do let __k_c1_6 ← (do let __k_c1_8 ← (pure "int("); let __k_c2_9 ← (do let __k_w0_10 ← (pure u); pure (KayoU256.toStr __k_w0_10)); pure (KayoConcat.kConcat __k_c1_8 __k_c2_9)); let __k_c2_7 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_6 __k_c2_7)) | (KVal.Str s) => (do let __k_c1_11 ← (do let __k_c1_13 ← (pure "str(\""); let __k_c2_14 ← (do let __k_arg_16 ← (pure (0 : UInt64)); let __k_arg_17 ← (do let __k_s_18 ← (pure s); pure (UInt64.ofNat __k_s_18.utf8ByteSize)); let __k_arg_19 ← (pure ""); KayoBody.lift (__kayo_fn_escape_canon_str_loop s __k_arg_16 __k_arg_17 __k_arg_19)); pure (KayoConcat.kConcat __k_c1_13 __k_c2_14)); let __k_c2_12 ← (pure "\")"); pure (KayoConcat.kConcat __k_c1_11 __k_c2_12)) | (KVal.Bytes bs) => (do let __k_c1_20 ← (do let __k_c1_22 ← (pure "bytes(["); let __k_c2_23 ← (do let __k_arg_25 ← (pure (0 : UInt64)); let __k_arg_26 ← (do let __k_b_27 ← (pure bs); pure (KayoBytes.len __k_b_27)); let __k_arg_28 ← (pure ([] : List String)); KayoBody.lift (__kayo_fn_format_bytes_dec bs __k_arg_25 __k_arg_26 __k_arg_28)); pure (KayoConcat.kConcat __k_c1_22 __k_c2_23)); let __k_c2_21 ← (pure "])"); pure (KayoConcat.kConcat __k_c1_20 __k_c2_21)) | (KVal.NoneVal ) => (pure "none") | (KVal.SomeVal inner) => (do let __k_c1_29 ← (do let __k_c1_31 ← (pure "some("); let __k_c2_32 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_31 __k_c2_32)); let __k_c2_30 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_29 __k_c2_30)) | (KVal.OkVal inner) => (do let __k_c1_34 ← (do let __k_c1_36 ← (pure "ok("); let __k_c2_37 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_36 __k_c2_37)); let __k_c2_35 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_34 __k_c2_35)) | (KVal.ErrVal inner) => (do let __k_c1_39 ← (do let __k_c1_41 ← (pure "err("); let __k_c2_42 ← ((do let __ans ← KayoBody.request (.call_format_val inner); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_41 __k_c2_42)); let __k_c2_40 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_39 __k_c2_40)) | (KVal.Tuple a b) => (do let __k_c1_44 ← (do let __k_c1_46 ← (do let __k_c1_48 ← (do let __k_c1_50 ← (pure "tuple("); let __k_c2_51 ← ((do let __ans ← KayoBody.request (.call_format_val a); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_50 __k_c2_51)); let __k_c2_49 ← (pure ", "); pure (KayoConcat.kConcat __k_c1_48 __k_c2_49)); let __k_c2_47 ← ((do let __ans ← KayoBody.request (.call_format_val b); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_46 __k_c2_47)); let __k_c2_45 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_44 __k_c2_45)) | (KVal.NTuple xs) => ((do let __ans ← KayoBody.request (.call_format_ntuple xs); match __ans with | .ret_format_ntuple v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")) | (KVal.List xs) => (do let __k_c1_55 ← (do let __k_c1_57 ← (pure "list(["); let __k_c2_58 ← ((do let __ans ← KayoBody.request (.call_format_val_list xs); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_57 __k_c2_58)); let __k_c2_56 ← (pure "])"); pure (KayoConcat.kConcat __k_c1_55 __k_c2_56)) | (KVal.Map m) => (do let __k_c1_60 ← (do let __k_c1_62 ← (pure "map({"); let __k_c2_63 ← (do let __k_arg_64 ← (do let __k_m_65 ← (pure m); pure __k_m_65.entries); (do let __ans ← KayoBody.request (.call_format_map_entries __k_arg_64); match __ans with | .ret_format_map_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_62 __k_c2_63)); let __k_c2_61 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_60 __k_c2_61)) | (KVal.Set s) => (do let __k_c1_66 ← (do let __k_c1_68 ← (pure "set({"); let __k_c2_69 ← (do let __k_arg_70 ← (do let __k_m_71 ← (pure s); pure __k_m_71.entries); (do let __ans ← KayoBody.request (.call_format_set_entries __k_arg_70); match __ans with | .ret_format_set_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_68 __k_c2_69)); let __k_c2_67 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_66 __k_c2_67)) | (KVal.Struct name fs) => (do let __k_c1_72 ← (do let __k_c1_74 ← (do let __k_c1_76 ← (do let __k_c1_78 ← (pure "struct("); let __k_c2_79 ← (pure name); pure (KayoConcat.kConcat __k_c1_78 __k_c2_79)); let __k_c2_77 ← (pure "{"); pure (KayoConcat.kConcat __k_c1_76 __k_c2_77)); let __k_c2_75 ← (do let __k_arg_80 ← (do let __k_m_81 ← (pure fs); pure __k_m_81.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_80); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_74 __k_c2_75)); let __k_c2_73 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_72 __k_c2_73)) | (KVal.Ctor en vn args) => (do let __k_if_82 ← (do let __k_l_83 ← (do let __k_l_85 ← (pure args); pure (UInt64.ofNat __k_l_85.length)); let __k_r_84 ← (pure (0 : UInt64)); pure (__k_l_83 == __k_r_84)); if __k_if_82 then (do let __k_c1_86 ← (do let __k_c1_88 ← (do let __k_c1_90 ← (do let __k_c1_92 ← (pure "ctor("); let __k_c2_93 ← (pure en); pure (KayoConcat.kConcat __k_c1_92 __k_c2_93)); let __k_c2_91 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_90 __k_c2_91)); let __k_c2_89 ← (pure vn); pure (KayoConcat.kConcat __k_c1_88 __k_c2_89)); let __k_c2_87 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_86 __k_c2_87)) else (do let __k_c1_94 ← (do let __k_c1_96 ← (do let __k_c1_98 ← (do let __k_c1_100 ← (do let __k_c1_102 ← (do let __k_c1_104 ← (pure "ctor("); let __k_c2_105 ← (pure en); pure (KayoConcat.kConcat __k_c1_104 __k_c2_105)); let __k_c2_103 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_102 __k_c2_103)); let __k_c2_101 ← (pure vn); pure (KayoConcat.kConcat __k_c1_100 __k_c2_101)); let __k_c2_99 ← (pure "("); pure (KayoConcat.kConcat __k_c1_98 __k_c2_99)); let __k_c2_97 ← ((do let __ans ← KayoBody.request (.call_format_val_list args); match __ans with | .ret_format_val_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_96 __k_c2_97)); let __k_c2_95 ← (pure "))"); pure (KayoConcat.kConcat __k_c1_94 __k_c2_95))) | (KVal.CtorStruct en vn fs) => (do let __k_c1_107 ← (do let __k_c1_109 ← (do let __k_c1_111 ← (do let __k_c1_113 ← (do let __k_c1_115 ← (do let __k_c1_117 ← (pure "ctor_struct("); let __k_c2_118 ← (pure en); pure (KayoConcat.kConcat __k_c1_117 __k_c2_118)); let __k_c2_116 ← (pure "::"); pure (KayoConcat.kConcat __k_c1_115 __k_c2_116)); let __k_c2_114 ← (pure vn); pure (KayoConcat.kConcat __k_c1_113 __k_c2_114)); let __k_c2_112 ← (pure "{"); pure (KayoConcat.kConcat __k_c1_111 __k_c2_112)); let __k_c2_110 ← (do let __k_arg_119 ← (do let __k_m_120 ← (pure fs); pure __k_m_120.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_119); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_109 __k_c2_110)); let __k_c2_108 ← (pure "})"); pure (KayoConcat.kConcat __k_c1_107 __k_c2_108)) | (KVal.Step m tps st ev) => (do let __k_c1_121 ← (do let __k_c1_123 ← (do let __k_c1_125 ← (do let __k_c1_127 ← (do let __k_c1_129 ← (do let __k_c1_131 ← (do let __k_c1_133 ← (do let __k_c1_135 ← (pure "step("); let __k_c2_136 ← (pure m); pure (KayoConcat.kConcat __k_c1_135 __k_c2_136)); let __k_c2_134 ← (pure ", state="); pure (KayoConcat.kConcat __k_c1_133 __k_c2_134)); let __k_c2_132 ← ((do let __ans ← KayoBody.request (.call_format_val st); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_131 __k_c2_132)); let __k_c2_130 ← (pure ", tapes={"); pure (KayoConcat.kConcat __k_c1_129 __k_c2_130)); let __k_c2_128 ← (do let __k_arg_138 ← (do let __k_m_139 ← (pure tps); pure __k_m_139.entries); (do let __ans ← KayoBody.request (.call_format_struct_fields __k_arg_138); match __ans with | .ret_format_struct_fields v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_127 __k_c2_128)); let __k_c2_126 ← (pure "}, event="); pure (KayoConcat.kConcat __k_c1_125 __k_c2_126)); let __k_c2_124 ← ((do let __ans ← KayoBody.request (.call_format_val ev); match __ans with | .ret_format_val v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_123 __k_c2_124)); let __k_c2_122 ← (pure ")"); pure (KayoConcat.kConcat __k_c1_121 __k_c2_122)) | (KVal.Pool m next_id items) => (do let __k_c1_141 ← (do let __k_c1_143 ← (do let __k_c1_145 ← (do let __k_c1_147 ← (do let __k_c1_149 ← (do let __k_c1_151 ← (pure "struct(Pool__"); let __k_c2_152 ← (pure m); pure (KayoConcat.kConcat __k_c1_151 __k_c2_152)); let __k_c2_150 ← (pure "{items: map({"); pure (KayoConcat.kConcat __k_c1_149 __k_c2_150)); let __k_c2_148 ← (do let __k_arg_153 ← (do let __k_m_154 ← (pure items); pure __k_m_154.entries); (do let __ans ← KayoBody.request (.call_format_pool_entries __k_arg_153); match __ans with | .ret_format_pool_entries v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KayoConcat.kConcat __k_c1_147 __k_c2_148)); let __k_c2_146 ← (pure "}), next_id: int("); pure (KayoConcat.kConcat __k_c1_145 __k_c2_146)); let __k_c2_144 ← (do let __k_iv_155 ← (pure next_id); pure (toString (__k_iv_155 : Int))); pure (KayoConcat.kConcat __k_c1_143 __k_c2_144)); let __k_c2_142 ← (pure ")})"); pure (KayoConcat.kConcat __k_c1_141 __k_c2_142)) | (KVal.Closure _ _ _) => (pure "closure"))
def kayo_format_val_list_body : kayo_format_val_listIn → KayoBody kayo_format_val_listIn kayo_format_val_listOut Empty kayo_format_val_listOut
  | .call_format_val_list xs => do let v ← __kayo_body_format_val_list xs; pure (.ret_format_val_list v)
  | .call_format_set_entries entries => do let v ← __kayo_body_format_set_entries entries; pure (.ret_format_set_entries v)
  | .call_format_struct_fields entries => do let v ← __kayo_body_format_struct_fields entries; pure (.ret_format_struct_fields v)
  | .call_format_pool_item v => do let v ← __kayo_body_format_pool_item v; pure (.ret_format_pool_item v)
  | .call_format_pool_entries entries => do let v ← __kayo_body_format_pool_entries entries; pure (.ret_format_pool_entries v)
  | .call_format_ntuple xs => do let v ← __kayo_body_format_ntuple xs; pure (.ret_format_ntuple v)
  | .call_format_map_entries entries => do let v ← __kayo_body_format_map_entries entries; pure (.ret_format_map_entries v)
  | .call_format_val v => do let v ← __kayo_body_format_val v; pure (.ret_format_val v)
def kayo_format_val_list_step (r : kayo_format_val_listIn → Outcome kayo_format_val_listOut) (s : kayo_format_val_listIn) := (kayo_format_val_list_body s).run r
theorem kayo_format_val_list_fuel_mono : FuelMono (runFuel kayo_format_val_list_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_val_list_body)
def __kayo_fn_format_val_list_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val_list xs) with
  | .ret_format_val_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val_list (xs : (List KVal)) : Outcome String := __kayo_fn_format_val_list_fuel defaultFuel xs
def __kayo_fn_format_set_entries_fuel (fuel : Nat) (entries : (List (KVal × Bool))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_set_entries entries) with
  | .ret_format_set_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_set_entries (entries : (List (KVal × Bool))) : Outcome String := __kayo_fn_format_set_entries_fuel defaultFuel entries
def __kayo_fn_format_struct_fields_fuel (fuel : Nat) (entries : (List (String × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_struct_fields entries) with
  | .ret_format_struct_fields v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_struct_fields (entries : (List (String × KVal))) : Outcome String := __kayo_fn_format_struct_fields_fuel defaultFuel entries
def __kayo_fn_format_pool_item_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_item v) with
  | .ret_format_pool_item v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_item (v : KVal) : Outcome String := __kayo_fn_format_pool_item_fuel defaultFuel v
def __kayo_fn_format_pool_entries_fuel (fuel : Nat) (entries : (List (Int × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_pool_entries entries) with
  | .ret_format_pool_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_pool_entries (entries : (List (Int × KVal))) : Outcome String := __kayo_fn_format_pool_entries_fuel defaultFuel entries
def __kayo_fn_format_ntuple_fuel (fuel : Nat) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_ntuple xs) with
  | .ret_format_ntuple v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_ntuple (xs : (List KVal)) : Outcome String := __kayo_fn_format_ntuple_fuel defaultFuel xs
def __kayo_fn_format_map_entries_fuel (fuel : Nat) (entries : (List (KVal × KVal))) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_map_entries entries) with
  | .ret_format_map_entries v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_map_entries (entries : (List (KVal × KVal))) : Outcome String := __kayo_fn_format_map_entries_fuel defaultFuel entries
def __kayo_fn_format_val_fuel (fuel : Nat) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_val_list_step fuel (.call_format_val v) with
  | .ret_format_val v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_format_val (v : KVal) : Outcome String := __kayo_fn_format_val_fuel defaultFuel v
def __kayo_fn_param_list_vec (xs : KParamList) : (List KParam) :=
  (match xs with | (KParamList.Nil ) => [] | (KParamList.Single x) => [x] | (KParamList.Cons x rest) => (x :: (__kayo_fn_param_list_vec rest)))
termination_by structural xs
def __kayo_fn_expr_list_vec (xs : KExprList) : (List KExpr) :=
  (match xs with | (KExprList.Nil ) => [] | (KExprList.Single x) => [x] | (KExprList.Cons x rest) => (x :: (__kayo_fn_expr_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_decl_list_vec (xs : KFieldDeclList) : (List KFieldDecl) :=
  (match xs with | (KFieldDeclList.Nil ) => [] | (KFieldDeclList.Single x) => [x] | (KFieldDeclList.Cons x rest) => (x :: (__kayo_fn_field_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_field_init_list_vec (xs : KFieldInitList) : (List KFieldInit) :=
  (match xs with | (KFieldInitList.Nil ) => [] | (KFieldInitList.Single x) => [x] | (KFieldInitList.Cons x rest) => (x :: (__kayo_fn_field_init_list_vec rest)))
termination_by structural xs
def __kayo_fn_match_arm_list_vec (xs : KMatchArmList) : (List KMatchArm) :=
  (match xs with | (KMatchArmList.Nil ) => [] | (KMatchArmList.Single x) => [x] | (KMatchArmList.Cons x rest) => (x :: (__kayo_fn_match_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_handle_arm_list_vec (xs : KHandleArmList) : (List KHandleArm) :=
  (match xs with | (KHandleArmList.Nil ) => [] | (KHandleArmList.Single x) => [x] | (KHandleArmList.Cons x rest) => (x :: (__kayo_fn_handle_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_list_elem_list_vec (xs : KListElemList) : (List KListElem) :=
  (match xs with | (KListElemList.Nil ) => [] | (KListElemList.Single x) => [x] | (KListElemList.Cons x rest) => (x :: (__kayo_fn_list_elem_list_vec rest)))
termination_by structural xs
def __kayo_fn_mapping_arm_list_vec (xs : KMappingArmList) : (List KMappingArm) :=
  (match xs with | (KMappingArmList.Nil ) => [] | (KMappingArmList.Single x) => [x] | (KMappingArmList.Cons x rest) => (x :: (__kayo_fn_mapping_arm_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_diff_list_vec (xs : KTapeDiffList) : (List KTapeDiff) :=
  (match xs with | (KTapeDiffList.Nil ) => [] | (KTapeDiffList.Single x) => [x] | (KTapeDiffList.Cons x rest) => (x :: (__kayo_fn_tape_diff_list_vec rest)))
termination_by structural xs
def __kayo_fn_tape_or_init_list_vec (xs : KTapeOrInitList) : (List KTapeOrInit) :=
  (match xs with | (KTapeOrInitList.Nil ) => [] | (KTapeOrInitList.Single x) => [x] | (KTapeOrInitList.Cons x rest) => (x :: (__kayo_fn_tape_or_init_list_vec rest)))
termination_by structural xs
inductive kayo_list_elem_to_patIn where
  | call_list_elem_to_pat (el : KListElem)
  | call_list_elems_to_pat_list (xs : KListElemList)
  | call_inits_to_field_pat_list (xs : KFieldInitList)
  | call_exprs_to_pat_list (xs : KExprList)
  | call_expr_to_pat (e : KExpr)
inductive kayo_list_elem_to_patOut where
  | ret_list_elem_to_pat : KListPatElem → kayo_list_elem_to_patOut
  | ret_list_elems_to_pat_list : KListPatElemList → kayo_list_elem_to_patOut
  | ret_inits_to_field_pat_list : KFieldPatList → kayo_list_elem_to_patOut
  | ret_exprs_to_pat_list : KPatList → kayo_list_elem_to_patOut
  | ret_expr_to_pat : KPat → kayo_list_elem_to_patOut
def __kayo_body_list_elem_to_pat (el : KListElem) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElem :=
  (match el with | (KListElem.Expr e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElem.Elem __k_ca_0)) | (KListElem.Spread r) => (do let __k_ca_2 ← (pure r); pure (KListPatElem.RestBind __k_ca_2)))
def __kayo_body_list_elems_to_pat_list (xs : KListElemList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KListPatElemList :=
  (match xs with | (KListElemList.Nil ) => (pure KListPatElemList.Nil) | (KListElemList.Single el) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Single __k_ca_0)) | (KListElemList.Cons el rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_list_elem_to_pat el); match __ans with | .ret_list_elem_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list rest); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KListPatElemList.Cons __k_ca_2 __k_ca_4)))
def __kayo_body_inits_to_field_pat_list (xs : KFieldInitList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KFieldPatList :=
  (match xs with | (KFieldInitList.Nil ) => (pure KFieldPatList.Nil) | (KFieldInitList.Single fi) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_0 ← (do let __k_ca_1 ← (pure n); pure (KFieldPat.Shorthand __k_ca_1)); pure (KFieldPatList.Single __k_ca_0)) | (KFieldInit.Init n e) => (do let __k_ca_2 ← (do let __k_ca_3 ← (pure n); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field __k_ca_3 __k_ca_4)); pure (KFieldPatList.Single __k_ca_2)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)) | (KFieldInitList.Cons fi rest) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_6 ← (do let __k_ca_7 ← (pure n); pure (KFieldPat.Shorthand __k_ca_7)); let __k_ca_8 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons __k_ca_6 __k_ca_8)) | (KFieldInit.Init n e) => (do let __k_ca_10 ← (do let __k_ca_11 ← (pure n); let __k_ca_12 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPat.Field __k_ca_11 __k_ca_12)); let __k_ca_14 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list rest); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KFieldPatList.Cons __k_ca_10 __k_ca_14)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)))
def __kayo_body_exprs_to_pat_list (xs : KExprList) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPatList :=
  (match xs with | (KExprList.Nil ) => (pure KPatList.Nil) | (KExprList.Single e) => (do let __k_ca_0 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Single __k_ca_0)) | (KExprList.Cons e rest) => (do let __k_ca_2 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat e); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_4 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPatList.Cons __k_ca_2 __k_ca_4)))
def __kayo_body_expr_to_pat (e : KExpr) : KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty KPat :=
  (match e with | (KExpr.Var x) => (do let __k_ca_0 ← (pure x); pure (KPat.Var __k_ca_0)) | (KExpr.IntLit n) => (do let __k_if_1 ← (do let __k_l_2 ← (pure n); let __k_r_3 ← (do let __k_w0_4 ← (pure (170141183460469231731687303715884105727 : Int)); pure (kayoIntToU256 __k_w0_4)); pure (decide (__k_l_2 <= __k_r_3))); if __k_if_1 then (do let __k_ca_5 ← (do let __k_w0_6 ← (pure n); pure (((Int.ofNat __k_w0_6.val + 2^127) % 2^128) - 2^127)); pure (KPat.IntLit __k_ca_5)) else (do let __k_ca_7 ← (do let __k_w0_8 ← (pure n); pure (KayoU256.toHex __k_w0_8)); pure (KPat.HexLit __k_ca_7))) | (KExpr.HexLit s) => (do let __k_ca_9 ← (pure s); pure (KPat.HexLit __k_ca_9)) | (KExpr.BoolTrue ) => (pure KPat.BoolTrue) | (KExpr.BoolFalse ) => (pure KPat.BoolFalse) | (KExpr.StrLit s) => (do let __k_ca_10 ← (pure s); pure (KPat.StrLit __k_ca_10)) | (KExpr.Unit ) => (pure KPat.Unit) | (KExpr.QualPath en vn) => (do let __k_ca_11 ← (pure en); let __k_ca_12 ← (pure vn); pure (KPat.CtorUnit __k_ca_11 __k_ca_12)) | (KExpr.QualCall en vn args) => (do let __k_ca_13 ← (pure en); let __k_ca_14 ← (pure vn); let __k_ca_15 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list args); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorTuple __k_ca_13 __k_ca_14 __k_ca_15)) | (KExpr.QualStruct en vn fs) => (do let __k_ca_17 ← (pure en); let __k_ca_18 ← (pure vn); let __k_ca_19 ← ((do let __ans ← KayoBody.request (.call_inits_to_field_pat_list fs); match __ans with | .ret_inits_to_field_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.CtorStruct __k_ca_17 __k_ca_18 __k_ca_19)) | (KExpr.Tuple a rest) => (do let __k_ca_21 ← ((do let __ans ← KayoBody.request (.call_expr_to_pat a); match __ans with | .ret_expr_to_pat v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); let __k_ca_23 ← ((do let __ans ← KayoBody.request (.call_exprs_to_pat_list rest); match __ans with | .ret_exprs_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.Tuple __k_ca_21 __k_ca_23)) | (KExpr.List es) => (do let __k_ca_25 ← ((do let __ans ← KayoBody.request (.call_list_elems_to_pat_list es); match __ans with | .ret_list_elems_to_pat_list v => pure v | _ => KayoLift.kRefuse "invalid-dispatch")); pure (KPat.List __k_ca_25)) | _ => (pure KPat.Wild))
def kayo_list_elem_to_pat_body : kayo_list_elem_to_patIn → KayoBody kayo_list_elem_to_patIn kayo_list_elem_to_patOut Empty kayo_list_elem_to_patOut
  | .call_list_elem_to_pat el => do let v ← __kayo_body_list_elem_to_pat el; pure (.ret_list_elem_to_pat v)
  | .call_list_elems_to_pat_list xs => do let v ← __kayo_body_list_elems_to_pat_list xs; pure (.ret_list_elems_to_pat_list v)
  | .call_inits_to_field_pat_list xs => do let v ← __kayo_body_inits_to_field_pat_list xs; pure (.ret_inits_to_field_pat_list v)
  | .call_exprs_to_pat_list xs => do let v ← __kayo_body_exprs_to_pat_list xs; pure (.ret_exprs_to_pat_list v)
  | .call_expr_to_pat e => do let v ← __kayo_body_expr_to_pat e; pure (.ret_expr_to_pat v)
def kayo_list_elem_to_pat_step (r : kayo_list_elem_to_patIn → Outcome kayo_list_elem_to_patOut) (s : kayo_list_elem_to_patIn) := (kayo_list_elem_to_pat_body s).run r
theorem kayo_list_elem_to_pat_fuel_mono : FuelMono (runFuel kayo_list_elem_to_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_list_elem_to_pat_body)
def __kayo_fn_list_elem_to_pat_fuel (fuel : Nat) (el : KListElem) : Outcome KListPatElem := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elem_to_pat el) with
  | .ret_list_elem_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elem_to_pat (el : KListElem) : Outcome KListPatElem := __kayo_fn_list_elem_to_pat_fuel defaultFuel el
def __kayo_fn_list_elems_to_pat_list_fuel (fuel : Nat) (xs : KListElemList) : Outcome KListPatElemList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_list_elems_to_pat_list xs) with
  | .ret_list_elems_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_list_elems_to_pat_list (xs : KListElemList) : Outcome KListPatElemList := __kayo_fn_list_elems_to_pat_list_fuel defaultFuel xs
def __kayo_fn_inits_to_field_pat_list_fuel (fuel : Nat) (xs : KFieldInitList) : Outcome KFieldPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_inits_to_field_pat_list xs) with
  | .ret_inits_to_field_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_inits_to_field_pat_list (xs : KFieldInitList) : Outcome KFieldPatList := __kayo_fn_inits_to_field_pat_list_fuel defaultFuel xs
def __kayo_fn_exprs_to_pat_list_fuel (fuel : Nat) (xs : KExprList) : Outcome KPatList := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_exprs_to_pat_list xs) with
  | .ret_exprs_to_pat_list v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_exprs_to_pat_list (xs : KExprList) : Outcome KPatList := __kayo_fn_exprs_to_pat_list_fuel defaultFuel xs
def __kayo_fn_expr_to_pat_fuel (fuel : Nat) (e : KExpr) : Outcome KPat := do
  match ← runFuel kayo_list_elem_to_pat_step fuel (.call_expr_to_pat e) with
  | .ret_expr_to_pat v => pure v
  | _ => .refused "invalid-dispatch"
def __kayo_fn_expr_to_pat (e : KExpr) : Outcome KPat := __kayo_fn_expr_to_pat_fuel defaultFuel e
def __kayo_fn_tape_or_inits_to_diffs (xs : (List KTapeOrInit)) : Outcome (List KTapeDiff) :=
  ((match xs with | [] => (pure ([] : List KTapeDiff)) | (h :: t) => (do let __k_lv_12 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (pure n); let __k_ca_1 ← (KayoBody.lift (__kayo_fn_expr_to_pat e)); pure (KTapeDiff.Read __k_ca_0 __k_ca_1)) | (KTapeOrInit.ReadWild n) => (do let __k_ca_3 ← (pure n); let __k_ca_4 ← (pure KPat.Wild); pure (KTapeDiff.Read __k_ca_3 __k_ca_4)) | (KTapeOrInit.WriteExpr n lhs rhs) => (do let __k_ca_5 ← (pure n); let __k_ca_6 ← (KayoBody.lift (__kayo_fn_expr_to_pat lhs)); let __k_ca_8 ← (pure rhs); pure (KTapeDiff.Write __k_ca_5 __k_ca_6 __k_ca_8)) | (KTapeOrInit.WriteWild n rhs) => (do let __k_ca_9 ← (pure n); let __k_ca_10 ← (pure KPat.Wild); let __k_ca_11 ← (pure rhs); pure (KTapeDiff.Write __k_ca_9 __k_ca_10 __k_ca_11))); (let d := __k_lv_12; (do let __k_a_13 ← (do let __k_el_15 ← (pure d); pure [__k_el_15]); let __k_b_14 ← (KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs t)); pure (__k_a_13 ++ __k_b_14))))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_rule_body_diffs (rb : KRuleBody) : Outcome (List KTapeDiff) :=
  ((match rb with | (KRuleBody.Plain ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransTuple _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransIf _ _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransMatch _ _ _ ds) => (pure (__kayo_fn_tape_diff_list_vec ds)) | (KRuleBody.TransBrace _ _ first tail) => (match tail with | (KRuleSecondBrace.None ) => (do let __k_arg_4 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs __k_arg_4)) | (KRuleSecondBrace.Diffs ds) => (pure (__kayo_fn_tape_diff_list_vec ds)))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_tape_or_inits_to_field_inits (xs : (List KTapeOrInit)) : KayoRes (List KFieldInit) :=
  (match xs with | [] => (pure ([] : List KFieldInit)) | (h :: t) => (do let __k_lv_3 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (pure n); let __k_ca_1 ← (pure e); pure (KFieldInit.Init __k_ca_0 __k_ca_1)) | _ => (do let __k_ca_2 ← (pure "_"); pure (KFieldInit.Shorthand __k_ca_2))); (let fi := __k_lv_3; (do let __k_a_4 ← (do let __k_el_6 ← (pure fi); pure [__k_el_6]); let __k_b_5 ← (KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits t)); pure (__k_a_4 ++ __k_b_5)))))
def __kayo_fn_vec_to_field_init_list (xs : (List KFieldInit)) : KayoRes KFieldInitList :=
  (match xs with | [] => (pure KFieldInitList.Nil) | [x] => (do let __k_ca_0 ← (pure x); pure (KFieldInitList.Single __k_ca_0)) | (x :: rest) => (do let __k_ca_1 ← (pure x); let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_vec_to_field_init_list rest)); pure (KFieldInitList.Cons __k_ca_1 __k_ca_2)))
def __kayo_fn_rule_body_trans (rb : KRuleBody) : KayoRes (Option (KStatePat × KStateExpr)) :=
  (match rb with | (KRuleBody.Plain _) => (pure Option.none) | (KRuleBody.TransTuple «from» «to» args _) => (do let __k_s_0 ← (do let __k_t1_1 ← (pure «from»); let __k_t2_2 ← (do let __k_ca_3 ← (pure «to»); let __k_ca_4 ← (pure args); pure (KStateExpr.Tuple __k_ca_3 __k_ca_4)); pure (__k_t1_1, __k_t2_2)); pure (Option.some __k_s_0)) | (KRuleBody.TransIf «from» c t f _) => (do let __k_s_5 ← (do let __k_t1_6 ← (pure «from»); let __k_t2_7 ← (do let __k_ca_8 ← (pure c); let __k_ca_9 ← (pure t); let __k_ca_10 ← (pure f); pure (KStateExpr.If __k_ca_8 __k_ca_9 __k_ca_10)); pure (__k_t1_6, __k_t2_7)); pure (Option.some __k_s_5)) | (KRuleBody.TransMatch «from» scr arms _) => (do let __k_s_11 ← (do let __k_t1_12 ← (pure «from»); let __k_t2_13 ← (do let __k_ca_14 ← (pure scr); let __k_ca_15 ← (pure arms); pure (KStateExpr.Match __k_ca_14 __k_ca_15)); pure (__k_t1_12, __k_t2_13)); pure (Option.some __k_s_11)) | (KRuleBody.TransBrace «from» «to» first tail) => (match tail with | (KRuleSecondBrace.None ) => (do let __k_s_16 ← (do let __k_t1_17 ← (pure «from»); let __k_t2_18 ← (do let __k_ca_19 ← (pure «to»); pure (KStateExpr.Unit __k_ca_19)); pure (__k_t1_17, __k_t2_18)); pure (Option.some __k_s_16)) | (KRuleSecondBrace.Diffs _) => (do let __k_s_20 ← (do let __k_t1_21 ← (pure «from»); let __k_t2_22 ← (do let __k_ca_23 ← (pure «to»); let __k_ca_24 ← (do let __k_arg_25 ← (do let __k_arg_26 ← (pure (__kayo_fn_tape_or_init_list_vec first)); KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits __k_arg_26)); KayoLift.kLift (__kayo_fn_vec_to_field_init_list __k_arg_25)); pure (KStateExpr.Struct __k_ca_23 __k_ca_24)); pure (__k_t1_21, __k_t2_22)); pure (Option.some __k_s_20))))
def __kayo_fn_tape_decl_list_vec (xs : KTapeDeclList) : (List KTapeDecl) :=
  (match xs with | (KTapeDeclList.Nil ) => [] | (KTapeDeclList.Single x) => [x] | (KTapeDeclList.Cons x rest) => (x :: (__kayo_fn_tape_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_variant_list_vec (xs : KVariantList) : (List KVariantDecl) :=
  (match xs with | (KVariantList.Nil ) => [] | (KVariantList.Single x) => [x] | (KVariantList.Cons x rest) => (x :: (__kayo_fn_variant_list_vec rest)))
termination_by structural xs
def __kayo_fn_qual_ctor_list_vec (xs : KQualCtorList) : (List KQualCtor) :=
  (match xs with | (KQualCtorList.Single x) => [x] | (KQualCtorList.Cons x rest) => (x :: (__kayo_fn_qual_ctor_list_vec rest)))
termination_by structural xs
def __kayo_fn_token_decl_list_vec (xs : KTokenDeclList) : (List KTokenDecl) :=
  (match xs with | (KTokenDeclList.Nil ) => [] | (KTokenDeclList.Single x) => [x] | (KTokenDeclList.Cons x rest) => (x :: (__kayo_fn_token_decl_list_vec rest)))
termination_by structural xs
def __kayo_fn_id_list_vec (xs : KIdList) : (List String) :=
  (match xs with | (KIdList.Nil ) => [] | (KIdList.Single x) => [x] | (KIdList.Cons x rest) => (x :: (__kayo_fn_id_list_vec rest)))
termination_by structural xs
def __kayo_fn_hook_bind_list_vec (xs : KHookBindList) : (List KHookBind) :=
  (match xs with | (KHookBindList.Nil ) => [] | (KHookBindList.Single x) => [x] | (KHookBindList.Cons x rest) => (x :: (__kayo_fn_hook_bind_list_vec rest)))
termination_by structural xs

end KayoSpec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
