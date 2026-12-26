module
public import Spec.EvalDecls
public import Spec.EvalCmp
public import Spec.EvalCanon
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers
public import Spec.EvalBase
public import Spec.Check
public import Spec.Verify
public import Spec.Limits

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec
def __kayo_fn_build_right_tuple (es : (List KVal)) : KVal :=
  (match es with | [] => (KVal.Unit ) | [x] => x | (a :: [b]) => (KVal.Tuple a b) | xs => (KVal.NTuple xs))
def __kayo_fn_coerce_field_entries (es : (List (String × KVal))) (tys : (KayoMap String KType)) (acc : (KayoMap String KVal)) : Outcome (KayoMap String KVal) :=
  ((match es with | [] => (pure acc) | ((k, v) :: rest) => (do let __k_lv_1 ← (let __k_scrut_0 := (KayoMap.get tys k); (match __k_scrut_0 with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v))); (let cv := __k_lv_1; (KayoBody.lift (__kayo_fn_coerce_field_entries rest tys (KayoMap.insert acc k cv)))))) : KayoBody Unit Unit Empty (KayoMap String KVal)).run (fun _ => .timeout)
def __kayo_fn_coerce_field_map (fs : (KayoMap String KVal)) (tys : (KayoMap String KType)) : Outcome (KayoMap String KVal) :=
  ((KayoBody.lift (__kayo_fn_coerce_field_entries (fs).entries tys (KayoMap.empty : KayoMap String KVal))) : KayoBody Unit Unit Empty (KayoMap String KVal)).run (fun _ => .timeout)
def __kayo_fn_eval_f32_binop (op : String) (a : KayoF32) (b : KayoF32) : EvalFlow :=
  Id.run ((if (op == "+") then (pure (EvalFlow.Ok (KVal.F32Val (KayoF32.add a b)))) else (if (op == "-") then (pure (EvalFlow.Ok (KVal.F32Val (KayoF32.sub a b)))) else (if (op == "*") then (pure (EvalFlow.Ok (KVal.F32Val (KayoF32.mul a b)))) else (if (op == "/") then (pure (EvalFlow.Ok (KVal.F32Val (KayoF32.div a b)))) else (if (op == "%") then (pure (EvalFlow.Ok (KVal.F32Val (KayoF32.rem a b)))) else (if (op == "<") then (pure (EvalFlow.Ok (KVal.Bool (decide (a < b))))) else (if (op == "<=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a <= b))))) else (if (op == ">") then (pure (EvalFlow.Ok (KVal.Bool (decide (a > b))))) else (if (op == ">=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a >= b))))) else (pure (EvalFlow.Refused "type-mismatch-binop"))))))))))) : Id EvalFlow)
def __kayo_fn_eval_f64_binop (op : String) (a : KayoF64) (b : KayoF64) : EvalFlow :=
  Id.run ((if (op == "+") then (pure (EvalFlow.Ok (KVal.F64Val (KayoF64.add a b)))) else (if (op == "-") then (pure (EvalFlow.Ok (KVal.F64Val (KayoF64.sub a b)))) else (if (op == "*") then (pure (EvalFlow.Ok (KVal.F64Val (KayoF64.mul a b)))) else (if (op == "/") then (pure (EvalFlow.Ok (KVal.F64Val (KayoF64.div a b)))) else (if (op == "%") then (pure (EvalFlow.Ok (KVal.F64Val (KayoF64.rem a b)))) else (if (op == "<") then (pure (EvalFlow.Ok (KVal.Bool (decide (a < b))))) else (if (op == "<=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a <= b))))) else (if (op == ">") then (pure (EvalFlow.Ok (KVal.Bool (decide (a > b))))) else (if (op == ">=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a >= b))))) else (pure (EvalFlow.Refused "type-mismatch-binop"))))))))))) : Id EvalFlow)
def __kayo_fn_eval_u256_binop (op : String) (a : KayoU256) (b : KayoU256) : EvalFlow :=
  Id.run ((if (op == "+") then (let __k_scrut_0 := (kayoCheckedAdd a b); (match __k_scrut_0 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "int-overflow")))) else (if (op == "-") then (let __k_scrut_1 := (kayoCheckedSub a b); (match __k_scrut_1 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "int-underflow")))) else (if (op == "*") then (let __k_scrut_2 := (kayoCheckedMul a b); (match __k_scrut_2 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "int-overflow")))) else (if (op == "/") then (let __k_scrut_3 := (kayoCheckedDiv a b); (match __k_scrut_3 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "div-by-zero")))) else (if (op == "%") then (let __k_scrut_4 := (kayoCheckedRem a b); (match __k_scrut_4 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "div-by-zero")))) else (if (op == "<<") then (do let __k_ca_6 ← (do let __k_ca_5 ← (if (decide (b >= (KayoU256.ofNat (256 : UInt64).toNat))) then (pure (KayoU256.ofNat (0 : UInt64).toNat)) else (pure (KayoInt.kShl a (KayoInt.kToNat b)))); pure (KVal.U256Val __k_ca_5)); pure (EvalFlow.Ok __k_ca_6)) else (if (op == ">>") then (do let __k_ca_8 ← (do let __k_ca_7 ← (if (decide (b >= (KayoU256.ofNat (256 : UInt64).toNat))) then (pure (KayoU256.ofNat (0 : UInt64).toNat)) else (pure (KayoInt.kShr a (KayoInt.kToNat b)))); pure (KVal.U256Val __k_ca_7)); pure (EvalFlow.Ok __k_ca_8)) else (if (op == "&") then (pure (EvalFlow.Ok (KVal.U256Val (KayoInt.kBitAnd a b)))) else (if (op == "^") then (pure (EvalFlow.Ok (KVal.U256Val (KayoInt.kBitXor a b)))) else (if (op == "|") then (pure (EvalFlow.Ok (KVal.U256Val (KayoInt.kBitOr a b)))) else (if (op == "<") then (pure (EvalFlow.Ok (KVal.Bool (decide (a < b))))) else (if (op == "<=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a <= b))))) else (if (op == ">") then (pure (EvalFlow.Ok (KVal.Bool (decide (a > b))))) else (if (op == ">=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a >= b))))) else (pure (EvalFlow.Refused "type-mismatch-binop")))))))))))))))) : Id EvalFlow)
def __kayo_fn_wrap_res_flow (r : (Except String KVal)) : EvalFlow :=
  (match r with | (Except.ok v) => (EvalFlow.Ok v) | (Except.error c) => (EvalFlow.Refused c))
def __kayo_fn_eval_bin_arith (op : String) (av : KVal) (bv : KVal) : EvalFlow :=
  Id.run ((let __k_scrut_0 := (op, (av, bv)); (match __k_scrut_0 with | ("++", ((KVal.Str a), (KVal.Str b))) => (pure (EvalFlow.Ok (KVal.Str (KayoConcat.kConcat a b)))) | ("++", ((KVal.Bytes a), (KVal.Bytes b))) => (pure (EvalFlow.Ok (KVal.Bytes (KayoBytes.concat a b)))) | ("++", ((KVal.List a), (KVal.List b))) => (pure (EvalFlow.Ok (KVal.List (a ++ b)))) | (op2, ((KVal.U256Val a), (KVal.U256Val b))) => (pure (__kayo_fn_eval_u256_binop op2 a b)) | (op2, ((KVal.U256Val a), (KVal.Int _ b))) => (pure (__kayo_fn_eval_u256_binop op2 a (kayoIntToU256 b))) | (op2, ((KVal.Int _ a), (KVal.U256Val b))) => (pure (__kayo_fn_eval_u256_binop op2 (kayoIntToU256 a) b)) | (op2, ((KVal.F32Val a), (KVal.F32Val b))) => (pure (__kayo_fn_eval_f32_binop op2 a b)) | (op2, ((KVal.F64Val a), (KVal.F64Val b))) => (pure (__kayo_fn_eval_f64_binop op2 a b)) | (op2, ((KVal.Int wa a), (KVal.Int wb b))) => (let w := (__kayo_fn_merge_widths wa wb); (if (op2 == "+") then (pure (__kayo_fn_wrap_res_flow (__kayo_fn_checked_int w ((a : Int) + b)))) else (if (op2 == "-") then (pure (__kayo_fn_wrap_res_flow (__kayo_fn_checked_int w ((a : Int) - b)))) else (if (op2 == "*") then (pure (__kayo_fn_wrap_res_flow (__kayo_fn_checked_mul_int w a b))) else (if (op2 == "/") then (pure (__kayo_fn_wrap_res_flow (__kayo_fn_checked_div w a b))) else (if (op2 == "%") then (pure (__kayo_fn_wrap_res_flow (__kayo_fn_checked_rem w a b))) else (if (op2 == "<<") then (do let __k_ca_7 ← (do let __k_ca_6 ← (do let __k_arg_5 ← (do let __k_w0_4 ← (do let __k_b_3 ← (do let __k_iv_2 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (pure b)); pure (UInt64.ofInt __k_iv_2)); pure (KayoInt.kShl (UInt64.ofInt a) (KayoInt.kToNat __k_b_3))); pure (Int.ofNat __k_w0_4.toNat)); pure (__kayo_fn_mask_width w __k_arg_5)); pure (KVal.Int w __k_ca_6)); pure (EvalFlow.Ok __k_ca_7)) else (if (op2 == ">>") then (do let __k_lv_9 ← (do let __k_iv_8 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (pure b)); pure (UInt64.ofInt __k_iv_8)); (let count := __k_lv_9; (do let __k_lv_10 ← (if (w == KWidth.I64) then (pure ((KayoInt.kShr (kayoU64ToI64 (UInt64.ofInt a)) (KayoInt.kToNat (kayoU64ToI64 count))).toInt)) else (pure (Int.ofNat (KayoInt.kShr (UInt64.ofInt a) (KayoInt.kToNat count)).toNat))); (let shifted := __k_lv_10; (pure (EvalFlow.Ok (KVal.Int w (__kayo_fn_mask_width w shifted)))))))) else (if (op2 == "&") then (pure (EvalFlow.Ok (KVal.Int w (__kayo_fn_mask_width w (Int.ofNat (KayoInt.kBitAnd (UInt64.ofInt a) (UInt64.ofInt b)).toNat))))) else (if (op2 == "^") then (pure (EvalFlow.Ok (KVal.Int w (__kayo_fn_mask_width w (Int.ofNat (KayoInt.kBitXor (UInt64.ofInt a) (UInt64.ofInt b)).toNat))))) else (if (op2 == "|") then (pure (EvalFlow.Ok (KVal.Int w (__kayo_fn_mask_width w (Int.ofNat (KayoInt.kBitOr (UInt64.ofInt a) (UInt64.ofInt b)).toNat))))) else (if (op2 == "<") then (pure (EvalFlow.Ok (KVal.Bool (decide (a < b))))) else (if (op2 == "<=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a <= b))))) else (if (op2 == ">") then (pure (EvalFlow.Ok (KVal.Bool (decide (a > b))))) else (if (op2 == ">=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a >= b))))) else (pure (EvalFlow.Refused "type-mismatch-binop"))))))))))))))))) | _ => (pure (EvalFlow.Refused "type-mismatch-binop")))) : Id EvalFlow)
def __kayo_checked_eval_bin_arith (op : String) (av : KVal) (bv : KVal) : KayoRes EvalFlow :=
  (let __k_scrut_0 := (op, (av, bv)); (match __k_scrut_0 with | ("++", ((KVal.Str a), (KVal.Str b))) => (pure (EvalFlow.Ok (KVal.Str (KayoConcat.kConcat a b)))) | ("++", ((KVal.Bytes a), (KVal.Bytes b))) => (pure (EvalFlow.Ok (KVal.Bytes (KayoBytes.concat a b)))) | ("++", ((KVal.List a), (KVal.List b))) => (pure (EvalFlow.Ok (KVal.List (a ++ b)))) | (op2, ((KVal.U256Val a), (KVal.U256Val b))) => (pure (__kayo_fn_eval_u256_binop op2 a b)) | (op2, ((KVal.U256Val a), (KVal.Int _ b))) => (pure (__kayo_fn_eval_u256_binop op2 a (kayoIntToU256 b))) | (op2, ((KVal.Int _ a), (KVal.U256Val b))) => (pure (__kayo_fn_eval_u256_binop op2 (kayoIntToU256 a) b)) | (op2, ((KVal.F32Val a), (KVal.F32Val b))) => (pure (__kayo_fn_eval_f32_binop op2 a b)) | (op2, ((KVal.F64Val a), (KVal.F64Val b))) => (pure (__kayo_fn_eval_f64_binop op2 a b)) | (op2, ((KVal.Int wa a), (KVal.Int wb b))) => (let w := (__kayo_fn_merge_widths wa wb); (if (op2 == "+") then (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_2)); pure (__kayo_fn_wrap_res_flow __k_arg_3)) else (if (op2 == "-") then (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_4)); pure (__kayo_fn_wrap_res_flow __k_arg_5)) else (if (op2 == "*") then (do let __k_arg_6 ← (KayoLift.kLift (__kayo_checked_checked_mul_int w a b)); pure (__kayo_fn_wrap_res_flow __k_arg_6)) else (if (op2 == "/") then (do let __k_arg_7 ← (KayoLift.kLift (__kayo_checked_checked_div w a b)); pure (__kayo_fn_wrap_res_flow __k_arg_7)) else (if (op2 == "%") then (do let __k_arg_8 ← (KayoLift.kLift (__kayo_checked_checked_rem w a b)); pure (__kayo_fn_wrap_res_flow __k_arg_8)) else (if (op2 == "<<") then (do let __k_ca_14 ← (do let __k_ca_13 ← (do let __k_arg_12 ← (do let __k_w0_11 ← (do let __k_b_10 ← (do let __k_iv_9 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (pure b)); pure (UInt64.ofInt __k_iv_9)); pure (KayoInt.kShl (UInt64.ofInt a) (KayoInt.kToNat __k_b_10))); pure (Int.ofNat __k_w0_11.toNat)); KayoLift.kLift (__kayo_checked_mask_width w __k_arg_12)); pure (KVal.Int w __k_ca_13)); pure (EvalFlow.Ok __k_ca_14)) else (if (op2 == ">>") then (do let __k_lv_16 ← (do let __k_iv_15 ← (if (decide (b < (0 : Int))) then (pure (0 : Int)) else (pure b)); pure (UInt64.ofInt __k_iv_15)); (let count := __k_lv_16; (do let __k_lv_17 ← (if (w == KWidth.I64) then (pure ((KayoInt.kShr (kayoU64ToI64 (UInt64.ofInt a)) (KayoInt.kToNat (kayoU64ToI64 count))).toInt)) else (pure (Int.ofNat (KayoInt.kShr (UInt64.ofInt a) (KayoInt.kToNat count)).toNat))); (let shifted := __k_lv_17; (do let __k_ca_19 ← (do let __k_ca_18 ← (KayoLift.kLift (__kayo_checked_mask_width w shifted)); pure (KVal.Int w __k_ca_18)); pure (EvalFlow.Ok __k_ca_19)))))) else (if (op2 == "&") then (do let __k_ca_21 ← (do let __k_ca_20 ← (KayoLift.kLift (__kayo_checked_mask_width w (Int.ofNat (KayoInt.kBitAnd (UInt64.ofInt a) (UInt64.ofInt b)).toNat))); pure (KVal.Int w __k_ca_20)); pure (EvalFlow.Ok __k_ca_21)) else (if (op2 == "^") then (do let __k_ca_23 ← (do let __k_ca_22 ← (KayoLift.kLift (__kayo_checked_mask_width w (Int.ofNat (KayoInt.kBitXor (UInt64.ofInt a) (UInt64.ofInt b)).toNat))); pure (KVal.Int w __k_ca_22)); pure (EvalFlow.Ok __k_ca_23)) else (if (op2 == "|") then (do let __k_ca_25 ← (do let __k_ca_24 ← (KayoLift.kLift (__kayo_checked_mask_width w (Int.ofNat (KayoInt.kBitOr (UInt64.ofInt a) (UInt64.ofInt b)).toNat))); pure (KVal.Int w __k_ca_24)); pure (EvalFlow.Ok __k_ca_25)) else (if (op2 == "<") then (pure (EvalFlow.Ok (KVal.Bool (decide (a < b))))) else (if (op2 == "<=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a <= b))))) else (if (op2 == ">") then (pure (EvalFlow.Ok (KVal.Bool (decide (a > b))))) else (if (op2 == ">=") then (pure (EvalFlow.Ok (KVal.Bool (decide (a >= b))))) else (pure (EvalFlow.Refused "type-mismatch-binop"))))))))))))))))) | _ => (pure (EvalFlow.Refused "type-mismatch-binop"))))
def __kayo_fn_merge_str_entries (es : (List (String × KVal))) (acc : (KayoMap String KVal)) : KayoRes (KayoMap String KVal) :=
  (match es with | [] => (pure acc) | ((k, v) :: rest) => (KayoLift.kLift (__kayo_fn_merge_str_entries rest (KayoMap.insert acc k v))))
def __kayo_fn_merge_str_maps (base : (KayoMap String KVal)) (over : (KayoMap String KVal)) : KayoRes (KayoMap String KVal) :=
  (KayoLift.kLift (__kayo_fn_merge_str_entries (over).entries base))
def __kayo_fn_match_lexical (p : KPat) (value : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_match_pat p value (KayoMap.empty : KayoMap String KVal))); KayoBody.opt __k_tr_0); (let bound := __k_lv_1; (do let __k_arg_2 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env bound)); pure (Option.some __k_arg_2)))) : KayoBody Unit Unit Unit (Option (KayoMap String KVal))) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option (KayoMap String KVal))).run (fun _ => .timeout)
@[expose] section
inductive kayo_bind_fn_paramsIn where
  | call_bind_fn_params (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal))
inductive kayo_bind_fn_paramsOut where
  | ret_bind_fn_params : (KayoMap String KVal) → kayo_bind_fn_paramsOut
abbrev __kayo_req_bind_fn_params {ε : Type} (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) : KayoBody kayo_bind_fn_paramsIn kayo_bind_fn_paramsOut ε (KayoMap String KVal) :=
  KayoBody.bind (KayoBody.request (.call_bind_fn_params ps args acc)) fun
    | .ret_bind_fn_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind_fn_params (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) : KayoBody kayo_bind_fn_paramsIn kayo_bind_fn_paramsOut Empty (KayoMap String KVal) :=
  (let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | (((KParam.Param n ty) :: pr), (v :: ar)) => (do let __k_arg_2 ← (do let __k_v_1 ← (KayoBody.lift (__kayo_fn_coerce_val_type ty v)); pure (KayoMap.insert acc n __k_v_1)); (__kayo_req_bind_fn_params pr ar __k_arg_2)) | _ => (pure acc)))
def kayo_bind_fn_params_body : kayo_bind_fn_paramsIn → KayoBody kayo_bind_fn_paramsIn kayo_bind_fn_paramsOut Empty kayo_bind_fn_paramsOut
  | .call_bind_fn_params ps args acc => do let v ← __kayo_body_bind_fn_params ps args acc; pure (.ret_bind_fn_params v)
def kayo_bind_fn_params_step (r : kayo_bind_fn_paramsIn → Outcome kayo_bind_fn_paramsOut) (s : kayo_bind_fn_paramsIn) := (kayo_bind_fn_params_body s).run r
theorem kayo_bind_fn_params_fuel_mono : FuelMono (runFuel kayo_bind_fn_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_fn_params_body)
def __kayo_fn_bind_fn_params_fuel (fuel : Nat) (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := do
  match ← runFuel kayo_bind_fn_params_step fuel (.call_bind_fn_params ps args acc) with
  | .ret_bind_fn_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_fn_params := @__kayo_fn_bind_fn_params_fuel
def __kayo_fn_bind_fn_params (ps : (List KParam)) (args : (List KVal)) (acc : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := __kayo_fn_bind_fn_params_fuel defaultFuel ps args acc
end
def __kayo_fn_const_step (w : EvalWorld) : EvalWorld :=
  Id.run ((let __k_scrut_0 := (w).const_steps; (match __k_scrut_0 with | (Option.some n) => (pure ({ w with const_steps := (Option.some ((n : Int) - (1 : Int))) } : EvalWorld)) | Option.none => (pure w))) : Id EvalWorld)
def __kayo_checked_const_step (w : EvalWorld) : KayoRes EvalWorld :=
  (let __k_scrut_0 := (w).const_steps; (match __k_scrut_0 with | (Option.some n) => (do let __k_sf_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); pure (Option.some __k_arg_1)); pure ({ w with const_steps := __k_sf_2 } : EvalWorld)) | Option.none => (pure w)))
def __kayo_fn_const_param_values (args : (KayoMap String KType)) : (KayoMap String KVal) :=
  Id.run ((do let __k_fl_0 ← (pure (args).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KVal)); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := (e).snd; (match __k_scrut_2 with | (KType.NatLit n) => (pure (KayoMap.insert acc (e).fst (__kayo_fn_decimal_value n KWidth.Int))) | _ => (pure acc)))) __k_fi_1) : Id (KayoMap String KVal))
def __kayo_fn_takes_const_nat (ps : (List KGenericParam)) : KayoRes Bool :=
  (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun found p => (if found then pure true else (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); pure (__k_cmp_2 != Option.none)))) __k_fi_1)
def __kayo_fn_frame_depth (w : EvalWorld) (tail : Bool) : Int :=
  Id.run ((if tail then (pure (w).depth) else (pure (((w).depth : Int) + (1 : Int)))) : Id Int)
def __kayo_checked_frame_depth (w : EvalWorld) (tail : Bool) : KayoRes Int :=
  (if tail then (pure (w).depth) else (KayoLift.kLift (KayoInt.kAdd (w).depth (1 : Int))))
def __kayo_fn_const_arg_key : String :=
  "#const:"
def __kayo_fn_type_arg_key : String :=
  "#type:"
def __kayo_fn_step_generic_args (tps : (KayoMap String KVal)) : (KayoMap String KType) :=
  Id.run ((do let __k_fl_0 ← (pure (tps).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KType)); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := ((kayoStrStripPrefix (e).fst (__kayo_fn_const_arg_key )), ((kayoStrStripPrefix (e).fst (__kayo_fn_type_arg_key )), (e).snd)); (match __k_scrut_2 with | ((Option.some n), (_, (KVal.Int _ k))) => (pure (KayoMap.insert acc n (KType.NatLit k))) | (_, ((Option.some n), (KVal.Str t))) => (pure (KayoMap.insert acc n (KType.Named (KayoConcat.kConcat "#" t)))) | _ => (pure acc)))) __k_fi_1) : Id (KayoMap String KType))
def __kayo_fn_trace_generic_args (steps : (List KVal)) : (KayoMap String KType) :=
  Id.run ((match steps with | ((KVal.Step _ tps _ _) :: _) => (pure (__kayo_fn_step_generic_args tps)) | _ => (pure (KayoMap.empty : KayoMap String KType))) : Id (KayoMap String KType))
def __kayo_fn_empty_guard_memo : GuardMemo :=
  Id.run ((pure ({ memo := (KayoMap.empty : KayoMap (String × ((List KVal) × UInt64)) ((List (KVal × UInt64)) × UInt64)), depth_memo := (KayoMap.empty : KayoMap (String × ((List KVal) × (UInt64 × UInt64))) ((List (KVal × UInt64)) × UInt64)), hit_cycle := false, hit_depth := false, ever_hit_depth := false, max_depth := (0 : UInt64) } : GuardMemo)) : Id GuardMemo)
def __kayo_fn_first_full_parse (cands : (List (KVal × UInt64))) (target_len : UInt64) : KayoRes (Option KVal) :=
  (match cands with | [] => (pure Option.none) | ((v, end_pos) :: rest) => (if (end_pos == target_len) then (pure (Option.some v)) else (KayoLift.kLift (__kayo_fn_first_full_parse rest target_len))))
def __kayo_fn_dedup_parse_results (xs : (List (KVal × UInt64))) (seen : (KayoSet UInt64)) (acc : (List (KVal × UInt64))) : KayoRes (List (KVal × UInt64)) :=
  (match xs with | [] => (pure acc) | (x :: rest) => (if (KayoSet.contains seen (x).snd) then (KayoLift.kLift (__kayo_fn_dedup_parse_results rest seen acc)) else (KayoLift.kLift (__kayo_fn_dedup_parse_results rest (KayoSet.insert seen (x).snd) (acc ++ [x])))))
def __kayo_fn_bind_rule_popped (binds : (List (String × UInt64))) (popped : (List KVal)) (env : (KayoMap String KVal)) : KayoRes (KayoMap String KVal) :=
  (match binds with | [] => (pure env) | ((name, idx) :: rest) => (KayoLift.kLift (__kayo_fn_bind_rule_popped rest popped (KayoMap.insert env name (kayoListGetOr popped idx KVal.Unit)))))
def __kayo_fn_bind_sym_at (binds : (List (String × UInt64))) (idx : UInt64) (val : KVal) (env : (KayoMap String KVal)) : KayoRes (KayoMap String KVal) :=
  (match binds with | [] => (pure env) | ((name, b_idx) :: rest) => (if (b_idx == idx) then (KayoLift.kLift (__kayo_fn_bind_sym_at rest idx val (KayoMap.insert env name val))) else (KayoLift.kLift (__kayo_fn_bind_sym_at rest idx val env))))
def __kayo_fn_eval_field_access (v : KVal) (fname : String) : KayoRes EvalFlow :=
  (let __k_scrut_0 := (v, fname); (match __k_scrut_0 with | ((KVal.Tuple a _), "0") => (pure (EvalFlow.Ok a)) | ((KVal.Tuple _ b), "1") => (pure (EvalFlow.Ok b)) | ((KVal.List steps), f) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure (EvalFlow.Refused "missing-field")) else (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_fn_held_instance v)); pure (__k_cmp_2 == Option.none)); if __k_sc_3 then (pure (f == "last")) else pure false); if __k_if_4 then (do let __k_ca_6 ← (do let __k_i_5 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_5 KVal.Unit)); pure (EvalFlow.Ok __k_ca_6)) else (do let __k_if_9 ← (do let __k_sc_8 ← (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_fn_held_instance v)); pure (__k_cmp_7 == Option.none)); if __k_sc_8 then (pure (f == "first")) else pure false); if __k_if_9 then (pure (EvalFlow.Ok (kayoListGetOr steps (0 : UInt64) KVal.Unit))) else (do let __k_scrut_11 ← (do let __k_i_10 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_10 KVal.Unit)); (match __k_scrut_11 with | (KVal.Step _ sub_tps _ _) => (let __k_scrut_12 := (KayoMap.get sub_tps f); (match __k_scrut_12 with | (Option.some fv) => (pure (EvalFlow.Ok fv)) | Option.none => (pure (EvalFlow.Refused "missing-field")))) | _ => (pure (EvalFlow.Refused "missing-field")))))))) | ((KVal.Step _ tps _ _), "tapes") => (pure (EvalFlow.Ok (KVal.Struct "Tapes" (__kayo_fn_declared_tapes_m7helpers tps)))) | ((KVal.Step _ _ st _), "state") => (pure (EvalFlow.Ok st)) | ((KVal.Step _ _ _ ev), "event") => (pure (EvalFlow.Ok ev)) | ((KVal.Struct _ fs), f) => (let __k_scrut_13 := (KayoMap.get fs f); (match __k_scrut_13 with | (Option.some fv) => (pure (EvalFlow.Ok fv)) | Option.none => (pure (EvalFlow.Refused "missing-field")))) | ((KVal.CtorStruct _ _ fs), f) => (let __k_scrut_14 := (KayoMap.get fs f); (match __k_scrut_14 with | (Option.some fv) => (pure (EvalFlow.Ok fv)) | Option.none => (pure (EvalFlow.Refused "missing-field")))) | _ => (pure (EvalFlow.Refused "missing-field"))))
def __kayo_fn_lookup_var (x : String) (w : EvalWorld) (env : (KayoMap String KVal)) : (Option KVal) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get env x); (match __k_scrut_0 with | (Option.some v) => (pure (Option.some v)) | Option.none => (pure (KayoMap.get (w).consts x)))) : Id (Option KVal))
def __kayo_fn_collect_eff_handlers (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) : KayoRes (Except EvalFlow (KayoMap String KVal)) :=
  (match binds with | [] => (pure (Except.ok acc)) | ((eff_n, h_var) :: rest) => (let __k_scrut_0 := (__kayo_fn_lookup_var h_var w env); (match __k_scrut_0 with | (Option.some hv) => (KayoLift.kLift (__kayo_fn_collect_eff_handlers rest w env (KayoMap.insert acc eff_n hv))) | Option.none => (pure (Except.error (EvalFlow.Refused "unbound-var"))))))
def __kayo_fn_collect_eff_outputs (binds : (List (String × String))) (effs : (KayoMap String KVal)) : KayoRes (List KVal) :=
  (match binds with | [] => (pure ([] : List KVal)) | ((eff_n, _) :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_collect_eff_outputs rest effs)); pure ([(KayoMap.getOr effs eff_n KVal.Unit)] ++ __k_b_0)))
def __kayo_fn_find_sealed_rule (rls : (List SealedRule)) (name : String) : KayoRes (Option SealedRule) :=
  (match rls with | [] => (pure Option.none) | (r :: rest) => (if ((r).name == name) then (pure (Option.some r)) else (KayoLift.kLift (__kayo_fn_find_sealed_rule rest name))))
def __kayo_fn_bind_readonly_tapes (entries : (List (String × KVal))) (ro_tps : (KayoSet String)) (acc : (KayoMap String KVal)) : KayoRes (KayoMap String KVal) :=
  (match entries with | [] => (pure acc) | ((k, v) :: rest) => (do let __k_lv_0 ← (if (KayoSet.contains ro_tps k) then (pure (KayoMap.insert acc (KayoConcat.kConcat "#readonly:" k) v)) else (pure acc)); (let a2 := __k_lv_0; (KayoLift.kLift (__kayo_fn_bind_readonly_tapes rest ro_tps a2)))))
@[expose] section
inductive kayo_coerce_payloadIn where
  | call_coerce_payload (args : (List KVal)) (tys : (List KType))
inductive kayo_coerce_payloadOut where
  | ret_coerce_payload : (List KVal) → kayo_coerce_payloadOut
abbrev __kayo_req_coerce_payload {ε : Type} (args : (List KVal)) (tys : (List KType)) : KayoBody kayo_coerce_payloadIn kayo_coerce_payloadOut ε (List KVal) :=
  KayoBody.bind (KayoBody.request (.call_coerce_payload args tys)) fun
    | .ret_coerce_payload v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_coerce_payload (args : (List KVal)) (tys : (List KType)) : KayoBody kayo_coerce_payloadIn kayo_coerce_payloadOut Empty (List KVal) :=
  (let __k_scrut_0 := (args, tys); (match __k_scrut_0 with | ((v :: vs), (ty :: ts)) => (do let __k_a_2 ← (do let __k_el_1 ← (KayoBody.lift (__kayo_fn_coerce_val_type ty v)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_coerce_payload vs ts)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure ([] : List KVal))))
def kayo_coerce_payload_body : kayo_coerce_payloadIn → KayoBody kayo_coerce_payloadIn kayo_coerce_payloadOut Empty kayo_coerce_payloadOut
  | .call_coerce_payload args tys => do let v ← __kayo_body_coerce_payload args tys; pure (.ret_coerce_payload v)
def kayo_coerce_payload_step (r : kayo_coerce_payloadIn → Outcome kayo_coerce_payloadOut) (s : kayo_coerce_payloadIn) := (kayo_coerce_payload_body s).run r
theorem kayo_coerce_payload_fuel_mono : FuelMono (runFuel kayo_coerce_payload_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_coerce_payload_body)
def __kayo_fn_coerce_payload_fuel (fuel : Nat) (args : (List KVal)) (tys : (List KType)) : Outcome (List KVal) := do
  match ← runFuel kayo_coerce_payload_step fuel (.call_coerce_payload args tys) with
  | .ret_coerce_payload v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_coerce_payload := @__kayo_fn_coerce_payload_fuel
def __kayo_fn_coerce_payload (args : (List KVal)) (tys : (List KType)) : Outcome (List KVal) := __kayo_fn_coerce_payload_fuel defaultFuel args tys
end
def __kayo_fn_field_decls_to_map (fs : (List KFieldDecl)) (acc : (KayoMap String KType)) : KayoRes (KayoMap String KType) :=
  (match fs with | [] => (pure acc) | ((KFieldDecl.Field n ty) :: rest) => (KayoLift.kLift (__kayo_fn_field_decls_to_map rest (KayoMap.insert acc n ty))))
def __kayo_fn_eval_variant_name (v : KVariantDecl) : KayoRes String :=
  (match v with | (KVariantDecl.Unit n) | (KVariantDecl.Tuple n _) | (KVariantDecl.Struct n _) | (KVariantDecl.TermUnit n) | (KVariantDecl.TermTuple n _) | (KVariantDecl.TermStruct n _) => (pure n))
def __kayo_fn_state_variant (name : String) (variants : (List KVariantDecl)) : KayoRes (Option KVariantDecl) :=
  (match variants with | [] => (pure Option.none) | (v :: rest) => (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_fn_eval_variant_name v)); pure (__k_cmp_0 == name)); if __k_if_1 then (pure (Option.some v)) else (KayoLift.kLift (__kayo_fn_state_variant name rest))))
def __kayo_fn_match_tape_patterns (diffs : (List KTapeDiff)) (tps : (KayoMap String KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) :=
  (KayoBody.finish ((match diffs with | [] => (pure (Option.some env)) | (d :: rest) => (do let __k_lv_0 ← (match d with | (KTapeDiff.Read n p) | (KTapeDiff.Write n p _) => (pure (n, p))); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let tname := __k_p1_5; (let pat := __k_p2_6; (do let __k_lv_2 ← (do let __k_tr_1 ← (pure (KayoMap.get tps tname)); KayoBody.opt __k_tr_1); (let tv := __k_lv_2; (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_match_pat pat tv env)); KayoBody.opt __k_tr_3); (let env2 := __k_lv_4; (KayoBody.lift (__kayo_fn_match_tape_patterns rest tps env2))))))))))) : KayoBody Unit Unit Unit (Option (KayoMap String KVal))) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option (KayoMap String KVal))).run (fun _ => .timeout)
def __kayo_fn_match_rule_diffs (diffs : (List KTapeDiff)) (tps : (KayoMap String KVal)) (from_binds : (KayoMap String KVal)) (locals : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_match_tape_patterns diffs tps from_binds)); KayoBody.opt __k_tr_0); (let patterns := __k_lv_1; (do let __k_lv_9 ← (do let __k_fl_2 ← (pure (locals).entries); let __k_fi_3 ← (KayoLift.kLift (__kayo_fn_merge_str_maps tps patterns)); __k_fl_2.foldlM (fun env entry => (do let __k_lv_4 ← (pure entry); (let __k_p1_7 := (__k_lv_4).1; let __k_p2_8 := (__k_lv_4).2; (let name := __k_p1_7; (let value := __k_p2_8; (let __k_scrut_5 := (kayoStrStripPrefix name "#readonly:"); (match __k_scrut_5 with | (Option.some tape) => (do let __k_if_6 ← (if (KayoMap.contains patterns tape) then pure true else (pure (KayoMap.contains locals tape))); if __k_if_6 then (pure env) else (pure (KayoMap.insert env tape value))) | Option.none => (pure (KayoMap.insert env name value))))))))) __k_fi_3); (let scope := __k_lv_9; (pure (Option.some scope)))))) : KayoBody Unit Unit Unit (Option (KayoMap String KVal))) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option (KayoMap String KVal))).run (fun _ => .timeout)
def __kayo_fn_match_state_pat (sp : KStatePat) (mname : String) (cur_st : KVal) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) :=
  (KayoBody.finish ((match sp with | (KStatePat.Unit sn) => (match cur_st with | (KVal.Ctor em vn args) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (em == mname) then (pure (vn == sn)) else pure false); if __k_sc_0 then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_1 then (pure (Option.some env)) else (pure Option.none)) | _ => (pure Option.none)) | (KStatePat.Tuple sn ps_l) => (match cur_st with | (KVal.Ctor em vn args) => (do let __k_if_2 ← (if (em == mname) then (pure (vn == sn)) else pure false); if __k_if_2 then (do let __k_lv_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_match_pat_list (__kayo_fn_pat_list_vec ps_l) args (KayoMap.empty : KayoMap String KVal))); KayoBody.opt __k_tr_3); (let bound := __k_lv_4; (do let __k_arg_5 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env bound)); pure (Option.some __k_arg_5)))) else (pure Option.none)) | _ => (pure Option.none)) | (KStatePat.Struct sn fps) => (match cur_st with | (KVal.CtorStruct em vn fs) => (do let __k_if_6 ← (if (em == mname) then (pure (vn == sn)) else pure false); if __k_if_6 then (do let __k_lv_7 ← (pure (__kayo_fn_field_pat_list_unpack fps)); (let __k_p1_11 := (__k_lv_7).1; let __k_p2_12 := (__k_lv_7).2; (let fp_vec := __k_p1_11; (do let __k_lv_9 ← (do let __k_tr_8 ← (KayoBody.lift (__kayo_fn_match_field_pats fp_vec fs (KayoMap.empty : KayoMap String KVal))); KayoBody.opt __k_tr_8); (let bound := __k_lv_9; (do let __k_arg_10 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env bound)); pure (Option.some __k_arg_10))))))) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Unit (Option (KayoMap String KVal))) (fun _ => Option.none) : KayoBody Unit Unit Empty (Option (KayoMap String KVal))).run (fun _ => .timeout)
def __kayo_fn_nat_result (t : KType) (a : KType) (b : KType) (op : String) : KType :=
  Id.run ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KType.NatLit x), (KType.NatLit y)) => (do let __k_lv_1 ← (if (op == "+") then (pure ((x : Int) + y)) else (if (op == "-") then (pure ((x : Int) - y)) else (pure ((x : Int) * y)))); (let n := __k_lv_1; (do let __k_if_2 ← (if (decide (n < (0 : Int))) then pure true else (pure (decide (n > (9223372036854775807 : Int))))); if __k_if_2 then (pure t) else (pure (KType.NatLit n))))) | _ => (pure t))) : Id KType)
def __kayo_checked_nat_result (t : KType) (a : KType) (b : KType) (op : String) : KayoRes KType :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KType.NatLit x), (KType.NatLit y)) => (do let __k_lv_1 ← (if (op == "+") then (KayoLift.kLift (KayoInt.kAdd x y)) else (if (op == "-") then (KayoLift.kLift (KayoInt.kSub x y)) else (KayoLift.kLift (KayoInt.kMul x y)))); (let n := __k_lv_1; (do let __k_if_2 ← (if (decide (n < (0 : Int))) then pure true else (pure (decide (n > (9223372036854775807 : Int))))); if __k_if_2 then (pure t) else (pure (KType.NatLit n))))) | _ => (pure t)))
@[expose] section
inductive kayo_closed_argIn where
  | call_closed_arg (t : KType) (args : (KayoMap String KType))
  | call_closed_args (ts : KTypeList) (args : (KayoMap String KType))
inductive kayo_closed_argOut where
  | ret_closed_arg : KType → kayo_closed_argOut
  | ret_closed_args : KTypeList → kayo_closed_argOut
abbrev __kayo_req_closed_arg {ε : Type} (t : KType) (args : (KayoMap String KType)) : KayoBody kayo_closed_argIn kayo_closed_argOut ε KType :=
  KayoBody.bind (KayoBody.request (.call_closed_arg t args)) fun
    | .ret_closed_arg v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_closed_args {ε : Type} (ts : KTypeList) (args : (KayoMap String KType)) : KayoBody kayo_closed_argIn kayo_closed_argOut ε KTypeList :=
  KayoBody.bind (KayoBody.request (.call_closed_args ts args)) fun
    | .ret_closed_args v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_closed_arg (t : KType) (args : (KayoMap String KType)) : KayoBody kayo_closed_argIn kayo_closed_argOut Empty KType :=
  (match t with | (KType.Named n) => (pure (KayoMap.getOr args n t)) | (KType.NatAdd a b) => (do let __k_arg_0 ← ((__kayo_req_closed_arg a args)); let __k_arg_1 ← ((__kayo_req_closed_arg b args)); KayoLift.kLift (__kayo_checked_nat_result t __k_arg_0 __k_arg_1 "+")) | (KType.NatSub a b) => (do let __k_arg_2 ← ((__kayo_req_closed_arg a args)); let __k_arg_3 ← ((__kayo_req_closed_arg b args)); KayoLift.kLift (__kayo_checked_nat_result t __k_arg_2 __k_arg_3 "-")) | (KType.NatMul a b) => (do let __k_arg_4 ← ((__kayo_req_closed_arg a args)); let __k_arg_5 ← ((__kayo_req_closed_arg b args)); KayoLift.kLift (__kayo_checked_nat_result t __k_arg_4 __k_arg_5 "*")) | (KType.Generic n ts) => (do let __k_ca_6 ← ((__kayo_req_closed_args ts args)); pure (KType.Generic n __k_ca_6)) | (KType.Tuple a ts) => (do let __k_ca_7 ← ((__kayo_req_closed_arg a args)); let __k_ca_8 ← ((__kayo_req_closed_args ts args)); pure (KType.Tuple __k_ca_7 __k_ca_8)) | (KType.MachineStates m ss) => (do let __k_ca_9 ← ((__kayo_req_closed_arg m args)); pure (KType.MachineStates __k_ca_9 ss)) | _ => (pure t))
def __kayo_body_closed_args (ts : KTypeList) (args : (KayoMap String KType)) : KayoBody kayo_closed_argIn kayo_closed_argOut Empty KTypeList :=
  (match ts with | (KTypeList.Nil ) => (pure KTypeList.Nil) | (KTypeList.Single a) => (do let __k_ca_0 ← ((__kayo_req_closed_arg a args)); pure (KTypeList.Single __k_ca_0)) | (KTypeList.Cons a rest) => (do let __k_ca_1 ← ((__kayo_req_closed_arg a args)); let __k_ca_2 ← ((__kayo_req_closed_args rest args)); pure (KTypeList.Cons __k_ca_1 __k_ca_2)))
def kayo_closed_arg_body : kayo_closed_argIn → KayoBody kayo_closed_argIn kayo_closed_argOut Empty kayo_closed_argOut
  | .call_closed_arg t args => do let v ← __kayo_body_closed_arg t args; pure (.ret_closed_arg v)
  | .call_closed_args ts args => do let v ← __kayo_body_closed_args ts args; pure (.ret_closed_args v)
def kayo_closed_arg_step (r : kayo_closed_argIn → Outcome kayo_closed_argOut) (s : kayo_closed_argIn) := (kayo_closed_arg_body s).run r
theorem kayo_closed_arg_fuel_mono : FuelMono (runFuel kayo_closed_arg_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_closed_arg_body)
theorem kayo_closed_arg_step_eq (__r : kayo_closed_argIn → Outcome kayo_closed_argOut) (t : KType) (args : (KayoMap String KType)) :
    kayo_closed_arg_step __r (.call_closed_arg t args) =
      KayoProg.run (do let v ← __kayo_body_closed_arg t args; pure (.ret_closed_arg v)) __r := rfl
abbrev kayo_closed_argsIn := kayo_closed_argIn
abbrev kayo_closed_argsOut := kayo_closed_argOut
abbrev kayo_closed_args_step := kayo_closed_arg_step
theorem kayo_closed_args_fuel_mono : FuelMono (runFuel kayo_closed_args_step) := kayo_closed_arg_fuel_mono
theorem kayo_closed_args_step_eq (__r : kayo_closed_argIn → Outcome kayo_closed_argOut) (ts : KTypeList) (args : (KayoMap String KType)) :
    kayo_closed_args_step __r (.call_closed_args ts args) =
      KayoProg.run (do let v ← __kayo_body_closed_args ts args; pure (.ret_closed_args v)) __r := rfl
def __kayo_fn_closed_arg_fuel (fuel : Nat) (t : KType) (args : (KayoMap String KType)) : Outcome KType := do
  match ← runFuel kayo_closed_arg_step fuel (.call_closed_arg t args) with
  | .ret_closed_arg v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_closed_arg := @__kayo_fn_closed_arg_fuel
def __kayo_fn_closed_arg (t : KType) (args : (KayoMap String KType)) : Outcome KType := __kayo_fn_closed_arg_fuel defaultFuel t args
def __kayo_fn_closed_args_fuel (fuel : Nat) (ts : KTypeList) (args : (KayoMap String KType)) : Outcome KTypeList := do
  match ← runFuel kayo_closed_arg_step fuel (.call_closed_args ts args) with
  | .ret_closed_args v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_closed_args := @__kayo_fn_closed_args_fuel
def __kayo_fn_closed_args (ts : KTypeList) (args : (KayoMap String KType)) : Outcome KTypeList := __kayo_fn_closed_args_fuel defaultFuel ts args
end
@[expose] section
inductive kayo_select_instanceIn where
  | call_select_instance (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType))
inductive kayo_select_instanceOut where
  | ret_select_instance : (Except String (KayoMap String KType)) → kayo_select_instanceOut
abbrev __kayo_req_select_instance {ε : Type} (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) : KayoBody kayo_select_instanceIn kayo_select_instanceOut ε (Except String (KayoMap String KType)) :=
  KayoBody.bind (KayoBody.request (.call_select_instance ps ts outer)) fun
    | .ret_select_instance v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_select_instance (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) : KayoBody kayo_select_instanceIn kayo_select_instanceOut Empty (Except String (KayoMap String KType)) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, ts); (match __k_scrut_0 with | ((p :: pr), (t :: tr)) => (do let __k_lv_2 ← (do let __k_tr_1 ← ((__kayo_req_select_instance pr tr outer)); KayoBody.err __k_tr_1); (let rest := __k_lv_2; (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_closed_arg t outer)); (let arg := __k_lv_3; (do let __k_lv_6 ← (do let __k_scrut_5 ← (do let __k_t1_4 ← (KayoLift.kLift (__kayo_fn_v2_param_min p)); pure (__k_t1_4, arg)); (match __k_scrut_5 with | ((Option.some min), (KType.NatLit n)) => (pure (decide (n >= min))) | ((Option.some _), _) => (pure false) | (Option.none, _) => (pure true))); (let in_range := __k_lv_6; (if in_range then (do let __k_arg_8 ← (do let __k_k_7 ← (KayoLift.kLift (__kayo_fn_v2_param_name p)); pure (KayoMap.insert rest __k_k_7 arg)); pure (Except.ok __k_arg_8)) else (pure (Except.error "const-nat-out-of-range"))))))))) | _ => (do let __k_if_9 ← (KayoLift.kLift (__kayo_fn_takes_const_nat ps)); if __k_if_9 then (pure (Except.error "unbound-const-param")) else (pure (Except.ok (KayoMap.empty : KayoMap String KType)))))) : KayoBody kayo_select_instanceIn kayo_select_instanceOut String (Except String (KayoMap String KType))) Except.error
def kayo_select_instance_body : kayo_select_instanceIn → KayoBody kayo_select_instanceIn kayo_select_instanceOut Empty kayo_select_instanceOut
  | .call_select_instance ps ts outer => do let v ← __kayo_body_select_instance ps ts outer; pure (.ret_select_instance v)
def kayo_select_instance_step (r : kayo_select_instanceIn → Outcome kayo_select_instanceOut) (s : kayo_select_instanceIn) := (kayo_select_instance_body s).run r
theorem kayo_select_instance_fuel_mono : FuelMono (runFuel kayo_select_instance_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_select_instance_body)
def __kayo_fn_select_instance_fuel (fuel : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) : Outcome (Except String (KayoMap String KType)) := do
  match ← runFuel kayo_select_instance_step fuel (.call_select_instance ps ts outer) with
  | .ret_select_instance v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_select_instance := @__kayo_fn_select_instance_fuel
def __kayo_fn_select_instance (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) : Outcome (Except String (KayoMap String KType)) := __kayo_fn_select_instance_fuel defaultFuel ps ts outer
end
def __kayo_fn_tail_marker : String :=
  "#tail:"
def __kayo_fn_stateless_machine_state : KVal :=
  (KVal.Unit )
def __kayo_fn_machine_init_state (m : SealedMachine) : KayoRes KVal :=
  (let __k_scrut_0 := (m).sts; (match __k_scrut_0 with | (first_st :: _) => (do let __k_ca_1 ← (KayoLift.kLift (__kayo_fn_eval_variant_name first_st)); pure (KVal.Ctor (m).state_owner __k_ca_1 ([] : List KVal))) | [] => (pure (__kayo_fn_stateless_machine_state ))))
def __kayo_fn_with_generic_args (tps : (KayoMap String KVal)) (args : (KayoMap String KType)) : Outcome (KayoMap String KVal) :=
  ((do let __k_lv_5 ← (do let __k_fl_0 ← (pure (args).entries); let __k_fi_1 ← (pure tps); __k_fl_0.foldlM (fun acc e => (let __k_scrut_2 := (e).snd; (match __k_scrut_2 with | (KType.NatLit _) => (pure acc) | t => (do let __k_v_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_mangle_type t)); pure (KVal.Str __k_ca_3)); pure (KayoMap.insert acc (KayoConcat.kConcat (__kayo_fn_type_arg_key ) (e).fst) __k_v_4))))) __k_fi_1); (let types := __k_lv_5; (do let __k_fl_6 ← (pure ((__kayo_fn_const_param_values args)).entries); let __k_fi_7 ← (pure types); __k_fl_6.foldlM (fun acc e => (pure (KayoMap.insert acc (KayoConcat.kConcat (__kayo_fn_const_arg_key ) (e).fst) (e).snd))) __k_fi_7))) : KayoBody Unit Unit Empty (KayoMap String KVal)).run (fun _ => .timeout)
@[expose] section
inductive kayo_first_stepIn where
  | call_first_step (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld)
inductive kayo_first_stepOut where
  | ret_first_step : (Except String KVal) → kayo_first_stepOut
abbrev __kayo_req_first_step {ε : Type} (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_first_stepIn kayo_first_stepOut ε (Except String KVal) :=
  KayoBody.bind (KayoBody.request (.call_first_step sm ts fm w)) fun
    | .ret_first_step v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_first_step (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_first_stepIn kayo_first_stepOut Empty (Except String KVal) :=
  KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_select_instance (sm).generics ts (w).generic_args)); KayoBody.err __k_tr_0); (let inst := __k_lv_1; (do let __k_arg_5 ← (do let __k_ca_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_coerce_field_map fm (sm).tps)); KayoBody.lift (__kayo_fn_with_generic_args __k_arg_2 inst)); let __k_ca_4 ← (KayoLift.kLift (__kayo_fn_machine_init_state sm)); pure (KVal.Step (sm).name __k_ca_3 __k_ca_4 KVal.NoneVal)); pure (Except.ok __k_arg_5)))) : KayoBody kayo_first_stepIn kayo_first_stepOut String (Except String KVal)) Except.error
def kayo_first_step_body : kayo_first_stepIn → KayoBody kayo_first_stepIn kayo_first_stepOut Empty kayo_first_stepOut
  | .call_first_step sm ts fm w => do let v ← __kayo_body_first_step sm ts fm w; pure (.ret_first_step v)
def kayo_first_step_step (r : kayo_first_stepIn → Outcome kayo_first_stepOut) (s : kayo_first_stepIn) := (kayo_first_step_body s).run r
theorem kayo_first_step_fuel_mono : FuelMono (runFuel kayo_first_step_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_first_step_body)
def __kayo_fn_first_step_fuel (fuel : Nat) (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : Outcome (Except String KVal) := do
  match ← runFuel kayo_first_step_step fuel (.call_first_step sm ts fm w) with
  | .ret_first_step v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_first_step := @__kayo_fn_first_step_fuel
def __kayo_fn_first_step (sm : SealedMachine) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : Outcome (Except String KVal) := __kayo_fn_first_step_fuel defaultFuel sm ts fm w
end
@[expose] section
inductive kayo_eval_machine_or_compose_initIn where
  | call_eval_machine_or_compose_init (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld)
inductive kayo_eval_machine_or_compose_initOut where
  | ret_eval_machine_or_compose_init : EvalFlow → kayo_eval_machine_or_compose_initOut
abbrev __kayo_req_eval_machine_or_compose_init {ε : Type} (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_eval_machine_or_compose_initIn kayo_eval_machine_or_compose_initOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_machine_or_compose_init mname ts fm w)) fun
    | .ret_eval_machine_or_compose_init v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_eval_machine_or_compose_init (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_eval_machine_or_compose_initIn kayo_eval_machine_or_compose_initOut Empty EvalFlow :=
  (let __k_scrut_0 := (KayoMap.get (w).machines mname); (match __k_scrut_0 with | (Option.some sm) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_first_step sm ts fm w)); (match __k_scrut_1 with | (Except.ok step) => (pure (EvalFlow.Ok (KVal.List [step]))) | (Except.error code) => (pure (EvalFlow.Refused code)))) | Option.none => (pure (EvalFlow.Refused "unknown-machine"))))
def kayo_eval_machine_or_compose_init_body : kayo_eval_machine_or_compose_initIn → KayoBody kayo_eval_machine_or_compose_initIn kayo_eval_machine_or_compose_initOut Empty kayo_eval_machine_or_compose_initOut
  | .call_eval_machine_or_compose_init mname ts fm w => do let v ← __kayo_body_eval_machine_or_compose_init mname ts fm w; pure (.ret_eval_machine_or_compose_init v)
def kayo_eval_machine_or_compose_init_step (r : kayo_eval_machine_or_compose_initIn → Outcome kayo_eval_machine_or_compose_initOut) (s : kayo_eval_machine_or_compose_initIn) := (kayo_eval_machine_or_compose_init_body s).run r
theorem kayo_eval_machine_or_compose_init_fuel_mono : FuelMono (runFuel kayo_eval_machine_or_compose_init_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_eval_machine_or_compose_init_body)
def __kayo_fn_eval_machine_or_compose_init_fuel (fuel : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_eval_machine_or_compose_init_step fuel (.call_eval_machine_or_compose_init mname ts fm w) with
  | .ret_eval_machine_or_compose_init v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_machine_or_compose_init := @__kayo_fn_eval_machine_or_compose_init_fuel
def __kayo_fn_eval_machine_or_compose_init (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_machine_or_compose_init_fuel defaultFuel mname ts fm w
end
def __kayo_fn_code_flow (code : String) : EvalFlow :=
  Id.run ((let __k_scrut_0 := (kayoStrStripPrefix code "incomplete:"); (match __k_scrut_0 with | (Option.some r) => (pure (EvalFlow.Incomplete r)) | Option.none => (pure (EvalFlow.Refused code)))) : Id EvalFlow)
def __kayo_fn_is_temporal_pat (pat : KPat) : (Option (String × (String × String))) :=
  (match pat with | (KPat.List es_l) => (match (__kayo_fn_list_pat_elem_list_vec es_l) with | ((KListPatElem.RestWild ) :: ((KListPatElem.Elem (KPat.Var s1)) :: ((KListPatElem.RestBind mid) :: ((KListPatElem.Elem (KPat.Var s2)) :: [(KListPatElem.RestWild )])))) => (Option.some (s1, (mid, s2))) | _ => Option.none) | _ => Option.none)
def __kayo_fn_bytes_from_list (xs : (List KVal)) (acc : (List UInt8)) : EvalFlow :=
  Id.run ((match xs with | [] => (pure (EvalFlow.Ok (KVal.Bytes (KayoBytes.fromList acc)))) | ((KVal.Int _ n) :: rest) => (pure (__kayo_fn_bytes_from_list rest (acc ++ [(UInt8.ofNat (UInt64.ofInt n).toNat)]))) | _ => (pure (EvalFlow.Refused "bytes-from-list-non-u8"))) : Id EvalFlow)
@[expose] section
inductive kayo_configIn where
  | call_config (v : KVal)
  | call_configs (m : (KayoMap String KVal))
inductive kayo_configOut where
  | ret_config : KVal → kayo_configOut
  | ret_configs : (KayoMap String KVal) → kayo_configOut
abbrev __kayo_req_config {ε : Type} (v : KVal) : KayoBody kayo_configIn kayo_configOut ε KVal :=
  KayoBody.bind (KayoBody.request (.call_config v)) fun
    | .ret_config v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_configs {ε : Type} (m : (KayoMap String KVal)) : KayoBody kayo_configIn kayo_configOut ε (KayoMap String KVal) :=
  KayoBody.bind (KayoBody.request (.call_configs m)) fun
    | .ret_configs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_config (v : KVal) : KayoBody kayo_configIn kayo_configOut Empty KVal :=
  (match v with | (KVal.SomeVal x) => (do let __k_ca_0 ← ((__kayo_req_config x)); pure (KVal.SomeVal __k_ca_0)) | (KVal.OkVal x) => (do let __k_ca_1 ← ((__kayo_req_config x)); pure (KVal.OkVal __k_ca_1)) | (KVal.ErrVal x) => (do let __k_ca_2 ← ((__kayo_req_config x)); pure (KVal.ErrVal __k_ca_2)) | (KVal.Tuple a b) => (do let __k_ca_3 ← ((__kayo_req_config a)); let __k_ca_4 ← ((__kayo_req_config b)); pure (KVal.Tuple __k_ca_3 __k_ca_4)) | (KVal.NTuple xs) => (do let __k_ca_9 ← (do let __k_fl_5 ← (pure xs); let __k_fi_6 ← (pure ([] : List KVal)); __k_fl_5.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_8 ← ((__kayo_req_config x)); pure (__fold_acc_0 ++ [__k_e_8])))) __k_fi_6); pure (KVal.NTuple __k_ca_9)) | (KVal.List xs) => (do let __k_scrut_12 ← (do let __k_t1_10 ← (KayoLift.kLift (__kayo_fn_held_instance v)); let __k_t2_11 ← (KayoLift.kLift (__kayo_fn_last_val xs)); pure (__k_t1_10, __k_t2_11)); (match __k_scrut_12 with | ((Option.some _), (Option.some (KVal.Step m tps st _))) => (do let __k_ca_16 ← (do let __k_el_15 ← (do let __k_ca_13 ← ((__kayo_req_configs tps)); let __k_ca_14 ← ((__kayo_req_config st)); pure (KVal.Step m __k_ca_13 __k_ca_14 KVal.NoneVal)); pure [__k_el_15]); pure (KVal.List __k_ca_16)) | _ => (do let __k_ca_21 ← (do let __k_fl_17 ← (pure xs); let __k_fi_18 ← (pure ([] : List KVal)); __k_fl_17.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_20 ← ((__kayo_req_config x)); pure (__fold_acc_2 ++ [__k_e_20])))) __k_fi_18); pure (KVal.List __k_ca_21)))) | (KVal.Step m tps st ev) => (do let __k_ca_22 ← ((__kayo_req_configs tps)); let __k_ca_23 ← ((__kayo_req_config st)); let __k_ca_24 ← ((__kayo_req_config ev)); pure (KVal.Step m __k_ca_22 __k_ca_23 __k_ca_24)) | (KVal.Struct n fs) => (do let __k_ca_25 ← ((__kayo_req_configs fs)); pure (KVal.Struct n __k_ca_25)) | (KVal.Ctor n tag xs) => (do let __k_ca_30 ← (do let __k_fl_26 ← (pure xs); let __k_fi_27 ← (pure ([] : List KVal)); __k_fl_26.foldlM (fun __fold_acc_4 __fold_el_5 => (let x := __fold_el_5; (do let __k_e_29 ← ((__kayo_req_config x)); pure (__fold_acc_4 ++ [__k_e_29])))) __k_fi_27); pure (KVal.Ctor n tag __k_ca_30)) | (KVal.CtorStruct n tag fs) => (do let __k_ca_31 ← ((__kayo_req_configs fs)); pure (KVal.CtorStruct n tag __k_ca_31)) | (KVal.Map m) => (do let __k_ca_36 ← (do let __k_fl_32 ← (pure (m).entries); let __k_fi_33 ← (pure (KayoMap.empty : KayoMap KVal KVal)); __k_fl_32.foldlM (fun acc e => (do let __k_k_34 ← ((__kayo_req_config (e).fst)); let __k_v_35 ← ((__kayo_req_config (e).snd)); pure (KayoMap.insert acc __k_k_34 __k_v_35))) __k_fi_33); pure (KVal.Map __k_ca_36)) | (KVal.Set m) => (do let __k_ca_40 ← (do let __k_fl_37 ← (pure (m).entries); let __k_fi_38 ← (pure (KayoMap.empty : KayoMap KVal Bool)); __k_fl_37.foldlM (fun acc e => (do let __k_k_39 ← ((__kayo_req_config (e).fst)); pure (KayoMap.insert acc __k_k_39 (e).snd))) __k_fi_38); pure (KVal.Set __k_ca_40)) | (KVal.Pool m n items) => (do let __k_ca_44 ← (do let __k_fl_41 ← (pure (items).entries); let __k_fi_42 ← (pure items); __k_fl_41.foldlM (fun acc e => (do let __k_v_43 ← ((__kayo_req_config (e).snd)); pure (KayoMap.insert acc (e).fst __k_v_43))) __k_fi_42); pure (KVal.Pool m n __k_ca_44)) | _ => (pure v))
def __kayo_body_configs (m : (KayoMap String KVal)) : KayoBody kayo_configIn kayo_configOut Empty (KayoMap String KVal) :=
  (do let __k_fl_0 ← (pure (m).entries); let __k_fi_1 ← (pure m); __k_fl_0.foldlM (fun acc e => (do let __k_v_2 ← ((__kayo_req_config (e).snd)); pure (KayoMap.insert acc (e).fst __k_v_2))) __k_fi_1)
def kayo_config_body : kayo_configIn → KayoBody kayo_configIn kayo_configOut Empty kayo_configOut
  | .call_config v => do let v ← __kayo_body_config v; pure (.ret_config v)
  | .call_configs m => do let v ← __kayo_body_configs m; pure (.ret_configs v)
def kayo_config_step (r : kayo_configIn → Outcome kayo_configOut) (s : kayo_configIn) := (kayo_config_body s).run r
theorem kayo_config_fuel_mono : FuelMono (runFuel kayo_config_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_config_body)
theorem kayo_config_step_eq (__r : kayo_configIn → Outcome kayo_configOut) (v : KVal) :
    kayo_config_step __r (.call_config v) =
      KayoProg.run (do let v ← __kayo_body_config v; pure (.ret_config v)) __r := rfl
abbrev kayo_configsIn := kayo_configIn
abbrev kayo_configsOut := kayo_configOut
abbrev kayo_configs_step := kayo_config_step
theorem kayo_configs_fuel_mono : FuelMono (runFuel kayo_configs_step) := kayo_config_fuel_mono
theorem kayo_configs_step_eq (__r : kayo_configIn → Outcome kayo_configOut) (m : (KayoMap String KVal)) :
    kayo_configs_step __r (.call_configs m) =
      KayoProg.run (do let v ← __kayo_body_configs m; pure (.ret_configs v)) __r := rfl
def __kayo_fn_config_fuel (fuel : Nat) (v : KVal) : Outcome KVal := do
  match ← runFuel kayo_config_step fuel (.call_config v) with
  | .ret_config v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_config := @__kayo_fn_config_fuel
def __kayo_fn_config (v : KVal) : Outcome KVal := __kayo_fn_config_fuel defaultFuel v
def __kayo_fn_configs_fuel (fuel : Nat) (m : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := do
  match ← runFuel kayo_config_step fuel (.call_configs m) with
  | .ret_configs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_configs := @__kayo_fn_configs_fuel
def __kayo_fn_configs (m : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := __kayo_fn_configs_fuel defaultFuel m
end
@[expose] section
inductive kayo_key_fieldsIn where
  | call_key_fields (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal))
  | call_key_like (k : KVal) (sample : KVal)
  | call_key_parts (xs : (List KVal)) (ys : (List KVal))
inductive kayo_key_fieldsOut where
  | ret_key_fields : (KayoMap String KVal) → kayo_key_fieldsOut
  | ret_key_like : KVal → kayo_key_fieldsOut
  | ret_key_parts : (List KVal) → kayo_key_fieldsOut
abbrev __kayo_req_key_fields {ε : Type} (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut ε (KayoMap String KVal) :=
  KayoBody.bind (KayoBody.request (.call_key_fields xs ys)) fun
    | .ret_key_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_key_like {ε : Type} (k : KVal) (sample : KVal) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut ε KVal :=
  KayoBody.bind (KayoBody.request (.call_key_like k sample)) fun
    | .ret_key_like v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_key_parts {ε : Type} (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut ε (List KVal) :=
  KayoBody.bind (KayoBody.request (.call_key_parts xs ys)) fun
    | .ret_key_parts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_key_fields (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut Empty (KayoMap String KVal) :=
  (do let __k_fl_0 ← (pure (xs).entries); let __k_fi_1 ← (pure (KayoMap.empty : KayoMap String KVal)); __k_fl_0.foldlM (fun acc p => (do let __k_v_2 ← ((__kayo_req_key_like (p).snd (KayoMap.getOr ys (p).fst (p).snd))); pure (KayoMap.insert acc (p).fst __k_v_2))) __k_fi_1)
def __kayo_body_key_like (k : KVal) (sample : KVal) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut Empty KVal :=
  (let __k_scrut_0 := (k, sample); (match __k_scrut_0 with | ((KVal.Int (KWidth.Int ) n), (KVal.Int w _)) => (pure (KVal.Int w n)) | ((KVal.Int (KWidth.Int ) n), (KVal.U256Val _)) => (pure (KVal.U256Val (kayoIntToU256 n))) | ((KVal.SomeVal x), (KVal.SomeVal y)) => (do let __k_ca_1 ← ((__kayo_req_key_like x y)); pure (KVal.SomeVal __k_ca_1)) | ((KVal.OkVal x), (KVal.OkVal y)) => (do let __k_ca_2 ← ((__kayo_req_key_like x y)); pure (KVal.OkVal __k_ca_2)) | ((KVal.ErrVal x), (KVal.ErrVal y)) => (do let __k_ca_3 ← ((__kayo_req_key_like x y)); pure (KVal.ErrVal __k_ca_3)) | ((KVal.Tuple a b), (KVal.Tuple c d)) => (do let __k_ca_4 ← ((__kayo_req_key_like a c)); let __k_ca_5 ← ((__kayo_req_key_like b d)); pure (KVal.Tuple __k_ca_4 __k_ca_5)) | ((KVal.NTuple xs), (KVal.NTuple ys)) => (do let __k_ca_6 ← ((__kayo_req_key_parts xs ys)); pure (KVal.NTuple __k_ca_6)) | ((KVal.List xs), (KVal.List ys)) => (do let __k_ca_13 ← (do let __k_fl_7 ← (pure xs); let __k_fi_8 ← (pure ([] : List KVal)); __k_fl_7.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_12 ← (do let __k_fl_10 ← (pure ys); let __k_fi_11 ← (pure x); __k_fl_10.foldlM (fun v y => ((__kayo_req_key_like v y))) __k_fi_11); pure (__fold_acc_0 ++ [__k_e_12])))) __k_fi_8); pure (KVal.List __k_ca_13)) | ((KVal.Struct n xs), (KVal.Struct _ ys)) => (do let __k_ca_14 ← ((__kayo_req_key_fields xs ys)); pure (KVal.Struct n __k_ca_14)) | ((KVal.Ctor n v xs), (KVal.Ctor _ u ys)) => (if (v == u) then (do let __k_ca_15 ← ((__kayo_req_key_parts xs ys)); pure (KVal.Ctor n v __k_ca_15)) else (pure k)) | ((KVal.CtorStruct n v xs), (KVal.CtorStruct _ u ys)) => (if (v == u) then (do let __k_ca_16 ← ((__kayo_req_key_fields xs ys)); pure (KVal.CtorStruct n v __k_ca_16)) else (pure k)) | ((KVal.Map xs), (KVal.Map ys)) => (let samples := (ys).entries; (do let __k_ca_26 ← (do let __k_fl_18 ← (pure (xs).entries); let __k_fi_19 ← (pure (KayoMap.empty : KayoMap KVal KVal)); __k_fl_18.foldlM (fun acc p => (do let __k_k_22 ← (do let __k_fl_20 ← (pure samples); let __k_fi_21 ← (pure (p).fst); __k_fl_20.foldlM (fun x q => ((__kayo_req_key_like x (q).fst))) __k_fi_21); let __k_v_25 ← (do let __k_fl_23 ← (pure samples); let __k_fi_24 ← (pure (p).snd); __k_fl_23.foldlM (fun x q => ((__kayo_req_key_like x (q).snd))) __k_fi_24); pure (KayoMap.insert acc __k_k_22 __k_v_25))) __k_fi_19); pure (KVal.Map __k_ca_26))) | ((KVal.Set xs), (KVal.Set ys)) => (let samples := (ys).entries; (do let __k_ca_33 ← (do let __k_fl_28 ← (pure (xs).entries); let __k_fi_29 ← (pure (KayoMap.empty : KayoMap KVal Bool)); __k_fl_28.foldlM (fun acc p => (do let __k_k_32 ← (do let __k_fl_30 ← (pure samples); let __k_fi_31 ← (pure (p).fst); __k_fl_30.foldlM (fun x q => ((__kayo_req_key_like x (q).fst))) __k_fi_31); pure (KayoMap.insert acc __k_k_32 true))) __k_fi_29); pure (KVal.Set __k_ca_33))) | _ => (pure k)))
def __kayo_body_key_parts (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_key_fieldsIn kayo_key_fieldsOut Empty (List KVal) :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: xr), (y :: yr)) => (do let __k_a_2 ← (do let __k_el_1 ← ((__kayo_req_key_like x y)); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_key_parts xr yr)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure xs)))
def kayo_key_fields_body : kayo_key_fieldsIn → KayoBody kayo_key_fieldsIn kayo_key_fieldsOut Empty kayo_key_fieldsOut
  | .call_key_fields xs ys => do let v ← __kayo_body_key_fields xs ys; pure (.ret_key_fields v)
  | .call_key_like k sample => do let v ← __kayo_body_key_like k sample; pure (.ret_key_like v)
  | .call_key_parts xs ys => do let v ← __kayo_body_key_parts xs ys; pure (.ret_key_parts v)
def kayo_key_fields_step (r : kayo_key_fieldsIn → Outcome kayo_key_fieldsOut) (s : kayo_key_fieldsIn) := (kayo_key_fields_body s).run r
theorem kayo_key_fields_fuel_mono : FuelMono (runFuel kayo_key_fields_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_key_fields_body)
theorem kayo_key_fields_step_eq (__r : kayo_key_fieldsIn → Outcome kayo_key_fieldsOut) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    kayo_key_fields_step __r (.call_key_fields xs ys) =
      KayoProg.run (do let v ← __kayo_body_key_fields xs ys; pure (.ret_key_fields v)) __r := rfl
abbrev kayo_key_likeIn := kayo_key_fieldsIn
abbrev kayo_key_likeOut := kayo_key_fieldsOut
abbrev kayo_key_like_step := kayo_key_fields_step
theorem kayo_key_like_fuel_mono : FuelMono (runFuel kayo_key_like_step) := kayo_key_fields_fuel_mono
theorem kayo_key_like_step_eq (__r : kayo_key_fieldsIn → Outcome kayo_key_fieldsOut) (k : KVal) (sample : KVal) :
    kayo_key_like_step __r (.call_key_like k sample) =
      KayoProg.run (do let v ← __kayo_body_key_like k sample; pure (.ret_key_like v)) __r := rfl
abbrev kayo_key_partsIn := kayo_key_fieldsIn
abbrev kayo_key_partsOut := kayo_key_fieldsOut
abbrev kayo_key_parts_step := kayo_key_fields_step
theorem kayo_key_parts_fuel_mono : FuelMono (runFuel kayo_key_parts_step) := kayo_key_fields_fuel_mono
theorem kayo_key_parts_step_eq (__r : kayo_key_fieldsIn → Outcome kayo_key_fieldsOut) (xs : (List KVal)) (ys : (List KVal)) :
    kayo_key_parts_step __r (.call_key_parts xs ys) =
      KayoProg.run (do let v ← __kayo_body_key_parts xs ys; pure (.ret_key_parts v)) __r := rfl
def __kayo_fn_key_fields_fuel (fuel : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := do
  match ← runFuel kayo_key_fields_step fuel (.call_key_fields xs ys) with
  | .ret_key_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_key_fields := @__kayo_fn_key_fields_fuel
def __kayo_fn_key_fields (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) : Outcome (KayoMap String KVal) := __kayo_fn_key_fields_fuel defaultFuel xs ys
def __kayo_fn_key_like_fuel (fuel : Nat) (k : KVal) (sample : KVal) : Outcome KVal := do
  match ← runFuel kayo_key_fields_step fuel (.call_key_like k sample) with
  | .ret_key_like v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_key_like := @__kayo_fn_key_like_fuel
def __kayo_fn_key_like (k : KVal) (sample : KVal) : Outcome KVal := __kayo_fn_key_like_fuel defaultFuel k sample
def __kayo_fn_key_parts_fuel (fuel : Nat) (xs : (List KVal)) (ys : (List KVal)) : Outcome (List KVal) := do
  match ← runFuel kayo_key_fields_step fuel (.call_key_parts xs ys) with
  | .ret_key_parts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_key_parts := @__kayo_fn_key_parts_fuel
def __kayo_fn_key_parts (xs : (List KVal)) (ys : (List KVal)) : Outcome (List KVal) := __kayo_fn_key_parts_fuel defaultFuel xs ys
end
def __kayo_fn_collection_insert {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] [KayoCmp V] (m : (KayoMap KVal V)) (k : KVal) (value : V) : Outcome (KayoMap KVal V) :=
  ((let entries := (m).entries; (do let __k_lv_3 ← (do let __k_fl_1 ← (pure entries); let __k_fi_2 ← (KayoBody.lift (__kayo_fn_config k)); __k_fl_1.foldlM (fun x p => (KayoBody.lift (__kayo_fn_key_like x (p).fst))) __k_fi_2); (let key := __k_lv_3; (do let __k_lv_7 ← (do let __k_fl_4 ← (pure entries); let __k_fi_5 ← (pure m); __k_fl_4.foldlM (fun acc p => (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_key_like (p).fst key)); (let x := __k_lv_6; (if (x == (p).fst) then (pure acc) else (pure (KayoMap.insert (KayoMap.remove acc (p).fst) x (p).snd)))))) __k_fi_5); (let refined := __k_lv_7; (pure (KayoMap.insert refined key value))))))) : KayoBody Unit Unit Empty (KayoMap KVal V)).run (fun _ => .timeout)
def __kayo_fn_collection_key {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] [KayoCmp V] (m : (KayoMap KVal V)) (key : KVal) : Outcome KVal :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_config key)); (let k := __k_lv_0; (if (KayoMap.contains m k) then (pure k) else (do let __k_fl_1 ← (pure (m).entries); let __k_fi_2 ← (pure k); __k_fl_1.foldlM (fun found p => (do let __k_if_5 ← (do let __k_cmp_3 ← (KayoBody.lift (__kayo_fn_key_like k (p).fst)); let __k_cmp_4 ← (KayoBody.lift (__kayo_fn_key_like (p).fst k)); pure (__k_cmp_3 == __k_cmp_4)); if __k_if_5 then (pure (p).fst) else (pure found))) __k_fi_2)))) : KayoBody Unit Unit Empty KVal).run (fun _ => .timeout)
@[expose] section
inductive kayo_bind_closure_paramsIn where
  | call_bind_closure_params (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal))
inductive kayo_bind_closure_paramsOut where
  | ret_bind_closure_params : (Option (KayoMap String KVal)) → kayo_bind_closure_paramsOut
abbrev __kayo_req_bind_closure_params {ε : Type} (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_bind_closure_paramsIn kayo_bind_closure_paramsOut ε (Option (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_bind_closure_params ps args env)) fun
    | .ret_bind_closure_params v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bind_closure_params (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) : KayoBody kayo_bind_closure_paramsIn kayo_bind_closure_paramsOut Empty (Option (KayoMap String KVal)) :=
  KayoBody.finish ((let __k_scrut_0 := (ps, args); (match __k_scrut_0 with | ([], []) => (pure (Option.some env)) | ((p :: pr), (a :: ar)) => (do let __k_lv_2 ← (do let __k_tr_1 ← (KayoBody.lift (__kayo_fn_match_pat p a (KayoMap.empty : KayoMap String KVal))); KayoBody.opt __k_tr_1); (let bound := __k_lv_2; (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env bound)); (__kayo_req_bind_closure_params pr ar __k_arg_3)))) | _ => (pure (Option.some env)))) : KayoBody kayo_bind_closure_paramsIn kayo_bind_closure_paramsOut Unit (Option (KayoMap String KVal))) (fun _ => Option.none)
def kayo_bind_closure_params_body : kayo_bind_closure_paramsIn → KayoBody kayo_bind_closure_paramsIn kayo_bind_closure_paramsOut Empty kayo_bind_closure_paramsOut
  | .call_bind_closure_params ps args env => do let v ← __kayo_body_bind_closure_params ps args env; pure (.ret_bind_closure_params v)
def kayo_bind_closure_params_step (r : kayo_bind_closure_paramsIn → Outcome kayo_bind_closure_paramsOut) (s : kayo_bind_closure_paramsIn) := (kayo_bind_closure_params_body s).run r
theorem kayo_bind_closure_params_fuel_mono : FuelMono (runFuel kayo_bind_closure_params_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bind_closure_params_body)
def __kayo_fn_bind_closure_params_fuel (fuel : Nat) (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := do
  match ← runFuel kayo_bind_closure_params_step fuel (.call_bind_closure_params ps args env) with
  | .ret_bind_closure_params v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bind_closure_params := @__kayo_fn_bind_closure_params_fuel
def __kayo_fn_bind_closure_params (ps : (List KPat)) (args : (List KVal)) (env : (KayoMap String KVal)) : Outcome (Option (KayoMap String KVal)) := __kayo_fn_bind_closure_params_fuel defaultFuel ps args env
end
def __kayo_fn_compose_is_terminal_val (v : KVal) (w : EvalWorld) : KayoRes Bool :=
  (match v with | (KVal.List steps) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure false) else (do let __k_scrut_2 ← (do let __k_i_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_1 KVal.Unit)); (match __k_scrut_2 with | (KVal.Step mname _ (KVal.Ctor _ st_name _) _) | (KVal.Step mname _ (KVal.CtorStruct _ st_name _) _) => (let __k_scrut_3 := (KayoMap.get (w).machines mname); (match __k_scrut_3 with | (Option.some sm) => (pure (KayoSet.contains (sm).terminals st_name)) | Option.none => (pure false))) | _ => (pure false))))) | _ => (pure false))
def __kayo_fn_u256_opt_val (o : (Option KayoU256)) : KVal :=
  (match o with | (Option.some u) => (KVal.SomeVal (KVal.U256Val u)) | Option.none => (KVal.NoneVal ))
def __kayo_fn_eval_width_qual (ns : String) (op : String) (args : (List KVal)) : Outcome (Option EvalFlow) :=
  ((if (ns == "F32") then (let __k_scrut_0 := (op, args); (match __k_scrut_0 with | ("from_bits", [v]) => (let __k_scrut_1 := (__kayo_fn_val_to_int v); (match __k_scrut_1 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.fromBits (UInt32.ofNat (UInt64.ofInt n).toNat)))))) | Option.none => (pure Option.none))) | ("to_bits", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U32 (Int.ofNat (KayoF32.toBits x).toNat))))) | ("is_nan", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.isNaN x))))) | ("is_infinite", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.isInfinite x))))) | ("neg", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.neg x))))) | ("abs", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.abs x))))) | ("sqrt", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.sqrt x))))) | ("add", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.add a b))))) | ("sub", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.sub a b))))) | ("mul", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.mul a b))))) | ("div", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.div a b))))) | ("rem", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF32.rem a b))))) | ("ieee_eq", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.ieeeEq a b))))) | ("ieee_lt", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.ieeeLt a b))))) | ("ieee_le", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.ieeeLe a b))))) | ("ieee_gt", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.ieeeGt a b))))) | ("ieee_ge", ((KVal.F32Val a) :: [(KVal.F32Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF32.ieeeGe a b))))) | ("to_f64", [(KVal.F32Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF32.toF64 x))))) | _ => (pure Option.none))) else (if (ns == "F64") then (let __k_scrut_2 := (op, args); (match __k_scrut_2 with | ("from_bits", [v]) => (let __k_scrut_3 := (__kayo_fn_val_to_int v); (match __k_scrut_3 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.fromBits (UInt64.ofInt n)))))) | Option.none => (pure Option.none))) | ("to_bits", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U64 (Int.ofNat (KayoF64.toBits x).toNat))))) | ("is_nan", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.isNaN x))))) | ("is_infinite", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.isInfinite x))))) | ("neg", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.neg x))))) | ("abs", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.abs x))))) | ("sqrt", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.sqrt x))))) | ("add", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.add a b))))) | ("sub", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.sub a b))))) | ("mul", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.mul a b))))) | ("div", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.div a b))))) | ("rem", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.F64Val (KayoF64.rem a b))))) | ("ieee_eq", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.ieeeEq a b))))) | ("ieee_lt", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.ieeeLt a b))))) | ("ieee_le", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.ieeeLe a b))))) | ("ieee_gt", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.ieeeGt a b))))) | ("ieee_ge", ((KVal.F64Val a) :: [(KVal.F64Val b)])) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (KayoF64.ieeeGe a b))))) | ("to_f32", [(KVal.F64Val x)]) => (pure (Option.some (EvalFlow.Ok (KVal.F32Val (KayoF64.toF32 x))))) | _ => (pure Option.none))) else (if (ns == "U256") then (let __k_scrut_4 := (op, args); (match __k_scrut_4 with | ("from_u64", [v]) => (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_cast_source KWidth.U64 v)); (match __k_scrut_5 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoIntToU256 n))))) | Option.none => (pure Option.none))) | ("from_int", [v]) => (let __k_scrut_6 := (__kayo_fn_val_to_u256 v); (match __k_scrut_6 with | (Option.some u) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val u)))) | Option.none => (pure Option.none))) | ("to_u64", [v]) => (let __k_scrut_7 := (__kayo_fn_val_to_u256 v); (match __k_scrut_7 with | (Option.some u) => (do let __k_arg_9 ← (do let __k_ca_8 ← (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U64 u)); pure (EvalFlow.Ok __k_ca_8)); pure (Option.some __k_arg_9)) | Option.none => (pure Option.none))) | ("to_u8", [v]) => (let __k_scrut_10 := (__kayo_fn_val_to_u256 v); (match __k_scrut_10 with | (Option.some u) => (do let __k_arg_12 ← (do let __k_ca_11 ← (KayoLift.kLift (__kayo_checked_narrow_u256 KWidth.U8 u)); pure (EvalFlow.Ok __k_ca_11)); pure (Option.some __k_arg_12)) | Option.none => (pure Option.none))) | ("to_int", [v]) => (let __k_scrut_13 := (__kayo_fn_val_to_u256 v); (match __k_scrut_13 with | (Option.some u) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_to_int_val u)))) | Option.none => (pure Option.none))) | ("to_str", [v]) => (let __k_scrut_14 := (__kayo_fn_val_to_u256 v); (match __k_scrut_14 with | (Option.some u) => (pure (Option.some (EvalFlow.Ok (KVal.Str (KayoU256.toStr u))))) | Option.none => (pure Option.none))) | ("to_hex", [v]) => (let __k_scrut_15 := (__kayo_fn_val_to_u256 v); (match __k_scrut_15 with | (Option.some u) => (pure (Option.some (EvalFlow.Ok (KVal.Str (KayoU256.toHex u))))) | Option.none => (pure Option.none))) | ("from_hex", [(KVal.Str s)]) => (do let __k_arg_18 ← (do let __k_ca_17 ← (let __k_scrut_16 := (KayoU256.fromHex s); (match __k_scrut_16 with | (Option.some u) => (pure (KVal.SomeVal (KVal.U256Val u))) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_17)); pure (Option.some __k_arg_18)) | ("wrapping_add", (a :: [b])) => (let __k_scrut_19 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_19 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoWrapAddU256 x y))))) | _ => (pure Option.none))) | ("wrapping_sub", (a :: [b])) => (let __k_scrut_20 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_20 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoWrapSubU256 x y))))) | _ => (pure Option.none))) | ("wrapping_mul", (a :: [b])) => (let __k_scrut_21 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_21 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoWrapMulU256 x y))))) | _ => (pure Option.none))) | ("checked_add", (a :: [b])) => (let __k_scrut_22 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_22 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_opt_val (kayoCheckedAdd x y))))) | _ => (pure Option.none))) | ("checked_sub", (a :: [b])) => (let __k_scrut_23 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_23 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_opt_val (kayoCheckedSub x y))))) | _ => (pure Option.none))) | ("checked_mul", (a :: [b])) => (let __k_scrut_24 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_24 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_opt_val (kayoCheckedMul x y))))) | _ => (pure Option.none))) | ("checked_div", (a :: [b])) => (let __k_scrut_25 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_25 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_opt_val (kayoCheckedDiv x y))))) | _ => (pure Option.none))) | ("checked_rem", (a :: [b])) => (let __k_scrut_26 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_26 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (__kayo_fn_u256_opt_val (kayoCheckedRem x y))))) | _ => (pure Option.none))) | ("trunc_div", (a :: [b])) => (let __k_scrut_27 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_27 with | ((Option.some x), (Option.some y)) => (do let __k_arg_29 ← (let __k_scrut_28 := (kayoCheckedDiv x y); (match __k_scrut_28 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "div-by-zero")))); pure (Option.some __k_arg_29)) | _ => (pure Option.none))) | ("trunc_rem", (a :: [b])) => (let __k_scrut_30 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_30 with | ((Option.some x), (Option.some y)) => (do let __k_arg_32 ← (let __k_scrut_31 := (kayoCheckedRem x y); (match __k_scrut_31 with | (Option.some v) => (pure (EvalFlow.Ok (KVal.U256Val v))) | Option.none => (pure (EvalFlow.Refused "div-by-zero")))); pure (Option.some __k_arg_32)) | _ => (pure Option.none))) | ("saturating_add", (a :: [b])) => (let __k_scrut_33 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_33 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoSatAddU256 x y))))) | _ => (pure Option.none))) | ("saturating_sub", (a :: [b])) => (let __k_scrut_34 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_34 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoSatSub x y))))) | _ => (pure Option.none))) | ("saturating_mul", (a :: [b])) => (let __k_scrut_35 := ((__kayo_fn_val_to_u256 a), (__kayo_fn_val_to_u256 b)); (match __k_scrut_35 with | ((Option.some x), (Option.some y)) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoSatMulU256 x y))))) | _ => (pure Option.none))) | _ => (do let __k_scrut_36 ← (KayoBody.lift (__kayo_fn_eval_fixed_width_qual KWidth.U256 op args)); (match __k_scrut_36 with | (Option.some res) => (pure (Option.some (__kayo_fn_wrap_res_flow res))) | Option.none => (pure Option.none))))) else (do let __k_if_41 ← (do let __k_sc_40 ← (do let __k_sc_39 ← (do let __k_sc_38 ← (do let __k_sc_37 ← (if (ns == "U8") then pure true else (pure (ns == "U16"))); if __k_sc_37 then pure true else (pure (ns == "U32"))); if __k_sc_38 then pure true else (pure (ns == "U64"))); if __k_sc_39 then pure true else (pure (ns == "I64"))); if __k_sc_40 then pure true else (pure (ns == "Int"))); if __k_if_41 then (do let __k_lv_42 ← (if (ns == "U8") then (pure KWidth.U8) else (if (ns == "U16") then (pure KWidth.U16) else (if (ns == "U32") then (pure KWidth.U32) else (if (ns == "U64") then (pure KWidth.U64) else (if (ns == "I64") then (pure KWidth.I64) else (pure KWidth.Int)))))); (let w := __k_lv_42; (let __k_scrut_43 := (op, args); (match __k_scrut_43 with | ("to_u8", [v]) => (do let __k_scrut_44 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_44 with | (Option.some n) => (do let __k_arg_47 ← (do let __k_ca_46 ← (do let __k_ca_45 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U8 n)); pure (KVal.Int KWidth.U8 __k_ca_45)); pure (EvalFlow.Ok __k_ca_46)); pure (Option.some __k_arg_47)) | Option.none => (pure Option.none))) | ("to_u32", [v]) => (do let __k_scrut_48 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_48 with | (Option.some n) => (do let __k_arg_51 ← (do let __k_ca_50 ← (do let __k_ca_49 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U32 n)); pure (KVal.Int KWidth.U32 __k_ca_49)); pure (EvalFlow.Ok __k_ca_50)); pure (Option.some __k_arg_51)) | Option.none => (pure Option.none))) | ("to_u64", [v]) => (do let __k_scrut_52 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_52 with | (Option.some n) => (do let __k_arg_55 ← (do let __k_ca_54 ← (do let __k_ca_53 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.U64 n)); pure (KVal.Int KWidth.U64 __k_ca_53)); pure (EvalFlow.Ok __k_ca_54)); pure (Option.some __k_arg_55)) | Option.none => (pure Option.none))) | ("to_i64", [v]) => (do let __k_scrut_56 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_56 with | (Option.some n) => (do let __k_arg_59 ← (do let __k_ca_58 ← (do let __k_ca_57 ← (KayoLift.kLift (__kayo_checked_mask_width KWidth.I64 n)); pure (KVal.Int KWidth.I64 __k_ca_57)); pure (EvalFlow.Ok __k_ca_58)); pure (Option.some __k_arg_59)) | Option.none => (pure Option.none))) | ("to_str", [v]) => (let __k_scrut_60 := (__kayo_fn_val_to_int v); (match __k_scrut_60 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.Str (toString (n : Int)))))) | Option.none => (pure Option.none))) | ("to_int", [v]) => (do let __k_scrut_61 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_61 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.Int n)))) | Option.none => (pure Option.none))) | ("to_u256", [v]) => (do let __k_scrut_62 ← (KayoLift.kLift (__kayo_fn_cast_source w v)); (match __k_scrut_62 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (kayoIntToU256 n))))) | Option.none => (pure Option.none))) | ("wrapping_add", (a :: [b])) => (let __k_scrut_63 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_63 with | ((Option.some x), (Option.some y)) => (do let __k_arg_67 ← (do let __k_ca_66 ← (do let __k_ca_65 ← (do let __k_arg_64 ← (KayoLift.kLift (KayoInt.kAdd x y)); KayoLift.kLift (__kayo_checked_mask_width w __k_arg_64)); pure (KVal.Int w __k_ca_65)); pure (EvalFlow.Ok __k_ca_66)); pure (Option.some __k_arg_67)) | _ => (pure Option.none))) | ("wrapping_sub", (a :: [b])) => (let __k_scrut_68 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_68 with | ((Option.some x), (Option.some y)) => (do let __k_arg_72 ← (do let __k_ca_71 ← (do let __k_ca_70 ← (do let __k_arg_69 ← (KayoLift.kLift (KayoInt.kSub x y)); KayoLift.kLift (__kayo_checked_mask_width w __k_arg_69)); pure (KVal.Int w __k_ca_70)); pure (EvalFlow.Ok __k_ca_71)); pure (Option.some __k_arg_72)) | _ => (pure Option.none))) | ("wrapping_mul", (a :: [b])) => (let __k_scrut_73 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_73 with | ((Option.some x), (Option.some y)) => (do let __k_arg_76 ← (do let __k_ca_75 ← (do let __k_ca_74 ← (KayoLift.kLift (__kayo_checked_wrapping_mul_int w x y)); pure (KVal.Int w __k_ca_74)); pure (EvalFlow.Ok __k_ca_75)); pure (Option.some __k_arg_76)) | _ => (pure Option.none))) | ("saturating_add", (a :: [b])) => (let __k_scrut_77 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_77 with | ((Option.some x), (Option.some y)) => (do let __k_arg_80 ← (do let __k_ca_79 ← (do let __k_arg_78 ← (KayoLift.kLift (KayoInt.kAdd x y)); KayoLift.kLift (__kayo_checked_saturating_int w __k_arg_78)); pure (EvalFlow.Ok __k_ca_79)); pure (Option.some __k_arg_80)) | _ => (pure Option.none))) | ("saturating_sub", (a :: [b])) => (let __k_scrut_81 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_81 with | ((Option.some x), (Option.some y)) => (do let __k_arg_84 ← (do let __k_ca_83 ← (do let __k_arg_82 ← (KayoLift.kLift (KayoInt.kSub x y)); KayoLift.kLift (__kayo_checked_saturating_int w __k_arg_82)); pure (EvalFlow.Ok __k_ca_83)); pure (Option.some __k_arg_84)) | _ => (pure Option.none))) | ("saturating_mul", (a :: [b])) => (let __k_scrut_85 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_85 with | ((Option.some x), (Option.some y)) => (do let __k_arg_87 ← (do let __k_ca_86 ← (KayoLift.kLift (__kayo_checked_saturating_mul_int w x y)); pure (EvalFlow.Ok __k_ca_86)); pure (Option.some __k_arg_87)) | _ => (pure Option.none))) | ("checked_add", (a :: [b])) => (let __k_scrut_88 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_88 with | ((Option.some x), (Option.some y)) => (do let __k_scrut_90 ← (do let __k_arg_89 ← (KayoLift.kLift (KayoInt.kAdd x y)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_89)); (match __k_scrut_90 with | (Except.ok v) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | (Except.error _) => (pure (Option.some (EvalFlow.Ok KVal.NoneVal))))) | _ => (pure Option.none))) | ("checked_sub", (a :: [b])) => (let __k_scrut_91 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_91 with | ((Option.some x), (Option.some y)) => (do let __k_scrut_93 ← (do let __k_arg_92 ← (KayoLift.kLift (KayoInt.kSub x y)); KayoLift.kLift (__kayo_checked_checked_int w __k_arg_92)); (match __k_scrut_93 with | (Except.ok v) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | (Except.error _) => (pure (Option.some (EvalFlow.Ok KVal.NoneVal))))) | _ => (pure Option.none))) | ("checked_mul", (a :: [b])) => (let __k_scrut_94 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_94 with | ((Option.some x), (Option.some y)) => (do let __k_scrut_95 ← (KayoLift.kLift (__kayo_checked_checked_mul_int w x y)); (match __k_scrut_95 with | (Except.ok v) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | (Except.error _) => (pure (Option.some (EvalFlow.Ok KVal.NoneVal))))) | _ => (pure Option.none))) | ("checked_div", (a :: [b])) => (let __k_scrut_96 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_96 with | ((Option.some x), (Option.some y)) => (do let __k_scrut_97 ← (KayoLift.kLift (__kayo_checked_checked_div w x y)); (match __k_scrut_97 with | (Except.ok v) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | (Except.error _) => (pure (Option.some (EvalFlow.Ok KVal.NoneVal))))) | _ => (pure Option.none))) | ("checked_rem", (a :: [b])) => (let __k_scrut_98 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_98 with | ((Option.some x), (Option.some y)) => (do let __k_scrut_99 ← (KayoLift.kLift (__kayo_checked_checked_rem w x y)); (match __k_scrut_99 with | (Except.ok v) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | (Except.error _) => (pure (Option.some (EvalFlow.Ok KVal.NoneVal))))) | _ => (pure Option.none))) | ("trunc_div", (a :: [b])) => (let __k_scrut_100 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_100 with | ((Option.some x), (Option.some y)) => (do let __k_arg_102 ← (do let __k_arg_101 ← (KayoLift.kLift (__kayo_checked_checked_trunc_div w x y)); pure (__kayo_fn_wrap_res_flow __k_arg_101)); pure (Option.some __k_arg_102)) | _ => (pure Option.none))) | ("trunc_rem", (a :: [b])) => (let __k_scrut_103 := ((__kayo_fn_val_to_int a), (__kayo_fn_val_to_int b)); (match __k_scrut_103 with | ((Option.some x), (Option.some y)) => (do let __k_arg_105 ← (do let __k_arg_104 ← (KayoLift.kLift (__kayo_checked_checked_trunc_rem w x y)); pure (__kayo_fn_wrap_res_flow __k_arg_104)); pure (Option.some __k_arg_105)) | _ => (pure Option.none))) | _ => (do let __k_scrut_106 ← (KayoBody.lift (__kayo_fn_eval_fixed_width_qual w op args)); (match __k_scrut_106 with | (Option.some res) => (pure (Option.some (__kayo_fn_wrap_res_flow res))) | Option.none => (pure Option.none))))))) else (pure Option.none))))) : KayoBody Unit Unit Empty (Option EvalFlow)).run (fun _ => .timeout)
def __kayo_fn_find_hook_bind (binds : (List HookEntry)) (ns : String) (op : String) (args : (List KVal)) : Outcome (Option KVal) :=
  ((match binds with | [] => (pure Option.none) | (b :: rest) => (do let __k_if_1 ← (do let __k_sc_0 ← (if ((b).hook_ns == ns) then (pure ((b).op_name == op)) else pure false); if __k_sc_0 then (KayoBody.lift (__kayo_fn_val_lists_eq (b).args args)) else pure false); if __k_if_1 then (pure (Option.some (b).res)) else (KayoBody.lift (__kayo_fn_find_hook_bind rest ns op args)))) : KayoBody Unit Unit Empty (Option KVal)).run (fun _ => .timeout)
def __kayo_fn_eval_tuple_index (v : KVal) (i : Int) : EvalFlow :=
  Id.run ((if (decide (i < (0 : Int))) then (pure (EvalFlow.Refused "tuple-index-out-of-bounds")) else (match v with | (KVal.Tuple a b) => (if (i == (0 : Int)) then (pure (EvalFlow.Ok a)) else (if (i == (1 : Int)) then (pure (EvalFlow.Ok b)) else (pure (EvalFlow.Refused "tuple-index-out-of-bounds")))) | (KVal.NTuple xs) => (let u := (UInt64.ofInt i); (if (decide (u >= (UInt64.ofNat (xs).length))) then (pure (EvalFlow.Refused "tuple-index-out-of-bounds")) else (pure (EvalFlow.Ok (kayoListGetOr xs u KVal.Unit))))) | _ => (pure (EvalFlow.Refused "missing-field")))) : Id EvalFlow)
def __kayo_fn_f32_literal (s : String) : KExpr :=
  Id.run ((do let __k_ca_0 ← (if (kayoStrEndsWith s "f32") then (pure s) else (pure (KayoConcat.kConcat s "f32"))); pure (KExpr.FloatLit __k_ca_0)) : Id KExpr)
def __kayo_fn_literal_at (t : KType) (e : KExpr) : Outcome KExpr :=
  ((let __k_scrut_0 := (t, e); (match __k_scrut_0 with | ((KType.F32 ), (KExpr.FloatLit s)) => (pure (__kayo_fn_f32_literal s)) | ((KType.F32 ), (KExpr.Neg (KExpr.FloatLit s))) => (pure (KExpr.Neg (__kayo_fn_f32_literal s))) | _ => (KayoBody.lift (__kayo_fn_resolve_literals e (Option.some t))))) : KayoBody Unit Unit Empty KExpr).run (fun _ => .timeout)
def __kayo_fn_read_as (ts : (List KType)) (res : (EvalFlow × (KayoMap String KVal))) (w : EvalWorld) : Outcome (EvalFlow × (KayoMap String KVal)) :=
  ((let __k_scrut_0 := (ts, res); (match __k_scrut_0 with | ([t], ((EvalFlow.Ok v), effs)) => (do let __k_t1_3 ← (do let __k_ca_2 ← (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_closed_arg t (w).generic_args)); KayoBody.lift (__kayo_fn_name_instance __k_arg_1 v)); pure (EvalFlow.Ok __k_ca_2)); pure (__k_t1_3, effs)) | _ => (pure res))) : KayoBody Unit Unit Empty (EvalFlow × (KayoMap String KVal))).run (fun _ => .timeout)
def __kayo_fn_read_literal (m : String) (ts : (List KType)) (res : (EvalFlow × (KayoMap String KVal))) (w : EvalWorld) : Outcome (EvalFlow × (KayoMap String KVal)) :=
  ((let __k_scrut_0 := (KayoMap.get (w).machines m); (match __k_scrut_0 with | (Option.some sm) => (if ((sm).generics == ([] : List KGenericParam)) then (KayoBody.lift (__kayo_fn_read_as ts res w)) else (pure res)) | Option.none => (pure res))) : KayoBody Unit Unit Empty (EvalFlow × (KayoMap String KVal))).run (fun _ => .timeout)
def __kayo_fn_prune_pool_entries (entries : (List (Int × KVal))) (w : EvalWorld) (acc : (KayoMap Int KVal)) : KayoRes (KayoMap Int KVal) :=
  (match entries with | [] => (pure acc) | ((id, p_val) :: rest) => (do let __k_lv_1 ← (do let __k_if_0 ← (KayoLift.kLift (__kayo_fn_compose_is_terminal_val p_val w)); if __k_if_0 then (pure acc) else (pure (KayoMap.insert acc id p_val))); (let acc2 := __k_lv_1; (KayoLift.kLift (__kayo_fn_prune_pool_entries rest w acc2)))))
def __kayo_fn_prune_pool_val (v : KVal) (w : EvalWorld) : KayoRes KVal :=
  (match v with | (KVal.Pool pm next_id items) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_prune_pool_entries (items).entries w (KayoMap.empty : KayoMap Int KVal))); pure (KVal.Pool pm next_id __k_ca_0)) | other => (pure other))
@[expose] section
inductive kayo_apply_rule_writes_effIn where
  | call_apply_rule_writes_eff (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_check_fn_requires (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal))
  | call_enter_fn_measure (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal))
  | call_eval_apply_closure (cl : KVal) (args : (List KVal)) (w : EvalWorld)
  | call_eval_bin_eff (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_block (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_block_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_call_named (callee : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_call_user_decl (callee : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_collection_qual (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_expr (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_expr_eff (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_expr_list (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_expr_list_eff (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_field_inits_eff (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_fn_call (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool)
  | call_eval_fn_trampoline (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld)
  | call_eval_forall_list (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_grammar_guard_stmts (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_handle_effect_expr (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_inst_call (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld)
  | call_eval_law_call (lb : KLawBody) (args : (List KVal)) (w : EvalWorld)
  | call_eval_law_runs (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld)
  | call_eval_law_steps_pairs (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld)
  | call_eval_list_elems_eff (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_list_filter_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal))
  | call_eval_list_filter_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal))
  | call_eval_list_fold_loop (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld)
  | call_eval_list_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal))
  | call_eval_machine_init_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_machine_or_compose_run (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_eval_machine_run_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_map_map_step_pure (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal))
  | call_eval_map_reduce_by_key_loop (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal))
  | call_eval_map_retain_loop (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal))
  | call_eval_match_arms_eff (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_pool_map_step_pure (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal))
  | call_eval_qual_call_dispatch (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal))
  | call_eval_rule_where_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal))
  | call_eval_self_tail_call (callee : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_state_expr_eff (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_state_match_arms_eff (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal))
  | call_eval_submachine_method_call (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_trace_method_call (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld)
  | call_eval_where_guard (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_invoke_effect_handler (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld)
  | call_machine_run_loop (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int)
  | call_obj_apply_guarded_rule (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld)
  | call_obj_extend_left_rec (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo)
  | call_obj_parse_guarded_nt (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo)
  | call_obj_parse_guarded_seq (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo)
  | call_obj_parse_str_world (g : ObjGrammar) (src : String) (w : EvalWorld)
  | call_obj_parse_tokens_world (g : ObjGrammar) (toks : (List String)) (w : EvalWorld)
  | call_run_fn_body (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal))
  | call_try_auto_rules (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld)
  | call_try_fire_rule (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld)
  | call_try_fire_rule_eff (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal))
  | call_try_run_handle_arms (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal))
  | call_try_temporal_pairs (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal))
inductive kayo_apply_rule_writes_effOut where
  | ret_apply_rule_writes_eff : ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_check_fn_requires : (Option EvalFlow) → kayo_apply_rule_writes_effOut
  | ret_enter_fn_measure : (Except EvalFlow EvalWorld) → kayo_apply_rule_writes_effOut
  | ret_eval_apply_closure : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_bin_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_block : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_block_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_call_named : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_call_user_decl : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_collection_qual : (Option EvalFlow) → kayo_apply_rule_writes_effOut
  | ret_eval_expr : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_expr_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_expr_list : (Except EvalFlow (List KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_expr_list_eff : ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_field_inits_eff : ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_fn_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_fn_trampoline : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_forall_list : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_grammar_guard_stmts : Bool → kayo_apply_rule_writes_effOut
  | ret_eval_handle_effect_expr : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_inst_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_law_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_law_runs : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_law_steps_pairs : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_list_elems_eff : ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_list_filter_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_list_filter_map_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_list_fold_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_list_map_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_machine_init_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_machine_or_compose_run : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_machine_run_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_map_map_step_pure : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_map_reduce_by_key_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_map_retain_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_match_arms_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_pool_map_step_pure : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_qual_call_dispatch : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_rule_where_eff : (WhereOutcome × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_self_tail_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_state_expr_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_state_match_arms_eff : (EvalFlow × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_eval_submachine_method_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_trace_method_call : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_eval_where_guard : (Except String (Option (KayoMap String KVal))) → kayo_apply_rule_writes_effOut
  | ret_invoke_effect_handler : (Except EvalFlow (KVal × KVal)) → kayo_apply_rule_writes_effOut
  | ret_machine_run_loop : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_obj_apply_guarded_rule : (List (KVal × UInt64)) → kayo_apply_rule_writes_effOut
  | ret_obj_extend_left_rec : ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))) → kayo_apply_rule_writes_effOut
  | ret_obj_parse_guarded_nt : ((List (KVal × UInt64)) × GuardMemo) → kayo_apply_rule_writes_effOut
  | ret_obj_parse_guarded_seq : ((List ((List KVal) × UInt64)) × GuardMemo) → kayo_apply_rule_writes_effOut
  | ret_obj_parse_str_world : (Except String (Option KVal)) → kayo_apply_rule_writes_effOut
  | ret_obj_parse_tokens_world : (Except String (Option KVal)) → kayo_apply_rule_writes_effOut
  | ret_run_fn_body : EvalFlow → kayo_apply_rule_writes_effOut
  | ret_try_auto_rules : RuleFireResult → kayo_apply_rule_writes_effOut
  | ret_try_fire_rule : RuleFireResult → kayo_apply_rule_writes_effOut
  | ret_try_fire_rule_eff : (RuleFireResult × (KayoMap String KVal)) → kayo_apply_rule_writes_effOut
  | ret_try_run_handle_arms : RuleFireResult → kayo_apply_rule_writes_effOut
  | ret_try_temporal_pairs : (Except String (Option (KayoMap String KVal))) → kayo_apply_rule_writes_effOut
abbrev __kayo_req_apply_rule_writes_eff {ε : Type} (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_apply_rule_writes_eff diffs tp_tys tps w env effs)) fun
    | .ret_apply_rule_writes_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_check_fn_requires {ε : Type} (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Option EvalFlow) :=
  KayoBody.bind (KayoBody.request (.call_check_fn_requires sf w fenv)) fun
    | .ret_check_fn_requires v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_enter_fn_measure {ε : Type} (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except EvalFlow EvalWorld) :=
  KayoBody.bind (KayoBody.request (.call_enter_fn_measure sf caller w fenv)) fun
    | .ret_enter_fn_measure v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_apply_closure {ε : Type} (cl : KVal) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_apply_closure cl args w)) fun
    | .ret_eval_apply_closure v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_bin_eff {ε : Type} (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_bin_eff op a b w env effs)) fun
    | .ret_eval_bin_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_block {ε : Type} (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_block b w env)) fun
    | .ret_eval_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_block_eff {ε : Type} (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_block_eff b w env effs)) fun
    | .ret_eval_block_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_call_named {ε : Type} (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_call_named callee args w)) fun
    | .ret_eval_call_named v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_call_user_decl {ε : Type} (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_call_user_decl callee args w)) fun
    | .ret_eval_call_user_decl v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_collection_qual {ε : Type} (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Option EvalFlow) :=
  KayoBody.bind (KayoBody.request (.call_eval_collection_qual ns op args w)) fun
    | .ret_eval_collection_qual v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_expr {ε : Type} (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_expr expr w env)) fun
    | .ret_eval_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_expr_eff {ε : Type} (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_expr_eff expr w env effs)) fun
    | .ret_eval_expr_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_expr_list {ε : Type} (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except EvalFlow (List KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_expr_list es w env)) fun
    | .ret_eval_expr_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_expr_list_eff {ε : Type} (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_expr_list_eff es w env effs)) fun
    | .ret_eval_expr_list_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_field_inits_eff {ε : Type} (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_field_inits_eff fs w env acc effs)) fun
    | .ret_eval_field_inits_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_fn_call {ε : Type} (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_fn_call sf inst args w tail)) fun
    | .ret_eval_fn_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_fn_trampoline {ε : Type} (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_fn_trampoline sf args caller_m entry)) fun
    | .ret_eval_fn_trampoline v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_forall_list {ε : Type} (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_forall_list xs var_n body is_forall w env)) fun
    | .ret_eval_forall_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_grammar_guard_stmts {ε : Type} (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_eval_grammar_guard_stmts stmts w env)) fun
    | .ret_eval_grammar_guard_stmts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_handle_effect_expr {ε : Type} (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_handle_effect_expr inner binds w env)) fun
    | .ret_eval_handle_effect_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_inst_call {ε : Type} (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_inst_call callee ts args w)) fun
    | .ret_eval_inst_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_law_call {ε : Type} (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_law_call lb args w)) fun
    | .ret_eval_law_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_law_runs {ε : Type} (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_law_runs es_l steps pred w)) fun
    | .ret_eval_law_runs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_law_steps_pairs {ε : Type} (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_law_steps_pairs steps s1n s2n pred w)) fun
    | .ret_eval_law_steps_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_list_elems_eff {ε : Type} (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_list_elems_eff es w env effs)) fun
    | .ret_eval_list_elems_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_list_filter_loop {ε : Type} (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_list_filter_loop xs cl w acc)) fun
    | .ret_eval_list_filter_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_list_filter_map_loop {ε : Type} (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_list_filter_map_loop xs cl w acc)) fun
    | .ret_eval_list_filter_map_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_list_fold_loop {ε : Type} (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_list_fold_loop xs acc cl w)) fun
    | .ret_eval_list_fold_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_list_map_loop {ε : Type} (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_list_map_loop xs cl w acc)) fun
    | .ret_eval_list_map_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_machine_init_eff {ε : Type} (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_machine_init_eff mname ts fs w env effs)) fun
    | .ret_eval_machine_init_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_machine_or_compose_run {ε : Type} (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_machine_or_compose_run mname ts fm handle_arms w env)) fun
    | .ret_eval_machine_or_compose_run v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_machine_run_eff {ε : Type} (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_machine_run_eff mname ts fs arms w env effs)) fun
    | .ret_eval_machine_run_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_map_map_step_pure {ε : Type} (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_map_map_step_pure entries cl w new_map outputs)) fun
    | .ret_eval_map_map_step_pure v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_map_reduce_by_key_loop {ε : Type} (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_map_reduce_by_key_loop es init_v cl w acc)) fun
    | .ret_eval_map_reduce_by_key_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_map_retain_loop {ε : Type} (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_map_retain_loop es cl w acc)) fun
    | .ret_eval_map_retain_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_match_arms_eff {ε : Type} (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_match_arms_eff arms scr w env effs)) fun
    | .ret_eval_match_arms_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_pool_map_step_pure {ε : Type} (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs)) fun
    | .ret_eval_pool_map_step_pure v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_qual_call_dispatch {ε : Type} (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_qual_call_dispatch ns op args w effs)) fun
    | .ret_eval_qual_call_dispatch v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_rule_where_eff {ε : Type} (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (WhereOutcome × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_rule_where_eff b w env emitted effs)) fun
    | .ret_eval_rule_where_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_self_tail_call {ε : Type} (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_self_tail_call callee args w)) fun
    | .ret_eval_self_tail_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_state_expr_eff {ε : Type} (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_state_expr_eff se sm w env effs)) fun
    | .ret_eval_state_expr_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_state_match_arms_eff {ε : Type} (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (EvalFlow × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_state_match_arms_eff arms sv sm w env effs)) fun
    | .ret_eval_state_match_arms_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_submachine_method_call {ε : Type} (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_submachine_method_call sub_val rname args w)) fun
    | .ret_eval_submachine_method_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_trace_method_call {ε : Type} (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_eval_trace_method_call rv mname args w)) fun
    | .ret_eval_trace_method_call v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_eval_where_guard {ε : Type} (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except String (Option (KayoMap String KVal))) :=
  KayoBody.bind (KayoBody.request (.call_eval_where_guard b w env)) fun
    | .ret_eval_where_guard v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_invoke_effect_handler {ε : Type} (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except EvalFlow (KVal × KVal)) :=
  KayoBody.bind (KayoBody.request (.call_invoke_effect_handler h_val op args w)) fun
    | .ret_invoke_effect_handler v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_machine_run_loop {ε : Type} (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_machine_run_loop sm steps cur_step handle_arms w env budget)) fun
    | .ret_machine_run_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_apply_guarded_rule {ε : Type} (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (List (KVal × UInt64)) :=
  KayoBody.bind (KayoBody.request (.call_obj_apply_guarded_rule r popped end_pos param_env w)) fun
    | .ret_obj_apply_guarded_rule v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_extend_left_rec {ε : Type} (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))) :=
  KayoBody.bind (KayoBody.request (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st)) fun
    | .ret_obj_extend_left_rec v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_parse_guarded_nt {ε : Type} (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((List (KVal × UInt64)) × GuardMemo) :=
  KayoBody.bind (KayoBody.request (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st)) fun
    | .ret_obj_parse_guarded_nt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_parse_guarded_seq {ε : Type} (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε ((List ((List KVal) × UInt64)) × GuardMemo) :=
  KayoBody.bind (KayoBody.request (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st)) fun
    | .ret_obj_parse_guarded_seq v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_parse_str_world {ε : Type} (g : ObjGrammar) (src : String) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except String (Option KVal)) :=
  KayoBody.bind (KayoBody.request (.call_obj_parse_str_world g src w)) fun
    | .ret_obj_parse_str_world v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_obj_parse_tokens_world {ε : Type} (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except String (Option KVal)) :=
  KayoBody.bind (KayoBody.request (.call_obj_parse_tokens_world g toks w)) fun
    | .ret_obj_parse_tokens_world v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_run_fn_body {ε : Type} (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε EvalFlow :=
  KayoBody.bind (KayoBody.request (.call_run_fn_body sf w fenv)) fun
    | .ret_run_fn_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_auto_rules {ε : Type} (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε RuleFireResult :=
  KayoBody.bind (KayoBody.request (.call_try_auto_rules sm rls cur_step w)) fun
    | .ret_try_auto_rules v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_fire_rule {ε : Type} (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε RuleFireResult :=
  KayoBody.bind (KayoBody.request (.call_try_fire_rule sm r args cur_step w)) fun
    | .ret_try_fire_rule v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_fire_rule_eff {ε : Type} (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (RuleFireResult × (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_try_fire_rule_eff sm r args cur_step w effs)) fun
    | .ret_try_fire_rule_eff v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_run_handle_arms {ε : Type} (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε RuleFireResult :=
  KayoBody.bind (KayoBody.request (.call_try_run_handle_arms sm arms cur_step w env)) fun
    | .ret_try_run_handle_arms v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_try_temporal_pairs {ε : Type} (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut ε (Except String (Option (KayoMap String KVal))) :=
  KayoBody.bind (KayoBody.request (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env)) fun
    | .ret_try_temporal_pairs v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_apply_rule_writes_eff (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) :=
  (do let __k_lv_0 ← (if (w).in_rule_mode then (pure w) else (pure ({ w with in_rule_mode := true } : EvalWorld))); (let rw := __k_lv_0; (match diffs with | [] => (pure ((Except.ok tps), effs)) | ((KTapeDiff.Read _ _) :: rest) => ((__kayo_req_apply_rule_writes_eff rest tp_tys tps w env effs)) | ((KTapeDiff.Write n _ rhs) :: rest) => (do let __k_lv_1 ← ((__kayo_req_eval_expr_eff rhs rw env effs)); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let r := __k_p1_5; (let effs1 := __k_p2_6; (match r with | (EvalFlow.Ok v) => (do let __k_lv_3 ← (let __k_scrut_2 := (KayoMap.get tp_tys n); (match __k_scrut_2 with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v))); (let cv := __k_lv_3; (do let __k_lv_4 ← (KayoLift.kLift (__kayo_fn_prune_pool_val cv w)); (let pv := __k_lv_4; ((__kayo_req_apply_rule_writes_eff rest tp_tys (KayoMap.insert tps n pv) w env effs1)))))) | other => (pure ((Except.error other), effs1))))))))))
def __kayo_body_check_fn_requires (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Option EvalFlow) :=
  (let __k_scrut_0 := (sf).req; (match __k_scrut_0 with | Option.none => (pure Option.none) | (Option.some re) => (do let __k_scrut_1 ← ((__kayo_req_eval_expr re w fenv)); (match __k_scrut_1 with | (EvalFlow.Ok (KVal.Bool true)) => (pure Option.none) | (EvalFlow.Ok (KVal.Bool false)) => (pure (Option.some (EvalFlow.Refused "fn-requires-failed"))) | (EvalFlow.Ok _) => (pure (Option.some (EvalFlow.Refused "requires-non-bool"))) | (EvalFlow.Refused c) => (pure (Option.some (EvalFlow.Refused c))) | (EvalFlow.Incomplete c) => (pure (Option.some (EvalFlow.Incomplete c))) | _ => (pure (Option.some (EvalFlow.Refused "try-without-target")))))))
def __kayo_body_enter_fn_measure (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except EvalFlow EvalWorld) :=
  (let __k_scrut_0 := (sf).decreases; (match __k_scrut_0 with | Option.none => (pure (Except.ok w)) | (Option.some me) => (do let __k_scrut_1 ← ((__kayo_req_eval_expr me w fenv)); (match __k_scrut_1 with | (EvalFlow.Ok mv) => (do let __k_lv_3 ← (do let __k_if_2 ← (KayoLift.kLift (__kayo_fn_takes_const_nat (sf).generics)); if __k_if_2 then (pure (w).generic_args) else (pure (KayoMap.empty : KayoMap String KType))); (let inst := __k_lv_3; (do let __k_lv_4 ← (match mv with | (KVal.List xs) => (pure (Option.some (Int.ofNat (UInt64.ofNat (xs).length).toNat))) | other => (pure (__kayo_fn_val_to_int other))); (let m_opt := __k_lv_4; (match m_opt with | (Option.some m) => (if (decide (m < (0 : Int))) then (pure (Except.error (EvalFlow.Refused "decreases-negative"))) else (match caller with | (Option.some prev) => (do let __k_if_6 ← (do let __k_sc_5 ← (if ((prev).name == (sf).name) then (pure ((prev).args == inst)) else pure false); if __k_sc_5 then (pure (decide (m >= (prev).value))) else pure false); if __k_if_6 then (pure (Except.error (EvalFlow.Refused "decreases-not-decreasing"))) else (pure (Except.ok ({ w with caller_measure := (Option.some ({ name := (sf).name, args := inst, value := m } : FnMeasure)) } : EvalWorld)))) | Option.none => (pure (Except.ok ({ w with caller_measure := (Option.some ({ name := (sf).name, args := inst, value := m } : FnMeasure)) } : EvalWorld))))) | Option.none => (pure (Except.error (EvalFlow.Refused "decreases-negative")))))))) | (EvalFlow.Refused c) => (pure (Except.error (EvalFlow.Refused c))) | (EvalFlow.Incomplete c) => (pure (Except.error (EvalFlow.Incomplete c))) | _ => (pure (Except.error (EvalFlow.Refused "try-without-target")))))))
def __kayo_body_eval_apply_closure (cl : KVal) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match cl with | (KVal.Closure ps body cenv) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_bind_closure_params ps args cenv)); (match __k_scrut_0 with | (Option.some env2) => ((__kayo_req_eval_expr body w env2)) | Option.none => (pure (EvalFlow.Refused "let-pattern-mismatch")))) | _ => (pure (EvalFlow.Refused "undesugared-lambda")))
def __kayo_body_eval_bin_eff (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let r1 := __k_p1_5; (let effs1 := __k_p2_6; (match r1 with | (EvalFlow.Ok av) => (do let __k_lv_1 ← ((__kayo_req_eval_expr_eff b w env effs1)); (let __k_p1_3 := (__k_lv_1).1; let __k_p2_4 := (__k_lv_1).2; (let r2 := __k_p1_3; (let effs2 := __k_p2_4; (match r2 with | (EvalFlow.Ok bv) => (do let __k_t1_2 ← (KayoLift.kLift (__kayo_checked_eval_bin_arith op av bv)); pure (__k_t1_2, effs2)) | other => (pure (other, effs2))))))) | other => (pure (other, effs1)))))))
def __kayo_body_eval_block (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_0 ← ((__kayo_req_eval_block_eff b w env (KayoMap.empty : KayoMap String KVal))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let res := __k_p1_1; (pure res))))
def __kayo_body_eval_block_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (match b with | (KBlock.Empty ) => (pure ((EvalFlow.Ok KVal.Unit), effs)) | (KBlock.Tail e) => ((__kayo_req_eval_expr_eff e w env effs)) | (KBlock.ExprSeq e rest) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let r1 := __k_p1_1; (let effs1 := __k_p2_2; (match r1 with | (EvalFlow.Ok _) => ((__kayo_req_eval_block_eff rest w env effs1)) | other => (pure (other, effs1))))))) | (KBlock.StmtSeq s rest) => (match s with | (KStmt.Let pat opt_ty val_e) => (do let __k_lv_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_resolve_binding pat opt_ty val_e (KExpr.Block rest) env)); (__kayo_req_eval_expr_eff __k_arg_3 w env effs)); (let __k_p1_7 := (__k_lv_4).1; let __k_p2_8 := (__k_lv_4).2; (let r1 := __k_p1_7; (let effs1 := __k_p2_8; (match r1 with | (EvalFlow.Ok v) => (do let __k_lv_5 ← (match opt_ty with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v)); (let cv := __k_lv_5; (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_match_lexical pat cv env)); (match __k_scrut_6 with | (Option.some env2) => ((__kayo_req_eval_block_eff rest w env2 effs1)) | Option.none => (pure ((EvalFlow.Refused "let-pattern-mismatch"), effs1)))))) | other => (pure (other, effs1))))))) | (KStmt.Requires e) => (do let __k_lv_9 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_10 := (__k_lv_9).1; let __k_p2_11 := (__k_lv_9).2; (let r1 := __k_p1_10; (let effs1 := __k_p2_11; (match r1 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_block_eff rest w env effs1)) | (EvalFlow.Ok (KVal.Bool false)) => (pure (EvalFlow.PropNone, effs1)) | other => (pure (other, effs1))))))) | (KStmt.Expr e) | (KStmt.Discard e) | (KStmt.Emit e) => (do let __k_lv_12 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_13 := (__k_lv_12).1; let __k_p2_14 := (__k_lv_12).2; (let r1 := __k_p1_13; (let effs1 := __k_p2_14; (match r1 with | (EvalFlow.Ok _) => ((__kayo_req_eval_block_eff rest w env effs1)) | other => (pure (other, effs1)))))))))
def __kayo_body_eval_call_named (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (if (callee == "assert") then (match args with | [(KVal.Bool true)] => (pure (EvalFlow.Ok KVal.Unit)) | [(KVal.Bool false)] => (pure (EvalFlow.Refused "assertion-failed")) | _ => (pure (EvalFlow.Refused "assert-non-bool"))) else (if (callee == "undef") then (match args with | [(KVal.Str label)] => (pure (EvalFlow.Refused (KayoConcat.kConcat "undef:" label))) | _ => (pure (EvalFlow.Refused "unknown-fn"))) else (let __k_scrut_0 := (kayoStrStripSuffix callee "_decode"); (match __k_scrut_0 with | (Option.some mname) => (let __k_scrut_1 := (KayoMap.get (w).mappings mname); (match __k_scrut_1 with | (Option.some sm) => (match args with | [arg] => (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_eval_mapping_decode (sm).arms arg (sm).src_w)); pure (EvalFlow.Ok __k_ca_2)) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => (let __k_scrut_3 := (kayoStrStripSuffix callee "_encode"); (match __k_scrut_3 with | (Option.some mname) => (let __k_scrut_4 := (KayoMap.get (w).mappings mname); (match __k_scrut_4 with | (Option.some sm) => (match args with | [arg] => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_eval_mapping_encode (sm).arms arg (sm).src_w)); pure (EvalFlow.Ok __k_ca_5)) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => (let __k_scrut_6 := (kayoStrStripSuffix callee "_lex"); (match __k_scrut_6 with | (Option.some gname) => (let __k_scrut_7 := (KayoMap.get (w).grammars gname); (match __k_scrut_7 with | (Option.some og) => (match args with | [(KVal.Str src)] => (do let __k_ca_13 ← (do let __k_scrut_8 ← (KayoBody.lift (__kayo_fn_obj_lex_str og src)); (match __k_scrut_8 with | (Option.some toks) => (do let __k_ca_12 ← (do let __k_fl_9 ← (pure toks); let __k_fi_10 ← (pure ([] : List KVal)); __k_fl_9.foldlM (fun __fold_acc_0 __fold_el_1 => (let t := __fold_el_1; (pure (__fold_acc_0 ++ [(KVal.Str t)])))) __k_fi_10); pure (KVal.List __k_ca_12)) | Option.none => (pure (KVal.List ([] : List KVal))))); pure (EvalFlow.Ok __k_ca_13)) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => (let __k_scrut_14 := (kayoStrStripSuffix callee "_parse_str"); (match __k_scrut_14 with | (Option.some gname) => (let __k_scrut_15 := (KayoMap.get (w).grammars gname); (match __k_scrut_15 with | (Option.some og) => (match args with | [(KVal.Str src)] => (do let __k_scrut_16 ← ((__kayo_req_obj_parse_str_world og src w)); (match __k_scrut_16 with | (Except.ok (Option.some ast_v)) => (pure (EvalFlow.Ok (KVal.SomeVal ast_v))) | (Except.ok Option.none) => (pure (EvalFlow.Ok KVal.NoneVal)) | (Except.error code) => (pure (EvalFlow.Refused code)))) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => (let __k_scrut_17 := (kayoStrStripSuffix callee "_parse"); (match __k_scrut_17 with | (Option.some gname) => (let __k_scrut_18 := (KayoMap.get (w).grammars gname); (match __k_scrut_18 with | (Option.some og) => (match args with | [(KVal.List vs)] => (do let __k_lv_23 ← (do let __k_fl_19 ← (pure vs); let __k_fi_20 ← (pure ([] : List String)); __k_fl_19.foldlM (fun __fold_acc_2 __fold_el_3 => (let v := __fold_el_3; (do let __k_e_22 ← (match v with | (KVal.Str s) => (pure s) | _ => (pure "")); pure (__fold_acc_2 ++ [__k_e_22])))) __k_fi_20); (let toks := __k_lv_23; (do let __k_scrut_24 ← ((__kayo_req_obj_parse_tokens_world og toks w)); (match __k_scrut_24 with | (Except.ok (Option.some ast_v)) => (pure (EvalFlow.Ok (KVal.SomeVal ast_v))) | (Except.ok Option.none) => (pure (EvalFlow.Ok KVal.NoneVal)) | (Except.error code) => (pure (EvalFlow.Refused code)))))) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => (let __k_scrut_25 := (kayoStrStripSuffix callee "_highlight"); (match __k_scrut_25 with | (Option.some gname) => (let __k_scrut_26 := (KayoMap.get (w).grammars gname); (match __k_scrut_26 with | (Option.some og) => (match args with | [(KVal.List vs)] => (do let __k_lv_31 ← (do let __k_fl_27 ← (pure vs); let __k_fi_28 ← (pure ([] : List String)); __k_fl_27.foldlM (fun __fold_acc_4 __fold_el_5 => (let v := __fold_el_5; (do let __k_e_30 ← (match v with | (KVal.Str s) => (pure s) | _ => (pure "")); pure (__fold_acc_4 ++ [__k_e_30])))) __k_fi_28); (let toks := __k_lv_31; (do let __k_ca_32 ← (KayoBody.lift (__kayo_fn_obj_highlight_tokens og toks)); pure (EvalFlow.Ok __k_ca_32)))) | _ => (pure (EvalFlow.Refused "unknown-fn"))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w)))) | Option.none => ((__kayo_req_eval_call_user_decl callee args w))))))))))))))))
def __kayo_body_eval_call_user_decl (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (let __k_scrut_0 := (KayoMap.get (w).fns callee); (match __k_scrut_0 with | (Option.some sf) => (do let __k_if_1 ← (KayoLift.kLift (__kayo_fn_takes_const_nat (sf).generics)); if __k_if_1 then (pure (EvalFlow.Refused "unbound-const-param")) else ((__kayo_req_eval_fn_call sf (KayoMap.empty : KayoMap String KType) args w false))) | Option.none => (let __k_scrut_2 := (KayoMap.get (w).queries callee); (match __k_scrut_2 with | (Option.some (ps, (ret_ty, qbody))) => (do let __k_lv_3 ← (KayoBody.lift (__kayo_fn_bind_fn_params ps args (KayoMap.empty : KayoMap String KVal))); (let qenv := __k_lv_3; (do let __k_scrut_4 ← ((__kayo_req_eval_block qbody ({ w with caller_measure := Option.none } : EvalWorld) qenv)); (match __k_scrut_4 with | (EvalFlow.Ok v) => (do let __k_ca_5 ← (KayoBody.lift (__kayo_fn_coerce_val_type ret_ty v)); pure (EvalFlow.Ok __k_ca_5)) | (EvalFlow.PropNone ) => (pure (EvalFlow.Ok KVal.NoneVal)) | (EvalFlow.PropErr e) => (pure (EvalFlow.Ok (KVal.ErrVal e))) | other => (pure other))))) | Option.none => (let __k_scrut_6 := (KayoMap.get (w).laws callee); (match __k_scrut_6 with | (Option.some lb) => ((__kayo_req_eval_law_call lb args w)) | Option.none => (pure (EvalFlow.Refused "unknown-fn"))))))))
def __kayo_body_eval_collection_qual (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Option EvalFlow) :=
  (let __k_scrut_0 := (ns, (op, args)); (match __k_scrut_0 with | ("Option", ("Some", [v])) => (pure (Option.some (EvalFlow.Ok (KVal.SomeVal v)))) | ("Result", ("Ok", [v])) => (pure (Option.some (EvalFlow.Ok (KVal.OkVal v)))) | ("Result", ("Err", [v])) => (pure (Option.some (EvalFlow.Ok (KVal.ErrVal v)))) | ("Map", ("empty", [])) => (pure (Option.some (EvalFlow.Ok (KVal.Map (KayoMap.empty : KayoMap KVal KVal))))) | ("Map", ("insert", ((KVal.Map m) :: (k :: [v])))) => (do let __k_arg_3 ← (do let __k_ca_2 ← (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_collection_insert m k v)); pure (KVal.Map __k_ca_1)); pure (EvalFlow.Ok __k_ca_2)); pure (Option.some __k_arg_3)) | ("Map", ("get", ((KVal.Map m) :: [k]))) => (do let __k_arg_7 ← (do let __k_ca_6 ← (do let __k_scrut_5 ← (do let __k_k_4 ← (KayoBody.lift (__kayo_fn_collection_key m k)); pure (KayoMap.get m __k_k_4)); (match __k_scrut_5 with | (Option.some v) => (pure (KVal.SomeVal v)) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_6)); pure (Option.some __k_arg_7)) | ("Map", ("get_or", ((KVal.Map m) :: (k :: [«def»])))) => (do let __k_arg_10 ← (do let __k_ca_9 ← (do let __k_k_8 ← (KayoBody.lift (__kayo_fn_collection_key m k)); pure (KayoMap.getOr m __k_k_8 «def»)); pure (EvalFlow.Ok __k_ca_9)); pure (Option.some __k_arg_10)) | ("Map", ("contains", ((KVal.Map m) :: [k]))) => (do let __k_arg_14 ← (do let __k_ca_13 ← (do let __k_ca_12 ← (do let __k_k_11 ← (KayoBody.lift (__kayo_fn_collection_key m k)); pure (KayoMap.contains m __k_k_11)); pure (KVal.Bool __k_ca_12)); pure (EvalFlow.Ok __k_ca_13)); pure (Option.some __k_arg_14)) | ("Map", ("remove", ((KVal.Map m) :: [k]))) => (do let __k_arg_18 ← (do let __k_ca_17 ← (do let __k_ca_16 ← (do let __k_k_15 ← (KayoBody.lift (__kayo_fn_collection_key m k)); pure (KayoMap.remove m __k_k_15)); pure (KVal.Map __k_ca_16)); pure (EvalFlow.Ok __k_ca_17)); pure (Option.some __k_arg_18)) | ("Map", ("entries", [(KVal.Map m)])) => (do let __k_lv_23 ← (do let __k_fl_19 ← (KayoBody.lift (__kayo_fn_ordered_entries (w).ord m)); let __k_fi_20 ← (pure ([] : List KVal)); __k_fl_19.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_22 ← (match p with | (k, v) => (pure (KVal.Tuple k v))); pure (__fold_acc_0 ++ [__k_e_22])))) __k_fi_20); (let pairs := __k_lv_23; (pure (Option.some (EvalFlow.Ok (KVal.List pairs)))))) | ("Map", ("retain", ((KVal.Map m) :: [cl]))) => (do let __k_arg_25 ← (do let __k_arg_24 ← (KayoBody.lift (__kayo_fn_ordered_entries (w).ord m)); (__kayo_req_eval_map_retain_loop __k_arg_24 cl w (KayoMap.empty : KayoMap KVal KVal))); pure (Option.some __k_arg_25)) | ("Map", ("reduce_by_key", ((KVal.List xs) :: (init_v :: [cl])))) => (do let __k_arg_26 ← ((__kayo_req_eval_map_reduce_by_key_loop xs init_v cl w (KayoMap.empty : KayoMap KVal KVal))); pure (Option.some __k_arg_26)) | ("Map", ("map_step", ((KVal.Map m) :: [cl]))) => (do let __k_arg_28 ← (do let __k_arg_27 ← (KayoBody.lift (__kayo_fn_ordered_entries (w).ord m)); (__kayo_req_eval_map_map_step_pure __k_arg_27 cl w (KayoMap.empty : KayoMap KVal KVal) ([] : List KVal))); pure (Option.some __k_arg_28)) | ("Set", ("empty", [])) => (pure (Option.some (EvalFlow.Ok (KVal.Set (KayoMap.empty : KayoMap KVal Bool))))) | ("Set", ("insert", ((KVal.Set s) :: [v]))) => (do let __k_arg_31 ← (do let __k_ca_30 ← (do let __k_ca_29 ← (KayoBody.lift (__kayo_fn_collection_insert s v true)); pure (KVal.Set __k_ca_29)); pure (EvalFlow.Ok __k_ca_30)); pure (Option.some __k_arg_31)) | ("Set", ("contains", ((KVal.Set s) :: [v]))) => (do let __k_arg_35 ← (do let __k_ca_34 ← (do let __k_ca_33 ← (do let __k_k_32 ← (KayoBody.lift (__kayo_fn_collection_key s v)); pure (KayoMap.contains s __k_k_32)); pure (KVal.Bool __k_ca_33)); pure (EvalFlow.Ok __k_ca_34)); pure (Option.some __k_arg_35)) | ("List", ("len", [(KVal.List xs)])) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U64 (Int.ofNat (UInt64.ofNat (xs).length).toNat))))) | ("List", ("push", ((KVal.List xs) :: [v]))) => (pure (Option.some (EvalFlow.Ok (KVal.List (xs ++ [v]))))) | ("List", ("first", [(KVal.List xs)])) | ("List", ("head", [(KVal.List xs)])) | ("List", ("last", [(KVal.List xs)])) => (do let __k_arg_39 ← (do let __k_ca_38 ← (do let __k_scrut_37 ← (do let __k_l_36 ← (if (op == "last") then (pure (xs).reverse) else (pure xs)); pure (kayoListGet __k_l_36 (0 : UInt64))); (match __k_scrut_37 with | (Option.some v) => (pure (KVal.SomeVal v)) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_38)); pure (Option.some __k_arg_39)) | ("List", ("get", ((KVal.List xs) :: [idx_v]))) => (let __k_scrut_40 := (__kayo_fn_val_to_int idx_v); (match __k_scrut_40 with | (Option.some i) => (do let __k_arg_43 ← (do let __k_ca_42 ← (if (decide (i < (0 : Int))) then (pure KVal.NoneVal) else (let __k_scrut_41 := (kayoListGet xs (UInt64.ofInt i)); (match __k_scrut_41 with | (Option.some v) => (pure (KVal.SomeVal v)) | Option.none => (pure KVal.NoneVal)))); pure (EvalFlow.Ok __k_ca_42)); pure (Option.some __k_arg_43)) | Option.none => (pure Option.none))) | ("List", ("get_or", ((KVal.List xs) :: (idx_v :: [«def»])))) => (let __k_scrut_44 := (__kayo_fn_val_to_int idx_v); (match __k_scrut_44 with | (Option.some i) => (do let __k_arg_46 ← (do let __k_ca_45 ← (if (decide (i < (0 : Int))) then (pure «def») else (pure (kayoListGetOr xs (UInt64.ofInt i) «def»))); pure (EvalFlow.Ok __k_ca_45)); pure (Option.some __k_arg_46)) | Option.none => (pure Option.none))) | ("List", ("set", ((KVal.List xs) :: (idx_v :: [val])))) => (let __k_scrut_47 := (__kayo_fn_val_to_int idx_v); (match __k_scrut_47 with | (Option.some i) => (pure (Option.some (EvalFlow.Ok (KVal.List (kayoListSet xs (UInt64.ofInt i) val))))) | Option.none => (pure Option.none))) | ("List", ("take", ((KVal.List xs) :: [n_v]))) => (let __k_scrut_48 := (__kayo_fn_val_to_int n_v); (match __k_scrut_48 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.List (kayoListTake xs (UInt64.ofInt n)))))) | Option.none => (pure Option.none))) | ("List", ("drop", ((KVal.List xs) :: [n_v]))) => (let __k_scrut_49 := (__kayo_fn_val_to_int n_v); (match __k_scrut_49 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.List (kayoListDrop xs (UInt64.ofInt n)))))) | Option.none => (pure Option.none))) | ("List", ("reverse", [(KVal.List xs)])) => (pure (Option.some (EvalFlow.Ok (KVal.List (xs).reverse)))) | ("List", ("concat", ((KVal.List a) :: [(KVal.List b)]))) => (pure (Option.some (EvalFlow.Ok (KVal.List (a ++ b))))) | ("List", ("fold", ((KVal.List xs) :: (init_v :: [cl])))) => (do let __k_arg_50 ← ((__kayo_req_eval_list_fold_loop xs init_v cl w)); pure (Option.some __k_arg_50)) | ("List", ("map", ((KVal.List xs) :: [cl]))) => (do let __k_arg_51 ← ((__kayo_req_eval_list_map_loop xs cl w ([] : List KVal))); pure (Option.some __k_arg_51)) | ("List", ("filter", ((KVal.List xs) :: [cl]))) => (do let __k_arg_52 ← ((__kayo_req_eval_list_filter_loop xs cl w ([] : List KVal))); pure (Option.some __k_arg_52)) | ("List", ("filter_map", ((KVal.List xs) :: [cl]))) => (do let __k_arg_53 ← ((__kayo_req_eval_list_filter_map_loop xs cl w ([] : List KVal))); pure (Option.some __k_arg_53)) | ("Str", ("len", [(KVal.Str s)])) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U64 (Int.ofNat (UInt64.ofNat (s).utf8ByteSize).toNat))))) | ("Str", ("concat", ((KVal.Str a) :: [(KVal.Str b)]))) => (pure (Option.some (EvalFlow.Ok (KVal.Str (KayoConcat.kConcat a b))))) | ("Str", ("starts_with", ((KVal.Str a) :: [(KVal.Str b)]))) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (kayoStrStartsWith a b))))) | ("Str", ("ends_with", ((KVal.Str a) :: [(KVal.Str b)]))) => (pure (Option.some (EvalFlow.Ok (KVal.Bool (kayoStrEndsWith a b))))) | ("Str", ("strip_prefix", ((KVal.Str a) :: [(KVal.Str b)]))) => (do let __k_arg_56 ← (do let __k_ca_55 ← (let __k_scrut_54 := (kayoStrStripPrefix a b); (match __k_scrut_54 with | (Option.some r) => (pure (KVal.SomeVal (KVal.Str r))) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_55)); pure (Option.some __k_arg_56)) | ("Str", ("strip_suffix", ((KVal.Str a) :: [(KVal.Str b)]))) => (do let __k_arg_59 ← (do let __k_ca_58 ← (let __k_scrut_57 := (kayoStrStripSuffix a b); (match __k_scrut_57 with | (Option.some r) => (pure (KVal.SomeVal (KVal.Str r))) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_58)); pure (Option.some __k_arg_59)) | ("Str", ("slice", ((KVal.Str s) :: (a_v :: [b_v])))) => (let __k_scrut_60 := ((__kayo_fn_val_to_int a_v), (__kayo_fn_val_to_int b_v)); (match __k_scrut_60 with | ((Option.some a), (Option.some b)) => (pure (Option.some (EvalFlow.Ok (KVal.Str (kayoStrSlice s (UInt64.ofInt a) (UInt64.ofInt b)))))) | _ => (pure Option.none))) | ("Str", ("byte_at", ((KVal.Str s) :: [i_v]))) => (let __k_scrut_61 := (__kayo_fn_val_to_int i_v); (match __k_scrut_61 with | (Option.some i) => (do let __k_arg_64 ← (do let __k_ca_63 ← (let __k_scrut_62 := (kayoStrByteAt s (UInt64.ofInt i)); (match __k_scrut_62 with | (Option.some b) => (pure (KVal.SomeVal (KVal.Int KWidth.U8 (Int.ofNat b.toNat)))) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_63)); pure (Option.some __k_arg_64)) | Option.none => (pure Option.none))) | ("Str", ("unescape_lit", [(KVal.Str s)])) => (pure (Option.some (EvalFlow.Ok (KVal.Str (kayoStrUnescapeLit s))))) | ("Bytes", ("from_list", [(KVal.List xs)])) => (pure (Option.some (__kayo_fn_bytes_from_list xs ([] : List UInt8)))) | ("Bytes", ("get", ((KVal.Bytes bs) :: [idx]))) => (let __k_scrut_65 := (__kayo_fn_val_to_int idx); (match __k_scrut_65 with | (Option.some i) => (do let __k_arg_68 ← (do let __k_ca_67 ← (let __k_scrut_66 := (KayoBytes.get bs (UInt64.ofInt i)); (match __k_scrut_66 with | (Option.some b) => (pure (KVal.SomeVal (KVal.Int KWidth.U8 (Int.ofNat b.toNat)))) | Option.none => (pure KVal.NoneVal))); pure (EvalFlow.Ok __k_ca_67)); pure (Option.some __k_arg_68)) | Option.none => (pure Option.none))) | ("Bytes", ("get_or", ((KVal.Bytes bs) :: (idx :: [fallback])))) => (let __k_scrut_69 := ((__kayo_fn_val_to_int idx), (__kayo_fn_val_to_int fallback)); (match __k_scrut_69 with | ((Option.some i), (Option.some d)) => (let b := (KayoBytes.getOr bs (UInt64.ofInt i) (UInt8.ofNat (UInt64.ofInt d).toNat)); (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U8 (Int.ofNat b.toNat)))))) | _ => (pure Option.none))) | ("Bytes", ("empty", [])) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes KayoBytes.empty)))) | ("Bytes", ("from_u8", [v])) => (let __k_scrut_71 := (__kayo_fn_val_to_int v); (match __k_scrut_71 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes (KayoBytes.fromU8 (UInt8.ofNat (UInt64.ofInt n).toNat)))))) | Option.none => (pure Option.none))) | ("Bytes", ("zeros", [v])) => (let __k_scrut_72 := (__kayo_fn_val_to_int v); (match __k_scrut_72 with | (Option.some n) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes (KayoBytes.zeros (UInt64.ofInt n)))))) | Option.none => (pure Option.none))) | ("Bytes", ("len", [(KVal.Bytes bs)])) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U64 (Int.ofNat (KayoBytes.len bs).toNat))))) | ("Bytes", ("slice", ((KVal.Bytes bs) :: (off_v :: [len_v])))) => (let __k_scrut_73 := ((__kayo_fn_val_to_int off_v), (__kayo_fn_val_to_int len_v)); (match __k_scrut_73 with | ((Option.some o), (Option.some l)) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes (KayoBytes.slice bs (UInt64.ofInt o) (UInt64.ofInt l)))))) | _ => (pure Option.none))) | ("Bytes", ("concat", ((KVal.Bytes a) :: [(KVal.Bytes b)]))) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes (KayoBytes.concat a b))))) | ("Bytes", ("to_u256_be", [(KVal.Bytes bs)])) => (pure (Option.some (EvalFlow.Ok (KVal.U256Val (KayoBytes.toU256Be bs))))) | ("Bytes", ("from_u256_be", [v])) => (let __k_scrut_74 := (__kayo_fn_val_to_u256 v); (match __k_scrut_74 with | (Option.some u) => (pure (Option.some (EvalFlow.Ok (KVal.Bytes (KayoBytes.fromU256Be u))))) | Option.none => (pure Option.none))) | ("Pool", ("empty", [])) => (pure (Option.some (EvalFlow.Ok (KVal.Pool "" (0 : Int) (KayoMap.empty : KayoMap Int KVal))))) | ("Pool", ("spawn", ((KVal.Pool pm next_id items) :: [init_v]))) => (do let __k_lv_75 ← (if (pm != "") then (pure pm) else (match init_v with | (KVal.List ((KVal.Step mn _ _ _) :: _)) => (pure mn) | _ => (pure pm))); (let pm2 := __k_lv_75; (do let __k_arg_78 ← (do let __k_ca_77 ← (do let __k_ca_76 ← (KayoLift.kLift (KayoInt.kAdd next_id (1 : Int))); pure (KVal.Pool pm2 __k_ca_76 (KayoMap.insert items next_id init_v))); pure (EvalFlow.Ok __k_ca_77)); pure (Option.some __k_arg_78)))) | ("Pool", ("map_step", ((KVal.Pool pm next_id items) :: [cl]))) => (do let __k_arg_79 ← ((__kayo_req_eval_pool_map_step_pure pm next_id (items).entries cl w (KayoMap.empty : KayoMap Int KVal) ([] : List KVal))); pure (Option.some __k_arg_79)) | ("Pool", ("len", [(KVal.Pool _ _ items)])) => (pure (Option.some (EvalFlow.Ok (KVal.Int KWidth.U64 (Int.ofNat (UInt64.ofNat ((items).entries).length).toNat))))) | ("Pool", ("entries", [(KVal.Pool _ _ items)])) => (do let __k_lv_84 ← (do let __k_fl_80 ← (pure (items).entries); let __k_fi_81 ← (pure ([] : List KVal)); __k_fl_80.foldlM (fun __fold_acc_2 __fold_el_3 => (let p := __fold_el_3; (do let __k_e_83 ← (match p with | (id, v) => (pure (KVal.Tuple (KVal.Int KWidth.U64 id) v))); pure (__fold_acc_2 ++ [__k_e_83])))) __k_fi_81); (let ps := __k_lv_84; (pure (Option.some (EvalFlow.Ok (KVal.List ps)))))) | _ => (pure Option.none)))
def __kayo_body_eval_expr (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff expr w env (KayoMap.empty : KayoMap String KVal))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let res := __k_p1_1; (pure res))))
def __kayo_body_eval_expr_eff (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (match expr with | (KExpr.Unconstrained _) => (pure ((EvalFlow.Refused "unconstrained"), effs)) | (KExpr.Inst ts (KExpr.Call f args_l)) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_list_eff args_l w env effs)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let rs := __k_p1_2; (let effs1 := __k_p2_3; (match rs with | (Except.ok args) => (do let __k_t1_1 ← ((__kayo_req_eval_inst_call f ts args w)); pure (__k_t1_1, effs1)) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.Inst ts (KExpr.MachineInit mname fs)) => (do let __k_arg_4 ← ((__kayo_req_eval_machine_init_eff mname ts fs w env effs)); KayoBody.lift (__kayo_fn_read_literal mname ts __k_arg_4 w)) | (KExpr.Inst ts (KExpr.MachineRun mname fs)) => (do let __k_arg_5 ← ((__kayo_req_eval_machine_run_eff mname ts fs ([] : List KHandleArm) w env effs)); KayoBody.lift (__kayo_fn_read_literal mname ts __k_arg_5 w)) | (KExpr.Inst ts (KExpr.Inst us target)) => (do let __k_arg_6 ← ((__kayo_req_eval_expr_eff (KExpr.Inst us target) w env effs)); KayoBody.lift (__kayo_fn_read_as ts __k_arg_6 w)) | (KExpr.Inst [t] (KExpr.IntLit _)) | (KExpr.Inst [t] (KExpr.HexLit _)) | (KExpr.Inst [t] (KExpr.FloatLit _)) | (KExpr.Inst [t] (KExpr.Neg (KExpr.IntLit _))) | (KExpr.Inst [t] (KExpr.Neg (KExpr.HexLit _))) | (KExpr.Inst [t] (KExpr.Neg (KExpr.FloatLit _))) => (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_literal_at t (__kayo_fn_strip_inst expr))); (__kayo_req_eval_expr_eff __k_arg_7 w env effs)) | (KExpr.Inst _ target) => ((__kayo_req_eval_expr_eff target w env effs)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_eval_expr_eff (__kayo_fn_turbofish_inst n ts tail) w env effs)) | (KExpr.Unit ) => (pure ((EvalFlow.Ok KVal.Unit), effs)) | (KExpr.IntLit n) => (pure ((EvalFlow.Ok (__kayo_fn_decimal_value n KWidth.Int)), effs)) | (KExpr.FixedLit t n) => (do let __k_t1_9 ← (do let __k_arg_8 ← (KayoLift.kLift (__kayo_checked_checked_int (__kayo_fn_width_from_type t) n)); pure (__kayo_fn_wrap_res_flow __k_arg_8)); pure (__k_t1_9, effs)) | (KExpr.HexLit h) => (do let __k_t1_12 ← (do let __k_ca_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (__kayo_fn_decimal_value __k_arg_10 KWidth.Int)); pure (EvalFlow.Ok __k_ca_11)); pure (__k_t1_12, effs)) | (KExpr.FloatLit s) => (do let __k_t1_14 ← (do let __k_ca_13 ← (KayoBody.lift (__kayo_fn_parse_float_lit_val s)); pure (EvalFlow.Ok __k_ca_13)); pure (__k_t1_14, effs)) | (KExpr.BoolTrue ) => (pure ((EvalFlow.Ok (KVal.Bool true)), effs)) | (KExpr.BoolFalse ) => (pure ((EvalFlow.Ok (KVal.Bool false)), effs)) | (KExpr.StrLit s) => (pure ((EvalFlow.Ok (KVal.Str (kayoStrUnescapeLit s))), effs)) | (KExpr.Var x) => (do let __k_t1_16 ← (let __k_scrut_15 := (__kayo_fn_lookup_var x w env); (match __k_scrut_15 with | (Option.some v) => (pure (EvalFlow.Ok v)) | Option.none => (pure (EvalFlow.Refused "unbound-var")))); pure (__k_t1_16, effs)) | (KExpr.Block b) => ((__kayo_req_eval_block_eff b w env effs)) | (KExpr.Tuple a rest) => (do let __k_lv_17 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_21 := (__k_lv_17).1; let __k_p2_22 := (__k_lv_17).2; (let r0 := __k_p1_21; (let effs1 := __k_p2_22; (match r0 with | (EvalFlow.Ok av) => (do let __k_lv_18 ← ((__kayo_req_eval_expr_list_eff rest w env effs1)); (let __k_p1_19 := (__k_lv_18).1; let __k_p2_20 := (__k_lv_18).2; (let rs := __k_p1_19; (let effs2 := __k_p2_20; (match rs with | (Except.ok rvs) => (pure ((EvalFlow.Ok (__kayo_fn_build_right_tuple ([av] ++ rvs))), effs2)) | (Except.error fl) => (pure (fl, effs2))))))) | other => (pure (other, effs1))))))) | (KExpr.List es) => (do let __k_lv_23 ← ((__kayo_req_eval_list_elems_eff es w env effs)); (let __k_p1_24 := (__k_lv_23).1; let __k_p2_25 := (__k_lv_23).2; (let rs := __k_p1_24; (let effs1 := __k_p2_25; (match rs with | (Except.ok vs) => (pure ((EvalFlow.Ok (KVal.List vs)), effs1)) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.StructLit sn fs) => (do let __k_lv_26 ← ((__kayo_req_eval_field_inits_eff fs w env (KayoMap.empty : KayoMap String KVal) effs)); (let __k_p1_31 := (__k_lv_26).1; let __k_p2_32 := (__k_lv_26).2; (let rs := __k_p1_31; (let effs1 := __k_p2_32; (match rs with | (Except.ok fm) => (let ftys := (KayoMap.getOr (w).struct_fields sn (KayoMap.empty : KayoMap String KType)); (do let __k_t1_30 ← (do let __k_ca_29 ← (do let __k_ca_28 ← (KayoBody.lift (__kayo_fn_coerce_field_map fm ftys)); pure (KVal.Struct sn __k_ca_28)); pure (EvalFlow.Ok __k_ca_29)); pure (__k_t1_30, effs1))) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.QualPath en vn) => (do let __k_if_33 ← (if (en == "Option") then (pure (vn == "None")) else pure false); if __k_if_33 then (pure ((EvalFlow.Ok KVal.NoneVal), effs)) else (if (KayoSet.contains (w).hooks en) then (pure ((EvalFlow.Refused "hook-unbound"), effs)) else (do let __k_t1_35 ← (let __k_scrut_34 := (KayoMap.get (w).enums en); (match __k_scrut_34 with | (Option.some vset) => (if (KayoSet.contains vset vn) then (pure (EvalFlow.Ok (KVal.Ctor en vn ([] : List KVal)))) else (pure (EvalFlow.Refused "unknown-qual-call"))) | Option.none => (pure (EvalFlow.Refused "unknown-qual-call")))); pure (__k_t1_35, effs)))) | (KExpr.QualStruct en vn fs) => (do let __k_lv_36 ← ((__kayo_req_eval_field_inits_eff fs w env (KayoMap.empty : KayoMap String KVal) effs)); (let __k_p1_37 := (__k_lv_36).1; let __k_p2_38 := (__k_lv_36).2; (let rs := __k_p1_37; (let effs1 := __k_p2_38; (match rs with | (Except.ok fm) => (pure ((EvalFlow.Ok (KVal.CtorStruct en vn fm)), effs1)) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.Call f args_l) => (do let __k_lv_39 ← ((__kayo_req_eval_expr_list_eff args_l w env effs)); (let __k_p1_42 := (__k_lv_39).1; let __k_p2_43 := (__k_lv_39).2; (let rs := __k_p1_42; (let effs1 := __k_p2_43; (match rs with | (Except.ok args) => (do let __k_t1_41 ← (let __k_scrut_40 := (kayoStrStripPrefix f (__kayo_fn_tail_marker )); (match __k_scrut_40 with | (Option.some callee) => ((__kayo_req_eval_self_tail_call callee args w)) | Option.none => ((__kayo_req_eval_call_named f args w)))); pure (__k_t1_41, effs1)) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.QualCall ns op args_l) => (do let __k_lv_44 ← ((__kayo_req_eval_expr_list_eff args_l w env effs)); (let __k_p1_45 := (__k_lv_44).1; let __k_p2_46 := (__k_lv_44).2; (let rs := __k_p1_45; (let effs1 := __k_p2_46; (match rs with | (Except.ok args) => ((__kayo_req_eval_qual_call_dispatch ns op args w effs1)) | (Except.error fl) => (pure (fl, effs1))))))) | (KExpr.MachineInit mname fs) => ((__kayo_req_eval_machine_init_eff mname ([] : List KType) fs w env effs)) | (KExpr.MachineRun mname fs) => ((__kayo_req_eval_machine_run_eff mname ([] : List KType) fs ([] : List KHandleArm) w env effs)) | (KExpr.Handle (KExpr.Inst ts (KExpr.MachineRun mname fs)) arms_l) => (do let __k_arg_47 ← ((__kayo_req_eval_machine_run_eff mname ts fs arms_l w env effs)); KayoBody.lift (__kayo_fn_read_literal mname ts __k_arg_47 w)) | (KExpr.Handle (KExpr.Inst ts target) arms_l) => (do let __k_arg_48 ← ((__kayo_req_eval_expr_eff (KExpr.Handle target arms_l) w env effs)); KayoBody.lift (__kayo_fn_read_as ts __k_arg_48 w)) | (KExpr.Handle (KExpr.Turbofish n ts tail) arms_l) => ((__kayo_req_eval_expr_eff (KExpr.Handle (__kayo_fn_turbofish_inst n ts tail) arms_l) w env effs)) | (KExpr.Handle (KExpr.MachineRun mname fs) arms_l) => ((__kayo_req_eval_machine_run_eff mname ([] : List KType) fs arms_l w env effs)) | (KExpr.MethodCall recv_e mname args_l) => (do let __k_lv_49 ← ((__kayo_req_eval_expr_eff recv_e w env effs)); (let __k_p1_56 := (__k_lv_49).1; let __k_p2_57 := (__k_lv_49).2; (let r0 := __k_p1_56; (let effs1 := __k_p2_57; (match r0 with | (EvalFlow.Ok rv) => (do let __k_lv_50 ← ((__kayo_req_eval_expr_list_eff args_l w env effs1)); (let __k_p1_54 := (__k_lv_50).1; let __k_p2_55 := (__k_lv_50).2; (let rs := __k_p1_54; (let effs2 := __k_p2_55; (match rs with | (Except.ok args) => (do let __k_t1_53 ← (do let __k_if_52 ← (if (w).in_rule_mode then pure true else (do let __k_cmp_51 ← (KayoLift.kLift (__kayo_fn_held_instance rv)); pure (__k_cmp_51 != Option.none))); if __k_if_52 then ((__kayo_req_eval_submachine_method_call rv mname args w)) else ((__kayo_req_eval_trace_method_call rv mname args w))); pure (__k_t1_53, effs2)) | (Except.error fl) => (pure (fl, effs2))))))) | other => (pure (other, effs1))))))) | (KExpr.HandleEffect inner binds_l) => (do let __k_t1_59 ← (do let __k_arg_58 ← (KayoLift.kLift (__kayo_fn_effect_binds_vec binds_l)); (__kayo_req_eval_handle_effect_expr inner __k_arg_58 w env)); pure (__k_t1_59, effs)) | (KExpr.Index a i) => (do let __k_lv_60 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_61 := (__k_lv_60).1; let __k_p2_62 := (__k_lv_60).2; (let r0 := __k_p1_61; (let effs1 := __k_p2_62; (match r0 with | (EvalFlow.Ok v) => (pure ((__kayo_fn_eval_tuple_index v i), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Field a fname) => (do let __k_lv_63 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_65 := (__k_lv_63).1; let __k_p2_66 := (__k_lv_63).2; (let r0 := __k_p1_65; (let effs1 := __k_p2_66; (match r0 with | (EvalFlow.Ok v) => (do let __k_t1_64 ← (KayoLift.kLift (__kayo_fn_eval_field_access v fname)); pure (__k_t1_64, effs1)) | other => (pure (other, effs1))))))) | (KExpr.Try a) => (do let __k_lv_67 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_69 := (__k_lv_67).1; let __k_p2_70 := (__k_lv_67).2; (let r0 := __k_p1_69; (let effs1 := __k_p2_70; (do let __k_lv_68 ← (match r0 with | (EvalFlow.Ok (KVal.SomeVal inner)) => (pure (EvalFlow.Ok inner)) | (EvalFlow.Ok (KVal.NoneVal )) => (pure EvalFlow.PropNone) | (EvalFlow.Ok (KVal.OkVal inner)) => (pure (EvalFlow.Ok inner)) | (EvalFlow.Ok (KVal.ErrVal e)) => (if (w).in_rule_mode then (pure (EvalFlow.Refused "result-try-in-rule")) else (pure (EvalFlow.PropErr e))) | (EvalFlow.Ok _) => (pure (EvalFlow.Refused "try-non-option-result")) | other => (pure other)); (let out := __k_lv_68; (pure (out, effs1)))))))) | (KExpr.IsPat a pat) => (do let __k_lv_71 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_76 := (__k_lv_71).1; let __k_p2_77 := (__k_lv_71).2; (let r0 := __k_p1_76; (let effs1 := __k_p2_77; (match r0 with | (EvalFlow.Ok v) => (do let __k_t1_75 ← (do let __k_ca_74 ← (do let __k_ca_73 ← (do let __k_scrut_72 ← (KayoBody.lift (__kayo_fn_match_pat pat v (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_72 with | (Option.some _) => (pure true) | Option.none => (pure false))); pure (KVal.Bool __k_ca_73)); pure (EvalFlow.Ok __k_ca_74)); pure (__k_t1_75, effs1)) | other => (pure (other, effs1))))))) | (KExpr.Neg a) => (do let __k_lv_78 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_82 := (__k_lv_78).1; let __k_p2_83 := (__k_lv_78).2; (let r0 := __k_p1_82; (let effs1 := __k_p2_83; (match r0 with | (EvalFlow.Ok (KVal.Int wd n)) => (do let __k_t1_81 ← (do let __k_arg_80 ← (do let __k_arg_79 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); KayoLift.kLift (__kayo_checked_checked_int wd __k_arg_79)); pure (__kayo_fn_wrap_res_flow __k_arg_80)); pure (__k_t1_81, effs1)) | (EvalFlow.Ok (KVal.F32Val x)) => (pure ((EvalFlow.Ok (KVal.F32Val (KayoF32.neg x))), effs1)) | (EvalFlow.Ok (KVal.F64Val x)) => (pure ((EvalFlow.Ok (KVal.F64Val (KayoF64.neg x))), effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "neg-non-int"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Not a) => (do let __k_lv_84 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_85 := (__k_lv_84).1; let __k_p2_86 := (__k_lv_84).2; (let r0 := __k_p1_85; (let effs1 := __k_p2_86; (match r0 with | (EvalFlow.Ok (KVal.Bool b)) => (pure ((EvalFlow.Ok (KVal.Bool (!b))), effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "not-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Pipe lhs rhs) => (match rhs with | (KExpr.Call f args_l) => ((__kayo_req_eval_expr_eff (KExpr.Call f ([lhs] ++ args_l)) w env effs)) | (KExpr.QualCall ns op args_l) => ((__kayo_req_eval_expr_eff (KExpr.QualCall ns op ([lhs] ++ args_l)) w env effs)) | (KExpr.Var f) => ((__kayo_req_eval_expr_eff (KExpr.Call f [lhs]) w env effs)) | (KExpr.QualPath ns op) => ((__kayo_req_eval_expr_eff (KExpr.QualCall ns op [lhs]) w env effs)) | (KExpr.Inst ts target) => ((__kayo_req_eval_expr_eff (KExpr.Inst ts (KExpr.Pipe lhs target)) w env effs)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_eval_expr_eff (KExpr.Pipe lhs (__kayo_fn_turbofish_inst n ts tail)) w env effs)) | _ => (pure ((EvalFlow.Refused "type-mismatch-binop"), effs))) | (KExpr.And a b) => (do let __k_lv_87 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_88 := (__k_lv_87).1; let __k_p2_89 := (__k_lv_87).2; (let r0 := __k_p1_88; (let effs1 := __k_p2_89; (match r0 with | (EvalFlow.Ok (KVal.Bool false)) => (pure ((EvalFlow.Ok (KVal.Bool false)), effs1)) | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_expr_eff b w env effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "and-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Or a b) => (do let __k_lv_90 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_91 := (__k_lv_90).1; let __k_p2_92 := (__k_lv_90).2; (let r0 := __k_p1_91; (let effs1 := __k_p2_92; (match r0 with | (EvalFlow.Ok (KVal.Bool true)) => (pure ((EvalFlow.Ok (KVal.Bool true)), effs1)) | (EvalFlow.Ok (KVal.Bool false)) => ((__kayo_req_eval_expr_eff b w env effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "or-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Implies a b) => (do let __k_lv_93 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_94 := (__k_lv_93).1; let __k_p2_95 := (__k_lv_93).2; (let r0 := __k_p1_94; (let effs1 := __k_p2_95; (match r0 with | (EvalFlow.Ok (KVal.Bool false)) => (pure ((EvalFlow.Ok (KVal.Bool true)), effs1)) | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_expr_eff b w env effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "implies-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Eq a b) => (do let __k_lv_96 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_103 := (__k_lv_96).1; let __k_p2_104 := (__k_lv_96).2; (let r1 := __k_p1_103; (let effs1 := __k_p2_104; (match r1 with | (EvalFlow.Ok av) => (do let __k_lv_97 ← ((__kayo_req_eval_expr_eff b w env effs1)); (let __k_p1_101 := (__k_lv_97).1; let __k_p2_102 := (__k_lv_97).2; (let r2 := __k_p1_101; (let effs2 := __k_p2_102; (match r2 with | (EvalFlow.Ok bv) => (do let __k_t1_100 ← (do let __k_ca_99 ← (do let __k_ca_98 ← (KayoBody.lift (__kayo_fn_vals_eq av bv)); pure (KVal.Bool __k_ca_98)); pure (EvalFlow.Ok __k_ca_99)); pure (__k_t1_100, effs2)) | other => (pure (other, effs2))))))) | other => (pure (other, effs1))))))) | (KExpr.Ne a b) => (do let __k_lv_105 ← ((__kayo_req_eval_expr_eff a w env effs)); (let __k_p1_113 := (__k_lv_105).1; let __k_p2_114 := (__k_lv_105).2; (let r1 := __k_p1_113; (let effs1 := __k_p2_114; (match r1 with | (EvalFlow.Ok av) => (do let __k_lv_106 ← ((__kayo_req_eval_expr_eff b w env effs1)); (let __k_p1_111 := (__k_lv_106).1; let __k_p2_112 := (__k_lv_106).2; (let r2 := __k_p1_111; (let effs2 := __k_p2_112; (match r2 with | (EvalFlow.Ok bv) => (do let __k_t1_110 ← (do let __k_ca_109 ← (do let __k_ca_108 ← (do let __k_nb_107 ← (KayoBody.lift (__kayo_fn_vals_eq av bv)); pure (!__k_nb_107)); pure (KVal.Bool __k_ca_108)); pure (EvalFlow.Ok __k_ca_109)); pure (__k_t1_110, effs2)) | other => (pure (other, effs2))))))) | other => (pure (other, effs1))))))) | (KExpr.Mul a b) => ((__kayo_req_eval_bin_eff "*" a b w env effs)) | (KExpr.Div a b) => ((__kayo_req_eval_bin_eff "/" a b w env effs)) | (KExpr.Rem a b) => ((__kayo_req_eval_bin_eff "%" a b w env effs)) | (KExpr.Add a b) => ((__kayo_req_eval_bin_eff "+" a b w env effs)) | (KExpr.Sub a b) => ((__kayo_req_eval_bin_eff "-" a b w env effs)) | (KExpr.Concat a b) => ((__kayo_req_eval_bin_eff "++" a b w env effs)) | (KExpr.Shl a b) => ((__kayo_req_eval_bin_eff "<<" a b w env effs)) | (KExpr.Shr a b) => ((__kayo_req_eval_bin_eff ">>" a b w env effs)) | (KExpr.BitAnd a b) => ((__kayo_req_eval_bin_eff "&" a b w env effs)) | (KExpr.BitXor a b) => ((__kayo_req_eval_bin_eff "^" a b w env effs)) | (KExpr.BitOr a b) => ((__kayo_req_eval_bin_eff "|" a b w env effs)) | (KExpr.Lt a b) => ((__kayo_req_eval_bin_eff "<" a b w env effs)) | (KExpr.Le a b) => ((__kayo_req_eval_bin_eff "<=" a b w env effs)) | (KExpr.Gt a b) => ((__kayo_req_eval_bin_eff ">" a b w env effs)) | (KExpr.Ge a b) => ((__kayo_req_eval_bin_eff ">=" a b w env effs)) | (KExpr.If (KCondExpr.Wrap c) tb el) => (do let __k_lv_115 ← ((__kayo_req_eval_expr_eff c w env effs)); (let __k_p1_116 := (__k_lv_115).1; let __k_p2_117 := (__k_lv_115).2; (let cr := __k_p1_116; (let effs1 := __k_p2_117; (match cr with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_block_eff tb w env effs1)) | (EvalFlow.Ok (KVal.Bool false)) => (match el with | (Option.some ee) => ((__kayo_req_eval_expr_eff ee w env effs1)) | Option.none => (pure ((EvalFlow.Ok KVal.Unit), effs1))) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "if-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KExpr.Match (KCondExpr.Wrap scr_e) arms_l) => (do let __k_lv_118 ← ((__kayo_req_eval_expr_eff scr_e w env effs)); (let __k_p1_119 := (__k_lv_118).1; let __k_p2_120 := (__k_lv_118).2; (let sr := __k_p1_119; (let effs1 := __k_p2_120; (match sr with | (EvalFlow.Ok scr) => ((__kayo_req_eval_match_arms_eff arms_l scr w env effs1)) | other => (pure (other, effs1))))))) | (KExpr.Lambda ps_l body) => (pure ((EvalFlow.Ok (KVal.Closure (__kayo_fn_pat_list_vec ps_l) body env)), effs)) | (KExpr.Forall x dom body) => (do let __k_t1_122 ← (let __k_scrut_121 := (__kayo_fn_lookup_var dom w env); (match __k_scrut_121 with | (Option.some (KVal.List xs)) => ((__kayo_req_eval_forall_list xs x body true w env)) | _ => (pure (EvalFlow.Refused "fold-non-list")))); pure (__k_t1_122, effs)) | (KExpr.Exists x dom body) => (do let __k_t1_124 ← (let __k_scrut_123 := (__kayo_fn_lookup_var dom w env); (match __k_scrut_123 with | (Option.some (KVal.List xs)) => ((__kayo_req_eval_forall_list xs x body false w env)) | _ => (pure (EvalFlow.Refused "fold-non-list")))); pure (__k_t1_124, effs)) | (KExpr.Let pat opt_ty val_e body) => (do let __k_lv_126 ← (do let __k_arg_125 ← (KayoBody.lift (__kayo_fn_resolve_binding pat opt_ty val_e body env)); (__kayo_req_eval_expr_eff __k_arg_125 w env effs)); (let __k_p1_129 := (__k_lv_126).1; let __k_p2_130 := (__k_lv_126).2; (let vr := __k_p1_129; (let effs1 := __k_p2_130; (match vr with | (EvalFlow.Ok v) => (do let __k_lv_127 ← (match opt_ty with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v)); (let cv := __k_lv_127; (do let __k_scrut_128 ← (KayoBody.lift (__kayo_fn_match_lexical pat cv env)); (match __k_scrut_128 with | (Option.some env2) => ((__kayo_req_eval_expr_eff body w env2 effs1)) | Option.none => (pure ((EvalFlow.Refused "let-pattern-mismatch"), effs1)))))) | other => (pure (other, effs1))))))) | _ => (pure ((EvalFlow.Refused "type-mismatch-binop"), effs)))
def __kayo_body_eval_expr_list (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except EvalFlow (List KVal)) :=
  (do let __k_lv_0 ← ((__kayo_req_eval_expr_list_eff es w env (KayoMap.empty : KayoMap String KVal))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let res := __k_p1_1; (pure res))))
def __kayo_body_eval_expr_list_eff (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) :=
  (match es with | [] => (pure ((Except.ok ([] : List KVal)), effs)) | (e :: rest) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let r1 := __k_p1_4; (let effs1 := __k_p2_5; (match r1 with | (EvalFlow.Ok v) => (do let __k_lv_1 ← ((__kayo_req_eval_expr_list_eff rest w env effs1)); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let r2 := __k_p1_2; (let effs2 := __k_p2_3; (match r2 with | (Except.ok vs) => (pure ((Except.ok ([v] ++ vs)), effs2)) | (Except.error fl) => (pure ((Except.error fl), effs2))))))) | other => (pure ((Except.error other), effs1))))))))
def __kayo_body_eval_field_inits_eff (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) :=
  (match fs with | [] => (pure ((Except.ok acc), effs)) | (f :: rest) => (match f with | (KFieldInit.Spread base_e) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff base_e w env effs)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let r1 := __k_p1_2; (let effs1 := __k_p2_3; (match r1 with | (EvalFlow.Ok (KVal.Struct _ bmap)) => (do let __k_arg_1 ← (KayoLift.kLift (__kayo_fn_merge_str_maps acc bmap)); (__kayo_req_eval_field_inits_eff rest w env __k_arg_1 effs1)) | (EvalFlow.Ok _) => (pure ((Except.error (EvalFlow.Refused "update-non-struct")), effs1)) | other => (pure ((Except.error other), effs1))))))) | (KFieldInit.Shorthand n) => (let __k_scrut_4 := (__kayo_fn_lookup_var n w env); (match __k_scrut_4 with | (Option.some v) => ((__kayo_req_eval_field_inits_eff rest w env (KayoMap.insert acc n v) effs)) | Option.none => (pure ((Except.error (EvalFlow.Refused "unbound-var")), effs)))) | (KFieldInit.Init n e) => (do let __k_lv_5 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_6 := (__k_lv_5).1; let __k_p2_7 := (__k_lv_5).2; (let r1 := __k_p1_6; (let effs1 := __k_p2_7; (match r1 with | (EvalFlow.Ok v) => ((__kayo_req_eval_field_inits_eff rest w env (KayoMap.insert acc n v) effs1)) | other => (pure ((Except.error other), effs1)))))))))
def __kayo_body_eval_fn_call (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_if_0 ← (if (!tail) then (pure (decide ((w).depth >= ((w).limits).call_depth))) else pure false); if __k_if_0 then (pure (EvalFlow.Incomplete (__kayo_fn_call_depth_reason (w).limits))) else (do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_sf_1 ← (KayoLift.kLift (__kayo_checked_frame_depth w tail)); pure ({ w with depth := __k_sf_1, caller_measure := Option.none, generic_args := inst } : EvalWorld)); KayoLift.kLift (__kayo_checked_const_step __k_arg_2)); (let entry := __k_lv_3; ((__kayo_req_eval_fn_trampoline sf args (w).caller_measure entry)))))
def __kayo_body_eval_fn_trampoline (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_bind_fn_params (sf).params args (__kayo_fn_const_param_values (entry).generic_args))); (let fenv := __k_lv_0; (do let __k_scrut_1 ← ((__kayo_req_check_fn_requires sf entry fenv)); (match __k_scrut_1 with | (Option.some stop) => (pure stop) | Option.none => (do let __k_scrut_2 ← ((__kayo_req_enter_fn_measure sf caller_m entry fenv)); (match __k_scrut_2 with | (Except.error stop) => (pure stop) | (Except.ok w2) => (do let __k_scrut_3 ← ((__kayo_req_run_fn_body sf w2 fenv)); (match __k_scrut_3 with | (EvalFlow.SelfTail next_args) => (do let __k_arg_4 ← (KayoLift.kLift (__kayo_checked_const_step entry)); (__kayo_req_eval_fn_trampoline sf next_args (w2).caller_measure __k_arg_4)) | other => (pure other)))))))))
def __kayo_body_eval_forall_list (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match xs with | [] => (pure (EvalFlow.Ok (KVal.Bool is_forall))) | (x :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_expr body w (KayoMap.insert env var_n x))); (match __k_scrut_0 with | (EvalFlow.Ok (KVal.Bool b)) => (do let __k_if_1 ← (if is_forall then (pure (!b)) else pure false); if __k_if_1 then (pure (EvalFlow.Ok (KVal.Bool false))) else (do let __k_if_2 ← (if (!is_forall) then (pure b) else pure false); if __k_if_2 then (pure (EvalFlow.Ok (KVal.Bool true))) else ((__kayo_req_eval_forall_list rest var_n body is_forall w env)))) | other => (pure other))))
def __kayo_body_eval_grammar_guard_stmts (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty Bool :=
  (match stmts with | [] => (pure true) | ((KStmt.Let p opt_ty val) :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_expr val w env)); (match __k_scrut_0 with | (EvalFlow.Ok v) => (do let __k_lv_1 ← (match opt_ty with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v)); (let cv := __k_lv_1; (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_lexical p cv env)); (match __k_scrut_2 with | (Option.some env2) => ((__kayo_req_eval_grammar_guard_stmts rest w env2)) | Option.none => (pure false))))) | _ => (pure false))) | ((KStmt.Requires e) :: rest) => (do let __k_scrut_3 ← ((__kayo_req_eval_expr e w env)); (match __k_scrut_3 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_grammar_guard_stmts rest w env)) | _ => (pure false))) | (_ :: rest) => ((__kayo_req_eval_grammar_guard_stmts rest w env)))
def __kayo_body_eval_handle_effect_expr (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match inner with | (KExpr.MethodCall recv_e rname args_l) => (do let __k_scrut_0 ← ((__kayo_req_eval_expr recv_e w env)); (match __k_scrut_0 with | (EvalFlow.Ok (KVal.List steps)) => (do let __k_scrut_1 ← ((__kayo_req_eval_expr_list args_l w env)); (match __k_scrut_1 with | (Except.ok args) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_collect_eff_handlers binds w env (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_2 with | (Except.ok effs0) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure (EvalFlow.Refused "input-rule-not-enabled")) else (do let __k_lv_5 ← (do let __k_i_4 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_4 KVal.Unit)); (let last_s := __k_lv_5; (match last_s with | (KVal.Step mname _ _ _) => (let __k_scrut_6 := (KayoMap.get (w).machines mname); (match __k_scrut_6 with | (Option.some sm) => (do let __k_scrut_7 ← (KayoLift.kLift (__kayo_fn_find_sealed_rule (sm).rls rname)); (match __k_scrut_7 with | (Option.some r) => (let guarded := (r).guarded; (do let __k_lv_9 ← (if ((r).ret_ty != Option.none) then (pure ((r).ret_ty != (Option.some KType.Unit))) else pure false); (let has_ret := __k_lv_9; (do let __k_lv_10 ← ((__kayo_req_try_fire_rule_eff sm r args last_s w effs0)); (let __k_p1_16 := (__k_lv_10).1; let __k_p2_17 := (__k_lv_10).2; (let fire_res := __k_p1_16; (let effs1 := __k_p2_17; (match fire_res with | (RuleFireResult.Fired ns rv) => (let next_sub := (KVal.List (steps ++ [ns])); (do let __k_lv_12 ← (KayoLift.kLift (__kayo_fn_collect_eff_outputs binds effs1)); (let h_outs := __k_lv_12; (do let __k_lv_13 ← (if has_ret then (pure (([next_sub] ++ h_outs) ++ [rv])) else (pure ([next_sub] ++ h_outs))); (let parts := __k_lv_13; (let tup := (__kayo_fn_build_right_tuple parts); (do let __k_ca_15 ← (if guarded then (pure (KVal.SomeVal tup)) else (pure tup)); pure (EvalFlow.Ok __k_ca_15)))))))) | (RuleFireResult.NotEnabled ) => (if guarded then (pure (EvalFlow.Ok KVal.NoneVal)) else (pure (EvalFlow.Refused "input-rule-not-enabled"))) | (RuleFireResult.Refused c) => (pure (EvalFlow.Refused c)) | (RuleFireResult.Incomplete c) => (pure (EvalFlow.Incomplete c)))))))))) | Option.none => (pure (EvalFlow.Refused "unknown-submachine-rule")))) | Option.none => (pure (EvalFlow.Refused "unknown-machine")))) | _ => (pure (EvalFlow.Refused "invalid-trace-method"))))))) | (Except.error fl) => (pure fl))) | (Except.error fl) => (pure fl))) | (EvalFlow.Ok _) => (pure (EvalFlow.Refused "invalid-trace-method")) | other => (pure other))) | _ => ((__kayo_req_eval_expr inner w env)))
def __kayo_body_eval_inst_call (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_1 ← (let __k_scrut_0 := (kayoStrStripPrefix callee (__kayo_fn_tail_marker )); (match __k_scrut_0 with | (Option.some g) => (pure (g, true)) | Option.none => (pure (callee, false)))); (let __k_p1_7 := (__k_lv_1).1; let __k_p2_8 := (__k_lv_1).2; (let f := __k_p1_7; (let tail := __k_p2_8; (let __k_scrut_2 := (KayoMap.get (w).fns f); (match __k_scrut_2 with | Option.none => ((__kayo_req_eval_call_named f args w)) | (Option.some sf) => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_select_instance (sf).generics ts (w).generic_args)); (match __k_scrut_3 with | (Except.error code) => (pure (EvalFlow.Refused code)) | (Except.ok inst) => (do let __k_if_6 ← (if tail then (do let __k_sc_5 ← (do let __k_nb_4 ← (KayoLift.kLift (__kayo_fn_takes_const_nat (sf).generics)); pure (!__k_nb_4)); if __k_sc_5 then pure true else (pure (inst == (w).generic_args))) else pure false); if __k_if_6 then (pure (EvalFlow.SelfTail args)) else ((__kayo_req_eval_fn_call sf inst args w false)))))))))))
def __kayo_body_eval_law_call (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (let __k_scrut_0 := (lb, args); (match __k_scrut_0 with | ((KLawBody.ForallSliceInst es_l m _ dom pred), _) => ((__kayo_req_eval_law_call (KLawBody.ForallSlice es_l m dom pred) args w)) | ((KLawBody.Expr pred), []) => ((__kayo_req_eval_expr pred w (KayoMap.empty : KayoMap String KVal))) | ((KLawBody.ForallVals ps_l pred), vs) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_bind_fn_params ps_l vs (KayoMap.empty : KayoMap String KVal))); (let lenv := __k_lv_1; ((__kayo_req_eval_expr pred w lenv)))) | ((KLawBody.ForallSlice es_l _ "steps" pred), [(KVal.List steps)]) => (let w := ({ w with generic_args := (__kayo_fn_trace_generic_args steps) } : EvalWorld); (let es := (__kayo_fn_list_pat_elem_list_vec es_l); (match es with | ((KListPatElem.Elem (KPat.Var s1n)) :: [(KListPatElem.Elem (KPat.Var s2n))]) => ((__kayo_req_eval_law_steps_pairs steps s1n s2n pred w)) | _ => (pure (EvalFlow.Refused "law-shape-unsupported"))))) | ((KLawBody.ForallSlice es_l _ "runs" pred), [(KVal.List steps)]) => ((__kayo_req_eval_law_runs es_l steps pred w)) | ((KLawBody.ForallSlice es_l _ "traces" pred), [(KVal.List steps)]) => ((__kayo_req_eval_law_runs es_l steps pred w)) | _ => (pure (EvalFlow.Refused "law-shape-unsupported"))))
def __kayo_body_eval_law_runs (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (let n := (UInt64.ofNat (steps).length); (if (decide (n < (2 : UInt64))) then (pure (EvalFlow.Ok (KVal.Bool true))) else (let w := ({ w with generic_args := (__kayo_fn_trace_generic_args steps) } : EvalWorld); (let consts := (__kayo_fn_const_param_values (w).generic_args); (let f := (kayoListGetOr steps (0 : UInt64) KVal.Unit); (do let __k_lv_5 ← (do let __k_i_4 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_4 KVal.Unit)); (let l := __k_lv_5; (let __k_scrut_6 := (__kayo_fn_list_pat_elem_list_vec es_l); (match __k_scrut_6 with | ((KListPatElem.Elem (KPat.Var first_n)) :: ((KListPatElem.RestBind mid_n) :: [(KListPatElem.Elem (KPat.Var last_n))])) => (do let __k_lv_8 ← (do let __k_n_7 ← (KayoLift.kLift (KayoInt.kSub n (2 : UInt64))); pure (kayoListTake (kayoListDrop steps (1 : UInt64)) __k_n_7)); (let mid := __k_lv_8; ((__kayo_req_eval_expr pred w (KayoMap.insert (KayoMap.insert (KayoMap.insert consts first_n f) mid_n (KVal.List mid)) last_n l))))) | ((KListPatElem.Elem (KPat.Var first_n)) :: ((KListPatElem.RestWild ) :: [(KListPatElem.Elem (KPat.Var last_n))])) => ((__kayo_req_eval_expr pred w (KayoMap.insert (KayoMap.insert consts first_n f) last_n l))) | _ => (pure (EvalFlow.Refused "law-shape-unsupported")))))))))))
def __kayo_body_eval_law_steps_pairs (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match steps with | (a :: (b :: rest)) => (let lenv := (KayoMap.insert (KayoMap.insert (__kayo_fn_const_param_values (w).generic_args) s1n a) s2n b); (do let __k_scrut_1 ← ((__kayo_req_eval_expr pred w lenv)); (match __k_scrut_1 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_law_steps_pairs ([b] ++ rest) s1n s2n pred w)) | (EvalFlow.Ok (KVal.Bool false)) => (pure (EvalFlow.Ok (KVal.Bool false))) | other => (pure other)))) | _ => (pure (EvalFlow.Ok (KVal.Bool true))))
def __kayo_body_eval_list_elems_eff (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) :=
  (match es with | [] => (pure ((Except.ok ([] : List KVal)), effs)) | ((KListElem.Expr e) :: rest) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_4 := (__k_lv_0).1; let __k_p2_5 := (__k_lv_0).2; (let r1 := __k_p1_4; (let effs1 := __k_p2_5; (match r1 with | (EvalFlow.Ok v) => (do let __k_lv_1 ← ((__kayo_req_eval_list_elems_eff rest w env effs1)); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let r2 := __k_p1_2; (let effs2 := __k_p2_3; (match r2 with | (Except.ok vr) => (pure ((Except.ok ([v] ++ vr)), effs2)) | (Except.error fl) => (pure ((Except.error fl), effs2))))))) | other => (pure ((Except.error other), effs1))))))) | ((KListElem.Spread e) :: rest) => (do let __k_lv_6 ← ((__kayo_req_eval_expr_eff e w env effs)); (let __k_p1_10 := (__k_lv_6).1; let __k_p2_11 := (__k_lv_6).2; (let r1 := __k_p1_10; (let effs1 := __k_p2_11; (match r1 with | (EvalFlow.Ok (KVal.List xs)) => (do let __k_lv_7 ← ((__kayo_req_eval_list_elems_eff rest w env effs1)); (let __k_p1_8 := (__k_lv_7).1; let __k_p2_9 := (__k_lv_7).2; (let r2 := __k_p1_8; (let effs2 := __k_p2_9; (match r2 with | (Except.ok vr) => (pure ((Except.ok (xs ++ vr)), effs2)) | (Except.error fl) => (pure ((Except.error fl), effs2))))))) | (EvalFlow.Ok _) => (pure ((Except.error (EvalFlow.Refused "cons-tail-not-list")), effs1)) | other => (pure ((Except.error other), effs1))))))))
def __kayo_body_eval_list_filter_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match xs with | [] => (pure (EvalFlow.Ok (KVal.List acc))) | (x :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [x] w)); (match __k_scrut_0 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_list_filter_loop rest cl w (acc ++ [x]))) | (EvalFlow.Ok (KVal.Bool false)) => ((__kayo_req_eval_list_filter_loop rest cl w acc)) | other => (pure other))))
def __kayo_body_eval_list_filter_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match xs with | [] => (pure (EvalFlow.Ok (KVal.List acc))) | (x :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [x] w)); (match __k_scrut_0 with | (EvalFlow.Ok (KVal.SomeVal v)) => ((__kayo_req_eval_list_filter_map_loop rest cl w (acc ++ [v]))) | (EvalFlow.Ok (KVal.NoneVal )) => ((__kayo_req_eval_list_filter_map_loop rest cl w acc)) | other => (pure other))))
def __kayo_body_eval_list_fold_loop (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match xs with | [] => (pure (EvalFlow.Ok acc)) | (x :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [acc, x] w)); (match __k_scrut_0 with | (EvalFlow.Ok acc2) => ((__kayo_req_eval_list_fold_loop rest acc2 cl w)) | other => (pure other))))
def __kayo_body_eval_list_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match xs with | [] => (pure (EvalFlow.Ok (KVal.List acc))) | (x :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [x] w)); (match __k_scrut_0 with | (EvalFlow.Ok v) => ((__kayo_req_eval_list_map_loop rest cl w (acc ++ [v]))) | other => (pure other))))
def __kayo_body_eval_machine_init_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (do let __k_lv_0 ← ((__kayo_req_eval_field_inits_eff fs w env (KayoMap.empty : KayoMap String KVal) effs)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let rs := __k_p1_2; (let effs1 := __k_p2_3; (do let __k_t1_1 ← (match rs with | (Except.ok fm) => (KayoBody.lift (__kayo_fn_eval_machine_or_compose_init mname ts fm w)) | (Except.error fl) => (pure fl)); pure (__k_t1_1, effs1))))))
def __kayo_body_eval_machine_or_compose_run (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (let __k_scrut_0 := (KayoMap.get (w).machines mname); (match __k_scrut_0 with | (Option.some sm) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_first_step sm ts fm w)); (match __k_scrut_1 with | (Except.ok init_step) => ((__kayo_req_machine_run_loop sm [init_step] init_step handle_arms w env ((w).limits).machine_steps)) | (Except.error code) => (pure (EvalFlow.Refused code)))) | Option.none => (pure (EvalFlow.Refused "unknown-machine"))))
def __kayo_body_eval_machine_run_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (do let __k_lv_0 ← ((__kayo_req_eval_field_inits_eff fs w env (KayoMap.empty : KayoMap String KVal) effs)); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let rs := __k_p1_2; (let effs1 := __k_p2_3; (do let __k_t1_1 ← (match rs with | (Except.ok fm) => ((__kayo_req_eval_machine_or_compose_run mname ts fm arms w env)) | (Except.error fl) => (pure fl)); pure (__k_t1_1, effs1))))))
def __kayo_body_eval_map_map_step_pure (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match entries with | [] => (pure (EvalFlow.Ok (KVal.Tuple (KVal.Map new_map) (KVal.List outputs)))) | ((k, m_val) :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [k, m_val] w)); (match __k_scrut_0 with | (EvalFlow.Ok res_v) => (do let __k_lv_1 ← (match res_v with | (KVal.Tuple um ov) => (pure (um, ov)) | um => (pure (um, KVal.Unit))); (let __k_p1_4 := (__k_lv_1).1; let __k_p2_5 := (__k_lv_1).2; (let updated_m := __k_p1_4; (let out_v := __k_p2_5; (let nm2 := (KayoMap.insert new_map k updated_m); (let outs2 := (outputs ++ [(KVal.Tuple k out_v)]); ((__kayo_req_eval_map_map_step_pure rest cl w nm2 outs2)))))))) | other => (pure other))))
def __kayo_body_eval_map_reduce_by_key_loop (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match es with | [] => (pure (EvalFlow.Ok (KVal.Map acc))) | ((KVal.Tuple k delta) :: rest) => (do let __k_lv_1 ← (do let __k_k_0 ← (KayoBody.lift (__kayo_fn_collection_key acc k)); pure (KayoMap.getOr acc __k_k_0 init_v)); (let cur := __k_lv_1; (do let __k_scrut_2 ← ((__kayo_req_eval_apply_closure cl [cur, delta] w)); (match __k_scrut_2 with | (EvalFlow.Ok next_v) => (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_collection_insert acc k next_v)); (__kayo_req_eval_map_reduce_by_key_loop rest init_v cl w __k_arg_3)) | other => (pure other))))) | _ => (pure (EvalFlow.Refused "type-mismatch-binop")))
def __kayo_body_eval_map_retain_loop (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match es with | [] => (pure (EvalFlow.Ok (KVal.Map acc))) | ((k, v) :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [k, v] w)); (match __k_scrut_0 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_map_retain_loop rest cl w (KayoMap.insert acc k v))) | (EvalFlow.Ok (KVal.Bool false)) => ((__kayo_req_eval_map_retain_loop rest cl w acc)) | other => (pure other))))
def __kayo_body_eval_match_arms_eff (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (match arms with | [] => (pure ((EvalFlow.Refused "non-exhaustive-match"), effs)) | ((KMatchArm.Arm pat wh rhs) :: rest) => (let __k_scrut_0 := (__kayo_fn_is_temporal_pat pat); (match __k_scrut_0 with | (Option.some (s1n, (midn, s2n))) => (match scr with | (KVal.List steps) => (do let __k_scrut_1 ← ((__kayo_req_try_temporal_pairs steps (0 : UInt64) (1 : UInt64) (UInt64.ofNat (steps).length) s1n midn s2n wh w env)); (match __k_scrut_1 with | (Except.ok (Option.some env2)) => ((__kayo_req_eval_expr_eff rhs w env2 effs)) | (Except.ok Option.none) => ((__kayo_req_eval_match_arms_eff rest scr w env effs)) | (Except.error code) => (pure ((__kayo_fn_code_flow code), effs)))) | _ => (pure ((EvalFlow.Refused "temporal-match-non-list"), effs))) | Option.none => (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_match_pat pat scr (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_2 with | (Option.some bound) => (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env bound)); (let env1 := __k_lv_3; (match wh with | Option.none => ((__kayo_req_eval_expr_eff rhs w env1 effs)) | (Option.some wb) => (do let __k_scrut_4 ← ((__kayo_req_eval_where_guard wb w env1)); (match __k_scrut_4 with | (Except.ok (Option.some env2)) => ((__kayo_req_eval_expr_eff rhs w env2 effs)) | (Except.ok Option.none) => ((__kayo_req_eval_match_arms_eff rest scr w env effs)) | (Except.error code) => (pure ((__kayo_fn_code_flow code), effs))))))) | Option.none => ((__kayo_req_eval_match_arms_eff rest scr w env effs)))))))
def __kayo_body_eval_pool_map_step_pure (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match entries with | [] => (pure (EvalFlow.Ok (KVal.Tuple (KVal.Pool pm next_id new_items) (KVal.List outputs)))) | ((id, p_val) :: rest) => (do let __k_scrut_0 ← ((__kayo_req_eval_apply_closure cl [(KVal.Int KWidth.U64 id), p_val] w)); (match __k_scrut_0 with | (EvalFlow.Ok res_v) => (do let __k_lv_1 ← (match res_v with | (KVal.Tuple up ov) => (pure (up, ov)) | up => (pure (up, KVal.Unit))); (let __k_p1_5 := (__k_lv_1).1; let __k_p2_6 := (__k_lv_1).2; (let updated_p := __k_p1_5; (let out_v := __k_p2_6; (do let __k_lv_3 ← (do let __k_if_2 ← (KayoLift.kLift (__kayo_fn_compose_is_terminal_val updated_p w)); if __k_if_2 then (pure new_items) else (pure (KayoMap.insert new_items id updated_p))); (let items2 := __k_lv_3; (let outs2 := (outputs ++ [(KVal.Tuple (KVal.Int KWidth.U64 id) out_v)]); ((__kayo_req_eval_pool_map_step_pure pm next_id rest cl w items2 outs2))))))))) | other => (pure other))))
def __kayo_body_eval_qual_call_dispatch (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (let __k_scrut_0 := (KayoMap.get effs ns); (match __k_scrut_0 with | (Option.some h_val) => (do let __k_scrut_1 ← ((__kayo_req_invoke_effect_handler h_val op args w)); (match __k_scrut_1 with | (Except.ok (new_h, ret_v)) => (pure ((EvalFlow.Ok ret_v), (KayoMap.insert effs ns new_h))) | (Except.error fl) => (pure (fl, effs)))) | Option.none => (do let __k_t1_6 ← (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_eval_width_qual ns op args)); (match __k_scrut_2 with | (Option.some fl) => (pure fl) | Option.none => (do let __k_scrut_3 ← ((__kayo_req_eval_collection_qual ns op args w)); (match __k_scrut_3 with | (Option.some fl) => (pure fl) | Option.none => (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_find_hook_bind (w).hook_binds ns op args)); (match __k_scrut_4 with | (Option.some hv) => (pure (EvalFlow.Ok hv)) | Option.none => (if (KayoSet.contains (w).hooks ns) then (pure (EvalFlow.Refused "hook-unbound")) else (let __k_scrut_5 := (KayoMap.get (w).enums ns); (match __k_scrut_5 with | (Option.some vset) => (if (KayoSet.contains vset op) then (pure (EvalFlow.Ok (KVal.Ctor ns op args))) else (pure (EvalFlow.Refused "unknown-qual-call"))) | Option.none => (pure (EvalFlow.Refused "unknown-qual-call"))))))))))); pure (__k_t1_6, effs))))
def __kayo_body_eval_rule_where_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (WhereOutcome × (KayoMap String KVal)) :=
  (do let __k_lv_0 ← (if (w).in_rule_mode then (pure w) else (pure ({ w with in_rule_mode := true } : EvalWorld))); (let rw := __k_lv_0; (match b with | (KBlock.Empty ) => (pure ((WhereOutcome.Matched env emitted Option.none), effs)) | (KBlock.Tail e) => (pure ((WhereOutcome.Matched env emitted (Option.some e)), effs)) | (KBlock.ExprSeq e rest) => (do let __k_lv_1 ← ((__kayo_req_eval_rule_where_eff rest rw env emitted effs)); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let out := __k_p1_2; (let effs1 := __k_p2_3; (match out with | (WhereOutcome.Matched env2 ev2 Option.none) => (pure ((WhereOutcome.Matched env2 ev2 (Option.some e)), effs1)) | other => (pure (other, effs1))))))) | (KBlock.StmtSeq s rest) => (match s with | (KStmt.Requires e) => (do let __k_lv_4 ← ((__kayo_req_eval_expr_eff e rw env effs)); (let __k_p1_5 := (__k_lv_4).1; let __k_p2_6 := (__k_lv_4).2; (let r := __k_p1_5; (let effs1 := __k_p2_6; (match r with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_rule_where_eff rest rw env emitted effs1)) | (EvalFlow.Ok (KVal.Bool false)) | (EvalFlow.PropNone ) => (pure (WhereOutcome.Rollback, effs1)) | (EvalFlow.Ok _) => (pure ((WhereOutcome.Refused "requires-non-bool"), effs1)) | (EvalFlow.PropErr _) => (pure ((WhereOutcome.Refused "result-try-in-rule"), effs1)) | (EvalFlow.SelfTail _) => (pure ((WhereOutcome.Refused "self-tail-outside-fn"), effs1)) | (EvalFlow.Refused c) => (pure ((WhereOutcome.Refused c), effs1)) | (EvalFlow.Incomplete c) => (pure ((WhereOutcome.Incomplete c), effs1))))))) | (KStmt.Let pat opt_ty val_e) => (do let __k_lv_8 ← (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_resolve_binding pat opt_ty val_e (KExpr.Block rest) env)); (__kayo_req_eval_expr_eff __k_arg_7 rw env effs)); (let __k_p1_11 := (__k_lv_8).1; let __k_p2_12 := (__k_lv_8).2; (let r := __k_p1_11; (let effs1 := __k_p2_12; (match r with | (EvalFlow.Ok v) => (do let __k_lv_9 ← (match opt_ty with | (Option.some ty) => (KayoBody.lift (__kayo_fn_coerce_val_type ty v)) | Option.none => (pure v)); (let cv := __k_lv_9; (do let __k_scrut_10 ← (KayoBody.lift (__kayo_fn_match_lexical pat cv env)); (match __k_scrut_10 with | (Option.some env2) => ((__kayo_req_eval_rule_where_eff rest rw env2 emitted effs1)) | Option.none => (pure (WhereOutcome.Rollback, effs1)))))) | (EvalFlow.PropNone ) => (pure (WhereOutcome.Rollback, effs1)) | (EvalFlow.PropErr _) => (pure ((WhereOutcome.Refused "result-try-in-rule"), effs1)) | (EvalFlow.SelfTail _) => (pure ((WhereOutcome.Refused "self-tail-outside-fn"), effs1)) | (EvalFlow.Refused c) => (pure ((WhereOutcome.Refused c), effs1)) | (EvalFlow.Incomplete c) => (pure ((WhereOutcome.Incomplete c), effs1))))))) | (KStmt.Emit e) => (do let __k_lv_13 ← ((__kayo_req_eval_expr_eff e rw env effs)); (let __k_p1_14 := (__k_lv_13).1; let __k_p2_15 := (__k_lv_13).2; (let r := __k_p1_14; (let effs1 := __k_p2_15; (match r with | (EvalFlow.Ok ev) => ((__kayo_req_eval_rule_where_eff rest rw env (KVal.SomeVal ev) effs1)) | (EvalFlow.PropNone ) => (pure (WhereOutcome.Rollback, effs1)) | (EvalFlow.PropErr _) => (pure ((WhereOutcome.Refused "result-try-in-rule"), effs1)) | (EvalFlow.SelfTail _) => (pure ((WhereOutcome.Refused "self-tail-outside-fn"), effs1)) | (EvalFlow.Refused c) => (pure ((WhereOutcome.Refused c), effs1)) | (EvalFlow.Incomplete c) => (pure ((WhereOutcome.Incomplete c), effs1))))))) | (KStmt.Discard e) | (KStmt.Expr e) => (do let __k_lv_16 ← ((__kayo_req_eval_expr_eff e rw env effs)); (let __k_p1_17 := (__k_lv_16).1; let __k_p2_18 := (__k_lv_16).2; (let r := __k_p1_17; (let effs1 := __k_p2_18; (match r with | (EvalFlow.Ok _) => ((__kayo_req_eval_rule_where_eff rest rw env emitted effs1)) | (EvalFlow.PropNone ) => (pure (WhereOutcome.Rollback, effs1)) | (EvalFlow.PropErr _) => (pure ((WhereOutcome.Refused "result-try-in-rule"), effs1)) | (EvalFlow.SelfTail _) => (pure ((WhereOutcome.Refused "self-tail-outside-fn"), effs1)) | (EvalFlow.Refused c) => (pure ((WhereOutcome.Refused c), effs1)) | (EvalFlow.Incomplete c) => (pure ((WhereOutcome.Incomplete c), effs1)))))))))))
def __kayo_body_eval_self_tail_call (callee : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (if (KayoMap.contains (w).fns callee) then (pure (EvalFlow.SelfTail args)) else ((__kayo_req_eval_call_named callee args w)))
def __kayo_body_eval_state_expr_eff (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (match se with | (KStateExpr.Unit sn) => (pure ((EvalFlow.Ok (KVal.Ctor (sm).state_owner sn ([] : List KVal))), effs)) | (KStateExpr.Tuple sn args_l) => (do let __k_lv_0 ← ((__kayo_req_eval_expr_list_eff args_l w env effs)); (let __k_p1_5 := (__k_lv_0).1; let __k_p2_6 := (__k_lv_0).2; (let rs := __k_p1_5; (let effs1 := __k_p2_6; (do let __k_t1_4 ← (match rs with | (Except.ok args) => (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_state_variant sn (sm).sts)); (match __k_scrut_1 with | (Option.some (KVariantDecl.Tuple _ ts)) | (Option.some (KVariantDecl.TermTuple _ ts)) => (do let __k_ca_3 ← (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_coerce_payload args (__kayo_fn_type_list_vec ts))); pure (KVal.Ctor (sm).state_owner sn __k_ca_2)); pure (EvalFlow.Ok __k_ca_3)) | _ => (pure (EvalFlow.Refused "invalid-state-payload")))) | (Except.error fl) => (pure fl)); pure (__k_t1_4, effs1)))))) | (KStateExpr.Struct sn fs) => (do let __k_lv_7 ← ((__kayo_req_eval_field_inits_eff fs w env (KayoMap.empty : KayoMap String KVal) effs)); (let __k_p1_13 := (__k_lv_7).1; let __k_p2_14 := (__k_lv_7).2; (let rs := __k_p1_13; (let effs1 := __k_p2_14; (do let __k_t1_12 ← (match rs with | (Except.ok fm) => (do let __k_scrut_8 ← (KayoLift.kLift (__kayo_fn_state_variant sn (sm).sts)); (match __k_scrut_8 with | (Option.some (KVariantDecl.Struct _ ds)) | (Option.some (KVariantDecl.TermStruct _ ds)) => (do let __k_ca_11 ← (do let __k_ca_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_field_decls_to_map ds (KayoMap.empty : KayoMap String KType))); KayoBody.lift (__kayo_fn_coerce_field_map fm __k_arg_9)); pure (KVal.CtorStruct (sm).state_owner sn __k_ca_10)); pure (EvalFlow.Ok __k_ca_11)) | _ => (pure (EvalFlow.Refused "invalid-state-payload")))) | (Except.error fl) => (pure fl)); pure (__k_t1_12, effs1)))))) | (KStateExpr.If (KCondExpr.Wrap c) t f) => (do let __k_lv_15 ← ((__kayo_req_eval_expr_eff c w env effs)); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let rc := __k_p1_16; (let effs1 := __k_p2_17; (match rc with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_state_expr_eff t sm w env effs1)) | (EvalFlow.Ok (KVal.Bool false)) => ((__kayo_req_eval_state_expr_eff f sm w env effs1)) | (EvalFlow.Ok _) => (pure ((EvalFlow.Refused "if-non-bool"), effs1)) | other => (pure (other, effs1))))))) | (KStateExpr.Match (KCondExpr.Wrap scr) arms) => (do let __k_lv_18 ← ((__kayo_req_eval_expr_eff scr w env effs)); (let __k_p1_19 := (__k_lv_18).1; let __k_p2_20 := (__k_lv_18).2; (let rs := __k_p1_19; (let effs1 := __k_p2_20; (match rs with | (EvalFlow.Ok sv) => ((__kayo_req_eval_state_match_arms_eff arms sv sm w env effs1)) | other => (pure (other, effs1))))))))
def __kayo_body_eval_state_match_arms_eff (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (EvalFlow × (KayoMap String KVal)) :=
  (match arms with | [] => (pure ((EvalFlow.Refused "non-exhaustive-match"), effs)) | ((KStateMatchArm.Arm p st) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_lexical p sv env)); (match __k_scrut_0 with | (Option.some env2) => ((__kayo_req_eval_state_expr_eff st sm w env2 effs)) | Option.none => ((__kayo_req_eval_state_match_arms_eff rest sv sm w env effs)))))
def __kayo_body_eval_submachine_method_call (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match sub_val with | (KVal.List steps) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure (EvalFlow.Refused "input-rule-not-enabled")) else (do let __k_lv_2 ← (do let __k_i_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_1 KVal.Unit)); (let last_s := __k_lv_2; (match last_s with | (KVal.Step mname _ _ _) => (let __k_scrut_3 := (KayoMap.get (w).machines mname); (match __k_scrut_3 with | (Option.some sm) => (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_find_sealed_rule (sm).rls rname)); (match __k_scrut_4 with | (Option.some r) => (let guarded := (r).guarded; (do let __k_lv_6 ← (if ((r).ret_ty != Option.none) then (pure ((r).ret_ty != (Option.some KType.Unit))) else pure false); (let has_ret := __k_lv_6; (do let __k_scrut_7 ← ((__kayo_req_try_fire_rule sm r args last_s w)); (match __k_scrut_7 with | (RuleFireResult.Fired ns rv) => (let next_sub := (KVal.List (steps ++ [ns])); (do let __k_lv_9 ← (if has_ret then (pure (KVal.Tuple next_sub rv)) else (pure next_sub)); (let base_v := __k_lv_9; (do let __k_ca_10 ← (if guarded then (pure (KVal.SomeVal base_v)) else (pure base_v)); pure (EvalFlow.Ok __k_ca_10))))) | (RuleFireResult.NotEnabled ) => (if guarded then (pure (EvalFlow.Ok KVal.NoneVal)) else (pure (EvalFlow.Refused "assertion-failed"))) | (RuleFireResult.Refused c) => (pure (EvalFlow.Refused c)) | (RuleFireResult.Incomplete c) => (pure (EvalFlow.Incomplete c))))))) | Option.none => (do let __k_if_11 ← (if (rname == "run") then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_11 then ((__kayo_req_machine_run_loop sm steps last_s ([] : List KHandleArm) w (KayoMap.empty : KayoMap String KVal) ((w).limits).machine_steps)) else (pure (EvalFlow.Refused "unknown-submachine-rule"))))) | Option.none => (pure (EvalFlow.Refused "unknown-machine")))) | _ => (pure (EvalFlow.Refused "invalid-trace-method"))))))) | _ => (pure (EvalFlow.Refused "invalid-trace-method")))
def __kayo_body_eval_trace_method_call (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (match rv with | (KVal.List steps) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure (EvalFlow.Refused "invalid-trace-method")) else (do let __k_lv_2 ← (do let __k_i_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_1 KVal.Unit)); (let last_s := __k_lv_2; (match last_s with | (KVal.Step mach_n _ _ _) => (let __k_scrut_3 := (KayoMap.get (w).machines mach_n); (match __k_scrut_3 with | (Option.some sm) => (do let __k_if_4 ← (if (mname == "resume") then (pure ((UInt64.ofNat (args).length) == (0 : UInt64))) else pure false); if __k_if_4 then ((__kayo_req_machine_run_loop sm steps last_s ([] : List KHandleArm) w (KayoMap.empty : KayoMap String KVal) ((w).limits).machine_steps)) else (do let __k_scrut_5 ← (KayoLift.kLift (__kayo_fn_find_sealed_rule (sm).rls mname)); (match __k_scrut_5 with | (Option.some r) => (do let __k_scrut_6 ← ((__kayo_req_try_fire_rule sm r args last_s w)); (match __k_scrut_6 with | (RuleFireResult.Fired ns _) => (pure (EvalFlow.Ok (KVal.List (steps ++ [ns])))) | (RuleFireResult.NotEnabled ) => (pure (EvalFlow.Refused "input-rule-not-enabled")) | (RuleFireResult.Refused c) => (pure (EvalFlow.Refused c)) | (RuleFireResult.Incomplete c) => (pure (EvalFlow.Incomplete c)))) | Option.none => (pure (EvalFlow.Refused "invalid-trace-method"))))) | Option.none => (pure (EvalFlow.Refused "unknown-machine")))) | _ => (pure (EvalFlow.Refused "invalid-trace-method"))))))) | _ => (pure (EvalFlow.Refused "invalid-trace-method")))
def __kayo_body_eval_where_guard (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except String (Option (KayoMap String KVal))) :=
  (match b with | (KBlock.Empty ) => (pure (Except.ok (Option.some env))) | (KBlock.Tail e) => (do let __k_scrut_0 ← ((__kayo_req_eval_expr e w env)); (match __k_scrut_0 with | (EvalFlow.Ok _) => (pure (Except.ok (Option.some env))) | (EvalFlow.Refused code) => (pure (Except.error code)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.ok Option.none)))) | (KBlock.ExprSeq e rest) => (do let __k_scrut_1 ← ((__kayo_req_eval_expr e w env)); (match __k_scrut_1 with | (EvalFlow.Ok _) => ((__kayo_req_eval_where_guard rest w env)) | (EvalFlow.Refused code) => (pure (Except.error code)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.ok Option.none)))) | (KBlock.StmtSeq s rest) => (match s with | (KStmt.Requires e) => (do let __k_scrut_2 ← ((__kayo_req_eval_expr e w env)); (match __k_scrut_2 with | (EvalFlow.Ok (KVal.Bool true)) => ((__kayo_req_eval_where_guard rest w env)) | (EvalFlow.Refused code) => (pure (Except.error code)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.ok Option.none)))) | (KStmt.Let pat opt_ty val_e) => (do let __k_scrut_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_resolve_binding pat opt_ty val_e (KExpr.Block rest) env)); (__kayo_req_eval_expr __k_arg_3 w env)); (match __k_scrut_4 with | (EvalFlow.Ok v) => (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_match_lexical pat v env)); (match __k_scrut_5 with | (Option.some env2) => ((__kayo_req_eval_where_guard rest w env2)) | Option.none => (pure (Except.ok Option.none)))) | (EvalFlow.Refused code) => (pure (Except.error code)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.ok Option.none)))) | (KStmt.Expr e) | (KStmt.Discard e) => (do let __k_scrut_6 ← ((__kayo_req_eval_expr e w env)); (match __k_scrut_6 with | (EvalFlow.Ok _) => ((__kayo_req_eval_where_guard rest w env)) | (EvalFlow.Refused code) => (pure (Except.error code)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.ok Option.none)))) | (KStmt.Emit _) => ((__kayo_req_eval_where_guard rest w env))))
def __kayo_body_invoke_effect_handler (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except EvalFlow (KVal × KVal)) :=
  (match h_val with | (KVal.List steps) => (let n := (UInt64.ofNat (steps).length); (if (n == (0 : UInt64)) then (pure (Except.error (EvalFlow.Refused "input-rule-not-enabled"))) else (do let __k_lv_2 ← (do let __k_i_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); pure (kayoListGetOr steps __k_i_1 KVal.Unit)); (let last_s := __k_lv_2; (match last_s with | (KVal.Step mname _ _ _) => (let __k_scrut_3 := (KayoMap.get (w).machines mname); (match __k_scrut_3 with | (Option.some sm) => (do let __k_scrut_4 ← (KayoLift.kLift (__kayo_fn_find_sealed_rule (sm).rls op)); (match __k_scrut_4 with | (Option.some r) => (do let __k_scrut_5 ← ((__kayo_req_try_fire_rule sm r args last_s w)); (match __k_scrut_5 with | (RuleFireResult.Fired ns rv) => (pure (Except.ok ((KVal.List (steps ++ [ns])), rv))) | (RuleFireResult.NotEnabled ) => (pure (Except.error EvalFlow.PropNone)) | (RuleFireResult.Refused c) => (pure (Except.error (EvalFlow.Refused c))) | (RuleFireResult.Incomplete c) => (pure (Except.error (EvalFlow.Incomplete c))))) | Option.none => (pure (Except.error (EvalFlow.Refused "effect-handler-mismatch"))))) | Option.none => (pure (Except.error (EvalFlow.Refused "unknown-machine"))))) | _ => (pure (Except.error (EvalFlow.Refused "effect-handler-mismatch")))))))) | _ => (pure (Except.error (EvalFlow.Refused "effect-handler-mismatch"))))
def __kayo_body_machine_run_loop (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_1 ← (do let __k_scrut_0 ← ((__kayo_req_try_auto_rules sm (sm).rls cur_step w)); (match __k_scrut_0 with | (RuleFireResult.NotEnabled ) => ((__kayo_req_try_run_handle_arms sm handle_arms cur_step w env)) | other => (pure other))); (let fired := __k_lv_1; (match fired with | (RuleFireResult.Fired next_step _) => (if (decide (budget <= (0 : Int))) then (pure (EvalFlow.Incomplete (__kayo_fn_machine_fuel_reason (w).limits))) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub budget (1 : Int))); (__kayo_req_machine_run_loop sm (steps ++ [next_step]) next_step handle_arms w env __k_arg_2))) | (RuleFireResult.Refused c) => (pure (EvalFlow.Refused c)) | (RuleFireResult.Incomplete c) => (pure (EvalFlow.Incomplete c)) | (RuleFireResult.NotEnabled ) => (pure (EvalFlow.Ok (KVal.List steps))))))
def __kayo_body_obj_apply_guarded_rule (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (List (KVal × UInt64)) :=
  (do let __k_lv_1 ← (if ((UInt64.ofNat ((r).guard).length) == (0 : UInt64)) then (pure true) else (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_bind_rule_popped (r).binds popped param_env)); (__kayo_req_eval_grammar_guard_stmts (r).guard w __k_arg_0))); (let ok := __k_lv_1; (if ok then (let __k_scrut_2 := (__kayo_fn_apply_cfg_action (r).action popped); (match __k_scrut_2 with | (Option.some v) => (pure [(v, end_pos)]) | Option.none => (pure ([] : List (KVal × UInt64))))) else (pure ([] : List (KVal × UInt64))))))
def __kayo_body_obj_extend_left_rec (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))) :=
  (do let __k_lv_11 ← (do let __k_fl_0 ← (pure lr_rules); let __k_fi_1 ← (pure (([] : List (KVal × UInt64)), st)); __k_fl_0.foldlM (fun acc r => (let tail_syms := (kayoListDrop (r).rhs (1 : UInt64)); (do let __k_lv_3 ← (KayoLift.kLift (__kayo_fn_bind_sym_at (r).binds (0 : UInt64) cur_val param_env)); (let env1 := __k_lv_3; (do let __k_lv_4 ← ((__kayo_req_obj_parse_guarded_seq g cur_params tail_syms (r).binds (1 : UInt64) env1 toks cur_pos w active cur_depth (acc).snd)); (let __k_p1_9 := (__k_lv_4).1; let __k_p2_10 := (__k_lv_4).2; (let parsed := __k_p1_9; (let st2 := __k_p2_10; (do let __k_lv_8 ← (do let __k_fl_5 ← (pure parsed); let __k_fi_6 ← (pure (acc).fst); __k_fl_5.foldlM (fun a2 m => (if (decide ((m).snd > cur_pos)) then (do let __k_b_7 ← ((__kayo_req_obj_apply_guarded_rule r ([cur_val] ++ (m).fst) (m).snd param_env w)); pure (a2 ++ __k_b_7)) else (pure a2))) __k_fi_6); (let applied := __k_lv_8; (pure (applied, st2)))))))))))) __k_fi_1); (let __k_p1_32 := (__k_lv_11).1; let __k_p2_33 := (__k_lv_11).2; (let raw_nexts := __k_p1_32; (let st1 := __k_p2_33; (do let __k_lv_12 ← (KayoLift.kLift (__kayo_fn_dedup_parse_results raw_nexts (KayoSet.empty : KayoSet UInt64) ([] : List (KVal × UInt64)))); (let nexts := __k_lv_12; (do let __k_lv_22 ← (match nexts with | [] => (pure (out, (emitted_pos, (visited_pos, st1)))) | [n] => (if (KayoSet.contains visited_pos (n).snd) then (pure (out, (emitted_pos, (visited_pos, st1)))) else ((__kayo_req_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules (n).fst (n).snd toks w active out emitted_pos (KayoSet.insert visited_pos (n).snd) cur_depth st1))) | _ => (do let __k_fl_13 ← (pure nexts); let __k_fi_14 ← (pure (out, (emitted_pos, (visited_pos, st1)))); __k_fl_13.foldlM (fun acc n => (do let __k_lv_15 ← (pure acc); (let __k_p1_16 := (__k_lv_15).1; let __k_p2_17 := (__k_lv_15).2; (let prev_out := __k_p1_16; (let __k_p1_18 := (__k_p2_17).1; let __k_p2_19 := (__k_p2_17).2; (let prev_emit := __k_p1_18; (let __k_p1_20 := (__k_p2_19).1; let __k_p2_21 := (__k_p2_19).2; (let prev_vis := __k_p1_20; (let prev_st := __k_p2_21; (if (KayoSet.contains prev_vis (n).snd) then (pure (prev_out, (prev_emit, (prev_vis, prev_st)))) else ((__kayo_req_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules (n).fst (n).snd toks w active prev_out prev_emit (KayoSet.insert prev_vis (n).snd) cur_depth prev_st)))))))))))) __k_fi_14)); (let __k_p1_26 := (__k_lv_22).1; let __k_p2_27 := (__k_lv_22).2; (let out2 := __k_p1_26; (let __k_p1_28 := (__k_p2_27).1; let __k_p2_29 := (__k_p2_27).2; (let emit2 := __k_p1_28; (let __k_p1_30 := (__k_p2_29).1; let __k_p2_31 := (__k_p2_29).2; (let vis2 := __k_p1_30; (let st2 := __k_p2_31; (do let __k_lv_23 ← (if (KayoSet.contains emit2 cur_pos) then (pure (out2, emit2)) else (pure ((out2 ++ [(cur_val, cur_pos)]), (KayoSet.insert emit2 cur_pos)))); (let __k_p1_24 := (__k_lv_23).1; let __k_p2_25 := (__k_lv_23).2; (let out3 := __k_p1_24; (let emit3 := __k_p2_25; (pure (out3, (emit3, (vis2, st2))))))))))))))))))))))
def __kayo_body_obj_parse_guarded_nt (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((List (KVal × UInt64)) × GuardMemo) :=
  (let is_helper := (KayoSet.contains (g).helper_nts nt); (do let __k_if_1 ← (if (!is_helper) then (pure (decide (cur_depth > (256 : UInt64)))) else pure false); if __k_if_1 then (pure (([] : List (KVal × UInt64)), ({ st with hit_depth := true, ever_hit_depth := true } : GuardMemo))) else (let key := (nt, (param_vals, pos)); (do let __k_lv_6 ← (let __k_scrut_3 := (KayoMap.get (st).memo key); (match __k_scrut_3 with | (Option.some (cached, sub_depth)) => (do let __k_if_5 ← (if is_helper then pure true else (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kAdd cur_depth sub_depth)); pure (decide (__k_cmp_4 <= (256 : UInt64))))); if __k_if_5 then (pure (Option.some (cached, sub_depth))) else (pure Option.none)) | Option.none => (pure Option.none))); (let cached_exact := __k_lv_6; (match cached_exact with | (Option.some (cached, sub_depth)) => (do let __k_lv_9 ← (do let __k_if_8 ← (do let __k_cmp_7 ← (KayoLift.kLift (KayoInt.kAdd cur_depth sub_depth)); pure (decide (__k_cmp_7 > (st).max_depth))); if __k_if_8 then (KayoLift.kLift (KayoInt.kAdd cur_depth sub_depth)) else (pure (st).max_depth)); (let md := __k_lv_9; (pure (cached, ({ st with max_depth := md } : GuardMemo))))) | Option.none => (let dkey := (nt, (param_vals, (pos, cur_depth))); (let __k_scrut_11 := (KayoMap.get (st).depth_memo dkey); (match __k_scrut_11 with | (Option.some (cached, max_d)) => (do let __k_lv_12 ← (if (decide (max_d > (st).max_depth)) then (pure max_d) else (pure (st).max_depth)); (let md := __k_lv_12; (pure (cached, ({ st with hit_depth := true, ever_hit_depth := true, max_depth := md } : GuardMemo))))) | Option.none => (if (KayoSet.contains active key) then (pure (([] : List (KVal × UInt64)), ({ st with hit_cycle := true } : GuardMemo))) else (let outer_cycle := (st).hit_cycle; (let outer_depth := (st).hit_depth; (let outer_max := (st).max_depth; (let st0 := ({ memo := (st).memo, depth_memo := (st).depth_memo, hit_cycle := false, hit_depth := false, ever_hit_depth := (st).ever_hit_depth, max_depth := cur_depth } : GuardMemo); (do let __k_lv_17 ← (if is_helper then (pure cur_depth) else (KayoLift.kLift (KayoInt.kAdd cur_depth (1 : UInt64)))); (let next_depth := __k_lv_17; (let active2 := (KayoSet.insert active key); (do let __k_lv_19 ← (KayoBody.lift (__kayo_fn_bind_fn_params (KayoMap.getOr (g).nt_params nt ([] : List KParam)) param_vals (KayoMap.empty : KayoMap String KVal))); (let param_env := __k_lv_19; (let base_rules := (KayoMap.getOr (g).base_rules_by_nt nt ([] : List CfgRule)); (let lr_rules := (KayoMap.getOr (g).lr_rules_by_nt nt ([] : List CfgRule)); (do let __k_lv_31 ← (do let __k_fl_22 ← (pure base_rules); let __k_fi_23 ← (pure (([] : List (KVal × UInt64)), st0)); __k_fl_22.foldlM (fun acc r => (do let __k_lv_24 ← ((__kayo_req_obj_parse_guarded_seq g param_vals (r).rhs (r).binds (0 : UInt64) param_env toks pos w active2 next_depth (acc).snd)); (let __k_p1_29 := (__k_lv_24).1; let __k_p2_30 := (__k_lv_24).2; (let parsed := __k_p1_29; (let st2 := __k_p2_30; (do let __k_lv_28 ← (do let __k_fl_25 ← (pure parsed); let __k_fi_26 ← (pure (acc).fst); __k_fl_25.foldlM (fun a2 m => (do let __k_b_27 ← ((__kayo_req_obj_apply_guarded_rule r (m).fst (m).snd param_env w)); pure (a2 ++ __k_b_27))) __k_fi_26); (let applied := __k_lv_28; (pure (applied, st2))))))))) __k_fi_23); (let __k_p1_64 := (__k_lv_31).1; let __k_p2_65 := (__k_lv_31).2; (let raw_base := __k_p1_64; (let st1 := __k_p2_65; (do let __k_lv_32 ← (KayoLift.kLift (__kayo_fn_dedup_parse_results raw_base (KayoSet.empty : KayoSet UInt64) ([] : List (KVal × UInt64)))); (let base_res := __k_lv_32; (do let __k_lv_49 ← (if ((UInt64.ofNat (lr_rules).length) == (0 : UInt64)) then (pure (base_res, st1)) else (do let __k_lv_42 ← (do let __k_fl_33 ← (pure base_res); let __k_fi_34 ← (pure (([] : List (KVal × UInt64)), ((KayoSet.empty : KayoSet UInt64), ((KayoSet.empty : KayoSet UInt64), st1)))); __k_fl_33.foldlM (fun acc b => (do let __k_lv_35 ← (pure acc); (let __k_p1_36 := (__k_lv_35).1; let __k_p2_37 := (__k_lv_35).2; (let prev_out := __k_p1_36; (let __k_p1_38 := (__k_p2_37).1; let __k_p2_39 := (__k_p2_37).2; (let prev_emit := __k_p1_38; (let __k_p1_40 := (__k_p2_39).1; let __k_p2_41 := (__k_p2_39).2; (let prev_vis := __k_p1_40; (let prev_st := __k_p2_41; (if (KayoSet.contains prev_vis (b).snd) then (pure (prev_out, (prev_emit, (prev_vis, prev_st)))) else ((__kayo_req_obj_extend_left_rec g nt is_helper param_vals param_env lr_rules (b).fst (b).snd toks w active2 prev_out prev_emit (KayoSet.insert prev_vis (b).snd) next_depth prev_st)))))))))))) __k_fi_34); (let __k_p1_43 := (__k_lv_42).1; let __k_p2_44 := (__k_lv_42).2; (let all_ext := __k_p1_43; (let __k_p1_45 := (__k_p2_44).1; let __k_p2_46 := (__k_p2_44).2; (let __k_p1_47 := (__k_p2_46).1; let __k_p2_48 := (__k_p2_46).2; (let st2 := __k_p2_48; (pure (all_ext, st2))))))))); (let __k_p1_62 := (__k_lv_49).1; let __k_p2_63 := (__k_lv_49).2; (let res := __k_p1_62; (let st_end := __k_p2_63; (let had_cycle := (st_end).hit_cycle; (let had_depth := (st_end).hit_depth; (let local_max := (st_end).max_depth; (do let __k_lv_53 ← (if (decide (local_max > cur_depth)) then (KayoLift.kLift (KayoInt.kSub local_max cur_depth)) else (pure (0 : UInt64))); (let sub_depth := __k_lv_53; (do let __k_lv_54 ← (if (decide (local_max > outer_max)) then (pure local_max) else (pure outer_max)); (let final_max := __k_lv_54; (do let __k_lv_56 ← (do let __k_if_55 ← (if (!had_cycle) then (pure (!had_depth)) else pure false); if __k_if_55 then (pure (KayoMap.insert (st_end).memo key (res, sub_depth))) else (pure (st_end).memo)); (let final_memo := __k_lv_56; (do let __k_lv_58 ← (do let __k_if_57 ← (if (!had_cycle) then (pure had_depth) else pure false); if __k_if_57 then (pure (KayoMap.insert (st_end).depth_memo dkey (res, local_max))) else (pure (st_end).depth_memo)); (let final_dmemo := __k_lv_58; (do let __k_t2_61 ← (do let __k_sf_59 ← (if outer_cycle then pure true else (pure had_cycle)); let __k_sf_60 ← (if outer_depth then pure true else (pure had_depth)); pure ({ memo := final_memo, depth_memo := final_dmemo, hit_cycle := __k_sf_59, hit_depth := __k_sf_60, ever_hit_depth := (st_end).ever_hit_depth, max_depth := final_max } : GuardMemo)); pure (res, __k_t2_61))))))))))))))))))))))))))))))))))))))))))))
def __kayo_body_obj_parse_guarded_seq (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty ((List ((List KVal) × UInt64)) × GuardMemo) :=
  (match syms with | [] => (pure ([(([] : List KVal), pos)], st)) | (sym :: rest) => (match sym with | (CfgSym.Lit lit) => (let __k_scrut_0 := (kayoListGet toks pos); (match __k_scrut_0 with | (Option.some t) => (if (t == lit) then (let v := (KVal.Str lit); (do let __k_lv_2 ← (KayoLift.kLift (__kayo_fn_bind_sym_at binds sym_idx v env)); (let env2 := __k_lv_2; (do let __k_lv_5 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd sym_idx (1 : UInt64))); let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_obj_parse_guarded_seq g cur_params rest binds __k_arg_3 env2 toks __k_arg_4 w active cur_depth st)); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let tails := __k_p1_10; (let st2 := __k_p2_11; (do let __k_t1_9 ← (do let __k_fl_6 ← (pure tails); let __k_fi_7 ← (pure ([] : List ((List KVal) × UInt64))); __k_fl_6.foldlM (fun __fold_acc_0 __fold_el_1 => (let pair := __fold_el_1; (pure (__fold_acc_0 ++ [(([v] ++ (pair).fst), (pair).snd)])))) __k_fi_7); pure (__k_t1_9, st2))))))))) else (pure (([] : List ((List KVal) × UInt64)), st))) | Option.none => (pure (([] : List ((List KVal) × UInt64)), st)))) | (CfgSym.Tok tname) => (let __k_scrut_12 := (kayoListGet toks pos); (match __k_scrut_12 with | (Option.some t) => (do let __k_scrut_13 ← (KayoBody.lift (__kayo_fn_match_obj_tok_by_name g tname t)); (match __k_scrut_13 with | (Option.some v) => (do let __k_lv_14 ← (KayoLift.kLift (__kayo_fn_bind_sym_at binds sym_idx v env)); (let env2 := __k_lv_14; (do let __k_lv_17 ← (do let __k_arg_15 ← (KayoLift.kLift (KayoInt.kAdd sym_idx (1 : UInt64))); let __k_arg_16 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_obj_parse_guarded_seq g cur_params rest binds __k_arg_15 env2 toks __k_arg_16 w active cur_depth st)); (let __k_p1_22 := (__k_lv_17).1; let __k_p2_23 := (__k_lv_17).2; (let tails := __k_p1_22; (let st2 := __k_p2_23; (do let __k_t1_21 ← (do let __k_fl_18 ← (pure tails); let __k_fi_19 ← (pure ([] : List ((List KVal) × UInt64))); __k_fl_18.foldlM (fun __fold_acc_2 __fold_el_3 => (let pair := __fold_el_3; (pure (__fold_acc_2 ++ [(([v] ++ (pair).fst), (pair).snd)])))) __k_fi_19); pure (__k_t1_21, st2)))))))) | Option.none => (pure (([] : List ((List KVal) × UInt64)), st)))) | Option.none => (pure (([] : List ((List KVal) × UInt64)), st)))) | (CfgSym.Nt sub_nt) => (do let __k_lv_24 ← ((__kayo_req_obj_parse_guarded_nt g sub_nt ([] : List KVal) toks pos w active cur_depth st)); (let __k_p1_37 := (__k_lv_24).1; let __k_p2_38 := (__k_lv_24).2; (let heads := __k_p1_37; (let st1 := __k_p2_38; (do let __k_fl_25 ← (pure heads); let __k_fi_26 ← (pure (([] : List ((List KVal) × UInt64)), st1)); __k_fl_25.foldlM (fun acc h => (do let __k_lv_27 ← (KayoLift.kLift (__kayo_fn_bind_sym_at binds sym_idx (h).fst env)); (let env2 := __k_lv_27; (do let __k_lv_29 ← (do let __k_arg_28 ← (KayoLift.kLift (KayoInt.kAdd sym_idx (1 : UInt64))); (__kayo_req_obj_parse_guarded_seq g cur_params rest binds __k_arg_28 env2 toks (h).snd w active cur_depth (acc).snd)); (let __k_p1_35 := (__k_lv_29).1; let __k_p2_36 := (__k_lv_29).2; (let tails := __k_p1_35; (let st2 := __k_p2_36; (do let __k_t1_34 ← (do let __k_b_33 ← (do let __k_fl_30 ← (pure tails); let __k_fi_31 ← (pure ([] : List ((List KVal) × UInt64))); __k_fl_30.foldlM (fun __fold_acc_4 __fold_el_5 => (let pair := __fold_el_5; (pure (__fold_acc_4 ++ [(([(h).fst] ++ (pair).fst), (pair).snd)])))) __k_fi_31); pure ((acc).fst ++ __k_b_33)); pure (__k_t1_34, st2))))))))) __k_fi_26))))) | (CfgSym.SelfNt sub_nt) => (do let __k_lv_39 ← ((__kayo_req_obj_parse_guarded_nt g sub_nt cur_params toks pos w active cur_depth st)); (let __k_p1_52 := (__k_lv_39).1; let __k_p2_53 := (__k_lv_39).2; (let heads := __k_p1_52; (let st1 := __k_p2_53; (do let __k_fl_40 ← (pure heads); let __k_fi_41 ← (pure (([] : List ((List KVal) × UInt64)), st1)); __k_fl_40.foldlM (fun acc h => (do let __k_lv_42 ← (KayoLift.kLift (__kayo_fn_bind_sym_at binds sym_idx (h).fst env)); (let env2 := __k_lv_42; (do let __k_lv_44 ← (do let __k_arg_43 ← (KayoLift.kLift (KayoInt.kAdd sym_idx (1 : UInt64))); (__kayo_req_obj_parse_guarded_seq g cur_params rest binds __k_arg_43 env2 toks (h).snd w active cur_depth (acc).snd)); (let __k_p1_50 := (__k_lv_44).1; let __k_p2_51 := (__k_lv_44).2; (let tails := __k_p1_50; (let st2 := __k_p2_51; (do let __k_t1_49 ← (do let __k_b_48 ← (do let __k_fl_45 ← (pure tails); let __k_fi_46 ← (pure ([] : List ((List KVal) × UInt64))); __k_fl_45.foldlM (fun __fold_acc_6 __fold_el_7 => (let pair := __fold_el_7; (pure (__fold_acc_6 ++ [(([(h).fst] ++ (pair).fst), (pair).snd)])))) __k_fi_46); pure ((acc).fst ++ __k_b_48)); pure (__k_t1_49, st2))))))))) __k_fi_41))))) | (CfgSym.NtCall sub_nt arg_exprs) => (do let __k_scrut_54 ← ((__kayo_req_eval_expr_list arg_exprs w env)); (match __k_scrut_54 with | (Except.ok arg_vals) => (do let __k_lv_55 ← ((__kayo_req_obj_parse_guarded_nt g sub_nt arg_vals toks pos w active cur_depth st)); (let __k_p1_68 := (__k_lv_55).1; let __k_p2_69 := (__k_lv_55).2; (let heads := __k_p1_68; (let st1 := __k_p2_69; (do let __k_fl_56 ← (pure heads); let __k_fi_57 ← (pure (([] : List ((List KVal) × UInt64)), st1)); __k_fl_56.foldlM (fun acc h => (do let __k_lv_58 ← (KayoLift.kLift (__kayo_fn_bind_sym_at binds sym_idx (h).fst env)); (let env2 := __k_lv_58; (do let __k_lv_60 ← (do let __k_arg_59 ← (KayoLift.kLift (KayoInt.kAdd sym_idx (1 : UInt64))); (__kayo_req_obj_parse_guarded_seq g cur_params rest binds __k_arg_59 env2 toks (h).snd w active cur_depth (acc).snd)); (let __k_p1_66 := (__k_lv_60).1; let __k_p2_67 := (__k_lv_60).2; (let tails := __k_p1_66; (let st2 := __k_p2_67; (do let __k_t1_65 ← (do let __k_b_64 ← (do let __k_fl_61 ← (pure tails); let __k_fi_62 ← (pure ([] : List ((List KVal) × UInt64))); __k_fl_61.foldlM (fun __fold_acc_8 __fold_el_9 => (let pair := __fold_el_9; (pure (__fold_acc_8 ++ [(([(h).fst] ++ (pair).fst), (pair).snd)])))) __k_fi_62); pure ((acc).fst ++ __k_b_64)); pure (__k_t1_65, st2))))))))) __k_fi_57))))) | (Except.error _) => (pure (([] : List ((List KVal) × UInt64)), st))))))
def __kayo_body_obj_parse_str_world (g : ObjGrammar) (src : String) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except String (Option KVal)) :=
  (if (__kayo_fn_obj_grammar_has_guards g) then (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_obj_lex_str_for_parse g src)); (match __k_scrut_0 with | (Option.some toks) => ((__kayo_req_obj_parse_tokens_world g toks w)) | Option.none => (pure (Except.ok Option.none)))) else (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_obj_parse_str g src)); pure (Except.ok __k_arg_1)))
def __kayo_body_obj_parse_tokens_world (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except String (Option KVal)) :=
  (if (__kayo_fn_obj_grammar_has_guards g) then (do let __k_lv_0 ← ((__kayo_req_obj_parse_guarded_nt g (g).start_nt ([] : List KVal) toks (0 : UInt64) w (KayoSet.empty : KayoSet (String × ((List KVal) × UInt64))) (0 : UInt64) (__kayo_fn_empty_guard_memo ))); (let __k_p1_2 := (__k_lv_0).1; let __k_p2_3 := (__k_lv_0).2; (let cands := __k_p1_2; (let st_end := __k_p2_3; (do let __k_scrut_1 ← (KayoLift.kLift (__kayo_fn_first_full_parse cands (UInt64.ofNat (toks).length))); (match __k_scrut_1 with | (Option.some v) => (pure (Except.ok (Option.some v))) | Option.none => (if (st_end).ever_hit_depth then (pure (Except.error "ddg-depth-limit:256")) else (pure (Except.ok Option.none))))))))) else (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_obj_parse_tokens g toks)); pure (Except.ok __k_arg_4)))
def __kayo_body_run_fn_body (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty EvalFlow :=
  (do let __k_lv_1 ← (let __k_scrut_0 := (w).const_steps; (match __k_scrut_0 with | (Option.some n) => (pure (decide (n < (0 : Int)))) | Option.none => (pure false))); (let exhausted := __k_lv_1; (if exhausted then (pure (EvalFlow.Incomplete "const-steps")) else (do let __k_scrut_3 ← (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_resolve_return (sf).body (sf).ret_ty)); (__kayo_req_eval_block __k_arg_2 w fenv)); (match __k_scrut_3 with | (EvalFlow.Ok v) => (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_coerce_val_type (sf).ret_ty v)); pure (EvalFlow.Ok __k_ca_4)) | (EvalFlow.PropNone ) => (pure (EvalFlow.Ok KVal.NoneVal)) | (EvalFlow.PropErr e) => (pure (EvalFlow.Ok (KVal.ErrVal e))) | (EvalFlow.SelfTail next_args) => (pure (EvalFlow.SelfTail next_args)) | (EvalFlow.Refused c) => (pure (EvalFlow.Refused c)) | (EvalFlow.Incomplete c) => (pure (EvalFlow.Incomplete c)))))))
def __kayo_body_try_auto_rules (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty RuleFireResult :=
  (match rls with | [] => (pure RuleFireResult.NotEnabled) | (r :: rest) => (if (r).has_params then ((__kayo_req_try_auto_rules sm rest cur_step w)) else (do let __k_scrut_0 ← ((__kayo_req_try_fire_rule sm r ([] : List KVal) cur_step w)); (match __k_scrut_0 with | (RuleFireResult.NotEnabled ) => ((__kayo_req_try_auto_rules sm rest cur_step w)) | other => (pure other)))))
def __kayo_body_try_fire_rule (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty RuleFireResult :=
  (do let __k_lv_0 ← ((__kayo_req_try_fire_rule_eff sm r args cur_step w (KayoMap.empty : KayoMap String KVal))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let res := __k_p1_1; (pure res))))
def __kayo_body_try_fire_rule_eff (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (RuleFireResult × (KayoMap String KVal)) :=
  (match cur_step with | (KVal.Step _ tps cur_st _) => (let w := ({ w with generic_args := (__kayo_fn_step_generic_args tps) } : EvalWorld); (do let __k_lv_1 ← (KayoLift.kLift (__kayo_fn_bind_readonly_tapes (tps).entries (sm).ro_tps (__kayo_fn_const_param_values (w).generic_args))); (let ro_env := __k_lv_1; (do let __k_lv_2 ← (KayoBody.lift (__kayo_fn_bind_fn_params (r).params args ro_env)); (let env0 := __k_lv_2; (do let __k_lv_4 ← (let __k_scrut_3 := (r).trans; (match __k_scrut_3 with | Option.none => (pure (Option.some (KayoMap.empty : KayoMap String KVal))) | (Option.some (from_p, _)) => (KayoBody.lift (__kayo_fn_match_state_pat from_p (sm).state_owner cur_st (KayoMap.empty : KayoMap String KVal))))); (let from_opt := __k_lv_4; (match from_opt with | Option.none => (pure (RuleFireResult.NotEnabled, effs)) | (Option.some from_binds) => (do let __k_lv_5 ← (KayoLift.kLift (__kayo_fn_merge_str_maps env0 from_binds)); (let env1 := __k_lv_5; (do let __k_scrut_6 ← (KayoBody.lift (__kayo_fn_match_rule_diffs (r).diffs tps from_binds env1)); (match __k_scrut_6 with | Option.none => (pure (RuleFireResult.NotEnabled, effs)) | (Option.some env2) => (do let __k_lv_7 ← (if (w).in_rule_mode then (pure w) else (pure ({ w with in_rule_mode := true } : EvalWorld))); (let rw := __k_lv_7; (do let __k_lv_9 ← (let __k_scrut_8 := (r).wh; (match __k_scrut_8 with | Option.none => (pure ((WhereOutcome.Matched env2 KVal.NoneVal Option.none), effs)) | (Option.some wb) => ((__kayo_req_eval_rule_where_eff wb rw env2 KVal.NoneVal effs)))); (let __k_p1_22 := (__k_lv_9).1; let __k_p2_23 := (__k_lv_9).2; (let wh_res := __k_p1_22; (let effs1 := __k_p2_23; (match wh_res with | (WhereOutcome.Rollback ) => (pure (RuleFireResult.NotEnabled, effs1)) | (WhereOutcome.Refused c) => (pure ((RuleFireResult.Refused c), effs1)) | (WhereOutcome.Incomplete c) => (pure ((RuleFireResult.Incomplete c), effs1)) | (WhereOutcome.Matched env3 ev ret_expr_opt) => (do let __k_lv_11 ← (let __k_scrut_10 := (r).trans; (match __k_scrut_10 with | Option.none => (pure ((EvalFlow.Ok cur_st), effs1)) | (Option.some (_, to_e)) => ((__kayo_req_eval_state_expr_eff to_e sm rw env3 effs1)))); (let __k_p1_20 := (__k_lv_11).1; let __k_p2_21 := (__k_lv_11).2; (let next_st_fl := __k_p1_20; (let effs2 := __k_p2_21; (match next_st_fl with | (EvalFlow.Ok next_st) => (do let __k_lv_12 ← ((__kayo_req_apply_rule_writes_eff (r).diffs (sm).tps tps rw env3 effs2)); (let __k_p1_18 := (__k_lv_12).1; let __k_p2_19 := (__k_lv_12).2; (let wr := __k_p1_18; (let effs3 := __k_p2_19; (match wr with | (Except.error (EvalFlow.Refused c)) => (pure ((RuleFireResult.Refused c), effs3)) | (Except.error (EvalFlow.Incomplete c)) => (pure ((RuleFireResult.Incomplete c), effs3)) | (Except.error (EvalFlow.PropNone )) => (pure (RuleFireResult.NotEnabled, effs3)) | (Except.error (EvalFlow.PropErr _)) => (pure ((RuleFireResult.Refused "result-try-in-rule"), effs3)) | (Except.error (EvalFlow.SelfTail _)) => (pure ((RuleFireResult.Refused "self-tail-outside-fn"), effs3)) | (Except.error (EvalFlow.Ok _)) => (pure (RuleFireResult.NotEnabled, effs3)) | (Except.ok new_tps) => (do let __k_lv_13 ← (match ret_expr_opt with | Option.none => (pure ((EvalFlow.Ok KVal.Unit), effs3)) | (Option.some re) => ((__kayo_req_eval_expr_eff re rw env3 effs3))); (let __k_p1_16 := (__k_lv_13).1; let __k_p2_17 := (__k_lv_13).2; (let ret_fl := __k_p1_16; (let effs4 := __k_p2_17; (match ret_fl with | (EvalFlow.Ok ret_raw) => (do let __k_lv_15 ← (let __k_scrut_14 := (r).ret_ty; (match __k_scrut_14 with | (Option.some rt) => (KayoBody.lift (__kayo_fn_coerce_val_type rt ret_raw)) | Option.none => (pure ret_raw))); (let ret_v := __k_lv_15; (pure ((RuleFireResult.Fired (KVal.Step (sm).name new_tps next_st ev) ret_v), effs4)))) | (EvalFlow.PropNone ) => (pure (RuleFireResult.NotEnabled, effs4)) | (EvalFlow.PropErr _) => (pure ((RuleFireResult.Refused "result-try-in-rule"), effs4)) | (EvalFlow.SelfTail _) => (pure ((RuleFireResult.Refused "self-tail-outside-fn"), effs4)) | (EvalFlow.Refused c) => (pure ((RuleFireResult.Refused c), effs4)) | (EvalFlow.Incomplete c) => (pure ((RuleFireResult.Incomplete c), effs4)))))))))))) | (EvalFlow.Refused c) => (pure ((RuleFireResult.Refused c), effs2)) | (EvalFlow.Incomplete c) => (pure ((RuleFireResult.Incomplete c), effs2)) | _ => (pure (RuleFireResult.NotEnabled, effs2)))))))))))))))))))))))))) | _ => (pure (RuleFireResult.NotEnabled, effs)))
def __kayo_body_try_run_handle_arms (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty RuleFireResult :=
  (match cur_step with | (KVal.Step _ _ cur_st _) => (match arms with | [] => (pure RuleFireResult.NotEnabled) | ((KHandleArm.Arm sp rhs) :: rest) => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_match_state_pat sp (sm).state_owner cur_st env)); (match __k_scrut_0 with | (Option.some henv) => (match rhs with | (KExpr.Call rname args_l) => (do let __k_scrut_1 ← ((__kayo_req_eval_expr_list args_l w henv)); (match __k_scrut_1 with | (Except.ok args) => (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_fn_find_sealed_rule (sm).rls rname)); (match __k_scrut_2 with | (Option.some r) => (do let __k_scrut_3 ← ((__kayo_req_try_fire_rule sm r args cur_step w)); (match __k_scrut_3 with | (RuleFireResult.NotEnabled ) => (pure (RuleFireResult.Refused "input-rule-not-enabled")) | result => (pure result))) | Option.none => (pure (RuleFireResult.Refused "input-rule-not-enabled")))) | (Except.error (EvalFlow.Refused c)) => (pure (RuleFireResult.Refused c)) | (Except.error (EvalFlow.Incomplete c)) => (pure (RuleFireResult.Incomplete c)) | (Except.error _) => (pure RuleFireResult.NotEnabled))) | _ => (pure RuleFireResult.NotEnabled)) | Option.none => ((__kayo_req_try_run_handle_arms sm rest cur_step w env))))) | _ => (pure RuleFireResult.NotEnabled))
def __kayo_body_try_temporal_pairs (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) : KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty (Except String (Option (KayoMap String KVal))) :=
  (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (decide (__k_cmp_0 >= n))); if __k_if_1 then (pure (Except.ok Option.none)) else (if (decide (j >= n)) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); (__kayo_req_try_temporal_pairs steps __k_arg_2 __k_arg_3 n s1n midn s2n wh w env)) else (let s1 := (kayoListGetOr steps i KVal.Unit); (let s2 := (kayoListGetOr steps j KVal.Unit); (do let __k_lv_10 ← (do let __k_l_7 ← (do let __k_n_6 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (kayoListDrop steps __k_n_6)); let __k_n_9 ← (do let __k_a_8 ← (KayoLift.kLift (KayoInt.kSub j i)); KayoLift.kLift (KayoInt.kSub __k_a_8 (1 : UInt64))); pure (kayoListTake __k_l_7 __k_n_9)); (let mid := __k_lv_10; (let env1 := (KayoMap.insert (KayoMap.insert (KayoMap.insert env s1n s1) midn (KVal.List mid)) s2n s2); (do let __k_lv_12 ← (match wh with | Option.none => (pure (Except.ok (Option.some env1))) | (Option.some wb) => ((__kayo_req_eval_where_guard wb w env1))); (let ok_opt := __k_lv_12; (match ok_opt with | (Except.ok Option.none) => (do let __k_arg_13 ← (KayoLift.kLift (KayoInt.kAdd j (1 : UInt64))); (__kayo_req_try_temporal_pairs steps i __k_arg_13 n s1n midn s2n wh w env)) | _ => (pure ok_opt)))))))))))
def kayo_apply_rule_writes_eff_body : kayo_apply_rule_writes_effIn → KayoBody kayo_apply_rule_writes_effIn kayo_apply_rule_writes_effOut Empty kayo_apply_rule_writes_effOut
  | .call_apply_rule_writes_eff diffs tp_tys tps w env effs => do let v ← __kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs; pure (.ret_apply_rule_writes_eff v)
  | .call_check_fn_requires sf w fenv => do let v ← __kayo_body_check_fn_requires sf w fenv; pure (.ret_check_fn_requires v)
  | .call_enter_fn_measure sf caller w fenv => do let v ← __kayo_body_enter_fn_measure sf caller w fenv; pure (.ret_enter_fn_measure v)
  | .call_eval_apply_closure cl args w => do let v ← __kayo_body_eval_apply_closure cl args w; pure (.ret_eval_apply_closure v)
  | .call_eval_bin_eff op a b w env effs => do let v ← __kayo_body_eval_bin_eff op a b w env effs; pure (.ret_eval_bin_eff v)
  | .call_eval_block b w env => do let v ← __kayo_body_eval_block b w env; pure (.ret_eval_block v)
  | .call_eval_block_eff b w env effs => do let v ← __kayo_body_eval_block_eff b w env effs; pure (.ret_eval_block_eff v)
  | .call_eval_call_named callee args w => do let v ← __kayo_body_eval_call_named callee args w; pure (.ret_eval_call_named v)
  | .call_eval_call_user_decl callee args w => do let v ← __kayo_body_eval_call_user_decl callee args w; pure (.ret_eval_call_user_decl v)
  | .call_eval_collection_qual ns op args w => do let v ← __kayo_body_eval_collection_qual ns op args w; pure (.ret_eval_collection_qual v)
  | .call_eval_expr expr w env => do let v ← __kayo_body_eval_expr expr w env; pure (.ret_eval_expr v)
  | .call_eval_expr_eff expr w env effs => do let v ← __kayo_body_eval_expr_eff expr w env effs; pure (.ret_eval_expr_eff v)
  | .call_eval_expr_list es w env => do let v ← __kayo_body_eval_expr_list es w env; pure (.ret_eval_expr_list v)
  | .call_eval_expr_list_eff es w env effs => do let v ← __kayo_body_eval_expr_list_eff es w env effs; pure (.ret_eval_expr_list_eff v)
  | .call_eval_field_inits_eff fs w env acc effs => do let v ← __kayo_body_eval_field_inits_eff fs w env acc effs; pure (.ret_eval_field_inits_eff v)
  | .call_eval_fn_call sf inst args w tail => do let v ← __kayo_body_eval_fn_call sf inst args w tail; pure (.ret_eval_fn_call v)
  | .call_eval_fn_trampoline sf args caller_m entry => do let v ← __kayo_body_eval_fn_trampoline sf args caller_m entry; pure (.ret_eval_fn_trampoline v)
  | .call_eval_forall_list xs var_n body is_forall w env => do let v ← __kayo_body_eval_forall_list xs var_n body is_forall w env; pure (.ret_eval_forall_list v)
  | .call_eval_grammar_guard_stmts stmts w env => do let v ← __kayo_body_eval_grammar_guard_stmts stmts w env; pure (.ret_eval_grammar_guard_stmts v)
  | .call_eval_handle_effect_expr inner binds w env => do let v ← __kayo_body_eval_handle_effect_expr inner binds w env; pure (.ret_eval_handle_effect_expr v)
  | .call_eval_inst_call callee ts args w => do let v ← __kayo_body_eval_inst_call callee ts args w; pure (.ret_eval_inst_call v)
  | .call_eval_law_call lb args w => do let v ← __kayo_body_eval_law_call lb args w; pure (.ret_eval_law_call v)
  | .call_eval_law_runs es_l steps pred w => do let v ← __kayo_body_eval_law_runs es_l steps pred w; pure (.ret_eval_law_runs v)
  | .call_eval_law_steps_pairs steps s1n s2n pred w => do let v ← __kayo_body_eval_law_steps_pairs steps s1n s2n pred w; pure (.ret_eval_law_steps_pairs v)
  | .call_eval_list_elems_eff es w env effs => do let v ← __kayo_body_eval_list_elems_eff es w env effs; pure (.ret_eval_list_elems_eff v)
  | .call_eval_list_filter_loop xs cl w acc => do let v ← __kayo_body_eval_list_filter_loop xs cl w acc; pure (.ret_eval_list_filter_loop v)
  | .call_eval_list_filter_map_loop xs cl w acc => do let v ← __kayo_body_eval_list_filter_map_loop xs cl w acc; pure (.ret_eval_list_filter_map_loop v)
  | .call_eval_list_fold_loop xs acc cl w => do let v ← __kayo_body_eval_list_fold_loop xs acc cl w; pure (.ret_eval_list_fold_loop v)
  | .call_eval_list_map_loop xs cl w acc => do let v ← __kayo_body_eval_list_map_loop xs cl w acc; pure (.ret_eval_list_map_loop v)
  | .call_eval_machine_init_eff mname ts fs w env effs => do let v ← __kayo_body_eval_machine_init_eff mname ts fs w env effs; pure (.ret_eval_machine_init_eff v)
  | .call_eval_machine_or_compose_run mname ts fm handle_arms w env => do let v ← __kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env; pure (.ret_eval_machine_or_compose_run v)
  | .call_eval_machine_run_eff mname ts fs arms w env effs => do let v ← __kayo_body_eval_machine_run_eff mname ts fs arms w env effs; pure (.ret_eval_machine_run_eff v)
  | .call_eval_map_map_step_pure entries cl w new_map outputs => do let v ← __kayo_body_eval_map_map_step_pure entries cl w new_map outputs; pure (.ret_eval_map_map_step_pure v)
  | .call_eval_map_reduce_by_key_loop es init_v cl w acc => do let v ← __kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc; pure (.ret_eval_map_reduce_by_key_loop v)
  | .call_eval_map_retain_loop es cl w acc => do let v ← __kayo_body_eval_map_retain_loop es cl w acc; pure (.ret_eval_map_retain_loop v)
  | .call_eval_match_arms_eff arms scr w env effs => do let v ← __kayo_body_eval_match_arms_eff arms scr w env effs; pure (.ret_eval_match_arms_eff v)
  | .call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs => do let v ← __kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs; pure (.ret_eval_pool_map_step_pure v)
  | .call_eval_qual_call_dispatch ns op args w effs => do let v ← __kayo_body_eval_qual_call_dispatch ns op args w effs; pure (.ret_eval_qual_call_dispatch v)
  | .call_eval_rule_where_eff b w env emitted effs => do let v ← __kayo_body_eval_rule_where_eff b w env emitted effs; pure (.ret_eval_rule_where_eff v)
  | .call_eval_self_tail_call callee args w => do let v ← __kayo_body_eval_self_tail_call callee args w; pure (.ret_eval_self_tail_call v)
  | .call_eval_state_expr_eff se sm w env effs => do let v ← __kayo_body_eval_state_expr_eff se sm w env effs; pure (.ret_eval_state_expr_eff v)
  | .call_eval_state_match_arms_eff arms sv sm w env effs => do let v ← __kayo_body_eval_state_match_arms_eff arms sv sm w env effs; pure (.ret_eval_state_match_arms_eff v)
  | .call_eval_submachine_method_call sub_val rname args w => do let v ← __kayo_body_eval_submachine_method_call sub_val rname args w; pure (.ret_eval_submachine_method_call v)
  | .call_eval_trace_method_call rv mname args w => do let v ← __kayo_body_eval_trace_method_call rv mname args w; pure (.ret_eval_trace_method_call v)
  | .call_eval_where_guard b w env => do let v ← __kayo_body_eval_where_guard b w env; pure (.ret_eval_where_guard v)
  | .call_invoke_effect_handler h_val op args w => do let v ← __kayo_body_invoke_effect_handler h_val op args w; pure (.ret_invoke_effect_handler v)
  | .call_machine_run_loop sm steps cur_step handle_arms w env budget => do let v ← __kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget; pure (.ret_machine_run_loop v)
  | .call_obj_apply_guarded_rule r popped end_pos param_env w => do let v ← __kayo_body_obj_apply_guarded_rule r popped end_pos param_env w; pure (.ret_obj_apply_guarded_rule v)
  | .call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st => do let v ← __kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st; pure (.ret_obj_extend_left_rec v)
  | .call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st => do let v ← __kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st; pure (.ret_obj_parse_guarded_nt v)
  | .call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st => do let v ← __kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st; pure (.ret_obj_parse_guarded_seq v)
  | .call_obj_parse_str_world g src w => do let v ← __kayo_body_obj_parse_str_world g src w; pure (.ret_obj_parse_str_world v)
  | .call_obj_parse_tokens_world g toks w => do let v ← __kayo_body_obj_parse_tokens_world g toks w; pure (.ret_obj_parse_tokens_world v)
  | .call_run_fn_body sf w fenv => do let v ← __kayo_body_run_fn_body sf w fenv; pure (.ret_run_fn_body v)
  | .call_try_auto_rules sm rls cur_step w => do let v ← __kayo_body_try_auto_rules sm rls cur_step w; pure (.ret_try_auto_rules v)
  | .call_try_fire_rule sm r args cur_step w => do let v ← __kayo_body_try_fire_rule sm r args cur_step w; pure (.ret_try_fire_rule v)
  | .call_try_fire_rule_eff sm r args cur_step w effs => do let v ← __kayo_body_try_fire_rule_eff sm r args cur_step w effs; pure (.ret_try_fire_rule_eff v)
  | .call_try_run_handle_arms sm arms cur_step w env => do let v ← __kayo_body_try_run_handle_arms sm arms cur_step w env; pure (.ret_try_run_handle_arms v)
  | .call_try_temporal_pairs steps i j n s1n midn s2n wh w env => do let v ← __kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env; pure (.ret_try_temporal_pairs v)
def kayo_apply_rule_writes_eff_step (r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (s : kayo_apply_rule_writes_effIn) := (kayo_apply_rule_writes_eff_body s).run r
theorem kayo_apply_rule_writes_eff_fuel_mono : FuelMono (runFuel kayo_apply_rule_writes_eff_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_apply_rule_writes_eff_body)
theorem kayo_apply_rule_writes_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_apply_rule_writes_eff_step __r (.call_apply_rule_writes_eff diffs tp_tys tps w env effs) =
      KayoProg.run (do let v ← __kayo_body_apply_rule_writes_eff diffs tp_tys tps w env effs; pure (.ret_apply_rule_writes_eff v)) __r := rfl
abbrev kayo_check_fn_requiresIn := kayo_apply_rule_writes_effIn
abbrev kayo_check_fn_requiresOut := kayo_apply_rule_writes_effOut
abbrev kayo_check_fn_requires_step := kayo_apply_rule_writes_eff_step
theorem kayo_check_fn_requires_fuel_mono : FuelMono (runFuel kayo_check_fn_requires_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_check_fn_requires_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    kayo_check_fn_requires_step __r (.call_check_fn_requires sf w fenv) =
      KayoProg.run (do let v ← __kayo_body_check_fn_requires sf w fenv; pure (.ret_check_fn_requires v)) __r := rfl
abbrev kayo_enter_fn_measureIn := kayo_apply_rule_writes_effIn
abbrev kayo_enter_fn_measureOut := kayo_apply_rule_writes_effOut
abbrev kayo_enter_fn_measure_step := kayo_apply_rule_writes_eff_step
theorem kayo_enter_fn_measure_fuel_mono : FuelMono (runFuel kayo_enter_fn_measure_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_enter_fn_measure_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    kayo_enter_fn_measure_step __r (.call_enter_fn_measure sf caller w fenv) =
      KayoProg.run (do let v ← __kayo_body_enter_fn_measure sf caller w fenv; pure (.ret_enter_fn_measure v)) __r := rfl
abbrev kayo_eval_apply_closureIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_apply_closureOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_apply_closure_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_apply_closure_fuel_mono : FuelMono (runFuel kayo_eval_apply_closure_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_apply_closure_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (cl : KVal) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_apply_closure_step __r (.call_eval_apply_closure cl args w) =
      KayoProg.run (do let v ← __kayo_body_eval_apply_closure cl args w; pure (.ret_eval_apply_closure v)) __r := rfl
abbrev kayo_eval_bin_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_bin_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_bin_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_bin_eff_fuel_mono : FuelMono (runFuel kayo_eval_bin_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_bin_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_bin_eff_step __r (.call_eval_bin_eff op a b w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_bin_eff op a b w env effs; pure (.ret_eval_bin_eff v)) __r := rfl
abbrev kayo_eval_blockIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_blockOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_block_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_block_fuel_mono : FuelMono (runFuel kayo_eval_block_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_block_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_block_step __r (.call_eval_block b w env) =
      KayoProg.run (do let v ← __kayo_body_eval_block b w env; pure (.ret_eval_block v)) __r := rfl
abbrev kayo_eval_block_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_block_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_block_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_block_eff_fuel_mono : FuelMono (runFuel kayo_eval_block_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_block_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_block_eff_step __r (.call_eval_block_eff b w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_block_eff b w env effs; pure (.ret_eval_block_eff v)) __r := rfl
abbrev kayo_eval_call_namedIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_call_namedOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_call_named_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_call_named_fuel_mono : FuelMono (runFuel kayo_eval_call_named_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_call_named_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_call_named_step __r (.call_eval_call_named callee args w) =
      KayoProg.run (do let v ← __kayo_body_eval_call_named callee args w; pure (.ret_eval_call_named v)) __r := rfl
abbrev kayo_eval_call_user_declIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_call_user_declOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_call_user_decl_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_call_user_decl_fuel_mono : FuelMono (runFuel kayo_eval_call_user_decl_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_call_user_decl_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_call_user_decl_step __r (.call_eval_call_user_decl callee args w) =
      KayoProg.run (do let v ← __kayo_body_eval_call_user_decl callee args w; pure (.ret_eval_call_user_decl v)) __r := rfl
abbrev kayo_eval_collection_qualIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_collection_qualOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_collection_qual_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_collection_qual_fuel_mono : FuelMono (runFuel kayo_eval_collection_qual_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_collection_qual_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_collection_qual_step __r (.call_eval_collection_qual ns op args w) =
      KayoProg.run (do let v ← __kayo_body_eval_collection_qual ns op args w; pure (.ret_eval_collection_qual v)) __r := rfl
abbrev kayo_eval_exprIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_exprOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_expr_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_expr_fuel_mono : FuelMono (runFuel kayo_eval_expr_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_expr_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_expr_step __r (.call_eval_expr expr w env) =
      KayoProg.run (do let v ← __kayo_body_eval_expr expr w env; pure (.ret_eval_expr v)) __r := rfl
abbrev kayo_eval_expr_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_expr_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_expr_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_expr_eff_fuel_mono : FuelMono (runFuel kayo_eval_expr_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_expr_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_expr_eff_step __r (.call_eval_expr_eff expr w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_expr_eff expr w env effs; pure (.ret_eval_expr_eff v)) __r := rfl
abbrev kayo_eval_expr_listIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_expr_listOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_expr_list_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_expr_list_fuel_mono : FuelMono (runFuel kayo_eval_expr_list_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_expr_list_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_expr_list_step __r (.call_eval_expr_list es w env) =
      KayoProg.run (do let v ← __kayo_body_eval_expr_list es w env; pure (.ret_eval_expr_list v)) __r := rfl
abbrev kayo_eval_expr_list_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_expr_list_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_expr_list_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_expr_list_eff_fuel_mono : FuelMono (runFuel kayo_eval_expr_list_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_expr_list_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_expr_list_eff_step __r (.call_eval_expr_list_eff es w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_expr_list_eff es w env effs; pure (.ret_eval_expr_list_eff v)) __r := rfl
abbrev kayo_eval_field_inits_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_field_inits_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_field_inits_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_field_inits_eff_fuel_mono : FuelMono (runFuel kayo_eval_field_inits_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_field_inits_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_field_inits_eff_step __r (.call_eval_field_inits_eff fs w env acc effs) =
      KayoProg.run (do let v ← __kayo_body_eval_field_inits_eff fs w env acc effs; pure (.ret_eval_field_inits_eff v)) __r := rfl
abbrev kayo_eval_fn_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_fn_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_fn_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_fn_call_fuel_mono : FuelMono (runFuel kayo_eval_fn_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_fn_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) :
    kayo_eval_fn_call_step __r (.call_eval_fn_call sf inst args w tail) =
      KayoProg.run (do let v ← __kayo_body_eval_fn_call sf inst args w tail; pure (.ret_eval_fn_call v)) __r := rfl
abbrev kayo_eval_fn_trampolineIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_fn_trampolineOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_fn_trampoline_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_fn_trampoline_fuel_mono : FuelMono (runFuel kayo_eval_fn_trampoline_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_fn_trampoline_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) :
    kayo_eval_fn_trampoline_step __r (.call_eval_fn_trampoline sf args caller_m entry) =
      KayoProg.run (do let v ← __kayo_body_eval_fn_trampoline sf args caller_m entry; pure (.ret_eval_fn_trampoline v)) __r := rfl
abbrev kayo_eval_forall_listIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_forall_listOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_forall_list_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_forall_list_fuel_mono : FuelMono (runFuel kayo_eval_forall_list_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_forall_list_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_forall_list_step __r (.call_eval_forall_list xs var_n body is_forall w env) =
      KayoProg.run (do let v ← __kayo_body_eval_forall_list xs var_n body is_forall w env; pure (.ret_eval_forall_list v)) __r := rfl
abbrev kayo_eval_grammar_guard_stmtsIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_grammar_guard_stmtsOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_grammar_guard_stmts_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_grammar_guard_stmts_fuel_mono : FuelMono (runFuel kayo_eval_grammar_guard_stmts_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_grammar_guard_stmts_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_grammar_guard_stmts_step __r (.call_eval_grammar_guard_stmts stmts w env) =
      KayoProg.run (do let v ← __kayo_body_eval_grammar_guard_stmts stmts w env; pure (.ret_eval_grammar_guard_stmts v)) __r := rfl
abbrev kayo_eval_handle_effect_exprIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_handle_effect_exprOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_handle_effect_expr_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_handle_effect_expr_fuel_mono : FuelMono (runFuel kayo_eval_handle_effect_expr_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_handle_effect_expr_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_handle_effect_expr_step __r (.call_eval_handle_effect_expr inner binds w env) =
      KayoProg.run (do let v ← __kayo_body_eval_handle_effect_expr inner binds w env; pure (.ret_eval_handle_effect_expr v)) __r := rfl
abbrev kayo_eval_inst_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_inst_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_inst_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_inst_call_fuel_mono : FuelMono (runFuel kayo_eval_inst_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_inst_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_inst_call_step __r (.call_eval_inst_call callee ts args w) =
      KayoProg.run (do let v ← __kayo_body_eval_inst_call callee ts args w; pure (.ret_eval_inst_call v)) __r := rfl
abbrev kayo_eval_law_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_law_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_law_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_law_call_fuel_mono : FuelMono (runFuel kayo_eval_law_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_law_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_law_call_step __r (.call_eval_law_call lb args w) =
      KayoProg.run (do let v ← __kayo_body_eval_law_call lb args w; pure (.ret_eval_law_call v)) __r := rfl
abbrev kayo_eval_law_runsIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_law_runsOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_law_runs_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_law_runs_fuel_mono : FuelMono (runFuel kayo_eval_law_runs_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_law_runs_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) :
    kayo_eval_law_runs_step __r (.call_eval_law_runs es_l steps pred w) =
      KayoProg.run (do let v ← __kayo_body_eval_law_runs es_l steps pred w; pure (.ret_eval_law_runs v)) __r := rfl
abbrev kayo_eval_law_steps_pairsIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_law_steps_pairsOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_law_steps_pairs_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_law_steps_pairs_fuel_mono : FuelMono (runFuel kayo_eval_law_steps_pairs_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_law_steps_pairs_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) :
    kayo_eval_law_steps_pairs_step __r (.call_eval_law_steps_pairs steps s1n s2n pred w) =
      KayoProg.run (do let v ← __kayo_body_eval_law_steps_pairs steps s1n s2n pred w; pure (.ret_eval_law_steps_pairs v)) __r := rfl
abbrev kayo_eval_list_elems_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_list_elems_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_list_elems_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_list_elems_eff_fuel_mono : FuelMono (runFuel kayo_eval_list_elems_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_list_elems_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_list_elems_eff_step __r (.call_eval_list_elems_eff es w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_list_elems_eff es w env effs; pure (.ret_eval_list_elems_eff v)) __r := rfl
abbrev kayo_eval_list_filter_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_list_filter_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_list_filter_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_list_filter_loop_fuel_mono : FuelMono (runFuel kayo_eval_list_filter_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_list_filter_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    kayo_eval_list_filter_loop_step __r (.call_eval_list_filter_loop xs cl w acc) =
      KayoProg.run (do let v ← __kayo_body_eval_list_filter_loop xs cl w acc; pure (.ret_eval_list_filter_loop v)) __r := rfl
abbrev kayo_eval_list_filter_map_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_list_filter_map_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_list_filter_map_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_list_filter_map_loop_fuel_mono : FuelMono (runFuel kayo_eval_list_filter_map_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_list_filter_map_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    kayo_eval_list_filter_map_loop_step __r (.call_eval_list_filter_map_loop xs cl w acc) =
      KayoProg.run (do let v ← __kayo_body_eval_list_filter_map_loop xs cl w acc; pure (.ret_eval_list_filter_map_loop v)) __r := rfl
abbrev kayo_eval_list_fold_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_list_fold_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_list_fold_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_list_fold_loop_fuel_mono : FuelMono (runFuel kayo_eval_list_fold_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_list_fold_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) :
    kayo_eval_list_fold_loop_step __r (.call_eval_list_fold_loop xs acc cl w) =
      KayoProg.run (do let v ← __kayo_body_eval_list_fold_loop xs acc cl w; pure (.ret_eval_list_fold_loop v)) __r := rfl
abbrev kayo_eval_list_map_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_list_map_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_list_map_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_list_map_loop_fuel_mono : FuelMono (runFuel kayo_eval_list_map_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_list_map_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) :
    kayo_eval_list_map_loop_step __r (.call_eval_list_map_loop xs cl w acc) =
      KayoProg.run (do let v ← __kayo_body_eval_list_map_loop xs cl w acc; pure (.ret_eval_list_map_loop v)) __r := rfl
abbrev kayo_eval_machine_init_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_machine_init_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_machine_init_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_machine_init_eff_fuel_mono : FuelMono (runFuel kayo_eval_machine_init_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_machine_init_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_machine_init_eff_step __r (.call_eval_machine_init_eff mname ts fs w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_machine_init_eff mname ts fs w env effs; pure (.ret_eval_machine_init_eff v)) __r := rfl
abbrev kayo_eval_machine_or_compose_runIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_machine_or_compose_runOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_machine_or_compose_run_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_machine_or_compose_run_fuel_mono : FuelMono (runFuel kayo_eval_machine_or_compose_run_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_machine_or_compose_run_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_machine_or_compose_run_step __r (.call_eval_machine_or_compose_run mname ts fm handle_arms w env) =
      KayoProg.run (do let v ← __kayo_body_eval_machine_or_compose_run mname ts fm handle_arms w env; pure (.ret_eval_machine_or_compose_run v)) __r := rfl
abbrev kayo_eval_machine_run_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_machine_run_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_machine_run_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_machine_run_eff_fuel_mono : FuelMono (runFuel kayo_eval_machine_run_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_machine_run_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_machine_run_eff_step __r (.call_eval_machine_run_eff mname ts fs arms w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_machine_run_eff mname ts fs arms w env effs; pure (.ret_eval_machine_run_eff v)) __r := rfl
abbrev kayo_eval_map_map_step_pureIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_map_map_step_pureOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_map_map_step_pure_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_map_map_step_pure_fuel_mono : FuelMono (runFuel kayo_eval_map_map_step_pure_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_map_map_step_pure_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) :
    kayo_eval_map_map_step_pure_step __r (.call_eval_map_map_step_pure entries cl w new_map outputs) =
      KayoProg.run (do let v ← __kayo_body_eval_map_map_step_pure entries cl w new_map outputs; pure (.ret_eval_map_map_step_pure v)) __r := rfl
abbrev kayo_eval_map_reduce_by_key_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_map_reduce_by_key_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_map_reduce_by_key_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_map_reduce_by_key_loop_fuel_mono : FuelMono (runFuel kayo_eval_map_reduce_by_key_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_map_reduce_by_key_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    kayo_eval_map_reduce_by_key_loop_step __r (.call_eval_map_reduce_by_key_loop es init_v cl w acc) =
      KayoProg.run (do let v ← __kayo_body_eval_map_reduce_by_key_loop es init_v cl w acc; pure (.ret_eval_map_reduce_by_key_loop v)) __r := rfl
abbrev kayo_eval_map_retain_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_map_retain_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_map_retain_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_map_retain_loop_fuel_mono : FuelMono (runFuel kayo_eval_map_retain_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_map_retain_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) :
    kayo_eval_map_retain_loop_step __r (.call_eval_map_retain_loop es cl w acc) =
      KayoProg.run (do let v ← __kayo_body_eval_map_retain_loop es cl w acc; pure (.ret_eval_map_retain_loop v)) __r := rfl
abbrev kayo_eval_match_arms_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_match_arms_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_match_arms_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_match_arms_eff_fuel_mono : FuelMono (runFuel kayo_eval_match_arms_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_match_arms_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_match_arms_eff_step __r (.call_eval_match_arms_eff arms scr w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_match_arms_eff arms scr w env effs; pure (.ret_eval_match_arms_eff v)) __r := rfl
abbrev kayo_eval_pool_map_step_pureIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_pool_map_step_pureOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_pool_map_step_pure_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_pool_map_step_pure_fuel_mono : FuelMono (runFuel kayo_eval_pool_map_step_pure_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_pool_map_step_pure_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) :
    kayo_eval_pool_map_step_pure_step __r (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) =
      KayoProg.run (do let v ← __kayo_body_eval_pool_map_step_pure pm next_id entries cl w new_items outputs; pure (.ret_eval_pool_map_step_pure v)) __r := rfl
abbrev kayo_eval_qual_call_dispatchIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_qual_call_dispatchOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_qual_call_dispatch_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_qual_call_dispatch_fuel_mono : FuelMono (runFuel kayo_eval_qual_call_dispatch_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_qual_call_dispatch_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    kayo_eval_qual_call_dispatch_step __r (.call_eval_qual_call_dispatch ns op args w effs) =
      KayoProg.run (do let v ← __kayo_body_eval_qual_call_dispatch ns op args w effs; pure (.ret_eval_qual_call_dispatch v)) __r := rfl
abbrev kayo_eval_rule_where_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_rule_where_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_rule_where_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_rule_where_eff_fuel_mono : FuelMono (runFuel kayo_eval_rule_where_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_rule_where_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) :
    kayo_eval_rule_where_eff_step __r (.call_eval_rule_where_eff b w env emitted effs) =
      KayoProg.run (do let v ← __kayo_body_eval_rule_where_eff b w env emitted effs; pure (.ret_eval_rule_where_eff v)) __r := rfl
abbrev kayo_eval_self_tail_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_self_tail_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_self_tail_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_self_tail_call_fuel_mono : FuelMono (runFuel kayo_eval_self_tail_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_self_tail_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (callee : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_self_tail_call_step __r (.call_eval_self_tail_call callee args w) =
      KayoProg.run (do let v ← __kayo_body_eval_self_tail_call callee args w; pure (.ret_eval_self_tail_call v)) __r := rfl
abbrev kayo_eval_state_expr_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_state_expr_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_state_expr_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_state_expr_eff_fuel_mono : FuelMono (runFuel kayo_eval_state_expr_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_state_expr_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_state_expr_eff_step __r (.call_eval_state_expr_eff se sm w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_state_expr_eff se sm w env effs; pure (.ret_eval_state_expr_eff v)) __r := rfl
abbrev kayo_eval_state_match_arms_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_state_match_arms_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_state_match_arms_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_state_match_arms_eff_fuel_mono : FuelMono (runFuel kayo_eval_state_match_arms_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_state_match_arms_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    kayo_eval_state_match_arms_eff_step __r (.call_eval_state_match_arms_eff arms sv sm w env effs) =
      KayoProg.run (do let v ← __kayo_body_eval_state_match_arms_eff arms sv sm w env effs; pure (.ret_eval_state_match_arms_eff v)) __r := rfl
abbrev kayo_eval_submachine_method_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_submachine_method_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_submachine_method_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_submachine_method_call_fuel_mono : FuelMono (runFuel kayo_eval_submachine_method_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_submachine_method_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_submachine_method_call_step __r (.call_eval_submachine_method_call sub_val rname args w) =
      KayoProg.run (do let v ← __kayo_body_eval_submachine_method_call sub_val rname args w; pure (.ret_eval_submachine_method_call v)) __r := rfl
abbrev kayo_eval_trace_method_callIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_trace_method_callOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_trace_method_call_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_trace_method_call_fuel_mono : FuelMono (runFuel kayo_eval_trace_method_call_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_trace_method_call_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_eval_trace_method_call_step __r (.call_eval_trace_method_call rv mname args w) =
      KayoProg.run (do let v ← __kayo_body_eval_trace_method_call rv mname args w; pure (.ret_eval_trace_method_call v)) __r := rfl
abbrev kayo_eval_where_guardIn := kayo_apply_rule_writes_effIn
abbrev kayo_eval_where_guardOut := kayo_apply_rule_writes_effOut
abbrev kayo_eval_where_guard_step := kayo_apply_rule_writes_eff_step
theorem kayo_eval_where_guard_fuel_mono : FuelMono (runFuel kayo_eval_where_guard_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_eval_where_guard_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_eval_where_guard_step __r (.call_eval_where_guard b w env) =
      KayoProg.run (do let v ← __kayo_body_eval_where_guard b w env; pure (.ret_eval_where_guard v)) __r := rfl
abbrev kayo_invoke_effect_handlerIn := kayo_apply_rule_writes_effIn
abbrev kayo_invoke_effect_handlerOut := kayo_apply_rule_writes_effOut
abbrev kayo_invoke_effect_handler_step := kayo_apply_rule_writes_eff_step
theorem kayo_invoke_effect_handler_fuel_mono : FuelMono (runFuel kayo_invoke_effect_handler_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_invoke_effect_handler_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) :
    kayo_invoke_effect_handler_step __r (.call_invoke_effect_handler h_val op args w) =
      KayoProg.run (do let v ← __kayo_body_invoke_effect_handler h_val op args w; pure (.ret_invoke_effect_handler v)) __r := rfl
abbrev kayo_machine_run_loopIn := kayo_apply_rule_writes_effIn
abbrev kayo_machine_run_loopOut := kayo_apply_rule_writes_effOut
abbrev kayo_machine_run_loop_step := kayo_apply_rule_writes_eff_step
theorem kayo_machine_run_loop_fuel_mono : FuelMono (runFuel kayo_machine_run_loop_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_machine_run_loop_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    kayo_machine_run_loop_step __r (.call_machine_run_loop sm steps cur_step handle_arms w env budget) =
      KayoProg.run (do let v ← __kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget; pure (.ret_machine_run_loop v)) __r := rfl
abbrev kayo_obj_apply_guarded_ruleIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_apply_guarded_ruleOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_apply_guarded_rule_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_apply_guarded_rule_fuel_mono : FuelMono (runFuel kayo_obj_apply_guarded_rule_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_apply_guarded_rule_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) :
    kayo_obj_apply_guarded_rule_step __r (.call_obj_apply_guarded_rule r popped end_pos param_env w) =
      KayoProg.run (do let v ← __kayo_body_obj_apply_guarded_rule r popped end_pos param_env w; pure (.ret_obj_apply_guarded_rule v)) __r := rfl
abbrev kayo_obj_extend_left_recIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_extend_left_recOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_extend_left_rec_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_extend_left_rec_fuel_mono : FuelMono (runFuel kayo_obj_extend_left_rec_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_extend_left_rec_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) :
    kayo_obj_extend_left_rec_step __r (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) =
      KayoProg.run (do let v ← __kayo_body_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st; pure (.ret_obj_extend_left_rec v)) __r := rfl
abbrev kayo_obj_parse_guarded_ntIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_parse_guarded_ntOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_parse_guarded_nt_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_parse_guarded_nt_fuel_mono : FuelMono (runFuel kayo_obj_parse_guarded_nt_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_parse_guarded_nt_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    kayo_obj_parse_guarded_nt_step __r (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) =
      KayoProg.run (do let v ← __kayo_body_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st; pure (.ret_obj_parse_guarded_nt v)) __r := rfl
abbrev kayo_obj_parse_guarded_seqIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_parse_guarded_seqOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_parse_guarded_seq_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_parse_guarded_seq_fuel_mono : FuelMono (runFuel kayo_obj_parse_guarded_seq_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_parse_guarded_seq_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) :
    kayo_obj_parse_guarded_seq_step __r (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) =
      KayoProg.run (do let v ← __kayo_body_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st; pure (.ret_obj_parse_guarded_seq v)) __r := rfl
abbrev kayo_obj_parse_str_worldIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_parse_str_worldOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_parse_str_world_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_parse_str_world_fuel_mono : FuelMono (runFuel kayo_obj_parse_str_world_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_parse_str_world_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (g : ObjGrammar) (src : String) (w : EvalWorld) :
    kayo_obj_parse_str_world_step __r (.call_obj_parse_str_world g src w) =
      KayoProg.run (do let v ← __kayo_body_obj_parse_str_world g src w; pure (.ret_obj_parse_str_world v)) __r := rfl
abbrev kayo_obj_parse_tokens_worldIn := kayo_apply_rule_writes_effIn
abbrev kayo_obj_parse_tokens_worldOut := kayo_apply_rule_writes_effOut
abbrev kayo_obj_parse_tokens_world_step := kayo_apply_rule_writes_eff_step
theorem kayo_obj_parse_tokens_world_fuel_mono : FuelMono (runFuel kayo_obj_parse_tokens_world_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_obj_parse_tokens_world_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) :
    kayo_obj_parse_tokens_world_step __r (.call_obj_parse_tokens_world g toks w) =
      KayoProg.run (do let v ← __kayo_body_obj_parse_tokens_world g toks w; pure (.ret_obj_parse_tokens_world v)) __r := rfl
abbrev kayo_run_fn_bodyIn := kayo_apply_rule_writes_effIn
abbrev kayo_run_fn_bodyOut := kayo_apply_rule_writes_effOut
abbrev kayo_run_fn_body_step := kayo_apply_rule_writes_eff_step
theorem kayo_run_fn_body_fuel_mono : FuelMono (runFuel kayo_run_fn_body_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_run_fn_body_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) :
    kayo_run_fn_body_step __r (.call_run_fn_body sf w fenv) =
      KayoProg.run (do let v ← __kayo_body_run_fn_body sf w fenv; pure (.ret_run_fn_body v)) __r := rfl
abbrev kayo_try_auto_rulesIn := kayo_apply_rule_writes_effIn
abbrev kayo_try_auto_rulesOut := kayo_apply_rule_writes_effOut
abbrev kayo_try_auto_rules_step := kayo_apply_rule_writes_eff_step
theorem kayo_try_auto_rules_fuel_mono : FuelMono (runFuel kayo_try_auto_rules_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_try_auto_rules_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    kayo_try_auto_rules_step __r (.call_try_auto_rules sm rls cur_step w) =
      KayoProg.run (do let v ← __kayo_body_try_auto_rules sm rls cur_step w; pure (.ret_try_auto_rules v)) __r := rfl
abbrev kayo_try_fire_ruleIn := kayo_apply_rule_writes_effIn
abbrev kayo_try_fire_ruleOut := kayo_apply_rule_writes_effOut
abbrev kayo_try_fire_rule_step := kayo_apply_rule_writes_eff_step
theorem kayo_try_fire_rule_fuel_mono : FuelMono (runFuel kayo_try_fire_rule_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_try_fire_rule_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) :
    kayo_try_fire_rule_step __r (.call_try_fire_rule sm r args cur_step w) =
      KayoProg.run (do let v ← __kayo_body_try_fire_rule sm r args cur_step w; pure (.ret_try_fire_rule v)) __r := rfl
abbrev kayo_try_fire_rule_effIn := kayo_apply_rule_writes_effIn
abbrev kayo_try_fire_rule_effOut := kayo_apply_rule_writes_effOut
abbrev kayo_try_fire_rule_eff_step := kayo_apply_rule_writes_eff_step
theorem kayo_try_fire_rule_eff_fuel_mono : FuelMono (runFuel kayo_try_fire_rule_eff_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_try_fire_rule_eff_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) :
    kayo_try_fire_rule_eff_step __r (.call_try_fire_rule_eff sm r args cur_step w effs) =
      KayoProg.run (do let v ← __kayo_body_try_fire_rule_eff sm r args cur_step w effs; pure (.ret_try_fire_rule_eff v)) __r := rfl
abbrev kayo_try_run_handle_armsIn := kayo_apply_rule_writes_effIn
abbrev kayo_try_run_handle_armsOut := kayo_apply_rule_writes_effOut
abbrev kayo_try_run_handle_arms_step := kayo_apply_rule_writes_eff_step
theorem kayo_try_run_handle_arms_fuel_mono : FuelMono (runFuel kayo_try_run_handle_arms_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_try_run_handle_arms_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_try_run_handle_arms_step __r (.call_try_run_handle_arms sm arms cur_step w env) =
      KayoProg.run (do let v ← __kayo_body_try_run_handle_arms sm arms cur_step w env; pure (.ret_try_run_handle_arms v)) __r := rfl
abbrev kayo_try_temporal_pairsIn := kayo_apply_rule_writes_effIn
abbrev kayo_try_temporal_pairsOut := kayo_apply_rule_writes_effOut
abbrev kayo_try_temporal_pairs_step := kayo_apply_rule_writes_eff_step
theorem kayo_try_temporal_pairs_fuel_mono : FuelMono (runFuel kayo_try_temporal_pairs_step) := kayo_apply_rule_writes_eff_fuel_mono
theorem kayo_try_temporal_pairs_step_eq (__r : kayo_apply_rule_writes_effIn → Outcome kayo_apply_rule_writes_effOut) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) :
    kayo_try_temporal_pairs_step __r (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env) =
      KayoProg.run (do let v ← __kayo_body_try_temporal_pairs steps i j n s1n midn s2n wh w env; pure (.ret_try_temporal_pairs v)) __r := rfl
def __kayo_fn_apply_rule_writes_eff_fuel (fuel : Nat) (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_apply_rule_writes_eff diffs tp_tys tps w env effs) with
  | .ret_apply_rule_writes_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_apply_rule_writes_eff := @__kayo_fn_apply_rule_writes_eff_fuel
def __kayo_fn_apply_rule_writes_eff (diffs : (List KTapeDiff)) (tp_tys : (KayoMap String KType)) (tps : (KayoMap String KVal)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) := __kayo_fn_apply_rule_writes_eff_fuel defaultFuel diffs tp_tys tps w env effs
def __kayo_fn_check_fn_requires_fuel (fuel : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome (Option EvalFlow) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_check_fn_requires sf w fenv) with
  | .ret_check_fn_requires v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_check_fn_requires := @__kayo_fn_check_fn_requires_fuel
def __kayo_fn_check_fn_requires (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome (Option EvalFlow) := __kayo_fn_check_fn_requires_fuel defaultFuel sf w fenv
def __kayo_fn_enter_fn_measure_fuel (fuel : Nat) (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome (Except EvalFlow EvalWorld) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_enter_fn_measure sf caller w fenv) with
  | .ret_enter_fn_measure v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_enter_fn_measure := @__kayo_fn_enter_fn_measure_fuel
def __kayo_fn_enter_fn_measure (sf : SealedFn) (caller : (Option FnMeasure)) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome (Except EvalFlow EvalWorld) := __kayo_fn_enter_fn_measure_fuel defaultFuel sf caller w fenv
def __kayo_fn_eval_apply_closure_fuel (fuel : Nat) (cl : KVal) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_apply_closure cl args w) with
  | .ret_eval_apply_closure v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_apply_closure := @__kayo_fn_eval_apply_closure_fuel
def __kayo_fn_eval_apply_closure (cl : KVal) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_apply_closure_fuel defaultFuel cl args w
def __kayo_fn_eval_bin_eff_fuel (fuel : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_bin_eff op a b w env effs) with
  | .ret_eval_bin_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_bin_eff := @__kayo_fn_eval_bin_eff_fuel
def __kayo_fn_eval_bin_eff (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_bin_eff_fuel defaultFuel op a b w env effs
def __kayo_fn_eval_block_fuel (fuel : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_block b w env) with
  | .ret_eval_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_block := @__kayo_fn_eval_block_fuel
def __kayo_fn_eval_block (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_eval_block_fuel defaultFuel b w env
def __kayo_fn_eval_block_eff_fuel (fuel : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_block_eff b w env effs) with
  | .ret_eval_block_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_block_eff := @__kayo_fn_eval_block_eff_fuel
def __kayo_fn_eval_block_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_block_eff_fuel defaultFuel b w env effs
def __kayo_fn_eval_call_named_fuel (fuel : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_call_named callee args w) with
  | .ret_eval_call_named v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_call_named := @__kayo_fn_eval_call_named_fuel
def __kayo_fn_eval_call_named (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_call_named_fuel defaultFuel callee args w
def __kayo_fn_eval_call_user_decl_fuel (fuel : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_call_user_decl callee args w) with
  | .ret_eval_call_user_decl v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_call_user_decl := @__kayo_fn_eval_call_user_decl_fuel
def __kayo_fn_eval_call_user_decl (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_call_user_decl_fuel defaultFuel callee args w
def __kayo_fn_eval_collection_qual_fuel (fuel : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) : Outcome (Option EvalFlow) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_collection_qual ns op args w) with
  | .ret_eval_collection_qual v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_collection_qual := @__kayo_fn_eval_collection_qual_fuel
def __kayo_fn_eval_collection_qual (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) : Outcome (Option EvalFlow) := __kayo_fn_eval_collection_qual_fuel defaultFuel ns op args w
def __kayo_fn_eval_expr_fuel (fuel : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_expr expr w env) with
  | .ret_eval_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_expr := @__kayo_fn_eval_expr_fuel
def __kayo_fn_eval_expr (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_eval_expr_fuel defaultFuel expr w env
def __kayo_fn_eval_expr_eff_fuel (fuel : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_expr_eff expr w env effs) with
  | .ret_eval_expr_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_expr_eff := @__kayo_fn_eval_expr_eff_fuel
def __kayo_fn_eval_expr_eff (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_expr_eff_fuel defaultFuel expr w env effs
def __kayo_fn_eval_expr_list_fuel (fuel : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except EvalFlow (List KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_expr_list es w env) with
  | .ret_eval_expr_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_expr_list := @__kayo_fn_eval_expr_list_fuel
def __kayo_fn_eval_expr_list (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except EvalFlow (List KVal)) := __kayo_fn_eval_expr_list_fuel defaultFuel es w env
def __kayo_fn_eval_expr_list_eff_fuel (fuel : Nat) (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_expr_list_eff es w env effs) with
  | .ret_eval_expr_list_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_expr_list_eff := @__kayo_fn_eval_expr_list_eff_fuel
def __kayo_fn_eval_expr_list_eff (es : (List KExpr)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) := __kayo_fn_eval_expr_list_eff_fuel defaultFuel es w env effs
def __kayo_fn_eval_field_inits_eff_fuel (fuel : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_field_inits_eff fs w env acc effs) with
  | .ret_eval_field_inits_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_field_inits_eff := @__kayo_fn_eval_field_inits_eff_fuel
def __kayo_fn_eval_field_inits_eff (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (KayoMap String KVal)) × (KayoMap String KVal)) := __kayo_fn_eval_field_inits_eff_fuel defaultFuel fs w env acc effs
def __kayo_fn_eval_fn_call_fuel (fuel : Nat) (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_fn_call sf inst args w tail) with
  | .ret_eval_fn_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_fn_call := @__kayo_fn_eval_fn_call_fuel
def __kayo_fn_eval_fn_call (sf : SealedFn) (inst : (KayoMap String KType)) (args : (List KVal)) (w : EvalWorld) (tail : Bool) : Outcome EvalFlow := __kayo_fn_eval_fn_call_fuel defaultFuel sf inst args w tail
def __kayo_fn_eval_fn_trampoline_fuel (fuel : Nat) (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_fn_trampoline sf args caller_m entry) with
  | .ret_eval_fn_trampoline v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_fn_trampoline := @__kayo_fn_eval_fn_trampoline_fuel
def __kayo_fn_eval_fn_trampoline (sf : SealedFn) (args : (List KVal)) (caller_m : (Option FnMeasure)) (entry : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_fn_trampoline_fuel defaultFuel sf args caller_m entry
def __kayo_fn_eval_forall_list_fuel (fuel : Nat) (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_forall_list xs var_n body is_forall w env) with
  | .ret_eval_forall_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_forall_list := @__kayo_fn_eval_forall_list_fuel
def __kayo_fn_eval_forall_list (xs : (List KVal)) (var_n : String) (body : KExpr) (is_forall : Bool) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_eval_forall_list_fuel defaultFuel xs var_n body is_forall w env
def __kayo_fn_eval_grammar_guard_stmts_fuel (fuel : Nat) (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome Bool := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_grammar_guard_stmts stmts w env) with
  | .ret_eval_grammar_guard_stmts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_grammar_guard_stmts := @__kayo_fn_eval_grammar_guard_stmts_fuel
def __kayo_fn_eval_grammar_guard_stmts (stmts : (List KStmt)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome Bool := __kayo_fn_eval_grammar_guard_stmts_fuel defaultFuel stmts w env
def __kayo_fn_eval_handle_effect_expr_fuel (fuel : Nat) (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_handle_effect_expr inner binds w env) with
  | .ret_eval_handle_effect_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_handle_effect_expr := @__kayo_fn_eval_handle_effect_expr_fuel
def __kayo_fn_eval_handle_effect_expr (inner : KExpr) (binds : (List (String × String))) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_eval_handle_effect_expr_fuel defaultFuel inner binds w env
def __kayo_fn_eval_inst_call_fuel (fuel : Nat) (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_inst_call callee ts args w) with
  | .ret_eval_inst_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_inst_call := @__kayo_fn_eval_inst_call_fuel
def __kayo_fn_eval_inst_call (callee : String) (ts : (List KType)) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_inst_call_fuel defaultFuel callee ts args w
def __kayo_fn_eval_law_call_fuel (fuel : Nat) (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_law_call lb args w) with
  | .ret_eval_law_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_law_call := @__kayo_fn_eval_law_call_fuel
def __kayo_fn_eval_law_call (lb : KLawBody) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_law_call_fuel defaultFuel lb args w
def __kayo_fn_eval_law_runs_fuel (fuel : Nat) (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_law_runs es_l steps pred w) with
  | .ret_eval_law_runs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_law_runs := @__kayo_fn_eval_law_runs_fuel
def __kayo_fn_eval_law_runs (es_l : KListPatElemList) (steps : (List KVal)) (pred : KExpr) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_law_runs_fuel defaultFuel es_l steps pred w
def __kayo_fn_eval_law_steps_pairs_fuel (fuel : Nat) (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_law_steps_pairs steps s1n s2n pred w) with
  | .ret_eval_law_steps_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_law_steps_pairs := @__kayo_fn_eval_law_steps_pairs_fuel
def __kayo_fn_eval_law_steps_pairs (steps : (List KVal)) (s1n : String) (s2n : String) (pred : KExpr) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_law_steps_pairs_fuel defaultFuel steps s1n s2n pred w
def __kayo_fn_eval_list_elems_eff_fuel (fuel : Nat) (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_list_elems_eff es w env effs) with
  | .ret_eval_list_elems_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_list_elems_eff := @__kayo_fn_eval_list_elems_eff_fuel
def __kayo_fn_eval_list_elems_eff (es : (List KListElem)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome ((Except EvalFlow (List KVal)) × (KayoMap String KVal)) := __kayo_fn_eval_list_elems_eff_fuel defaultFuel es w env effs
def __kayo_fn_eval_list_filter_loop_fuel (fuel : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_list_filter_loop xs cl w acc) with
  | .ret_eval_list_filter_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_list_filter_loop := @__kayo_fn_eval_list_filter_loop_fuel
def __kayo_fn_eval_list_filter_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := __kayo_fn_eval_list_filter_loop_fuel defaultFuel xs cl w acc
def __kayo_fn_eval_list_filter_map_loop_fuel (fuel : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_list_filter_map_loop xs cl w acc) with
  | .ret_eval_list_filter_map_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_list_filter_map_loop := @__kayo_fn_eval_list_filter_map_loop_fuel
def __kayo_fn_eval_list_filter_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := __kayo_fn_eval_list_filter_map_loop_fuel defaultFuel xs cl w acc
def __kayo_fn_eval_list_fold_loop_fuel (fuel : Nat) (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_list_fold_loop xs acc cl w) with
  | .ret_eval_list_fold_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_list_fold_loop := @__kayo_fn_eval_list_fold_loop_fuel
def __kayo_fn_eval_list_fold_loop (xs : (List KVal)) (acc : KVal) (cl : KVal) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_list_fold_loop_fuel defaultFuel xs acc cl w
def __kayo_fn_eval_list_map_loop_fuel (fuel : Nat) (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_list_map_loop xs cl w acc) with
  | .ret_eval_list_map_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_list_map_loop := @__kayo_fn_eval_list_map_loop_fuel
def __kayo_fn_eval_list_map_loop (xs : (List KVal)) (cl : KVal) (w : EvalWorld) (acc : (List KVal)) : Outcome EvalFlow := __kayo_fn_eval_list_map_loop_fuel defaultFuel xs cl w acc
def __kayo_fn_eval_machine_init_eff_fuel (fuel : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_machine_init_eff mname ts fs w env effs) with
  | .ret_eval_machine_init_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_machine_init_eff := @__kayo_fn_eval_machine_init_eff_fuel
def __kayo_fn_eval_machine_init_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_machine_init_eff_fuel defaultFuel mname ts fs w env effs
def __kayo_fn_eval_machine_or_compose_run_fuel (fuel : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_machine_or_compose_run mname ts fm handle_arms w env) with
  | .ret_eval_machine_or_compose_run v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_machine_or_compose_run := @__kayo_fn_eval_machine_or_compose_run_fuel
def __kayo_fn_eval_machine_or_compose_run (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_eval_machine_or_compose_run_fuel defaultFuel mname ts fm handle_arms w env
def __kayo_fn_eval_machine_run_eff_fuel (fuel : Nat) (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_machine_run_eff mname ts fs arms w env effs) with
  | .ret_eval_machine_run_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_machine_run_eff := @__kayo_fn_eval_machine_run_eff_fuel
def __kayo_fn_eval_machine_run_eff (mname : String) (ts : (List KType)) (fs : (List KFieldInit)) (arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_machine_run_eff_fuel defaultFuel mname ts fs arms w env effs
def __kayo_fn_eval_map_map_step_pure_fuel (fuel : Nat) (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_map_map_step_pure entries cl w new_map outputs) with
  | .ret_eval_map_map_step_pure v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_map_map_step_pure := @__kayo_fn_eval_map_map_step_pure_fuel
def __kayo_fn_eval_map_map_step_pure (entries : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (new_map : (KayoMap KVal KVal)) (outputs : (List KVal)) : Outcome EvalFlow := __kayo_fn_eval_map_map_step_pure_fuel defaultFuel entries cl w new_map outputs
def __kayo_fn_eval_map_reduce_by_key_loop_fuel (fuel : Nat) (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_map_reduce_by_key_loop es init_v cl w acc) with
  | .ret_eval_map_reduce_by_key_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_map_reduce_by_key_loop := @__kayo_fn_eval_map_reduce_by_key_loop_fuel
def __kayo_fn_eval_map_reduce_by_key_loop (es : (List KVal)) (init_v : KVal) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : Outcome EvalFlow := __kayo_fn_eval_map_reduce_by_key_loop_fuel defaultFuel es init_v cl w acc
def __kayo_fn_eval_map_retain_loop_fuel (fuel : Nat) (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_map_retain_loop es cl w acc) with
  | .ret_eval_map_retain_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_map_retain_loop := @__kayo_fn_eval_map_retain_loop_fuel
def __kayo_fn_eval_map_retain_loop (es : (List (KVal × KVal))) (cl : KVal) (w : EvalWorld) (acc : (KayoMap KVal KVal)) : Outcome EvalFlow := __kayo_fn_eval_map_retain_loop_fuel defaultFuel es cl w acc
def __kayo_fn_eval_match_arms_eff_fuel (fuel : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_match_arms_eff arms scr w env effs) with
  | .ret_eval_match_arms_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_match_arms_eff := @__kayo_fn_eval_match_arms_eff_fuel
def __kayo_fn_eval_match_arms_eff (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_match_arms_eff_fuel defaultFuel arms scr w env effs
def __kayo_fn_eval_pool_map_step_pure_fuel (fuel : Nat) (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_pool_map_step_pure pm next_id entries cl w new_items outputs) with
  | .ret_eval_pool_map_step_pure v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_pool_map_step_pure := @__kayo_fn_eval_pool_map_step_pure_fuel
def __kayo_fn_eval_pool_map_step_pure (pm : String) (next_id : Int) (entries : (List (Int × KVal))) (cl : KVal) (w : EvalWorld) (new_items : (KayoMap Int KVal)) (outputs : (List KVal)) : Outcome EvalFlow := __kayo_fn_eval_pool_map_step_pure_fuel defaultFuel pm next_id entries cl w new_items outputs
def __kayo_fn_eval_qual_call_dispatch_fuel (fuel : Nat) (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_qual_call_dispatch ns op args w effs) with
  | .ret_eval_qual_call_dispatch v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_qual_call_dispatch := @__kayo_fn_eval_qual_call_dispatch_fuel
def __kayo_fn_eval_qual_call_dispatch (ns : String) (op : String) (args : (List KVal)) (w : EvalWorld) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_qual_call_dispatch_fuel defaultFuel ns op args w effs
def __kayo_fn_eval_rule_where_eff_fuel (fuel : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) : Outcome (WhereOutcome × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_rule_where_eff b w env emitted effs) with
  | .ret_eval_rule_where_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_rule_where_eff := @__kayo_fn_eval_rule_where_eff_fuel
def __kayo_fn_eval_rule_where_eff (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (emitted : KVal) (effs : (KayoMap String KVal)) : Outcome (WhereOutcome × (KayoMap String KVal)) := __kayo_fn_eval_rule_where_eff_fuel defaultFuel b w env emitted effs
def __kayo_fn_eval_self_tail_call_fuel (fuel : Nat) (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_self_tail_call callee args w) with
  | .ret_eval_self_tail_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_self_tail_call := @__kayo_fn_eval_self_tail_call_fuel
def __kayo_fn_eval_self_tail_call (callee : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_self_tail_call_fuel defaultFuel callee args w
def __kayo_fn_eval_state_expr_eff_fuel (fuel : Nat) (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_state_expr_eff se sm w env effs) with
  | .ret_eval_state_expr_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_state_expr_eff := @__kayo_fn_eval_state_expr_eff_fuel
def __kayo_fn_eval_state_expr_eff (se : KStateExpr) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_state_expr_eff_fuel defaultFuel se sm w env effs
def __kayo_fn_eval_state_match_arms_eff_fuel (fuel : Nat) (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_state_match_arms_eff arms sv sm w env effs) with
  | .ret_eval_state_match_arms_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_state_match_arms_eff := @__kayo_fn_eval_state_match_arms_eff_fuel
def __kayo_fn_eval_state_match_arms_eff (arms : (List KStateMatchArm)) (sv : KVal) (sm : SealedMachine) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) : Outcome (EvalFlow × (KayoMap String KVal)) := __kayo_fn_eval_state_match_arms_eff_fuel defaultFuel arms sv sm w env effs
def __kayo_fn_eval_submachine_method_call_fuel (fuel : Nat) (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_submachine_method_call sub_val rname args w) with
  | .ret_eval_submachine_method_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_submachine_method_call := @__kayo_fn_eval_submachine_method_call_fuel
def __kayo_fn_eval_submachine_method_call (sub_val : KVal) (rname : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_submachine_method_call_fuel defaultFuel sub_val rname args w
def __kayo_fn_eval_trace_method_call_fuel (fuel : Nat) (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_trace_method_call rv mname args w) with
  | .ret_eval_trace_method_call v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_trace_method_call := @__kayo_fn_eval_trace_method_call_fuel
def __kayo_fn_eval_trace_method_call (rv : KVal) (mname : String) (args : (List KVal)) (w : EvalWorld) : Outcome EvalFlow := __kayo_fn_eval_trace_method_call_fuel defaultFuel rv mname args w
def __kayo_fn_eval_where_guard_fuel (fuel : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except String (Option (KayoMap String KVal))) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_eval_where_guard b w env) with
  | .ret_eval_where_guard v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_where_guard := @__kayo_fn_eval_where_guard_fuel
def __kayo_fn_eval_where_guard (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except String (Option (KayoMap String KVal))) := __kayo_fn_eval_where_guard_fuel defaultFuel b w env
def __kayo_fn_invoke_effect_handler_fuel (fuel : Nat) (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) : Outcome (Except EvalFlow (KVal × KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_invoke_effect_handler h_val op args w) with
  | .ret_invoke_effect_handler v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_invoke_effect_handler := @__kayo_fn_invoke_effect_handler_fuel
def __kayo_fn_invoke_effect_handler (h_val : KVal) (op : String) (args : (List KVal)) (w : EvalWorld) : Outcome (Except EvalFlow (KVal × KVal)) := __kayo_fn_invoke_effect_handler_fuel defaultFuel h_val op args w
def __kayo_fn_machine_run_loop_fuel (fuel : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_machine_run_loop sm steps cur_step handle_arms w env budget) with
  | .ret_machine_run_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_machine_run_loop := @__kayo_fn_machine_run_loop_fuel
def __kayo_fn_machine_run_loop (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) : Outcome EvalFlow := __kayo_fn_machine_run_loop_fuel defaultFuel sm steps cur_step handle_arms w env budget
def __kayo_fn_obj_apply_guarded_rule_fuel (fuel : Nat) (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) : Outcome (List (KVal × UInt64)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_apply_guarded_rule r popped end_pos param_env w) with
  | .ret_obj_apply_guarded_rule v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_apply_guarded_rule := @__kayo_fn_obj_apply_guarded_rule_fuel
def __kayo_fn_obj_apply_guarded_rule (r : CfgRule) (popped : (List KVal)) (end_pos : UInt64) (param_env : (KayoMap String KVal)) (w : EvalWorld) : Outcome (List (KVal × UInt64)) := __kayo_fn_obj_apply_guarded_rule_fuel defaultFuel r popped end_pos param_env w
def __kayo_fn_obj_extend_left_rec_fuel (fuel : Nat) (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_extend_left_rec g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st) with
  | .ret_obj_extend_left_rec v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_extend_left_rec := @__kayo_fn_obj_extend_left_rec_fuel
def __kayo_fn_obj_extend_left_rec (g : ObjGrammar) (nt : String) (is_helper : Bool) (cur_params : (List KVal)) (param_env : (KayoMap String KVal)) (lr_rules : (List CfgRule)) (cur_val : KVal) (cur_pos : UInt64) (toks : (List String)) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (out : (List (KVal × UInt64))) (emitted_pos : (KayoSet UInt64)) (visited_pos : (KayoSet UInt64)) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List (KVal × UInt64)) × ((KayoSet UInt64) × ((KayoSet UInt64) × GuardMemo))) := __kayo_fn_obj_extend_left_rec_fuel defaultFuel g nt is_helper cur_params param_env lr_rules cur_val cur_pos toks w active out emitted_pos visited_pos cur_depth st
def __kayo_fn_obj_parse_guarded_nt_fuel (fuel : Nat) (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List (KVal × UInt64)) × GuardMemo) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_parse_guarded_nt g nt param_vals toks pos w active cur_depth st) with
  | .ret_obj_parse_guarded_nt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_parse_guarded_nt := @__kayo_fn_obj_parse_guarded_nt_fuel
def __kayo_fn_obj_parse_guarded_nt (g : ObjGrammar) (nt : String) (param_vals : (List KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List (KVal × UInt64)) × GuardMemo) := __kayo_fn_obj_parse_guarded_nt_fuel defaultFuel g nt param_vals toks pos w active cur_depth st
def __kayo_fn_obj_parse_guarded_seq_fuel (fuel : Nat) (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List ((List KVal) × UInt64)) × GuardMemo) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_parse_guarded_seq g cur_params syms binds sym_idx env toks pos w active cur_depth st) with
  | .ret_obj_parse_guarded_seq v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_parse_guarded_seq := @__kayo_fn_obj_parse_guarded_seq_fuel
def __kayo_fn_obj_parse_guarded_seq (g : ObjGrammar) (cur_params : (List KVal)) (syms : (List CfgSym)) (binds : (List (String × UInt64))) (sym_idx : UInt64) (env : (KayoMap String KVal)) (toks : (List String)) (pos : UInt64) (w : EvalWorld) (active : (KayoSet (String × ((List KVal) × UInt64)))) (cur_depth : UInt64) (st : GuardMemo) : Outcome ((List ((List KVal) × UInt64)) × GuardMemo) := __kayo_fn_obj_parse_guarded_seq_fuel defaultFuel g cur_params syms binds sym_idx env toks pos w active cur_depth st
def __kayo_fn_obj_parse_str_world_fuel (fuel : Nat) (g : ObjGrammar) (src : String) (w : EvalWorld) : Outcome (Except String (Option KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_parse_str_world g src w) with
  | .ret_obj_parse_str_world v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_parse_str_world := @__kayo_fn_obj_parse_str_world_fuel
def __kayo_fn_obj_parse_str_world (g : ObjGrammar) (src : String) (w : EvalWorld) : Outcome (Except String (Option KVal)) := __kayo_fn_obj_parse_str_world_fuel defaultFuel g src w
def __kayo_fn_obj_parse_tokens_world_fuel (fuel : Nat) (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) : Outcome (Except String (Option KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_obj_parse_tokens_world g toks w) with
  | .ret_obj_parse_tokens_world v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_obj_parse_tokens_world := @__kayo_fn_obj_parse_tokens_world_fuel
def __kayo_fn_obj_parse_tokens_world (g : ObjGrammar) (toks : (List String)) (w : EvalWorld) : Outcome (Except String (Option KVal)) := __kayo_fn_obj_parse_tokens_world_fuel defaultFuel g toks w
def __kayo_fn_run_fn_body_fuel (fuel : Nat) (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome EvalFlow := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_run_fn_body sf w fenv) with
  | .ret_run_fn_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_run_fn_body := @__kayo_fn_run_fn_body_fuel
def __kayo_fn_run_fn_body (sf : SealedFn) (w : EvalWorld) (fenv : (KayoMap String KVal)) : Outcome EvalFlow := __kayo_fn_run_fn_body_fuel defaultFuel sf w fenv
def __kayo_fn_try_auto_rules_fuel (fuel : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) : Outcome RuleFireResult := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_try_auto_rules sm rls cur_step w) with
  | .ret_try_auto_rules v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_auto_rules := @__kayo_fn_try_auto_rules_fuel
def __kayo_fn_try_auto_rules (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) : Outcome RuleFireResult := __kayo_fn_try_auto_rules_fuel defaultFuel sm rls cur_step w
def __kayo_fn_try_fire_rule_fuel (fuel : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) : Outcome RuleFireResult := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_try_fire_rule sm r args cur_step w) with
  | .ret_try_fire_rule v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_fire_rule := @__kayo_fn_try_fire_rule_fuel
def __kayo_fn_try_fire_rule (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) : Outcome RuleFireResult := __kayo_fn_try_fire_rule_fuel defaultFuel sm r args cur_step w
def __kayo_fn_try_fire_rule_eff_fuel (fuel : Nat) (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) : Outcome (RuleFireResult × (KayoMap String KVal)) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_try_fire_rule_eff sm r args cur_step w effs) with
  | .ret_try_fire_rule_eff v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_fire_rule_eff := @__kayo_fn_try_fire_rule_eff_fuel
def __kayo_fn_try_fire_rule_eff (sm : SealedMachine) (r : SealedRule) (args : (List KVal)) (cur_step : KVal) (w : EvalWorld) (effs : (KayoMap String KVal)) : Outcome (RuleFireResult × (KayoMap String KVal)) := __kayo_fn_try_fire_rule_eff_fuel defaultFuel sm r args cur_step w effs
def __kayo_fn_try_run_handle_arms_fuel (fuel : Nat) (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome RuleFireResult := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_try_run_handle_arms sm arms cur_step w env) with
  | .ret_try_run_handle_arms v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_run_handle_arms := @__kayo_fn_try_run_handle_arms_fuel
def __kayo_fn_try_run_handle_arms (sm : SealedMachine) (arms : (List KHandleArm)) (cur_step : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome RuleFireResult := __kayo_fn_try_run_handle_arms_fuel defaultFuel sm arms cur_step w env
def __kayo_fn_try_temporal_pairs_fuel (fuel : Nat) (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except String (Option (KayoMap String KVal))) := do
  match ← runFuel kayo_apply_rule_writes_eff_step fuel (.call_try_temporal_pairs steps i j n s1n midn s2n wh w env) with
  | .ret_try_temporal_pairs v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_try_temporal_pairs := @__kayo_fn_try_temporal_pairs_fuel
def __kayo_fn_try_temporal_pairs (steps : (List KVal)) (i : UInt64) (j : UInt64) (n : UInt64) (s1n : String) (midn : String) (s2n : String) (wh : (Option KBlock)) (w : EvalWorld) (env : (KayoMap String KVal)) : Outcome (Except String (Option (KayoMap String KVal))) := __kayo_fn_try_temporal_pairs_fuel defaultFuel steps i j n s1n midn s2n wh w env
end
def __kayo_fn_collect_eval_variant_names (vs : (List KVariantDecl)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match vs with | [] => (pure acc) | (v :: rest) => (do let __k_arg_1 ← (do let __k_e_0 ← (KayoLift.kLift (__kayo_fn_eval_variant_name v)); pure (KayoSet.insert acc __k_e_0)); KayoLift.kLift (__kayo_fn_collect_eval_variant_names rest __k_arg_1)))
def __kayo_fn_field_decl_names (fs : (List KFieldDecl)) : (List String) :=
  Id.run ((do let __k_fl_0 ← (pure fs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let f := __fold_el_1; (do let __k_e_3 ← (match f with | (KFieldDecl.Field n _) => (pure n)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1) : Id (List String))
def __kayo_fn_decl_variant_shapes (vs : (List KVariantDecl)) : KayoRes (List (String × (List String))) :=
  (do let __k_fl_0 ← (pure vs); let __k_fi_1 ← (pure ([] : List (String × (List String)))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_e_4 ← (match v with | (KVariantDecl.Struct n ds) | (KVariantDecl.TermStruct n ds) => (pure (n, (__kayo_fn_field_decl_names ds))) | other => (do let __k_t1_3 ← (KayoLift.kLift (__kayo_fn_eval_variant_name other)); pure (__k_t1_3, ([] : List String)))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
def __kayo_fn_find_decreases_attr (attrs : (List KAttr)) : KayoRes (Option KExpr) :=
  (match attrs with | [] => (pure Option.none) | ((KAttr.Decreases e) :: _) => (pure (Option.some e)) | (_ :: rest) => (KayoLift.kLift (__kayo_fn_find_decreases_attr rest)))
@[expose] section
inductive kayo_mark_self_tail_blockIn where
  | call_mark_self_tail_block (f : String) (b : KBlock)
  | call_mark_self_tail_expr (f : String) (e : KExpr)
inductive kayo_mark_self_tail_blockOut where
  | ret_mark_self_tail_block : KBlock → kayo_mark_self_tail_blockOut
  | ret_mark_self_tail_expr : KExpr → kayo_mark_self_tail_blockOut
abbrev __kayo_req_mark_self_tail_block {ε : Type} (f : String) (b : KBlock) : KayoBody kayo_mark_self_tail_blockIn kayo_mark_self_tail_blockOut ε KBlock :=
  KayoBody.bind (KayoBody.request (.call_mark_self_tail_block f b)) fun
    | .ret_mark_self_tail_block v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_mark_self_tail_expr {ε : Type} (f : String) (e : KExpr) : KayoBody kayo_mark_self_tail_blockIn kayo_mark_self_tail_blockOut ε KExpr :=
  KayoBody.bind (KayoBody.request (.call_mark_self_tail_expr f e)) fun
    | .ret_mark_self_tail_expr v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_mark_self_tail_block (f : String) (b : KBlock) : KayoBody kayo_mark_self_tail_blockIn kayo_mark_self_tail_blockOut Empty KBlock :=
  (match b with | (KBlock.Empty ) => (pure KBlock.Empty) | (KBlock.Tail e) => (do let __k_ca_0 ← ((__kayo_req_mark_self_tail_expr f e)); pure (KBlock.Tail __k_ca_0)) | (KBlock.ExprSeq e rest) => (do let __k_ca_1 ← ((__kayo_req_mark_self_tail_block f rest)); pure (KBlock.ExprSeq e __k_ca_1)) | (KBlock.StmtSeq (KStmt.Requires _) _) => (pure b) | (KBlock.StmtSeq s rest) => (do let __k_ca_2 ← ((__kayo_req_mark_self_tail_block f rest)); pure (KBlock.StmtSeq s __k_ca_2)))
def __kayo_body_mark_self_tail_expr (f : String) (e : KExpr) : KayoBody kayo_mark_self_tail_blockIn kayo_mark_self_tail_blockOut Empty KExpr :=
  (match e with | (KExpr.Call g args) => (if (g == f) then (pure (KExpr.Call (KayoConcat.kConcat (__kayo_fn_tail_marker ) g) args)) else (pure e)) | (KExpr.If c tb el) => (do let __k_ca_0 ← ((__kayo_req_mark_self_tail_block f tb)); let __k_ca_2 ← (match el with | (Option.some x) => (do let __k_arg_1 ← ((__kayo_req_mark_self_tail_expr f x)); pure (Option.some __k_arg_1)) | Option.none => (pure Option.none)); pure (KExpr.If c __k_ca_0 __k_ca_2)) | (KExpr.Match c arms) => (do let __k_ca_8 ← (do let __k_fl_3 ← (pure arms); let __k_fi_4 ← (pure ([] : List KMatchArm)); __k_fl_3.foldlM (fun __fold_acc_0 __fold_el_1 => (let arm := __fold_el_1; (do let __k_e_7 ← (match arm with | (KMatchArm.Arm p wh rhs) => (do let __k_ca_6 ← ((__kayo_req_mark_self_tail_expr f rhs)); pure (KMatchArm.Arm p wh __k_ca_6))); pure (__fold_acc_0 ++ [__k_e_7])))) __k_fi_4); pure (KExpr.Match c __k_ca_8)) | (KExpr.Inst ts target) => (do let __k_ca_9 ← ((__kayo_req_mark_self_tail_expr f target)); pure (KExpr.Inst ts __k_ca_9)) | (KExpr.Turbofish n ts tail) => ((__kayo_req_mark_self_tail_expr f (__kayo_fn_turbofish_inst n ts tail))) | (KExpr.Block b) => (do let __k_ca_10 ← ((__kayo_req_mark_self_tail_block f b)); pure (KExpr.Block __k_ca_10)) | (KExpr.Let p t v body) => (do let __k_ca_11 ← ((__kayo_req_mark_self_tail_expr f body)); pure (KExpr.Let p t v __k_ca_11)) | _ => (pure e))
def kayo_mark_self_tail_block_body : kayo_mark_self_tail_blockIn → KayoBody kayo_mark_self_tail_blockIn kayo_mark_self_tail_blockOut Empty kayo_mark_self_tail_blockOut
  | .call_mark_self_tail_block f b => do let v ← __kayo_body_mark_self_tail_block f b; pure (.ret_mark_self_tail_block v)
  | .call_mark_self_tail_expr f e => do let v ← __kayo_body_mark_self_tail_expr f e; pure (.ret_mark_self_tail_expr v)
def kayo_mark_self_tail_block_step (r : kayo_mark_self_tail_blockIn → Outcome kayo_mark_self_tail_blockOut) (s : kayo_mark_self_tail_blockIn) := (kayo_mark_self_tail_block_body s).run r
theorem kayo_mark_self_tail_block_fuel_mono : FuelMono (runFuel kayo_mark_self_tail_block_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_mark_self_tail_block_body)
theorem kayo_mark_self_tail_block_step_eq (__r : kayo_mark_self_tail_blockIn → Outcome kayo_mark_self_tail_blockOut) (f : String) (b : KBlock) :
    kayo_mark_self_tail_block_step __r (.call_mark_self_tail_block f b) =
      KayoProg.run (do let v ← __kayo_body_mark_self_tail_block f b; pure (.ret_mark_self_tail_block v)) __r := rfl
abbrev kayo_mark_self_tail_exprIn := kayo_mark_self_tail_blockIn
abbrev kayo_mark_self_tail_exprOut := kayo_mark_self_tail_blockOut
abbrev kayo_mark_self_tail_expr_step := kayo_mark_self_tail_block_step
theorem kayo_mark_self_tail_expr_fuel_mono : FuelMono (runFuel kayo_mark_self_tail_expr_step) := kayo_mark_self_tail_block_fuel_mono
theorem kayo_mark_self_tail_expr_step_eq (__r : kayo_mark_self_tail_blockIn → Outcome kayo_mark_self_tail_blockOut) (f : String) (e : KExpr) :
    kayo_mark_self_tail_expr_step __r (.call_mark_self_tail_expr f e) =
      KayoProg.run (do let v ← __kayo_body_mark_self_tail_expr f e; pure (.ret_mark_self_tail_expr v)) __r := rfl
def __kayo_fn_mark_self_tail_block_fuel (fuel : Nat) (f : String) (b : KBlock) : Outcome KBlock := do
  match ← runFuel kayo_mark_self_tail_block_step fuel (.call_mark_self_tail_block f b) with
  | .ret_mark_self_tail_block v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_mark_self_tail_block := @__kayo_fn_mark_self_tail_block_fuel
def __kayo_fn_mark_self_tail_block (f : String) (b : KBlock) : Outcome KBlock := __kayo_fn_mark_self_tail_block_fuel defaultFuel f b
def __kayo_fn_mark_self_tail_expr_fuel (fuel : Nat) (f : String) (e : KExpr) : Outcome KExpr := do
  match ← runFuel kayo_mark_self_tail_block_step fuel (.call_mark_self_tail_expr f e) with
  | .ret_mark_self_tail_expr v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_mark_self_tail_expr := @__kayo_fn_mark_self_tail_expr_fuel
def __kayo_fn_mark_self_tail_expr (f : String) (e : KExpr) : Outcome KExpr := __kayo_fn_mark_self_tail_expr_fuel defaultFuel f e
end
def __kayo_fn_eval_variant_terminal (v : KVariantDecl) : Bool :=
  Id.run ((match v with | (KVariantDecl.TermUnit _) | (KVariantDecl.TermTuple _ _) | (KVariantDecl.TermStruct _ _) => (pure true) | _ => (pure false)) : Id Bool)
def __kayo_fn_collect_eval_terms (vs : (List KVariantDecl)) (acc : (KayoSet String)) : KayoRes (KayoSet String) :=
  (match vs with | [] => (pure acc) | (v :: rest) => (do let __k_lv_1 ← (if (__kayo_fn_eval_variant_terminal v) then (do let __k_e_0 ← (KayoLift.kLift (__kayo_fn_eval_variant_name v)); pure (KayoSet.insert acc __k_e_0)) else (pure acc)); (let a2 := __k_lv_1; (KayoLift.kLift (__kayo_fn_collect_eval_terms rest a2)))))
@[expose] section
inductive kayo_expand_eval_tapes_roIn where
  | call_expand_eval_tapes_ro (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String))
inductive kayo_expand_eval_tapes_roOut where
  | ret_expand_eval_tapes_ro : ((KayoMap String KType) × (KayoSet String)) → kayo_expand_eval_tapes_roOut
abbrev __kayo_req_expand_eval_tapes_ro {ε : Type} (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) : KayoBody kayo_expand_eval_tapes_roIn kayo_expand_eval_tapes_roOut ε ((KayoMap String KType) × (KayoSet String)) :=
  KayoBody.bind (KayoBody.request (.call_expand_eval_tapes_ro ts groups acc ro)) fun
    | .ret_expand_eval_tapes_ro v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expand_eval_tapes_ro (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) : KayoBody kayo_expand_eval_tapes_roIn kayo_expand_eval_tapes_roOut Empty ((KayoMap String KType) × (KayoSet String)) :=
  (match ts with | [] => (pure (acc, ro)) | (t :: rest) => (do let __k_lv_0 ← (match t with | (KTapeDecl.Rw n ty) => (pure ((KayoMap.insert acc n ty), ro)) | (KTapeDecl.Ro n ty) => (pure ((KayoMap.insert acc n ty), (KayoSet.insert ro n))) | (KTapeDecl.Spread g) => ((__kayo_req_expand_eval_tapes_ro (KayoMap.getOr groups g ([] : List KTapeDecl)) groups acc ro))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let acc2 := __k_p1_1; (let ro2 := __k_p2_2; ((__kayo_req_expand_eval_tapes_ro rest groups acc2 ro2)))))))
def kayo_expand_eval_tapes_ro_body : kayo_expand_eval_tapes_roIn → KayoBody kayo_expand_eval_tapes_roIn kayo_expand_eval_tapes_roOut Empty kayo_expand_eval_tapes_roOut
  | .call_expand_eval_tapes_ro ts groups acc ro => do let v ← __kayo_body_expand_eval_tapes_ro ts groups acc ro; pure (.ret_expand_eval_tapes_ro v)
def kayo_expand_eval_tapes_ro_step (r : kayo_expand_eval_tapes_roIn → Outcome kayo_expand_eval_tapes_roOut) (s : kayo_expand_eval_tapes_roIn) := (kayo_expand_eval_tapes_ro_body s).run r
theorem kayo_expand_eval_tapes_ro_fuel_mono : FuelMono (runFuel kayo_expand_eval_tapes_ro_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expand_eval_tapes_ro_body)
def __kayo_fn_expand_eval_tapes_ro_fuel (fuel : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) : Outcome ((KayoMap String KType) × (KayoSet String)) := do
  match ← runFuel kayo_expand_eval_tapes_ro_step fuel (.call_expand_eval_tapes_ro ts groups acc ro) with
  | .ret_expand_eval_tapes_ro v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expand_eval_tapes_ro := @__kayo_fn_expand_eval_tapes_ro_fuel
def __kayo_fn_expand_eval_tapes_ro (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) : Outcome ((KayoMap String KType) × (KayoSet String)) := __kayo_fn_expand_eval_tapes_ro_fuel defaultFuel ts groups acc ro
end
def __kayo_fn_seal_machine_items (items : (List KMachineItem)) (groups : (KayoMap String (List KTapeDecl))) (tps : (KayoMap String KType)) (ro_tps : (KayoSet String)) (sts : (List KVariantDecl)) (terms : (KayoSet String)) (rls : (List SealedRule)) : Outcome ((KayoMap String KType) × ((KayoSet String) × ((List KVariantDecl) × ((KayoSet String) × (List SealedRule))))) :=
  ((match items with | [] => (pure (tps, (ro_tps, (sts, (terms, rls))))) | (it :: rest) => (match it with | (KMachineItem.Tapes ts) => (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_expand_eval_tapes_ro ts groups tps ro_tps)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let tps2 := __k_p1_1; (let ro2 := __k_p2_2; (KayoBody.lift (__kayo_fn_seal_machine_items rest groups tps2 ro2 sts terms rls)))))) | (KMachineItem.States vs) => (do let __k_arg_3 ← (KayoLift.kLift (__kayo_fn_collect_eval_terms vs terms)); KayoBody.lift (__kayo_fn_seal_machine_items rest groups tps ro_tps vs __k_arg_3 rls)) | (KMachineItem.Rule rd) => (do let __k_lv_4 ← (match rd with | (KRuleDecl.Rule n ps rt b w) => (pure (n, (ps, (rt, (b, w))))) | (KRuleDecl.Pure n ps rt e) => (pure (n, (ps, (rt, ((KRuleBody.Plain ([] : List KTapeDiff)), (Option.some (KBlock.Tail e)))))))); (let __k_p1_12 := (__k_lv_4).1; let __k_p2_13 := (__k_lv_4).2; (let rn := __k_p1_12; (let __k_p1_14 := (__k_p2_13).1; let __k_p2_15 := (__k_p2_13).2; (let opt_ps := __k_p1_14; (let __k_p1_16 := (__k_p2_15).1; let __k_p2_17 := (__k_p2_15).2; (let ret_ty := __k_p1_16; (let __k_p1_18 := (__k_p2_17).1; let __k_p2_19 := (__k_p2_17).2; (let rb := __k_p1_18; (let wh := __k_p2_19; (do let __k_lv_5 ← (match opt_ps with | (Option.some (KOptRuleParams.Params pl)) => (pure (true, pl)) | Option.none => (pure (false, ([] : List KParam)))); (let __k_p1_10 := (__k_lv_5).1; let __k_p2_11 := (__k_lv_5).2; (let has_ps := __k_p1_10; (let ps_vec := __k_p2_11; (do let __k_lv_9 ← (do let __k_sf_6 ← (KayoLift.kLift (__kayo_fn_rule_body_trans rb)); let __k_sf_7 ← (KayoLift.kLift (__kayo_fn_rule_body_diffs rb)); let __k_sf_8 ← (KayoLift.kLift (__kayo_fn_rule_guarded rb wh)); pure ({ name := rn, has_params := has_ps, params := ps_vec, ret_ty := ret_ty, trans := __k_sf_6, diffs := __k_sf_7, wh := wh, guarded := __k_sf_8 } : SealedRule)); (let sr := __k_lv_9; (KayoBody.lift (__kayo_fn_seal_machine_items rest groups tps ro_tps sts terms (rls ++ [sr]))))))))))))))))))))) : KayoBody Unit Unit Empty ((KayoMap String KType) × ((KayoSet String) × ((List KVariantDecl) × ((KayoSet String) × (List SealedRule)))))).run (fun _ => .timeout)
def __kayo_fn_build_eval_world (items : (List KTopItem)) (w : EvalWorld) : Outcome (Except String EvalWorld) :=
  ((match items with | [] => (pure (Except.ok w)) | (item :: rest) => (do let __k_lv_43 ← (match item with | (KTopItem.Struct n _ fs) | (KTopItem.LinearStruct n _ fs) | (KTopItem.AffineStruct n _ fs) => (do let __k_sf_1 ← (do let __k_v_0 ← (KayoLift.kLift (__kayo_fn_field_decls_to_map fs (KayoMap.empty : KayoMap String KType))); pure (KayoMap.insert (w).struct_fields n __k_v_0)); pure ({ w with struct_fields := __k_sf_1, ord := (__kayo_fn_decl_order_add_struct (w).ord n (__kayo_fn_field_decl_names fs)) } : EvalWorld)) | (KTopItem.Enum n _ vs) => (do let __k_sf_3 ← (do let __k_v_2 ← (KayoLift.kLift (__kayo_fn_collect_eval_variant_names vs (KayoSet.empty : KayoSet String))); pure (KayoMap.insert (w).enums n __k_v_2)); let __k_sf_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_decl_variant_shapes vs)); KayoLift.kLift (__kayo_fn_decl_order_add_enum (w).ord n __k_arg_4)); pure ({ w with enums := __k_sf_3, ord := __k_sf_5 } : EvalWorld)) | (KTopItem.Effect n _ _) => (pure ({ w with hooks := (KayoSet.insert (w).hooks n) } : EvalWorld)) | (KTopItem.TapesGroup n ts) => (pure ({ w with tapes_groups := (KayoMap.insert (w).tapes_groups n ts) } : EvalWorld)) | (KTopItem.TokensGroup n ts) => (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_expand_token_decls ts (w).tokens_groups)); (let specs := __k_lv_6; (pure ({ w with tokens_groups := (KayoMap.insert (w).tokens_groups n specs) } : EvalWorld)))) | (KTopItem.Grammar n g_src g_ast ds) => (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_seal_obj_grammar g_src g_ast ds (w).tokens_groups)); (let og := __k_lv_7; (pure ({ w with grammars := (KayoMap.insert (w).grammars n og) } : EvalWorld)))) | (KTopItem.Mapping n a _ arms) => (let sm := ({ src_w := (__kayo_fn_width_from_type a), arms := arms } : SealedMapping); (pure ({ w with mappings := (KayoMap.insert (w).mappings n sm) } : EvalWorld))) | (KTopItem.Fn fd) => (do let __k_lv_9 ← (match fd with | (KFnDecl.Fn a nm g p r rq b) | (KFnDecl.TransparentFn a nm g p r rq b) | (KFnDecl.PartialFn a nm g p r rq b) | (KFnDecl.TransparentPartialFn a nm g p r rq b) => (pure (a, (nm, (g, (p, (r, (rq, b)))))))); (let __k_p1_13 := (__k_lv_9).1; let __k_p2_14 := (__k_lv_9).2; (let attrs := __k_p1_13; (let __k_p1_15 := (__k_p2_14).1; let __k_p2_16 := (__k_p2_14).2; (let n := __k_p1_15; (let __k_p1_17 := (__k_p2_16).1; let __k_p2_18 := (__k_p2_16).2; (let gps := __k_p1_17; (let __k_p1_19 := (__k_p2_18).1; let __k_p2_20 := (__k_p2_18).2; (let pl := __k_p1_19; (let __k_p1_21 := (__k_p2_20).1; let __k_p2_22 := (__k_p2_20).2; (let ret := __k_p1_21; (let __k_p1_23 := (__k_p2_22).1; let __k_p2_24 := (__k_p2_22).2; (let req := __k_p1_23; (let body := __k_p2_24; (do let __k_lv_12 ← (do let __k_sf_10 ← (KayoLift.kLift (__kayo_fn_find_decreases_attr attrs)); let __k_sf_11 ← (KayoBody.lift (__kayo_fn_mark_self_tail_block n body)); pure ({ name := n, generics := (__kayo_fn_v2_generic_params gps), params := pl, ret_ty := ret, req := req, decreases := __k_sf_10, body := __k_sf_11 } : SealedFn)); (let sf := __k_lv_12; (pure ({ w with fns := (KayoMap.insert (w).fns n sf) } : EvalWorld)))))))))))))))))) | (KTopItem.Query n pl ret body) => (pure ({ w with queries := (KayoMap.insert (w).queries n (pl, (ret, body))) } : EvalWorld)) | (KTopItem.Law (KLawDecl.Law n body)) | (KTopItem.Law (KLawDecl.LawUsing n body _)) | (KTopItem.Law (KLawDecl.Premise n body _)) => (pure ({ w with laws := (KayoMap.insert (w).laws n body) } : EvalWorld)) | (KTopItem.Machine md) => (do let __k_lv_25 ← (match md with | (KMachineDecl.Machine _ nm _ _ its) => (pure (nm, (([] : List KGenericParam), its))) | (KMachineDecl.Typed _ nm (KMachineSig.Generic ps) _ _ its) | (KMachineDecl.Typed _ nm (KMachineSig.GenericAbi ps _) _ _ its) => (pure (nm, ((__kayo_fn_v2_generic_params (KGenericParams.Some ps)), its))) | (KMachineDecl.Typed _ nm (KMachineSig.Abi _) _ _ its) => (pure (nm, (([] : List KGenericParam), its)))); (let __k_p1_39 := (__k_lv_25).1; let __k_p2_40 := (__k_lv_25).2; (let mname := __k_p1_39; (let __k_p1_41 := (__k_p2_40).1; let __k_p2_42 := (__k_p2_40).2; (let gps := __k_p1_41; (let mitems := __k_p2_42; (do let __k_lv_26 ← (KayoBody.lift (__kayo_fn_seal_machine_items mitems (w).tapes_groups (KayoMap.empty : KayoMap String KType) (KayoSet.empty : KayoSet String) ([] : List KVariantDecl) (KayoSet.empty : KayoSet String) ([] : List SealedRule))); (let __k_p1_31 := (__k_lv_26).1; let __k_p2_32 := (__k_lv_26).2; (let tps := __k_p1_31; (let __k_p1_33 := (__k_p2_32).1; let __k_p2_34 := (__k_p2_32).2; (let ro_tps := __k_p1_33; (let __k_p1_35 := (__k_p2_34).1; let __k_p2_36 := (__k_p2_34).2; (let sts := __k_p1_35; (let __k_p1_37 := (__k_p2_36).1; let __k_p2_38 := (__k_p2_36).2; (let terms := __k_p1_37; (let rls := __k_p2_38; (let sm := ({ name := mname, generics := gps, state_owner := mname, tps := tps, ro_tps := ro_tps, sts := sts, terminals := terms, rls := rls } : SealedMachine); (do let __k_lv_28 ← (KayoLift.kLift (__kayo_fn_collect_eval_variant_names sts (KayoSet.empty : KayoSet String))); (let m_variants := __k_lv_28; (do let __k_sf_30 ← (do let __k_arg_29 ← (KayoLift.kLift (__kayo_fn_decl_variant_shapes sts)); KayoLift.kLift (__kayo_fn_decl_order_add_enum (w).ord mname __k_arg_29)); pure ({ w with machines := (KayoMap.insert (w).machines mname sm), enums := (KayoMap.insert (w).enums mname m_variants), ord := __k_sf_30 } : EvalWorld))))))))))))))))))))) | _ => (pure w)); (let w2 := __k_lv_43; (KayoBody.lift (__kayo_fn_build_eval_world rest w2))))) : KayoBody Unit Unit Empty (Except String EvalWorld)).run (fun _ => .timeout)
def __kayo_fn_const_steps : Int :=
  (100000 : Int)
def __kayo_fn_empty_eval_world : EvalWorld :=
  Id.run ((pure ({ consts := (KayoMap.empty : KayoMap String KVal), fns := (KayoMap.empty : KayoMap String SealedFn), queries := (KayoMap.empty : KayoMap String ((List KParam) × (KType × KBlock))), laws := (KayoMap.empty : KayoMap String KLawBody), mappings := (KayoMap.empty : KayoMap String SealedMapping), grammars := (KayoMap.empty : KayoMap String ObjGrammar), machines := (KayoMap.empty : KayoMap String SealedMachine), struct_fields := (KayoMap.empty : KayoMap String (KayoMap String KType)), tapes_groups := (KayoMap.empty : KayoMap String (List KTapeDecl)), tokens_groups := (KayoMap.empty : KayoMap String (List ObjTokSpec)), hooks := (KayoSet.empty : KayoSet String), enums := (KayoMap.empty : KayoMap String (KayoSet String)), hook_binds := ([] : List HookEntry), caller_measure := Option.none, generic_args := (KayoMap.empty : KayoMap String KType), in_rule_mode := false, limits := (__kayo_fn_normative_limits ), depth := (0 : Int), const_steps := Option.none, ord := (__kayo_fn_empty_decl_order ) } : EvalWorld)) : Id EvalWorld)
@[expose] section
inductive kayo_eval_constsIn where
  | call_eval_consts (items : (List KTopItem)) (w : EvalWorld)
inductive kayo_eval_constsOut where
  | ret_eval_consts : (Except String EvalWorld) → kayo_eval_constsOut
abbrev __kayo_req_eval_consts {ε : Type} (items : (List KTopItem)) (w : EvalWorld) : KayoBody kayo_eval_constsIn kayo_eval_constsOut ε (Except String EvalWorld) :=
  KayoBody.bind (KayoBody.request (.call_eval_consts items w)) fun
    | .ret_eval_consts v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_eval_consts (items : (List KTopItem)) (w : EvalWorld) : KayoBody kayo_eval_constsIn kayo_eval_constsOut Empty (Except String EvalWorld) :=
  (match items with | ((KTopItem.Const n ty val_e) :: rest) => (do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_resolve_literals val_e (Option.some ty))); KayoBody.lift (__kayo_fn_eval_expr __k_arg_0 ({ w with const_steps := (Option.some (__kayo_fn_const_steps )) } : EvalWorld) (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_1 with | (EvalFlow.Ok v) => (do let __k_arg_4 ← (do let __k_sf_3 ← (do let __k_v_2 ← (KayoBody.lift (__kayo_fn_coerce_val_type ty v)); pure (KayoMap.insert (w).consts n __k_v_2)); pure ({ w with consts := __k_sf_3 } : EvalWorld)); (__kayo_req_eval_consts rest __k_arg_4)) | _ => (pure (Except.error "const-eval-refused")))) | _ => (pure (Except.ok w)))
def kayo_eval_consts_body : kayo_eval_constsIn → KayoBody kayo_eval_constsIn kayo_eval_constsOut Empty kayo_eval_constsOut
  | .call_eval_consts items w => do let v ← __kayo_body_eval_consts items w; pure (.ret_eval_consts v)
def kayo_eval_consts_step (r : kayo_eval_constsIn → Outcome kayo_eval_constsOut) (s : kayo_eval_constsIn) := (kayo_eval_consts_body s).run r
theorem kayo_eval_consts_fuel_mono : FuelMono (runFuel kayo_eval_consts_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_eval_consts_body)
def __kayo_fn_eval_consts_fuel (fuel : Nat) (items : (List KTopItem)) (w : EvalWorld) : Outcome (Except String EvalWorld) := do
  match ← runFuel kayo_eval_consts_step fuel (.call_eval_consts items w) with
  | .ret_eval_consts v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_consts := @__kayo_fn_eval_consts_fuel
def __kayo_fn_eval_consts (items : (List KTopItem)) (w : EvalWorld) : Outcome (Except String EvalWorld) := __kayo_fn_eval_consts_fuel defaultFuel items w
end
@[expose] section
inductive kayo_eval_field_initsIn where
  | call_eval_field_inits (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal))
inductive kayo_eval_field_initsOut where
  | ret_eval_field_inits : (Except EvalFlow (KayoMap String KVal)) → kayo_eval_field_initsOut
abbrev __kayo_req_eval_field_inits {ε : Type} (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) : KayoBody kayo_eval_field_initsIn kayo_eval_field_initsOut ε (Except EvalFlow (KayoMap String KVal)) :=
  KayoBody.bind (KayoBody.request (.call_eval_field_inits fs w env acc)) fun
    | .ret_eval_field_inits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_eval_field_inits (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) : KayoBody kayo_eval_field_initsIn kayo_eval_field_initsOut Empty (Except EvalFlow (KayoMap String KVal)) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_eval_field_inits_eff fs w env acc (KayoMap.empty : KayoMap String KVal))); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let res := __k_p1_1; (pure res))))
def kayo_eval_field_inits_body : kayo_eval_field_initsIn → KayoBody kayo_eval_field_initsIn kayo_eval_field_initsOut Empty kayo_eval_field_initsOut
  | .call_eval_field_inits fs w env acc => do let v ← __kayo_body_eval_field_inits fs w env acc; pure (.ret_eval_field_inits v)
def kayo_eval_field_inits_step (r : kayo_eval_field_initsIn → Outcome kayo_eval_field_initsOut) (s : kayo_eval_field_initsIn) := (kayo_eval_field_inits_body s).run r
theorem kayo_eval_field_inits_fuel_mono : FuelMono (runFuel kayo_eval_field_inits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_eval_field_inits_body)
def __kayo_fn_eval_field_inits_fuel (fuel : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) : Outcome (Except EvalFlow (KayoMap String KVal)) := do
  match ← runFuel kayo_eval_field_inits_step fuel (.call_eval_field_inits fs w env acc) with
  | .ret_eval_field_inits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_eval_field_inits := @__kayo_fn_eval_field_inits_fuel
def __kayo_fn_eval_field_inits (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) : Outcome (Except EvalFlow (KayoMap String KVal)) := __kayo_fn_eval_field_inits_fuel defaultFuel fs w env acc
end
def __kayo_fn_eval_hook_binds_list (bs : (List KHookBind)) (w : EvalWorld) (acc : (List HookEntry)) : Outcome (Except String (List HookEntry)) :=
  (KayoBody.finish ((match bs with | [] => (pure (Except.ok acc)) | ((KHookBind.Bind hns op args_l res_e) :: rest) => (do let __k_lv_1 ← (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_eval_expr_list args_l w (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_0 with | (Except.ok vs) => (pure (Except.ok vs)) | (Except.error (EvalFlow.Refused c)) => (pure (Except.error c)) | (Except.error (EvalFlow.Incomplete r)) => (pure (Except.error (__kayo_fn_incomplete_code r))) | (Except.error _) => (pure (Except.error "hook-arg-error")))); (let args_res := __k_lv_1; (do let __k_lv_3 ← (do let __k_tr_2 ← (pure args_res); KayoBody.err __k_tr_2); (let args := __k_lv_3; (do let __k_lv_5 ← (do let __k_scrut_4 ← (KayoBody.lift (__kayo_fn_eval_expr res_e w (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_4 with | (EvalFlow.Ok v) => (pure (Except.ok v)) | (EvalFlow.Refused c) => (pure (Except.error c)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r))) | _ => (pure (Except.error "hook-res-error")))); (let rv_res := __k_lv_5; (do let __k_lv_7 ← (do let __k_tr_6 ← (pure rv_res); KayoBody.err __k_tr_6); (let rv := __k_lv_7; (let entry := ({ hook_ns := hns, op_name := op, args := args, res := rv } : HookEntry); (KayoBody.lift (__kayo_fn_eval_hook_binds_list rest w (acc ++ [entry]))))))))))))) : KayoBody Unit Unit String (Except String (List HookEntry))) Except.error : KayoBody Unit Unit Empty (Except String (List HookEntry))).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_program_ast_ord (prog : KProgram) : Outcome (Except String (KVal × DeclOrder)) :=
  (KayoBody.finish ((match prog with | (KProgram.Program items tests) => (do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_build_eval_world items (__kayo_fn_empty_eval_world ))); KayoBody.err __k_tr_0); (let w0 := __k_lv_1; (do let __k_lv_5 ← (do let __k_tr_2 ← (do let __k_arg_4 ← (do let __k_tr_3 ← (KayoBody.lift (__kayo_fn_const_eval_order items)); KayoBody.err __k_tr_3); KayoBody.lift (__kayo_fn_eval_consts __k_arg_4 w0)); KayoBody.err __k_tr_2); (let w1 := __k_lv_5; (match tests with | [] => (pure (Except.ok (KVal.Unit, (w1).ord))) | ((KTestDecl.Test _ opt_wh body) :: _) => (do let __k_lv_7 ← (match opt_wh with | (Option.some (KOptWith.With bl)) => (do let __k_tr_6 ← (KayoBody.lift (__kayo_fn_eval_hook_binds_list bl w1 ([] : List HookEntry))); KayoBody.err __k_tr_6) | Option.none => (pure ([] : List HookEntry))); (let hbinds := __k_lv_7; (let w2 := ({ w1 with hook_binds := hbinds } : EvalWorld); (do let __k_scrut_9 ← (KayoBody.lift (__kayo_fn_eval_block body w2 (KayoMap.empty : KayoMap String KVal))); (match __k_scrut_9 with | (EvalFlow.Ok v) => (pure (Except.ok (v, (w2).ord))) | (EvalFlow.PropNone ) => (pure (Except.ok (KVal.NoneVal, (w2).ord))) | (EvalFlow.PropErr e) => (pure (Except.ok ((KVal.ErrVal e), (w2).ord))) | (EvalFlow.SelfTail _) => (pure (Except.error "self-tail-outside-fn")) | (EvalFlow.Refused c) => (pure (Except.error c)) | (EvalFlow.Incomplete r) => (pure (Except.error (__kayo_fn_incomplete_code r)))))))))))))) : KayoBody Unit Unit String (Except String (KVal × DeclOrder))) Except.error : KayoBody Unit Unit Empty (Except String (KVal × DeclOrder))).run (fun _ => .timeout)
@[expose] def __kayo_fn_eval_program_ast (prog : KProgram) : Outcome (Except String KVal) :=
  (KayoBody.finish ((do let __k_lv_1 ← (do let __k_tr_0 ← (KayoBody.lift (__kayo_fn_eval_program_ast_ord prog)); KayoBody.err __k_tr_0); (let __k_p1_2 := (__k_lv_1).1; let __k_p2_3 := (__k_lv_1).2; (let v := __k_p1_2; (pure (Except.ok v))))) : KayoBody Unit Unit String (Except String KVal)) Except.error : KayoBody Unit Unit Empty (Except String KVal)).run (fun _ => .timeout)

theorem eval_bin_eff_raw_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_bin_eff op a b w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_bin_eff (KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_bin_eff

theorem eval_bin_eff_succ (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_bin_eff_fuel (__k + 1) op a b w env effs = KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_bin_eff_fuel
  rw [eval_bin_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_bin_eff op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_bin_eff_dispatch (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_bin_eff op a b w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_bin_eff (__kayo_fn_eval_bin_eff_fuel __k op a b w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_bin_eff_raw_succ, eval_bin_eff_succ]

theorem eval_bin_eff_request_eval {ε : Type} (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_bin_eff (ε := ε) op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_bin_eff_fuel __k op a b w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_bin_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_bin_eff_dispatch]
  cases __kayo_fn_eval_bin_eff_fuel __k op a b w env effs <;> rfl

theorem eval_bin_eff_request_run (__k : Nat) (op : String) (a : KExpr) (b : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_bin_eff (ε := Empty) op a b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_bin_eff_fuel __k op a b w env effs := by
  unfold KayoProg.run
  rw [eval_bin_eff_request_eval]
  cases __kayo_fn_eval_bin_eff_fuel __k op a b w env effs <;> rfl

theorem eval_block_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_block b w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block (KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_block

theorem eval_block_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_block_fuel (__k + 1) b w env = KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_block_fuel
  rw [eval_block_raw_succ]
  cases KayoProg.run (__kayo_body_eval_block b w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_block_eff_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_block_eff b w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block_eff (KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_block_eff

theorem eval_block_eff_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_block_eff_fuel (__k + 1) b w env effs = KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_block_eff_fuel
  rw [eval_block_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_block_eff b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_block_eff_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_block_eff b w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_block_eff (__kayo_fn_eval_block_eff_fuel __k b w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_block_eff_raw_succ, eval_block_eff_succ]

theorem eval_block_eff_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_block_eff (ε := ε) b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_block_eff_fuel __k b w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_block_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_block_eff_dispatch]
  cases __kayo_fn_eval_block_eff_fuel __k b w env effs <;> rfl

theorem eval_block_eff_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_block_eff (ε := Empty) b w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_block_eff_fuel __k b w env effs := by
  unfold KayoProg.run
  rw [eval_block_eff_request_eval]
  cases __kayo_fn_eval_block_eff_fuel __k b w env effs <;> rfl

theorem eval_expr_raw_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr expr w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr (KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr

theorem eval_expr_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_fuel (__k + 1) expr w env = KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_fuel
  rw [eval_expr_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr expr w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_eff_raw_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_expr_eff expr w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_eff (KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_expr_eff

theorem eval_expr_eff_succ (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_expr_eff_fuel (__k + 1) expr w env effs = KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_expr_eff_fuel
  rw [eval_expr_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_expr_eff expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_expr_eff_dispatch (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_expr_eff expr w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_expr_eff (__kayo_fn_eval_expr_eff_fuel __k expr w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_expr_eff_raw_succ, eval_expr_eff_succ]

theorem eval_expr_eff_request_eval {ε : Type} (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_expr_eff (ε := ε) expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_expr_eff_fuel __k expr w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_expr_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_expr_eff_dispatch]
  cases __kayo_fn_eval_expr_eff_fuel __k expr w env effs <;> rfl

theorem eval_expr_eff_request_run (__k : Nat) (expr : KExpr) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_expr_eff (ε := Empty) expr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_expr_eff_fuel __k expr w env effs := by
  unfold KayoProg.run
  rw [eval_expr_eff_request_eval]
  cases __kayo_fn_eval_expr_eff_fuel __k expr w env effs <;> rfl

theorem eval_match_arms_eff_raw_succ (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_match_arms_eff arms scr w env effs) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff (KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff

theorem eval_match_arms_eff_succ (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    __kayo_fn_eval_match_arms_eff_fuel (__k + 1) arms scr w env effs = KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_match_arms_eff_fuel
  rw [eval_match_arms_eff_raw_succ]
  cases KayoProg.run (__kayo_body_eval_match_arms_eff arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_match_arms_eff_dispatch (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_match_arms_eff arms scr w env effs) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_match_arms_eff (__kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_match_arms_eff_raw_succ, eval_match_arms_eff_succ]

theorem eval_match_arms_eff_request_eval {ε : Type} (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_match_arms_eff (ε := ε) arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_match_arms_eff KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_match_arms_eff_dispatch]
  cases __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs <;> rfl

theorem eval_match_arms_eff_request_run (__k : Nat) (arms : (List KMatchArm)) (scr : KVal) (w : EvalWorld) (env : (KayoMap String KVal)) (effs : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_match_arms_eff (ε := Empty) arms scr w env effs) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs := by
  unfold KayoProg.run
  rw [eval_match_arms_eff_request_eval]
  cases __kayo_fn_eval_match_arms_eff_fuel __k arms scr w env effs <;> rfl

theorem eval_where_guard_raw_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_eval_where_guard b w env) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_eval_where_guard (KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_eval_where_guard

theorem eval_where_guard_succ (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    __kayo_fn_eval_where_guard_fuel (__k + 1) b w env = KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_eval_where_guard_fuel
  rw [eval_where_guard_raw_succ]
  cases KayoProg.run (__kayo_body_eval_where_guard b w env) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem eval_where_guard_dispatch (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_eval_where_guard b w env) = tagOutcome kayo_apply_rule_writes_effOut.ret_eval_where_guard (__kayo_fn_eval_where_guard_fuel __k b w env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_where_guard_raw_succ, eval_where_guard_succ]

theorem eval_where_guard_request_eval {ε : Type} (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_where_guard (ε := ε) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_eval_where_guard_fuel __k b w env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_where_guard KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_where_guard_dispatch]
  cases __kayo_fn_eval_where_guard_fuel __k b w env <;> rfl

theorem eval_where_guard_request_run (__k : Nat) (b : KBlock) (w : EvalWorld) (env : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_where_guard (ε := Empty) b w env) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_eval_where_guard_fuel __k b w env := by
  unfold KayoProg.run
  rw [eval_where_guard_request_eval]
  cases __kayo_fn_eval_where_guard_fuel __k b w env <;> rfl

theorem machine_run_loop_raw_succ (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_machine_run_loop sm steps cur_step handle_arms w env budget) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_machine_run_loop (KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_machine_run_loop

theorem machine_run_loop_succ (__k : Nat) (sm : SealedMachine) (steps : (List KVal)) (cur_step : KVal) (handle_arms : (List KHandleArm)) (w : EvalWorld) (env : (KayoMap String KVal)) (budget : Int) :
    __kayo_fn_machine_run_loop_fuel (__k + 1) sm steps cur_step handle_arms w env budget = KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_machine_run_loop_fuel
  rw [machine_run_loop_raw_succ]
  cases KayoProg.run (__kayo_body_machine_run_loop sm steps cur_step handle_arms w env budget) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_auto_rules_raw_succ (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step (__k + 1) (.call_try_auto_rules sm rls cur_step w) =
      tagOutcome kayo_apply_rule_writes_effOut.ret_try_auto_rules (KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) kayo_apply_rule_writes_effOut.ret_try_auto_rules

theorem try_auto_rules_succ (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    __kayo_fn_try_auto_rules_fuel (__k + 1) sm rls cur_step w = KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) := by
  unfold __kayo_fn_try_auto_rules_fuel
  rw [try_auto_rules_raw_succ]
  cases KayoProg.run (__kayo_body_try_auto_rules sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) <;> rfl

theorem try_auto_rules_dispatch (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    runFuel kayo_apply_rule_writes_eff_step __k (.call_try_auto_rules sm rls cur_step w) = tagOutcome kayo_apply_rule_writes_effOut.ret_try_auto_rules (__kayo_fn_try_auto_rules_fuel __k sm rls cur_step w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_auto_rules_raw_succ, try_auto_rules_succ]

theorem try_auto_rules_request_eval {ε : Type} (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_try_auto_rules (ε := ε) sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) =
      match __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_auto_rules KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_auto_rules_dispatch]
  cases __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w <;> rfl

theorem try_auto_rules_request_run (__k : Nat) (sm : SealedMachine) (rls : (List SealedRule)) (cur_step : KVal) (w : EvalWorld) :
    KayoProg.run (__kayo_req_try_auto_rules (ε := Empty) sm rls cur_step w) (runFuel kayo_apply_rule_writes_eff_step __k) = __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w := by
  unfold KayoProg.run
  rw [try_auto_rules_request_eval]
  cases __kayo_fn_try_auto_rules_fuel __k sm rls cur_step w <;> rfl

theorem eval_expr_step (k : Nat) (e : KExpr) (w : EvalWorld) (env : KayoMap String KVal) :
    __kayo_fn_eval_expr_fuel (k + 1) e w env =
      (do let v ← __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty; pure v.1) := by
  rw [eval_expr_succ]
  simp only [__kayo_body_eval_expr, KayoProg.run_bind, eval_expr_eff_request_run]
  cases __kayo_fn_eval_expr_eff_fuel k e w env KayoMap.empty <;> rfl

theorem eval_expr_eff_Unit (k : Nat) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) .Unit w env effs = .ok (.Ok .Unit, effs) := by
  rw [eval_expr_eff_succ]
  rfl

theorem eval_expr_eff_Block (k : Nat) (b : KBlock) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.Block b) w env effs =
      __kayo_fn_eval_block_eff_fuel k b w env effs := by
  rw [eval_expr_eff_succ]
  exact eval_block_eff_request_run k b w env effs

theorem eval_expr_eff_HexLit (k : Nat) (h : String) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_expr_eff_fuel (k + 1) (.HexLit h) w env effs =
      (do let n ← __kayo_fn_hex_integer h
          pure (.Ok (__kayo_fn_decimal_value n .Int), effs)) := by
  rw [eval_expr_eff_succ]
  simp only [__kayo_body_eval_expr_eff]
  cases __kayo_fn_hex_integer h <;> rfl

theorem eval_match_arms_eff_nil (k : Nat) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) [] v w env effs =
      .ok (.Refused "non-exhaustive-match", effs) := by
  rw [eval_match_arms_eff_succ]
  rfl

theorem eval_match_arms_eff_miss (k : Nat) (p : KPat) (wh : Option KBlock)
    (rhs : KExpr) (rest : List KMatchArm) (v : KVal) (w : EvalWorld) (env effs : KayoMap String KVal)
    (regular : __kayo_fn_is_temporal_pat p = none)
    (miss : __kayo_fn_match_pat p v KayoMap.empty = .ok none) :
    __kayo_fn_eval_match_arms_eff_fuel (k + 1) (.Arm p wh rhs :: rest) v w env effs =
      __kayo_fn_eval_match_arms_eff_fuel k rest v w env effs := by
  rw [eval_match_arms_eff_succ]
  simp only [__kayo_body_eval_match_arms_eff, regular, miss, KayoProg.run_bind,
    KayoBody.lift, KayoProg.run_lift, eval_match_arms_eff_request_run]

end KayoSpec
