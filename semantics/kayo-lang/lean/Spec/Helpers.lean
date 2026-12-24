module
public import Spec.HelpersDecls
public import Spec.HelpersCmp
public import Spec.HelpersCanon
public import Spec.Types
public import Spec.Ast

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_add_variant_ranks (e : String) (vs : (List (String × (List String)))) (i : Int) (ranks : (KayoMap String Int)) (fields : (KayoMap String (List String))) : KayoRes ((KayoMap String Int) × (KayoMap String (List String))) :=
  (match vs with | [] => (pure (ranks, fields)) | ((vn, names) :: rest) => (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); KayoLift.kLift (__kayo_fn_add_variant_ranks e rest __k_arg_0 (KayoMap.insert ranks vn i) (KayoMap.insert fields (KayoConcat.kConcat (KayoConcat.kConcat e "::") vn) names))))
@[expose] def __kayo_fn_type_list_vec (xs : KTypeList) : (List KType) :=
  (match xs with | (KTypeList.Nil ) => [] | (KTypeList.Single x) => [x] | (KTypeList.Cons x rest) => (x :: (__kayo_fn_type_list_vec rest)))
termination_by structural xs
@[expose] def __kayo_fn_turbofish_inst (n : String) (ts : KTypeList) (tail : KTurbofishTail) : KExpr :=
  (KExpr.Inst (__kayo_fn_type_list_vec ts) (match tail with | (KTurbofishTail.Call es) => (KExpr.Call n es) | (KTurbofishTail.QualCall op es) => (KExpr.QualCall n op es) | (KTurbofishTail.QualPath op) => (KExpr.QualPath n op) | (KTurbofishTail.QualStruct v fs) => (KExpr.QualStruct n v fs) | (KTurbofishTail.StructLit fs) => (KExpr.StructLit n fs) | (KTurbofishTail.MachineInit fs) => (KExpr.MachineInit n fs) | (KTurbofishTail.MachineRun fs) => (KExpr.MachineRun n fs)))
@[expose] def __kayo_fn_list_contains_str (xs : (List String)) (target : String) : KayoRes Bool :=
  (match xs with | [] => (pure false) | (h :: t) => (if (h == target) then (pure true) else (KayoLift.kLift (__kayo_fn_list_contains_str t target))))
@[expose] def __kayo_fn_effect_binds_vec (bs : KEffectBinds) : KayoRes (List (String × String)) :=
  (match bs with | (KEffectBinds.One (KEffectBind.Bind e h)) => (pure [(e, h)]) | (KEffectBinds.Many xs) => (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List (String × String))); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let b := __fold_el_1; (do let __k_e_3 ← (match b with | (KEffectBind.Bind e h) => (pure (e, h))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1))
@[expose] def __kayo_fn_field_pat_list_unpack (xs : KFieldPatList) : ((List KFieldPat) × Bool) :=
  (match xs with | (KFieldPatList.Nil ) => ([], false) | (KFieldPatList.Rest ) => ([], true) | (KFieldPatList.Single x) => ([x], false) | (KFieldPatList.Cons x rest) => (match (__kayo_fn_field_pat_list_unpack rest) with | (ys, has_rest) => ((x :: ys), has_rest)))
termination_by structural xs
@[expose] section
inductive kayo_hex_integer_loopIn where
  | call_hex_integer_loop (text : String) (pos : UInt64) (acc : Int)
inductive kayo_hex_integer_loopOut where
  | ret_hex_integer_loop : Int → kayo_hex_integer_loopOut
abbrev __kayo_req_hex_integer_loop {ε : Type} (text : String) (pos : UInt64) (acc : Int) : KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_hex_integer_loop text pos acc)) fun
    | .ret_hex_integer_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty Int :=
  (let __k_scrut_0 := (kayoStrByteAt text pos); (match __k_scrut_0 with | Option.none => (pure acc) | (Option.some 95) => (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_hex_integer_loop text __k_arg_1 acc)) | (Option.some byte) => (let c := (Int.ofNat byte.toNat); (do let __k_lv_3 ← (if (decide (c >= (97 : Int))) then (KayoLift.kLift (KayoInt.kSub c (87 : Int))) else (if (decide (c >= (65 : Int))) then (KayoLift.kLift (KayoInt.kSub c (55 : Int))) else (KayoLift.kLift (KayoInt.kSub c (48 : Int))))); (let digit := __k_lv_3; (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_6 ← (do let __k_a_5 ← (KayoLift.kLift (KayoInt.kMul acc (16 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_5 digit)); (__kayo_req_hex_integer_loop text __k_arg_4 __k_arg_6)))))))
def kayo_hex_integer_loop_body : kayo_hex_integer_loopIn → KayoBody kayo_hex_integer_loopIn kayo_hex_integer_loopOut Empty kayo_hex_integer_loopOut
  | .call_hex_integer_loop text pos acc => do let v ← __kayo_body_hex_integer_loop text pos acc; pure (.ret_hex_integer_loop v)
def kayo_hex_integer_loop_step (r : kayo_hex_integer_loopIn → Outcome kayo_hex_integer_loopOut) (s : kayo_hex_integer_loopIn) := (kayo_hex_integer_loop_body s).run r
theorem kayo_hex_integer_loop_fuel_mono : FuelMono (runFuel kayo_hex_integer_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_integer_loop_body)
def __kayo_fn_hex_integer_loop_fuel (fuel : Nat) (text : String) (pos : UInt64) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_hex_integer_loop_step fuel (.call_hex_integer_loop text pos acc) with
  | .ret_hex_integer_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_hex_integer_loop := @__kayo_fn_hex_integer_loop_fuel
def __kayo_fn_hex_integer_loop (text : String) (pos : UInt64) (acc : Int) : Outcome Int := __kayo_fn_hex_integer_loop_fuel defaultFuel text pos acc
end
@[expose] def __kayo_fn_hex_integer (text : String) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_hex_integer_loop text (2 : UInt64) (0 : Int))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_list_pat_elem_list_vec (xs : KListPatElemList) : (List KListPatElem) :=
  (match xs with | (KListPatElemList.Nil ) => [] | (KListPatElemList.Single x) => [x] | (KListPatElemList.Cons x rest) => (x :: (__kayo_fn_list_pat_elem_list_vec rest)))
termination_by structural xs
@[expose] def __kayo_fn_bit_binder_width (width : Int) : KWidth :=
  (if (decide (width ≤ (8 : Int))) then (KWidth.U8 ) else (if (decide (width ≤ (16 : Int))) then (KWidth.U16 ) else (if (decide (width ≤ (32 : Int))) then (KWidth.U32 ) else (if (decide (width ≤ (64 : Int))) then (KWidth.U64 ) else (if (decide (width ≤ (256 : Int))) then (KWidth.U256 ) else (KWidth.Int ))))))
@[expose] section
inductive kayo_parse_dec_exp_digitsIn where
  | call_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int)
inductive kayo_parse_dec_exp_digitsOut where
  | ret_parse_dec_exp_digits : Int → kayo_parse_dec_exp_digitsOut
abbrev __kayo_req_parse_dec_exp_digits {ε : Type} (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_dec_exp_digitsIn kayo_parse_dec_exp_digitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_parse_dec_exp_digits s pos len acc)) fun
    | .ret_parse_dec_exp_digits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : KayoBody kayo_parse_dec_exp_digitsIn kayo_parse_dec_exp_digitsOut Empty Int :=
  (if (decide (pos >= len)) then (pure acc) else (let __k_scrut_0 := (kayoStrByteAt s pos); (match __k_scrut_0 with | (Option.some 95) => (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_parse_dec_exp_digits s __k_arg_1 len acc)) | (Option.some b) => (do let __k_if_2 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_2 then (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_6 ← (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kMul acc (10 : Int))); let __k_b_5 ← (KayoLift.kLift (KayoInt.kSub (Int.ofNat b.toNat) (48 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_4 __k_b_5)); (__kayo_req_parse_dec_exp_digits s __k_arg_3 len __k_arg_6)) else (pure acc)) | Option.none => (pure acc))))
def kayo_parse_dec_exp_digits_body : kayo_parse_dec_exp_digitsIn → KayoBody kayo_parse_dec_exp_digitsIn kayo_parse_dec_exp_digitsOut Empty kayo_parse_dec_exp_digitsOut
  | .call_parse_dec_exp_digits s pos len acc => do let v ← __kayo_body_parse_dec_exp_digits s pos len acc; pure (.ret_parse_dec_exp_digits v)
def kayo_parse_dec_exp_digits_step (r : kayo_parse_dec_exp_digitsIn → Outcome kayo_parse_dec_exp_digitsOut) (s : kayo_parse_dec_exp_digitsIn) := (kayo_parse_dec_exp_digits_body s).run r
theorem kayo_parse_dec_exp_digits_fuel_mono : FuelMono (runFuel kayo_parse_dec_exp_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_dec_exp_digits_body)
def __kayo_fn_parse_dec_exp_digits_fuel (fuel : Nat) (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_parse_dec_exp_digits_step fuel (.call_parse_dec_exp_digits s pos len acc) with
  | .ret_parse_dec_exp_digits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_dec_exp_digits := @__kayo_fn_parse_dec_exp_digits_fuel
def __kayo_fn_parse_dec_exp_digits (s : String) (pos : UInt64) (len : UInt64) (acc : Int) : Outcome Int := __kayo_fn_parse_dec_exp_digits_fuel defaultFuel s pos len acc
end
@[expose] section
inductive kayo_parse_dec_float_digitsIn where
  | call_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int)
inductive kayo_parse_dec_float_digitsOut where
  | ret_parse_dec_float_digits : (Int × (Int × UInt64)) → kayo_parse_dec_float_digitsOut
abbrev __kayo_req_parse_dec_float_digits {ε : Type} (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : KayoBody kayo_parse_dec_float_digitsIn kayo_parse_dec_float_digitsOut ε (Int × (Int × UInt64)) :=
  KayoBody.bind (KayoBody.request (.call_parse_dec_float_digits s pos len in_frac mant frac_digits)) fun
    | .ret_parse_dec_float_digits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : KayoBody kayo_parse_dec_float_digitsIn kayo_parse_dec_float_digitsOut Empty (Int × (Int × UInt64)) :=
  (if (decide (pos >= len)) then (pure (mant, (frac_digits, pos))) else (let __k_scrut_0 := (kayoStrByteAt s pos); (match __k_scrut_0 with | (Option.some 95) => (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_parse_dec_float_digits s __k_arg_1 len in_frac mant frac_digits)) | (Option.some 46) => (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (__kayo_req_parse_dec_float_digits s __k_arg_2 len true mant frac_digits)) | (Option.some b) => (do let __k_if_3 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_3 then (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); let __k_arg_7 ← (do let __k_a_5 ← (KayoLift.kLift (KayoInt.kMul mant (10 : Int))); let __k_b_6 ← (KayoLift.kLift (KayoInt.kSub (Int.ofNat b.toNat) (48 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); let __k_arg_8 ← (if in_frac then (KayoLift.kLift (KayoInt.kAdd frac_digits (1 : Int))) else (pure frac_digits)); (__kayo_req_parse_dec_float_digits s __k_arg_4 len in_frac __k_arg_7 __k_arg_8)) else (pure (mant, (frac_digits, pos)))) | Option.none => (pure (mant, (frac_digits, pos))))))
def kayo_parse_dec_float_digits_body : kayo_parse_dec_float_digitsIn → KayoBody kayo_parse_dec_float_digitsIn kayo_parse_dec_float_digitsOut Empty kayo_parse_dec_float_digitsOut
  | .call_parse_dec_float_digits s pos len in_frac mant frac_digits => do let v ← __kayo_body_parse_dec_float_digits s pos len in_frac mant frac_digits; pure (.ret_parse_dec_float_digits v)
def kayo_parse_dec_float_digits_step (r : kayo_parse_dec_float_digitsIn → Outcome kayo_parse_dec_float_digitsOut) (s : kayo_parse_dec_float_digitsIn) := (kayo_parse_dec_float_digits_body s).run r
theorem kayo_parse_dec_float_digits_fuel_mono : FuelMono (runFuel kayo_parse_dec_float_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_dec_float_digits_body)
def __kayo_fn_parse_dec_float_digits_fuel (fuel : Nat) (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : Outcome (Int × (Int × UInt64)) := do
  match ← runFuel kayo_parse_dec_float_digits_step fuel (.call_parse_dec_float_digits s pos len in_frac mant frac_digits) with
  | .ret_parse_dec_float_digits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_dec_float_digits := @__kayo_fn_parse_dec_float_digits_fuel
def __kayo_fn_parse_dec_float_digits (s : String) (pos : UInt64) (len : UInt64) (in_frac : Bool) (mant : Int) (frac_digits : Int) : Outcome (Int × (Int × UInt64)) := __kayo_fn_parse_dec_float_digits_fuel defaultFuel s pos len in_frac mant frac_digits
end
@[expose] section
inductive kayo_pow_natIn where
  | call_pow_nat (base : Int) (exp : Int)
inductive kayo_pow_natOut where
  | ret_pow_nat : Int → kayo_pow_natOut
abbrev __kayo_req_pow_nat {ε : Type} (base : Int) (exp : Int) : KayoBody kayo_pow_natIn kayo_pow_natOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_pow_nat base exp)) fun
    | .ret_pow_nat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_pow_nat (base : Int) (exp : Int) : KayoBody kayo_pow_natIn kayo_pow_natOut Empty Int :=
  (if (decide (exp <= (0 : Int))) then (pure (1 : Int)) else (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem exp (2 : Int))); pure (__k_cmp_0 == (0 : Int))); if __k_if_1 then (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kDiv exp (2 : Int))); (__kayo_req_pow_nat base __k_arg_2)); (let half := __k_lv_3; (KayoLift.kLift (KayoInt.kMul half half)))) else (do let __k_b_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub exp (1 : Int))); (__kayo_req_pow_nat base __k_arg_4)); KayoLift.kLift (KayoInt.kMul base __k_b_5))))
def kayo_pow_nat_body : kayo_pow_natIn → KayoBody kayo_pow_natIn kayo_pow_natOut Empty kayo_pow_natOut
  | .call_pow_nat base exp => do let v ← __kayo_body_pow_nat base exp; pure (.ret_pow_nat v)
def kayo_pow_nat_step (r : kayo_pow_natIn → Outcome kayo_pow_natOut) (s : kayo_pow_natIn) := (kayo_pow_nat_body s).run r
theorem kayo_pow_nat_fuel_mono : FuelMono (runFuel kayo_pow_nat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_pow_nat_body)
def __kayo_fn_pow_nat_fuel (fuel : Nat) (base : Int) (exp : Int) : Outcome Int := do
  match ← runFuel kayo_pow_nat_step fuel (.call_pow_nat base exp) with
  | .ret_pow_nat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_pow_nat := @__kayo_fn_pow_nat_fuel
def __kayo_fn_pow_nat (base : Int) (exp : Int) : Outcome Int := __kayo_fn_pow_nat_fuel defaultFuel base exp
end
@[expose] section
inductive kayo_bit_len_posIn where
  | call_bit_len_pos (n : Int)
inductive kayo_bit_len_posOut where
  | ret_bit_len_pos : Int → kayo_bit_len_posOut
abbrev __kayo_req_bit_len_pos {ε : Type} (n : Int) : KayoBody kayo_bit_len_posIn kayo_bit_len_posOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_bit_len_pos n)) fun
    | .ret_bit_len_pos v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bit_len_pos (n : Int) : KayoBody kayo_bit_len_posIn kayo_bit_len_posOut Empty Int :=
  (if (decide (n <= (0 : Int))) then (pure (0 : Int)) else (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (2 : Int))); (__kayo_req_bit_len_pos __k_arg_0)); KayoLift.kLift (KayoInt.kAdd (1 : Int) __k_b_1)))
def kayo_bit_len_pos_body : kayo_bit_len_posIn → KayoBody kayo_bit_len_posIn kayo_bit_len_posOut Empty kayo_bit_len_posOut
  | .call_bit_len_pos n => do let v ← __kayo_body_bit_len_pos n; pure (.ret_bit_len_pos v)
def kayo_bit_len_pos_step (r : kayo_bit_len_posIn → Outcome kayo_bit_len_posOut) (s : kayo_bit_len_posIn) := (kayo_bit_len_pos_body s).run r
theorem kayo_bit_len_pos_fuel_mono : FuelMono (runFuel kayo_bit_len_pos_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bit_len_pos_body)
def __kayo_fn_bit_len_pos_fuel (fuel : Nat) (n : Int) : Outcome Int := do
  match ← runFuel kayo_bit_len_pos_step fuel (.call_bit_len_pos n) with
  | .ret_bit_len_pos v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bit_len_pos := @__kayo_fn_bit_len_pos_fuel
def __kayo_fn_bit_len_pos (n : Int) : Outcome Int := __kayo_fn_bit_len_pos_fuel defaultFuel n
end
@[expose] section
inductive kayo_round_pos_ratio_to_ieee_bitsIn where
  | call_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int)
inductive kayo_round_pos_ratio_to_ieee_bitsOut where
  | ret_round_pos_ratio_to_ieee_bits : Int → kayo_round_pos_ratio_to_ieee_bitsOut
abbrev __kayo_req_round_pos_ratio_to_ieee_bits {ε : Type} (num : Int) (den : Int) (prec : Int) (emax : Int) : KayoBody kayo_round_pos_ratio_to_ieee_bitsIn kayo_round_pos_ratio_to_ieee_bitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_round_pos_ratio_to_ieee_bits num den prec emax)) fun
    | .ret_round_pos_ratio_to_ieee_bits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int) : KayoBody kayo_round_pos_ratio_to_ieee_bitsIn kayo_round_pos_ratio_to_ieee_bitsOut Empty Int :=
  (if (num == (0 : Int)) then (pure (0 : Int)) else (do let __k_lv_0 ← (KayoLift.kLift (KayoInt.kSub (1 : Int) emax)); (let emin := __k_lv_0; (do let __k_lv_1 ← (KayoLift.kLift (KayoInt.kSub prec (1 : Int))); (let frac_bits := __k_lv_1; (do let __k_lv_2 ← (if (prec == (24 : Int)) then (pure (8 : Int)) else (pure (11 : Int))); (let ebits := __k_lv_2; (do let __k_lv_4 ← (do let __k_a_3 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) ebits)); KayoLift.kLift (KayoInt.kSub __k_a_3 (1 : Int))); (let max_exp := __k_lv_4; (do let __k_lv_5 ← (KayoLift.kLift (KayoInt.kSub emin frac_bits)); (let min_sub := __k_lv_5; (do let __k_lv_6 ← (KayoBody.lift (__kayo_fn_bit_len_pos num)); (let bl_n := __k_lv_6; (do let __k_lv_7 ← (KayoBody.lift (__kayo_fn_bit_len_pos den)); (let bl_d := __k_lv_7; (do let __k_lv_8 ← (KayoLift.kLift (KayoInt.kSub bl_n bl_d)); (let est := __k_lv_8; (do let __k_lv_16 ← (if (decide (est >= (0 : Int))) then (do let __k_if_11 ← (do let __k_cmp_10 ← (do let __k_b_9 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) est)); KayoLift.kLift (KayoInt.kMul den __k_b_9)); pure (decide (num >= __k_cmp_10))); if __k_if_11 then (pure est) else (KayoLift.kLift (KayoInt.kSub est (1 : Int)))) else (do let __k_if_15 ← (do let __k_cmp_14 ← (do let __k_b_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kNeg est)); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_12)); KayoLift.kLift (KayoInt.kMul num __k_b_13)); pure (decide (__k_cmp_14 >= den))); if __k_if_15 then (pure est) else (KayoLift.kLift (KayoInt.kSub est (1 : Int))))); (let floor_log2 := __k_lv_16; (if (decide (floor_log2 > emax)) then (do let __k_b_17 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_17)) else (do let __k_if_19 ← (do let __k_cmp_18 ← (KayoLift.kLift (KayoInt.kSub min_sub (1 : Int))); pure (decide (floor_log2 < __k_cmp_18))); if __k_if_19 then (pure (0 : Int)) else (do let __k_lv_24 ← (do let __k_if_22 ← (do let __k_cmp_21 ← (do let __k_a_20 ← (KayoLift.kLift (KayoInt.kSub floor_log2 prec)); KayoLift.kLift (KayoInt.kAdd __k_a_20 (1 : Int))); pure (decide (__k_cmp_21 > min_sub))); if __k_if_22 then (do let __k_a_23 ← (KayoLift.kLift (KayoInt.kSub floor_log2 prec)); KayoLift.kLift (KayoInt.kAdd __k_a_23 (1 : Int))) else (pure min_sub)); (let target_exp := __k_lv_24; (do let __k_lv_27 ← (if (decide (target_exp < (0 : Int))) then (do let __k_b_26 ← (do let __k_arg_25 ← (KayoLift.kLift (KayoInt.kNeg target_exp)); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_25)); KayoLift.kLift (KayoInt.kMul num __k_b_26)) else (pure num)); (let scaled_num := __k_lv_27; (do let __k_lv_29 ← (if (decide (target_exp > (0 : Int))) then (do let __k_b_28 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) target_exp)); KayoLift.kLift (KayoInt.kMul den __k_b_28)) else (pure den)); (let scaled_den := __k_lv_29; (do let __k_lv_30 ← (KayoLift.kLift (KayoInt.kDiv scaled_num scaled_den)); (let q0 := __k_lv_30; (do let __k_lv_31 ← (KayoLift.kLift (KayoInt.kRem scaled_num scaled_den)); (let rem := __k_lv_31; (do let __k_lv_32 ← (KayoLift.kLift (KayoInt.kMul rem (2 : Int))); (let twice_rem := __k_lv_32; (do let __k_lv_34 ← (if (decide (twice_rem > scaled_den)) then pure true else (if (twice_rem == scaled_den) then (do let __k_cmp_33 ← (KayoLift.kLift (KayoInt.kRem q0 (2 : Int))); pure (__k_cmp_33 == (1 : Int))) else pure false)); (let round_up := __k_lv_34; (do let __k_lv_35 ← (if round_up then (KayoLift.kLift (KayoInt.kAdd q0 (1 : Int))) else (pure q0)); (let q1 := __k_lv_35; (do let __k_lv_36 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) prec)); (let top := __k_lv_36; (do let __k_lv_39 ← (if (decide (q1 >= top)) then (do let __k_t1_37 ← (KayoLift.kLift (KayoInt.kDiv q1 (2 : Int))); let __k_t2_38 ← (KayoLift.kLift (KayoInt.kAdd target_exp (1 : Int))); pure (__k_t1_37, __k_t2_38)) else (pure (q1, target_exp))); (let __k_p1_49 := (__k_lv_39).1; let __k_p2_50 := (__k_lv_39).2; (let sig := __k_p1_49; (let exp_final := __k_p2_50; (do let __k_lv_41 ← (do let __k_a_40 ← (KayoLift.kLift (KayoInt.kAdd exp_final frac_bits)); KayoLift.kLift (KayoInt.kAdd __k_a_40 emax)); (let biased := __k_lv_41; (if (decide (biased >= max_exp)) then (do let __k_b_42 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_42)) else (do let __k_if_44 ← (if (exp_final == min_sub) then (do let __k_cmp_43 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); pure (decide (sig < __k_cmp_43))) else pure false); if __k_if_44 then (pure sig) else (do let __k_a_46 ← (do let __k_b_45 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kMul biased __k_b_45)); let __k_b_48 ← (do let __k_b_47 ← (KayoBody.lift (__kayo_fn_pow_nat (2 : Int) frac_bits)); KayoLift.kLift (KayoInt.kRem sig __k_b_47)); KayoLift.kLift (KayoInt.kAdd __k_a_46 __k_b_48)))))))))))))))))))))))))))))))))))))))))))))))))
def kayo_round_pos_ratio_to_ieee_bits_body : kayo_round_pos_ratio_to_ieee_bitsIn → KayoBody kayo_round_pos_ratio_to_ieee_bitsIn kayo_round_pos_ratio_to_ieee_bitsOut Empty kayo_round_pos_ratio_to_ieee_bitsOut
  | .call_round_pos_ratio_to_ieee_bits num den prec emax => do let v ← __kayo_body_round_pos_ratio_to_ieee_bits num den prec emax; pure (.ret_round_pos_ratio_to_ieee_bits v)
def kayo_round_pos_ratio_to_ieee_bits_step (r : kayo_round_pos_ratio_to_ieee_bitsIn → Outcome kayo_round_pos_ratio_to_ieee_bitsOut) (s : kayo_round_pos_ratio_to_ieee_bitsIn) := (kayo_round_pos_ratio_to_ieee_bits_body s).run r
theorem kayo_round_pos_ratio_to_ieee_bits_fuel_mono : FuelMono (runFuel kayo_round_pos_ratio_to_ieee_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_round_pos_ratio_to_ieee_bits_body)
def __kayo_fn_round_pos_ratio_to_ieee_bits_fuel (fuel : Nat) (num : Int) (den : Int) (prec : Int) (emax : Int) : Outcome Int := do
  match ← runFuel kayo_round_pos_ratio_to_ieee_bits_step fuel (.call_round_pos_ratio_to_ieee_bits num den prec emax) with
  | .ret_round_pos_ratio_to_ieee_bits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_round_pos_ratio_to_ieee_bits := @__kayo_fn_round_pos_ratio_to_ieee_bits_fuel
def __kayo_fn_round_pos_ratio_to_ieee_bits (num : Int) (den : Int) (prec : Int) (emax : Int) : Outcome Int := __kayo_fn_round_pos_ratio_to_ieee_bits_fuel defaultFuel num den prec emax
end
@[expose] section
inductive kayo_parse_float_magnitude_bitsIn where
  | call_parse_float_magnitude_bits (text : String) (is_f32 : Bool)
inductive kayo_parse_float_magnitude_bitsOut where
  | ret_parse_float_magnitude_bits : Int → kayo_parse_float_magnitude_bitsOut
abbrev __kayo_req_parse_float_magnitude_bits {ε : Type} (text : String) (is_f32 : Bool) : KayoBody kayo_parse_float_magnitude_bitsIn kayo_parse_float_magnitude_bitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_parse_float_magnitude_bits text is_f32)) fun
    | .ret_parse_float_magnitude_bits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_float_magnitude_bits (text : String) (is_f32 : Bool) : KayoBody kayo_parse_float_magnitude_bitsIn kayo_parse_float_magnitude_bitsOut Empty Int :=
  (do let __k_lv_2 ← (let __k_scrut_0 := (kayoStrStripSuffix text "f32"); (match __k_scrut_0 with | (Option.some b) => (pure b) | Option.none => (let __k_scrut_1 := (kayoStrStripSuffix text "f64"); (match __k_scrut_1 with | (Option.some b) => (pure b) | Option.none => (pure text))))); (let body := __k_lv_2; (let len := (UInt64.ofNat (body).utf8ByteSize); (do let __k_lv_4 ← (KayoBody.lift (__kayo_fn_parse_dec_float_digits body (0 : UInt64) len false (0 : Int) (0 : Int))); (let __k_p1_24 := (__k_lv_4).1; let __k_p2_25 := (__k_lv_4).2; (let mant := __k_p1_24; (let __k_p1_26 := (__k_p2_25).1; let __k_p2_27 := (__k_p2_25).2; (let frac_digits := __k_p1_26; (let pos := __k_p2_27; (do let __k_lv_14 ← (if (decide (pos < len)) then (do let __k_lv_5 ← (KayoLift.kLift (KayoInt.kAdd pos (1 : UInt64))); (let p1 := __k_lv_5; (do let __k_lv_9 ← (let __k_scrut_6 := (kayoStrByteAt body p1); (match __k_scrut_6 with | (Option.some 45) => (do let __k_t2_7 ← (KayoLift.kLift (KayoInt.kAdd p1 (1 : UInt64))); pure (true, __k_t2_7)) | (Option.some 43) => (do let __k_t2_8 ← (KayoLift.kLift (KayoInt.kAdd p1 (1 : UInt64))); pure (false, __k_t2_8)) | _ => (pure (false, p1)))); (let __k_p1_12 := (__k_lv_9).1; let __k_p2_13 := (__k_lv_9).2; (let neg_exp := __k_p1_12; (let p2 := __k_p2_13; (do let __k_lv_10 ← (KayoBody.lift (__kayo_fn_parse_dec_exp_digits body p2 len (0 : Int))); (let mag := __k_lv_10; (do let __k_a_11 ← (if neg_exp then (KayoLift.kLift (KayoInt.kNeg mag)) else (pure mag)); KayoLift.kLift (KayoInt.kSub __k_a_11 frac_digits)))))))))) else (KayoLift.kLift (KayoInt.kNeg frac_digits))); (let exp10 := __k_lv_14; (do let __k_lv_15 ← (if is_f32 then (pure (24 : Int)) else (pure (53 : Int))); (let prec := __k_lv_15; (do let __k_lv_16 ← (if is_f32 then (pure (127 : Int)) else (pure (1023 : Int))); (let emax := __k_lv_16; (if (mant == (0 : Int)) then (pure (0 : Int)) else (if (decide (exp10 > (400 : Int))) then (do let __k_lv_17 ← (if is_f32 then (pure (255 : Int)) else (pure (2047 : Int))); (let max_exp := __k_lv_17; (do let __k_b_19 ← (do let __k_arg_18 ← (KayoLift.kLift (KayoInt.kSub prec (1 : Int))); KayoBody.lift (__kayo_fn_pow_nat (2 : Int) __k_arg_18)); KayoLift.kLift (KayoInt.kMul max_exp __k_b_19)))) else (if (decide (exp10 < ((-400) : Int))) then (pure (0 : Int)) else (if (decide (exp10 >= (0 : Int))) then (do let __k_arg_21 ← (do let __k_b_20 ← (KayoBody.lift (__kayo_fn_pow_nat (10 : Int) exp10)); KayoLift.kLift (KayoInt.kMul mant __k_b_20)); KayoBody.lift (__kayo_fn_round_pos_ratio_to_ieee_bits __k_arg_21 (1 : Int) prec emax)) else (do let __k_arg_23 ← (do let __k_arg_22 ← (KayoLift.kLift (KayoInt.kNeg exp10)); KayoBody.lift (__kayo_fn_pow_nat (10 : Int) __k_arg_22)); KayoBody.lift (__kayo_fn_round_pos_ratio_to_ieee_bits mant __k_arg_23 prec emax)))))))))))))))))))))
def kayo_parse_float_magnitude_bits_body : kayo_parse_float_magnitude_bitsIn → KayoBody kayo_parse_float_magnitude_bitsIn kayo_parse_float_magnitude_bitsOut Empty kayo_parse_float_magnitude_bitsOut
  | .call_parse_float_magnitude_bits text is_f32 => do let v ← __kayo_body_parse_float_magnitude_bits text is_f32; pure (.ret_parse_float_magnitude_bits v)
def kayo_parse_float_magnitude_bits_step (r : kayo_parse_float_magnitude_bitsIn → Outcome kayo_parse_float_magnitude_bitsOut) (s : kayo_parse_float_magnitude_bitsIn) := (kayo_parse_float_magnitude_bits_body s).run r
theorem kayo_parse_float_magnitude_bits_fuel_mono : FuelMono (runFuel kayo_parse_float_magnitude_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_float_magnitude_bits_body)
def __kayo_fn_parse_float_magnitude_bits_fuel (fuel : Nat) (text : String) (is_f32 : Bool) : Outcome Int := do
  match ← runFuel kayo_parse_float_magnitude_bits_step fuel (.call_parse_float_magnitude_bits text is_f32) with
  | .ret_parse_float_magnitude_bits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_float_magnitude_bits := @__kayo_fn_parse_float_magnitude_bits_fuel
def __kayo_fn_parse_float_magnitude_bits (text : String) (is_f32 : Bool) : Outcome Int := __kayo_fn_parse_float_magnitude_bits_fuel defaultFuel text is_f32
end
@[expose] section
inductive kayo_parse_float_lit_bitsIn where
  | call_parse_float_lit_bits (text : String) (is_f32 : Bool)
inductive kayo_parse_float_lit_bitsOut where
  | ret_parse_float_lit_bits : Int → kayo_parse_float_lit_bitsOut
abbrev __kayo_req_parse_float_lit_bits {ε : Type} (text : String) (is_f32 : Bool) : KayoBody kayo_parse_float_lit_bitsIn kayo_parse_float_lit_bitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_parse_float_lit_bits text is_f32)) fun
    | .ret_parse_float_lit_bits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_float_lit_bits (text : String) (is_f32 : Bool) : KayoBody kayo_parse_float_lit_bitsIn kayo_parse_float_lit_bitsOut Empty Int :=
  (let __k_scrut_0 := (kayoStrStripPrefix text "-"); (match __k_scrut_0 with | (Option.some magnitude) => (do let __k_a_1 ← (KayoBody.lift (__kayo_fn_parse_float_magnitude_bits magnitude is_f32)); let __k_b_2 ← (if is_f32 then (pure (2147483648 : Int)) else (pure (9223372036854775808 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_1 __k_b_2)) | Option.none => (KayoBody.lift (__kayo_fn_parse_float_magnitude_bits text is_f32))))
def kayo_parse_float_lit_bits_body : kayo_parse_float_lit_bitsIn → KayoBody kayo_parse_float_lit_bitsIn kayo_parse_float_lit_bitsOut Empty kayo_parse_float_lit_bitsOut
  | .call_parse_float_lit_bits text is_f32 => do let v ← __kayo_body_parse_float_lit_bits text is_f32; pure (.ret_parse_float_lit_bits v)
def kayo_parse_float_lit_bits_step (r : kayo_parse_float_lit_bitsIn → Outcome kayo_parse_float_lit_bitsOut) (s : kayo_parse_float_lit_bitsIn) := (kayo_parse_float_lit_bits_body s).run r
theorem kayo_parse_float_lit_bits_fuel_mono : FuelMono (runFuel kayo_parse_float_lit_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_float_lit_bits_body)
def __kayo_fn_parse_float_lit_bits_fuel (fuel : Nat) (text : String) (is_f32 : Bool) : Outcome Int := do
  match ← runFuel kayo_parse_float_lit_bits_step fuel (.call_parse_float_lit_bits text is_f32) with
  | .ret_parse_float_lit_bits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_float_lit_bits := @__kayo_fn_parse_float_lit_bits_fuel
def __kayo_fn_parse_float_lit_bits (text : String) (is_f32 : Bool) : Outcome Int := __kayo_fn_parse_float_lit_bits_fuel defaultFuel text is_f32
end
@[expose] def __kayo_fn_pat_list_vec (xs : KPatList) : (List KPat) :=
  (match xs with | (KPatList.Nil ) => [] | (KPatList.Single x) => [x] | (KPatList.Cons x rest) => (x :: (__kayo_fn_pat_list_vec rest)))
termination_by structural xs
@[expose] def __kayo_fn_signed_pat (p : KPat) : Outcome KPat :=
  ((match p with | (KPat.NegDecLit n) => (do let __k_ca_0 ← (KayoLift.kLift (KayoInt.kNeg n)); pure (KPat.DecLit __k_ca_0)) | (KPat.NegHexLit h) => (do let __k_ca_2 ← (do let __k_ng_1 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (KayoInt.kNeg __k_ng_1)); pure (KPat.DecLit __k_ca_2)) | (KPat.NegFloatLit s) => (pure (KPat.FloatLit (KayoConcat.kConcat "-" s))) | _ => (pure p)) : KayoBody Unit Unit Empty KPat).run (fun _ => .timeout)
@[expose] def __kayo_fn_empty_decl_order : DeclOrder :=
  Id.run ((pure ({ variants := (KayoMap.empty : KayoMap String (KayoMap String Int)), fields := (KayoMap.empty : KayoMap String (List String)) } : DeclOrder)) : Id DeclOrder)
@[expose] section
inductive kayo_byte_key_beforeIn where
  | call_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64)
inductive kayo_byte_key_beforeOut where
  | ret_byte_key_before : Bool → kayo_byte_key_beforeOut
abbrev __kayo_req_byte_key_before {ε : Type} (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_byte_key_before a b i)) fun
    | .ret_byte_key_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty Bool :=
  (let __k_scrut_0 := ((KayoBytes.get a i), (KayoBytes.get b i)); (match __k_scrut_0 with | ((Option.some x), (Option.some y)) => (if (x == y) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_byte_key_before a b __k_arg_1)) else (pure (decide (x < y)))) | _ => (pure (decide ((KayoBytes.len a) < (KayoBytes.len b))))))
def kayo_byte_key_before_body : kayo_byte_key_beforeIn → KayoBody kayo_byte_key_beforeIn kayo_byte_key_beforeOut Empty kayo_byte_key_beforeOut
  | .call_byte_key_before a b i => do let v ← __kayo_body_byte_key_before a b i; pure (.ret_byte_key_before v)
def kayo_byte_key_before_step (r : kayo_byte_key_beforeIn → Outcome kayo_byte_key_beforeOut) (s : kayo_byte_key_beforeIn) := (kayo_byte_key_before_body s).run r
theorem kayo_byte_key_before_fuel_mono : FuelMono (runFuel kayo_byte_key_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_byte_key_before_body)
def __kayo_fn_byte_key_before_fuel (fuel : Nat) (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := do
  match ← runFuel kayo_byte_key_before_step fuel (.call_byte_key_before a b i) with
  | .ret_byte_key_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_byte_key_before := @__kayo_fn_byte_key_before_fuel
def __kayo_fn_byte_key_before (a : KayoBytes) (b : KayoBytes) (i : UInt64) : Outcome Bool := __kayo_fn_byte_key_before_fuel defaultFuel a b i
end
def __kayo_fn_decl_field_vals (ord : DeclOrder) (key : String) (fs : (KayoMap String KVal)) : (List KVal) :=
  Id.run ((let __k_scrut_0 := (KayoMap.get (ord).fields key); (match __k_scrut_0 with | (Option.some names) => (do let __k_fl_1 ← (pure names); let __k_fi_2 ← (pure ([] : List KVal)); __k_fl_1.foldlM (fun __fold_acc_0 __fold_el_1 => (let n := __fold_el_1; (let __k_scrut_4 := (KayoMap.get fs n); (match __k_scrut_4 with | (Option.some __fm_val_2) => (pure (__fold_acc_0 ++ [__fm_val_2])) | Option.none => (pure __fold_acc_0))))) __k_fi_2) | Option.none => (do let __k_fl_5 ← (pure (fs).entries); let __k_fi_6 ← (pure ([] : List KVal)); __k_fl_5.foldlM (fun __fold_acc_3 __fold_el_4 => (let p := __fold_el_4; (pure (__fold_acc_3 ++ [(p).snd])))) __k_fi_6))) : Id (List KVal))
def __kayo_fn_ctor_parts (ord : DeclOrder) (v : KVal) : (String × (String × (List KVal))) :=
  Id.run ((match v with | (KVal.Ctor e vn args) => (pure (e, (vn, args))) | (KVal.CtorStruct e vn fs) => (pure (e, (vn, (__kayo_fn_decl_field_vals ord (KayoConcat.kConcat (KayoConcat.kConcat e "::") vn) fs)))) | _ => (pure ("", ("", ([] : List KVal))))) : Id (String × (String × (List KVal))))
def __kayo_fn_variant_rank (ord : DeclOrder) (e : String) (v : String) : Int :=
  Id.run ((pure (KayoMap.getOr (KayoMap.getOr (ord).variants e (KayoMap.empty : KayoMap String Int)) v (0 : Int))) : Id Int)
@[expose] section
inductive kayo_ctor_key_beforeIn where
  | call_ctor_key_before (ord : DeclOrder) (a : KVal) (b : KVal)
  | call_key_before (ord : DeclOrder) (a : KVal) (b : KVal)
  | call_keys_before (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal))
inductive kayo_ctor_key_beforeOut where
  | ret_ctor_key_before : Bool → kayo_ctor_key_beforeOut
  | ret_key_before : Bool → kayo_ctor_key_beforeOut
  | ret_keys_before : Bool → kayo_ctor_key_beforeOut
abbrev __kayo_req_ctor_key_before {ε : Type} (ord : DeclOrder) (a : KVal) (b : KVal) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_ctor_key_before ord a b)) fun
    | .ret_ctor_key_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_key_before {ε : Type} (ord : DeclOrder) (a : KVal) (b : KVal) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_key_before ord a b)) fun
    | .ret_key_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_keys_before {ε : Type} (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_keys_before ord xs ys)) fun
    | .ret_keys_before v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_ctor_key_before (ord : DeclOrder) (a : KVal) (b : KVal) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut Empty Bool :=
  (do let __k_lv_0 ← (pure (__kayo_fn_ctor_parts ord a)); (let __k_p1_8 := (__k_lv_0).1; let __k_p2_9 := (__k_lv_0).2; (let e1 := __k_p1_8; (let __k_p1_10 := (__k_p2_9).1; let __k_p2_11 := (__k_p2_9).2; (let v1 := __k_p1_10; (let p1 := __k_p2_11; (do let __k_lv_1 ← (pure (__kayo_fn_ctor_parts ord b)); (let __k_p1_4 := (__k_lv_1).1; let __k_p2_5 := (__k_lv_1).2; (let e2 := __k_p1_4; (let __k_p1_6 := (__k_p2_5).1; let __k_p2_7 := (__k_p2_5).2; (let v2 := __k_p1_6; (let p2 := __k_p2_7; (let r1 := (__kayo_fn_variant_rank ord e1 v1); (let r2 := (__kayo_fn_variant_rank ord e2 v2); (if (r1 != r2) then (pure (decide (r1 < r2))) else ((__kayo_req_keys_before ord p1 p2)))))))))))))))))
def __kayo_body_key_before (ord : DeclOrder) (a : KVal) (b : KVal) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((KVal.Bool x), (KVal.Bool y)) => (if (!x) then (pure y) else pure false) | ((KVal.Int _ x), (KVal.Int _ y)) => (pure (decide (x < y))) | ((KVal.U256Val x), (KVal.U256Val y)) => (pure (decide (x < y))) | ((KVal.F32Val x), (KVal.F32Val y)) => (pure (decide (x < y))) | ((KVal.F64Val x), (KVal.F64Val y)) => (pure (decide (x < y))) | ((KVal.Bytes x), (KVal.Bytes y)) => (KayoBody.lift (__kayo_fn_byte_key_before x y (0 : UInt64))) | ((KVal.SomeVal _), (KVal.NoneVal )) | ((KVal.OkVal _), (KVal.ErrVal _)) => (pure true) | ((KVal.SomeVal x), (KVal.SomeVal y)) | ((KVal.OkVal x), (KVal.OkVal y)) | ((KVal.ErrVal x), (KVal.ErrVal y)) => ((__kayo_req_key_before ord x y)) | ((KVal.Tuple x u), (KVal.Tuple y v)) => (if (x == y) then ((__kayo_req_key_before ord u v)) else ((__kayo_req_key_before ord x y))) | ((KVal.List xs), (KVal.List ys)) | ((KVal.NTuple xs), (KVal.NTuple ys)) => ((__kayo_req_keys_before ord xs ys)) | ((KVal.Struct s xs), (KVal.Struct _ ys)) => ((__kayo_req_keys_before ord (__kayo_fn_decl_field_vals ord s xs) (__kayo_fn_decl_field_vals ord s ys))) | ((KVal.Ctor _ _ _), (KVal.Ctor _ _ _)) | ((KVal.Ctor _ _ _), (KVal.CtorStruct _ _ _)) | ((KVal.CtorStruct _ _ _), (KVal.Ctor _ _ _)) | ((KVal.CtorStruct _ _ _), (KVal.CtorStruct _ _ _)) => ((__kayo_req_ctor_key_before ord a b)) | _ => (pure false)))
def __kayo_body_keys_before (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) : KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut Empty Bool :=
  (let __k_scrut_0 := (xs, ys); (match __k_scrut_0 with | ((x :: rest), (y :: tail)) => (if (x == y) then ((__kayo_req_keys_before ord rest tail)) else ((__kayo_req_key_before ord x y))) | _ => (pure (decide ((UInt64.ofNat (xs).length) < (UInt64.ofNat (ys).length))))))
def kayo_ctor_key_before_body : kayo_ctor_key_beforeIn → KayoBody kayo_ctor_key_beforeIn kayo_ctor_key_beforeOut Empty kayo_ctor_key_beforeOut
  | .call_ctor_key_before ord a b => do let v ← __kayo_body_ctor_key_before ord a b; pure (.ret_ctor_key_before v)
  | .call_key_before ord a b => do let v ← __kayo_body_key_before ord a b; pure (.ret_key_before v)
  | .call_keys_before ord xs ys => do let v ← __kayo_body_keys_before ord xs ys; pure (.ret_keys_before v)
def kayo_ctor_key_before_step (r : kayo_ctor_key_beforeIn → Outcome kayo_ctor_key_beforeOut) (s : kayo_ctor_key_beforeIn) := (kayo_ctor_key_before_body s).run r
theorem kayo_ctor_key_before_fuel_mono : FuelMono (runFuel kayo_ctor_key_before_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_ctor_key_before_body)
theorem kayo_ctor_key_before_step_eq (__r : kayo_ctor_key_beforeIn → Outcome kayo_ctor_key_beforeOut) (ord : DeclOrder) (a : KVal) (b : KVal) :
    kayo_ctor_key_before_step __r (.call_ctor_key_before ord a b) =
      KayoProg.run (do let v ← __kayo_body_ctor_key_before ord a b; pure (.ret_ctor_key_before v)) __r := rfl
abbrev kayo_key_beforeIn := kayo_ctor_key_beforeIn
abbrev kayo_key_beforeOut := kayo_ctor_key_beforeOut
abbrev kayo_key_before_step := kayo_ctor_key_before_step
theorem kayo_key_before_fuel_mono : FuelMono (runFuel kayo_key_before_step) := kayo_ctor_key_before_fuel_mono
theorem kayo_key_before_step_eq (__r : kayo_ctor_key_beforeIn → Outcome kayo_ctor_key_beforeOut) (ord : DeclOrder) (a : KVal) (b : KVal) :
    kayo_key_before_step __r (.call_key_before ord a b) =
      KayoProg.run (do let v ← __kayo_body_key_before ord a b; pure (.ret_key_before v)) __r := rfl
abbrev kayo_keys_beforeIn := kayo_ctor_key_beforeIn
abbrev kayo_keys_beforeOut := kayo_ctor_key_beforeOut
abbrev kayo_keys_before_step := kayo_ctor_key_before_step
theorem kayo_keys_before_fuel_mono : FuelMono (runFuel kayo_keys_before_step) := kayo_ctor_key_before_fuel_mono
theorem kayo_keys_before_step_eq (__r : kayo_ctor_key_beforeIn → Outcome kayo_ctor_key_beforeOut) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) :
    kayo_keys_before_step __r (.call_keys_before ord xs ys) =
      KayoProg.run (do let v ← __kayo_body_keys_before ord xs ys; pure (.ret_keys_before v)) __r := rfl
def __kayo_fn_ctor_key_before_fuel (fuel : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) : Outcome Bool := do
  match ← runFuel kayo_ctor_key_before_step fuel (.call_ctor_key_before ord a b) with
  | .ret_ctor_key_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_ctor_key_before := @__kayo_fn_ctor_key_before_fuel
def __kayo_fn_ctor_key_before (ord : DeclOrder) (a : KVal) (b : KVal) : Outcome Bool := __kayo_fn_ctor_key_before_fuel defaultFuel ord a b
def __kayo_fn_key_before_fuel (fuel : Nat) (ord : DeclOrder) (a : KVal) (b : KVal) : Outcome Bool := do
  match ← runFuel kayo_ctor_key_before_step fuel (.call_key_before ord a b) with
  | .ret_key_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_key_before := @__kayo_fn_key_before_fuel
def __kayo_fn_key_before (ord : DeclOrder) (a : KVal) (b : KVal) : Outcome Bool := __kayo_fn_key_before_fuel defaultFuel ord a b
def __kayo_fn_keys_before_fuel (fuel : Nat) (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := do
  match ← runFuel kayo_ctor_key_before_step fuel (.call_keys_before ord xs ys) with
  | .ret_keys_before v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_keys_before := @__kayo_fn_keys_before_fuel
def __kayo_fn_keys_before (ord : DeclOrder) (xs : (List KVal)) (ys : (List KVal)) : Outcome Bool := __kayo_fn_keys_before_fuel defaultFuel ord xs ys
end
def __kayo_fn_insert_entry {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] [KayoCmp V] (ord : DeclOrder) (pair : (KVal × V)) (entries : (List (KVal × V))) : Outcome (List (KVal × V)) :=
  ((match entries with | [] => (pure [pair]) | (head :: rest) => (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_key_before ord (pair).fst (head).fst)); if __k_if_0 then (pure ([pair] ++ entries)) else (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_insert_entry ord pair rest)); pure ([head] ++ __k_b_1)))) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
@[expose] def __kayo_fn_ordered_entries {V : Type} [BEq V] [KayoCanon V] [KayoKeyOrd V] [KayoCmp V] (ord : DeclOrder) (m : (KayoMap KVal V)) : Outcome (List (KVal × V)) :=
  ((do let __k_fl_0 ← (pure (m).entries); let __k_fi_1 ← (pure ([] : List (KVal × V))); __k_fl_0.foldlM (fun acc pair => (KayoBody.lift (__kayo_fn_insert_entry ord pair acc))) __k_fi_1) : KayoBody Unit Unit Empty (List (KVal × V))).run (fun _ => .timeout)
def __kayo_fn_join_hint (a : WidthHint) (b : WidthHint) : WidthHint :=
  Id.run ((let __k_scrut_0 := (a, b); (match __k_scrut_0 with | ((WidthHint.Required _), _) => (pure a) | (_, (WidthHint.Required _)) => (pure b) | ((WidthHint.Binding ), (WidthHint.Fixed t)) | ((WidthHint.Fixed t), (WidthHint.Binding )) => (pure (WidthHint.Required t)) | ((WidthHint.Unknown ), _) => (pure b) | _ => (pure a))) : Id WidthHint)
def __kayo_fn_only_constraint (h : WidthHint) : WidthHint :=
  (match h with | (WidthHint.Required _) => h | _ => (WidthHint.Unknown ))
@[expose] section
inductive kayo_fixed_literalsIn where
  | call_fixed_literals (e : KExpr) (t : KType)
  | call_resolve_list_literals (xs : (List KListElem)) (t : KType)
  | call_resolve_literals (e : KExpr) (expected : (Option KType))
  | call_resolve_operands (es : (List KExpr)) (tys : (List KType))
  | call_resolve_return (b : KBlock) (ty : KType)
inductive kayo_fixed_literalsOut where
  | ret_fixed_literals : KExpr → kayo_fixed_literalsOut
  | ret_resolve_list_literals : (List KListElem) → kayo_fixed_literalsOut
  | ret_resolve_literals : KExpr → kayo_fixed_literalsOut
  | ret_resolve_operands : (List KExpr) → kayo_fixed_literalsOut
  | ret_resolve_return : KBlock → kayo_fixed_literalsOut
abbrev __kayo_req_fixed_literals {ε : Type} (e : KExpr) (t : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut ε KExpr :=
  KayoBody.bind (KayoBody.request (.call_fixed_literals e t)) fun
    | .ret_fixed_literals v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_list_literals {ε : Type} (xs : (List KListElem)) (t : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut ε (List KListElem) :=
  KayoBody.bind (KayoBody.request (.call_resolve_list_literals xs t)) fun
    | .ret_resolve_list_literals v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_literals {ε : Type} (e : KExpr) (expected : (Option KType)) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut ε KExpr :=
  KayoBody.bind (KayoBody.request (.call_resolve_literals e expected)) fun
    | .ret_resolve_literals v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_operands {ε : Type} (es : (List KExpr)) (tys : (List KType)) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut ε (List KExpr) :=
  KayoBody.bind (KayoBody.request (.call_resolve_operands es tys)) fun
    | .ret_resolve_operands v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_resolve_return {ε : Type} (b : KBlock) (ty : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut ε KBlock :=
  KayoBody.bind (KayoBody.request (.call_resolve_return b ty)) fun
    | .ret_resolve_return v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_fixed_literals (e : KExpr) (t : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty KExpr :=
  (match e with | (KExpr.If _ _ _) | (KExpr.Block _) => ((__kayo_req_resolve_literals e (Option.some t))) | (KExpr.IntLit n) => (pure (KExpr.FixedLit t n)) | (KExpr.HexLit h) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_hex_integer h)); pure (KExpr.FixedLit t __k_ca_0)) | (KExpr.Neg (KExpr.IntLit n)) => (do let __k_ca_1 ← (KayoLift.kLift (KayoInt.kNeg n)); pure (KExpr.FixedLit t __k_ca_1)) | (KExpr.Neg (KExpr.HexLit h)) => (do let __k_ca_3 ← (do let __k_ng_2 ← (KayoBody.lift (__kayo_fn_hex_integer h)); KayoLift.kLift (KayoInt.kNeg __k_ng_2)); pure (KExpr.FixedLit t __k_ca_3)) | (KExpr.Add a b) => (do let __k_ca_4 ← ((__kayo_req_fixed_literals a t)); let __k_ca_5 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Add __k_ca_4 __k_ca_5)) | (KExpr.Sub a b) => (do let __k_ca_6 ← ((__kayo_req_fixed_literals a t)); let __k_ca_7 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Sub __k_ca_6 __k_ca_7)) | (KExpr.Mul a b) => (do let __k_ca_8 ← ((__kayo_req_fixed_literals a t)); let __k_ca_9 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Mul __k_ca_8 __k_ca_9)) | (KExpr.Div a b) => (do let __k_ca_10 ← ((__kayo_req_fixed_literals a t)); let __k_ca_11 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Div __k_ca_10 __k_ca_11)) | (KExpr.Rem a b) => (do let __k_ca_12 ← ((__kayo_req_fixed_literals a t)); let __k_ca_13 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Rem __k_ca_12 __k_ca_13)) | (KExpr.BitAnd a b) => (do let __k_ca_14 ← ((__kayo_req_fixed_literals a t)); let __k_ca_15 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.BitAnd __k_ca_14 __k_ca_15)) | (KExpr.BitOr a b) => (do let __k_ca_16 ← ((__kayo_req_fixed_literals a t)); let __k_ca_17 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.BitOr __k_ca_16 __k_ca_17)) | (KExpr.BitXor a b) => (do let __k_ca_18 ← ((__kayo_req_fixed_literals a t)); let __k_ca_19 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.BitXor __k_ca_18 __k_ca_19)) | (KExpr.Shl a b) => (do let __k_ca_20 ← ((__kayo_req_fixed_literals a t)); let __k_ca_21 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Shl __k_ca_20 __k_ca_21)) | (KExpr.Shr a b) => (do let __k_ca_22 ← ((__kayo_req_fixed_literals a t)); let __k_ca_23 ← ((__kayo_req_fixed_literals b t)); pure (KExpr.Shr __k_ca_22 __k_ca_23)) | _ => (pure e))
def __kayo_body_resolve_list_literals (xs : (List KListElem)) (t : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty (List KListElem) :=
  (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List KListElem)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_4 ← (match x with | (KListElem.Expr e) => (do let __k_ca_3 ← ((__kayo_req_resolve_literals e (Option.some t))); pure (KListElem.Expr __k_ca_3)) | (KListElem.Spread _) => (pure x)); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1)
def __kayo_body_resolve_literals (e : KExpr) (expected : (Option KType)) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty KExpr :=
  (match expected with | Option.none => (pure e) | (Option.some t) => (match e with | (KExpr.Block b) => (do let __k_ca_0 ← ((__kayo_req_resolve_return b t)); pure (KExpr.Block __k_ca_0)) | (KExpr.Inst ts target) => (do let __k_ca_1 ← ((__kayo_req_resolve_literals target expected)); pure (KExpr.Inst ts __k_ca_1)) | (KExpr.If c yes no) => (do let __k_ca_2 ← ((__kayo_req_resolve_return yes t)); let __k_ca_4 ← (match no with | (Option.some other) => (do let __k_arg_3 ← ((__kayo_req_resolve_literals other expected)); pure (Option.some __k_arg_3)) | Option.none => (pure Option.none)); pure (KExpr.If c __k_ca_2 __k_ca_4)) | _ => (let __k_scrut_5 := (t, e); (match __k_scrut_5 with | ((KType.Generic "Map" (KTypeList.Cons kt (KTypeList.Single vt))), (KExpr.QualCall "Map" "insert" (m :: (k :: [v])))) => (do let __k_ca_9 ← (do let __k_el_6 ← ((__kayo_req_resolve_literals m expected)); let __k_el_7 ← ((__kayo_req_resolve_literals k (Option.some kt))); let __k_el_8 ← ((__kayo_req_resolve_literals v (Option.some vt))); pure [__k_el_6, __k_el_7, __k_el_8]); pure (KExpr.QualCall "Map" "insert" __k_ca_9)) | ((KType.Generic "Set" (KTypeList.Single et)), (KExpr.QualCall "Set" "insert" (s :: [x]))) => (do let __k_ca_12 ← (do let __k_el_10 ← ((__kayo_req_resolve_literals s expected)); let __k_el_11 ← ((__kayo_req_resolve_literals x (Option.some et))); pure [__k_el_10, __k_el_11]); pure (KExpr.QualCall "Set" "insert" __k_ca_12)) | ((KType.Generic "List" (KTypeList.Single et)), (KExpr.List xs)) => (do let __k_ca_13 ← ((__kayo_req_resolve_list_literals xs et)); pure (KExpr.List __k_ca_13)) | ((KType.Tuple «at» ts), (KExpr.Tuple a rest)) => (do let __k_ca_14 ← ((__kayo_req_resolve_literals a (Option.some «at»))); let __k_ca_15 ← ((__kayo_req_resolve_operands rest (__kayo_fn_type_list_vec ts))); pure (KExpr.Tuple __k_ca_14 __k_ca_15)) | _ => (match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => ((__kayo_req_fixed_literals e t)) | _ => (pure e))))))
def __kayo_body_resolve_operands (es : (List KExpr)) (tys : (List KType)) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty (List KExpr) :=
  (let __k_scrut_0 := (es, tys); (match __k_scrut_0 with | ((e :: er), (t :: tr)) => (do let __k_a_2 ← (do let __k_el_1 ← ((__kayo_req_resolve_literals e (Option.some t))); pure [__k_el_1]); let __k_b_3 ← ((__kayo_req_resolve_operands er tr)); pure (__k_a_2 ++ __k_b_3)) | _ => (pure es)))
def __kayo_body_resolve_return (b : KBlock) (ty : KType) : KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty KBlock :=
  (match b with | (KBlock.Tail e) => (do let __k_ca_0 ← ((__kayo_req_resolve_literals e (Option.some ty))); pure (KBlock.Tail __k_ca_0)) | (KBlock.StmtSeq (KStmt.Let (KPat.Var n) Option.none value) (KBlock.Tail (KExpr.Var result))) => (if (n == result) then (pure (KBlock.StmtSeq (KStmt.Let (KPat.Var n) (Option.some ty) value) (KBlock.Tail (KExpr.Var result)))) else (pure b)) | (KBlock.StmtSeq stmt rest) => (do let __k_ca_1 ← ((__kayo_req_resolve_return rest ty)); pure (KBlock.StmtSeq stmt __k_ca_1)) | (KBlock.ExprSeq e rest) => (do let __k_ca_2 ← ((__kayo_req_resolve_return rest ty)); pure (KBlock.ExprSeq e __k_ca_2)) | (KBlock.Empty ) => (pure b))
def kayo_fixed_literals_body : kayo_fixed_literalsIn → KayoBody kayo_fixed_literalsIn kayo_fixed_literalsOut Empty kayo_fixed_literalsOut
  | .call_fixed_literals e t => do let v ← __kayo_body_fixed_literals e t; pure (.ret_fixed_literals v)
  | .call_resolve_list_literals xs t => do let v ← __kayo_body_resolve_list_literals xs t; pure (.ret_resolve_list_literals v)
  | .call_resolve_literals e expected => do let v ← __kayo_body_resolve_literals e expected; pure (.ret_resolve_literals v)
  | .call_resolve_operands es tys => do let v ← __kayo_body_resolve_operands es tys; pure (.ret_resolve_operands v)
  | .call_resolve_return b ty => do let v ← __kayo_body_resolve_return b ty; pure (.ret_resolve_return v)
def kayo_fixed_literals_step (r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (s : kayo_fixed_literalsIn) := (kayo_fixed_literals_body s).run r
theorem kayo_fixed_literals_fuel_mono : FuelMono (runFuel kayo_fixed_literals_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_fixed_literals_body)
theorem kayo_fixed_literals_step_eq (__r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (e : KExpr) (t : KType) :
    kayo_fixed_literals_step __r (.call_fixed_literals e t) =
      KayoProg.run (do let v ← __kayo_body_fixed_literals e t; pure (.ret_fixed_literals v)) __r := rfl
abbrev kayo_resolve_list_literalsIn := kayo_fixed_literalsIn
abbrev kayo_resolve_list_literalsOut := kayo_fixed_literalsOut
abbrev kayo_resolve_list_literals_step := kayo_fixed_literals_step
theorem kayo_resolve_list_literals_fuel_mono : FuelMono (runFuel kayo_resolve_list_literals_step) := kayo_fixed_literals_fuel_mono
theorem kayo_resolve_list_literals_step_eq (__r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (xs : (List KListElem)) (t : KType) :
    kayo_resolve_list_literals_step __r (.call_resolve_list_literals xs t) =
      KayoProg.run (do let v ← __kayo_body_resolve_list_literals xs t; pure (.ret_resolve_list_literals v)) __r := rfl
abbrev kayo_resolve_literalsIn := kayo_fixed_literalsIn
abbrev kayo_resolve_literalsOut := kayo_fixed_literalsOut
abbrev kayo_resolve_literals_step := kayo_fixed_literals_step
theorem kayo_resolve_literals_fuel_mono : FuelMono (runFuel kayo_resolve_literals_step) := kayo_fixed_literals_fuel_mono
theorem kayo_resolve_literals_step_eq (__r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (e : KExpr) (expected : (Option KType)) :
    kayo_resolve_literals_step __r (.call_resolve_literals e expected) =
      KayoProg.run (do let v ← __kayo_body_resolve_literals e expected; pure (.ret_resolve_literals v)) __r := rfl
abbrev kayo_resolve_operandsIn := kayo_fixed_literalsIn
abbrev kayo_resolve_operandsOut := kayo_fixed_literalsOut
abbrev kayo_resolve_operands_step := kayo_fixed_literals_step
theorem kayo_resolve_operands_fuel_mono : FuelMono (runFuel kayo_resolve_operands_step) := kayo_fixed_literals_fuel_mono
theorem kayo_resolve_operands_step_eq (__r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (es : (List KExpr)) (tys : (List KType)) :
    kayo_resolve_operands_step __r (.call_resolve_operands es tys) =
      KayoProg.run (do let v ← __kayo_body_resolve_operands es tys; pure (.ret_resolve_operands v)) __r := rfl
abbrev kayo_resolve_returnIn := kayo_fixed_literalsIn
abbrev kayo_resolve_returnOut := kayo_fixed_literalsOut
abbrev kayo_resolve_return_step := kayo_fixed_literals_step
theorem kayo_resolve_return_fuel_mono : FuelMono (runFuel kayo_resolve_return_step) := kayo_fixed_literals_fuel_mono
theorem kayo_resolve_return_step_eq (__r : kayo_fixed_literalsIn → Outcome kayo_fixed_literalsOut) (b : KBlock) (ty : KType) :
    kayo_resolve_return_step __r (.call_resolve_return b ty) =
      KayoProg.run (do let v ← __kayo_body_resolve_return b ty; pure (.ret_resolve_return v)) __r := rfl
def __kayo_fn_fixed_literals_fuel (fuel : Nat) (e : KExpr) (t : KType) : Outcome KExpr := do
  match ← runFuel kayo_fixed_literals_step fuel (.call_fixed_literals e t) with
  | .ret_fixed_literals v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_fixed_literals := @__kayo_fn_fixed_literals_fuel
def __kayo_fn_fixed_literals (e : KExpr) (t : KType) : Outcome KExpr := __kayo_fn_fixed_literals_fuel defaultFuel e t
def __kayo_fn_resolve_list_literals_fuel (fuel : Nat) (xs : (List KListElem)) (t : KType) : Outcome (List KListElem) := do
  match ← runFuel kayo_fixed_literals_step fuel (.call_resolve_list_literals xs t) with
  | .ret_resolve_list_literals v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_list_literals := @__kayo_fn_resolve_list_literals_fuel
def __kayo_fn_resolve_list_literals (xs : (List KListElem)) (t : KType) : Outcome (List KListElem) := __kayo_fn_resolve_list_literals_fuel defaultFuel xs t
def __kayo_fn_resolve_literals_fuel (fuel : Nat) (e : KExpr) (expected : (Option KType)) : Outcome KExpr := do
  match ← runFuel kayo_fixed_literals_step fuel (.call_resolve_literals e expected) with
  | .ret_resolve_literals v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_literals := @__kayo_fn_resolve_literals_fuel
def __kayo_fn_resolve_literals (e : KExpr) (expected : (Option KType)) : Outcome KExpr := __kayo_fn_resolve_literals_fuel defaultFuel e expected
def __kayo_fn_resolve_operands_fuel (fuel : Nat) (es : (List KExpr)) (tys : (List KType)) : Outcome (List KExpr) := do
  match ← runFuel kayo_fixed_literals_step fuel (.call_resolve_operands es tys) with
  | .ret_resolve_operands v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_operands := @__kayo_fn_resolve_operands_fuel
def __kayo_fn_resolve_operands (es : (List KExpr)) (tys : (List KType)) : Outcome (List KExpr) := __kayo_fn_resolve_operands_fuel defaultFuel es tys
def __kayo_fn_resolve_return_fuel (fuel : Nat) (b : KBlock) (ty : KType) : Outcome KBlock := do
  match ← runFuel kayo_fixed_literals_step fuel (.call_resolve_return b ty) with
  | .ret_resolve_return v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_resolve_return := @__kayo_fn_resolve_return_fuel
def __kayo_fn_resolve_return (b : KBlock) (ty : KType) : Outcome KBlock := __kayo_fn_resolve_return_fuel defaultFuel b ty
end
def __kayo_fn_value_hint (v : KVal) : WidthHint :=
  (match v with | (KVal.Int (KWidth.U8 ) _) => (WidthHint.Fixed (KType.U8 )) | (KVal.Int (KWidth.U16 ) _) => (WidthHint.Fixed (KType.U16 )) | (KVal.Int (KWidth.U32 ) _) => (WidthHint.Fixed (KType.U32 )) | (KVal.Int (KWidth.U64 ) _) => (WidthHint.Fixed (KType.U64 )) | (KVal.Int (KWidth.I64 ) _) => (WidthHint.Fixed (KType.I64 )) | (KVal.U256Val _) => (WidthHint.Fixed (KType.U256 )) | _ => (WidthHint.Unknown ))
def __kayo_fn_fixed_hint (t : KType) : WidthHint :=
  Id.run ((match t with | (KType.U8 ) | (KType.U16 ) | (KType.U32 ) | (KType.U64 ) | (KType.I64 ) | (KType.U256 ) => (pure (WidthHint.Fixed t)) | _ => (pure WidthHint.Unknown)) : Id WidthHint)
@[expose] section
inductive kayo_width_hintIn where
  | call_width_hint (e : KExpr) (scope : (KayoMap String WidthHint))
inductive kayo_width_hintOut where
  | ret_width_hint : WidthHint → kayo_width_hintOut
abbrev __kayo_req_width_hint {ε : Type} (e : KExpr) (scope : (KayoMap String WidthHint)) : KayoBody kayo_width_hintIn kayo_width_hintOut ε WidthHint :=
  KayoBody.bind (KayoBody.request (.call_width_hint e scope)) fun
    | .ret_width_hint v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : KayoBody kayo_width_hintIn kayo_width_hintOut Empty WidthHint :=
  (match e with | (KExpr.Var x) => (pure (KayoMap.getOr scope x WidthHint.Unknown)) | (KExpr.FixedLit t _) => (pure (__kayo_fn_fixed_hint t)) | (KExpr.Neg x) => ((__kayo_req_width_hint x scope)) | (KExpr.Not x) => (do let __k_arg_0 ← ((__kayo_req_width_hint x scope)); pure (__kayo_fn_only_constraint __k_arg_0)) | (KExpr.Add a b) | (KExpr.Sub a b) | (KExpr.Mul a b) | (KExpr.Div a b) | (KExpr.Rem a b) | (KExpr.BitAnd a b) | (KExpr.BitOr a b) | (KExpr.BitXor a b) | (KExpr.Shl a b) | (KExpr.Shr a b) => (do let __k_arg_1 ← ((__kayo_req_width_hint a scope)); let __k_arg_2 ← ((__kayo_req_width_hint b scope)); pure (__kayo_fn_join_hint __k_arg_1 __k_arg_2)) | (KExpr.Eq a b) | (KExpr.Ne a b) | (KExpr.Lt a b) | (KExpr.Le a b) | (KExpr.Gt a b) | (KExpr.Ge a b) | (KExpr.And a b) | (KExpr.Or a b) | (KExpr.Implies a b) => (do let __k_arg_5 ← (do let __k_arg_3 ← ((__kayo_req_width_hint a scope)); let __k_arg_4 ← ((__kayo_req_width_hint b scope)); pure (__kayo_fn_join_hint __k_arg_3 __k_arg_4)); pure (__kayo_fn_only_constraint __k_arg_5)) | (KExpr.If (KCondExpr.Wrap c) yes no) => (do let __k_lv_6 ← (match no with | (Option.some x) => ((__kayo_req_width_hint x scope)) | _ => (pure WidthHint.Unknown)); (let alt := __k_lv_6; (do let __k_arg_8 ← (do let __k_arg_7 ← ((__kayo_req_width_hint c scope)); pure (__kayo_fn_only_constraint __k_arg_7)); let __k_arg_10 ← (do let __k_arg_9 ← ((__kayo_req_width_hint (KExpr.Block yes) scope)); pure (__kayo_fn_join_hint __k_arg_9 alt)); pure (__kayo_fn_join_hint __k_arg_8 __k_arg_10)))) | (KExpr.Block (KBlock.Tail x)) => ((__kayo_req_width_hint x scope)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Let p ty x) rest)) => ((__kayo_req_width_hint (KExpr.Let p ty x (KExpr.Block rest)) scope)) | (KExpr.Block (KBlock.ExprSeq x rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Requires x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Expr x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Emit x) rest)) | (KExpr.Block (KBlock.StmtSeq (KStmt.Discard x) rest)) => (do let __k_arg_12 ← (do let __k_arg_11 ← ((__kayo_req_width_hint x scope)); pure (__kayo_fn_only_constraint __k_arg_11)); let __k_arg_13 ← ((__kayo_req_width_hint (KExpr.Block rest) scope)); pure (__kayo_fn_join_hint __k_arg_12 __k_arg_13)) | (KExpr.Let p ty x body) => (do let __k_lv_14 ← ((__kayo_req_width_hint x scope)); (let h := __k_lv_14; (do let __k_lv_15 ← (match ty with | (Option.some t) => (pure (__kayo_fn_join_hint h (__kayo_fn_fixed_hint t))) | _ => (pure h)); (let bound := __k_lv_15; (do let __k_lv_16 ← (match p with | (KPat.Var n) => (pure (KayoMap.insert scope n bound)) | _ => (pure scope)); (let inner := __k_lv_16; (do let __k_arg_17 ← ((__kayo_req_width_hint body inner)); pure (__kayo_fn_join_hint (__kayo_fn_only_constraint bound) __k_arg_17)))))))) | _ => (pure WidthHint.Unknown))
def kayo_width_hint_body : kayo_width_hintIn → KayoBody kayo_width_hintIn kayo_width_hintOut Empty kayo_width_hintOut
  | .call_width_hint e scope => do let v ← __kayo_body_width_hint e scope; pure (.ret_width_hint v)
def kayo_width_hint_step (r : kayo_width_hintIn → Outcome kayo_width_hintOut) (s : kayo_width_hintIn) := (kayo_width_hint_body s).run r
theorem kayo_width_hint_fuel_mono : FuelMono (runFuel kayo_width_hint_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_width_hint_body)
def __kayo_fn_width_hint_fuel (fuel : Nat) (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := do
  match ← runFuel kayo_width_hint_step fuel (.call_width_hint e scope) with
  | .ret_width_hint v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_width_hint := @__kayo_fn_width_hint_fuel
def __kayo_fn_width_hint (e : KExpr) (scope : (KayoMap String WidthHint)) : Outcome WidthHint := __kayo_fn_width_hint_fuel defaultFuel e scope
end
@[expose] def __kayo_fn_resolve_binding (p : KPat) (ty : (Option KType)) (value : KExpr) (body : KExpr) (env : (KayoMap String KVal)) : Outcome KExpr :=
  ((let __k_scrut_0 := (p, ty); (match __k_scrut_0 with | ((KPat.Var n), Option.none) => (do let __k_lv_3 ← (do let __k_fl_1 ← (pure (env).entries); let __k_fi_2 ← (pure (KayoMap.empty : KayoMap String WidthHint)); __k_fl_1.foldlM (fun acc pair => (pure (KayoMap.insert acc (pair).fst (__kayo_fn_value_hint (pair).snd)))) __k_fi_2); (let scope := __k_lv_3; (do let __k_lv_5 ← (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_width_hint body (KayoMap.insert scope n WidthHint.Binding))); pure (__kayo_fn_only_constraint __k_arg_4)); (let constraint := __k_lv_5; (do let __k_lv_8 ← (do let __k_scrut_7 ← (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_width_hint value scope)); pure (__kayo_fn_join_hint constraint __k_arg_6)); (match __k_scrut_7 with | (WidthHint.Required t) | (WidthHint.Fixed t) => (pure (Option.some t)) | _ => (pure Option.none))); (let expected := __k_lv_8; (KayoBody.lift (__kayo_fn_resolve_literals value expected)))))))) | _ => (KayoBody.lift (__kayo_fn_resolve_literals value ty)))) : KayoBody Unit Unit Empty KExpr).run (fun _ => .timeout)
@[expose] def __kayo_fn_v2_param_min (p : KGenericParam) : KayoRes (Option Int) :=
  (match p with | (KGenericParam.ConstNat _) => (pure (Option.some (0 : Int))) | (KGenericParam.ConstNatGe _ min) => (pure (Option.some min)) | (KGenericParam.Type _) | (KGenericParam.Bound _ _) | (KGenericParam.RefBound _ _ _) => (pure Option.none))
@[expose] def __kayo_fn_declared_tapes (tps : (KayoMap String KVal)) : (KayoMap String KVal) :=
  Id.run ((do let __k_fl_0 ← (pure (tps).entries); let __k_fi_1 ← (pure tps); __k_fl_0.foldlM (fun acc e => (if (kayoStrStartsWith (e).fst "#") then (pure (KayoMap.remove acc (e).fst)) else (pure acc))) __k_fi_1) : Id (KayoMap String KVal))
@[expose] def __kayo_fn_v2_param_name (p : KGenericParam) : KayoRes String :=
  (match p with | (KGenericParam.Type n) | (KGenericParam.Bound n _) | (KGenericParam.RefBound n _ _) | (KGenericParam.ConstNat n) | (KGenericParam.ConstNatGe n _) => (pure n))
def __kayo_fn_vec_type_list (ts : (List KType)) : KayoRes KTypeList :=
  (match ts with | [] => (pure KTypeList.Nil) | [t] => (pure (KTypeList.Single t)) | (t :: rest) => (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_vec_type_list rest)); pure (KTypeList.Cons t __k_ca_0)))
@[expose] def __kayo_fn_inst_operands (n : String) (op : String) (ts : (List KType)) (arity : UInt64) : KayoRes (List KType) :=
  (do let __k_lv_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_vec_type_list ts)); pure (KType.Generic n __k_ca_0)); (let whole := __k_lv_1; (let __k_scrut_2 := (n, (op, ts)); (match __k_scrut_2 with | (_, ("empty", _)) | (_, ("None", _)) => (pure ([] : List KType)) | ("Option", ("Some", [t])) | ("Result", ("Ok", (t :: [_]))) | ("Result", ("Err", (_ :: [t]))) => (pure [t]) | ("List", ("push", [t])) | ("Set", ("insert", [t])) | ("Set", ("contains", [t])) | ("Set", ("remove", [t])) | ("Map", ("get", (t :: [_]))) | ("Map", ("contains", (t :: [_]))) | ("Map", ("remove", (t :: [_]))) => (pure [whole, t]) | ("List", ("concat", _)) | ("List", ("union", _)) | ("Set", ("concat", _)) | ("Set", ("union", _)) => (pure [whole, whole]) | ("List", ("get", _)) | ("List", ("take", _)) | ("List", ("drop", _)) => (pure [whole, KType.U64]) | ("List", ("get_or", [t])) | ("List", ("set", [t])) => (pure [whole, KType.U64, t]) | ("Map", ("insert", (k :: [v]))) | ("Map", ("get_or", (k :: [v]))) => (pure [whole, k, v]) | ("Option", ("unwrap_or", [t])) | ("Result", ("unwrap_or", (t :: [_]))) => (pure [whole, t]) | ("Map", ("reduce_by_key", (k :: [v]))) => (if (arity == (3 : UInt64)) then (pure [(KType.Generic "List" (KTypeList.Single (KType.Tuple k (KTypeList.Single KType.Any)))), v]) else (pure [KType.Any, KType.Any, v])) | _ => (pure [whole])))))
@[expose] section
inductive kayo_parse_float_lit_valIn where
  | call_parse_float_lit_val (text : String)
inductive kayo_parse_float_lit_valOut where
  | ret_parse_float_lit_val : KVal → kayo_parse_float_lit_valOut
abbrev __kayo_req_parse_float_lit_val {ε : Type} (text : String) : KayoBody kayo_parse_float_lit_valIn kayo_parse_float_lit_valOut ε KVal :=
  KayoBody.bind (KayoBody.request (.call_parse_float_lit_val text)) fun
    | .ret_parse_float_lit_val v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_parse_float_lit_val (text : String) : KayoBody kayo_parse_float_lit_valIn kayo_parse_float_lit_valOut Empty KVal :=
  (if (kayoStrEndsWith text "f32") then (do let __k_ca_3 ← (do let __k_f0_2 ← (do let __k_w0_1 ← (do let __k_iv_0 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits text true)); pure (UInt64.ofInt __k_iv_0)); pure (UInt32.ofNat __k_w0_1.toNat)); pure (KayoF32.fromBits __k_f0_2)); pure (KVal.F32Val __k_ca_3)) else (do let __k_ca_6 ← (do let __k_f0_5 ← (do let __k_iv_4 ← (KayoBody.lift (__kayo_fn_parse_float_lit_bits text false)); pure (UInt64.ofInt __k_iv_4)); pure (KayoF64.fromBits __k_f0_5)); pure (KVal.F64Val __k_ca_6)))
def kayo_parse_float_lit_val_body : kayo_parse_float_lit_valIn → KayoBody kayo_parse_float_lit_valIn kayo_parse_float_lit_valOut Empty kayo_parse_float_lit_valOut
  | .call_parse_float_lit_val text => do let v ← __kayo_body_parse_float_lit_val text; pure (.ret_parse_float_lit_val v)
def kayo_parse_float_lit_val_step (r : kayo_parse_float_lit_valIn → Outcome kayo_parse_float_lit_valOut) (s : kayo_parse_float_lit_valIn) := (kayo_parse_float_lit_val_body s).run r
theorem kayo_parse_float_lit_val_fuel_mono : FuelMono (runFuel kayo_parse_float_lit_val_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_parse_float_lit_val_body)
def __kayo_fn_parse_float_lit_val_fuel (fuel : Nat) (text : String) : Outcome KVal := do
  match ← runFuel kayo_parse_float_lit_val_step fuel (.call_parse_float_lit_val text) with
  | .ret_parse_float_lit_val v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_parse_float_lit_val := @__kayo_fn_parse_float_lit_val_fuel
def __kayo_fn_parse_float_lit_val (text : String) : Outcome KVal := __kayo_fn_parse_float_lit_val_fuel defaultFuel text
end
@[expose] def __kayo_fn_decl_order_add_enum (ord : DeclOrder) (e : String) (vs : (List (String × (List String)))) : KayoRes DeclOrder :=
  (do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_add_variant_ranks e vs (0 : Int) (KayoMap.empty : KayoMap String Int) (ord).fields)); (let __k_p1_1 := (__k_lv_0).1; let __k_p2_2 := (__k_lv_0).2; (let ranks := __k_p1_1; (let fields := __k_p2_2; (pure ({ variants := (KayoMap.insert (ord).variants e ranks), fields := fields } : DeclOrder))))))
@[expose] def __kayo_fn_decl_order_add_struct (ord : DeclOrder) (s : String) (names : (List String)) : DeclOrder :=
  Id.run ((pure ({ ord with fields := (KayoMap.insert (ord).fields s names) } : DeclOrder)) : Id DeclOrder)
@[expose] section
inductive kayo_expr_to_patIn where
  | call_expr_to_pat (e : KExpr)
  | call_exprs_to_pat_list (xs : (List KExpr))
  | call_inits_to_field_pat_list (xs : (List KFieldInit))
  | call_list_elem_to_pat (el : KListElem)
  | call_list_elems_to_pat_list (xs : (List KListElem))
inductive kayo_expr_to_patOut where
  | ret_expr_to_pat : KPat → kayo_expr_to_patOut
  | ret_exprs_to_pat_list : KPatList → kayo_expr_to_patOut
  | ret_inits_to_field_pat_list : KFieldPatList → kayo_expr_to_patOut
  | ret_list_elem_to_pat : KListPatElem → kayo_expr_to_patOut
  | ret_list_elems_to_pat_list : KListPatElemList → kayo_expr_to_patOut
abbrev __kayo_req_expr_to_pat {ε : Type} (e : KExpr) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut ε KPat :=
  KayoBody.bind (KayoBody.request (.call_expr_to_pat e)) fun
    | .ret_expr_to_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_exprs_to_pat_list {ε : Type} (xs : (List KExpr)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut ε KPatList :=
  KayoBody.bind (KayoBody.request (.call_exprs_to_pat_list xs)) fun
    | .ret_exprs_to_pat_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_inits_to_field_pat_list {ε : Type} (xs : (List KFieldInit)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut ε KFieldPatList :=
  KayoBody.bind (KayoBody.request (.call_inits_to_field_pat_list xs)) fun
    | .ret_inits_to_field_pat_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_list_elem_to_pat {ε : Type} (el : KListElem) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut ε KListPatElem :=
  KayoBody.bind (KayoBody.request (.call_list_elem_to_pat el)) fun
    | .ret_list_elem_to_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_list_elems_to_pat_list {ε : Type} (xs : (List KListElem)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut ε KListPatElemList :=
  KayoBody.bind (KayoBody.request (.call_list_elems_to_pat_list xs)) fun
    | .ret_list_elems_to_pat_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_expr_to_pat (e : KExpr) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty KPat :=
  (match e with | (KExpr.Var x) => (pure (KPat.Var x)) | (KExpr.IntLit n) => (pure (KPat.IntLit n)) | (KExpr.HexLit s) => (pure (KPat.HexLit s)) | (KExpr.FloatLit s) => (pure (KPat.FloatLit s)) | (KExpr.BoolTrue ) => (pure KPat.BoolTrue) | (KExpr.BoolFalse ) => (pure KPat.BoolFalse) | (KExpr.StrLit s) => (pure (KPat.StrLit s)) | (KExpr.Unit ) => (pure KPat.Unit) | (KExpr.QualPath en vn) => (pure (KPat.CtorUnit en vn)) | (KExpr.QualCall en vn args) => (do let __k_ca_0 ← ((__kayo_req_exprs_to_pat_list args)); pure (KPat.CtorTuple en vn __k_ca_0)) | (KExpr.QualStruct en vn fs) => (do let __k_ca_1 ← ((__kayo_req_inits_to_field_pat_list fs)); pure (KPat.CtorStruct en vn __k_ca_1)) | (KExpr.Tuple a rest) => (do let __k_ca_2 ← ((__kayo_req_expr_to_pat a)); let __k_ca_3 ← ((__kayo_req_exprs_to_pat_list rest)); pure (KPat.Tuple __k_ca_2 __k_ca_3)) | (KExpr.List es) => (do let __k_ca_4 ← ((__kayo_req_list_elems_to_pat_list es)); pure (KPat.List __k_ca_4)) | _ => (pure KPat.Wild))
def __kayo_body_exprs_to_pat_list (xs : (List KExpr)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty KPatList :=
  (match xs with | [] => (pure KPatList.Nil) | [e] => (do let __k_ca_0 ← ((__kayo_req_expr_to_pat e)); pure (KPatList.Single __k_ca_0)) | (e :: rest) => (do let __k_ca_1 ← ((__kayo_req_expr_to_pat e)); let __k_ca_2 ← ((__kayo_req_exprs_to_pat_list rest)); pure (KPatList.Cons __k_ca_1 __k_ca_2)))
def __kayo_body_inits_to_field_pat_list (xs : (List KFieldInit)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty KFieldPatList :=
  (match xs with | [] => (pure KFieldPatList.Nil) | [fi] => (match fi with | (KFieldInit.Shorthand n) => (pure (KFieldPatList.Single (KFieldPat.Shorthand n))) | (KFieldInit.Init n e) => (do let __k_ca_1 ← (do let __k_ca_0 ← ((__kayo_req_expr_to_pat e)); pure (KFieldPat.Field n __k_ca_0)); pure (KFieldPatList.Single __k_ca_1)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)) | (fi :: rest) => (match fi with | (KFieldInit.Shorthand n) => (do let __k_ca_2 ← ((__kayo_req_inits_to_field_pat_list rest)); pure (KFieldPatList.Cons (KFieldPat.Shorthand n) __k_ca_2)) | (KFieldInit.Init n e) => (do let __k_ca_4 ← (do let __k_ca_3 ← ((__kayo_req_expr_to_pat e)); pure (KFieldPat.Field n __k_ca_3)); let __k_ca_5 ← ((__kayo_req_inits_to_field_pat_list rest)); pure (KFieldPatList.Cons __k_ca_4 __k_ca_5)) | (KFieldInit.Spread _) => (pure KFieldPatList.Rest)))
def __kayo_body_list_elem_to_pat (el : KListElem) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty KListPatElem :=
  (match el with | (KListElem.Expr e) => (do let __k_ca_0 ← ((__kayo_req_expr_to_pat e)); pure (KListPatElem.Elem __k_ca_0)) | (KListElem.Spread (KExpr.Var r)) => (pure (KListPatElem.RestBind r)) | (KListElem.Spread _) => (pure KListPatElem.RestWild))
def __kayo_body_list_elems_to_pat_list (xs : (List KListElem)) : KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty KListPatElemList :=
  (match xs with | [] => (pure KListPatElemList.Nil) | [el] => (do let __k_ca_0 ← ((__kayo_req_list_elem_to_pat el)); pure (KListPatElemList.Single __k_ca_0)) | (el :: rest) => (do let __k_ca_1 ← ((__kayo_req_list_elem_to_pat el)); let __k_ca_2 ← ((__kayo_req_list_elems_to_pat_list rest)); pure (KListPatElemList.Cons __k_ca_1 __k_ca_2)))
def kayo_expr_to_pat_body : kayo_expr_to_patIn → KayoBody kayo_expr_to_patIn kayo_expr_to_patOut Empty kayo_expr_to_patOut
  | .call_expr_to_pat e => do let v ← __kayo_body_expr_to_pat e; pure (.ret_expr_to_pat v)
  | .call_exprs_to_pat_list xs => do let v ← __kayo_body_exprs_to_pat_list xs; pure (.ret_exprs_to_pat_list v)
  | .call_inits_to_field_pat_list xs => do let v ← __kayo_body_inits_to_field_pat_list xs; pure (.ret_inits_to_field_pat_list v)
  | .call_list_elem_to_pat el => do let v ← __kayo_body_list_elem_to_pat el; pure (.ret_list_elem_to_pat v)
  | .call_list_elems_to_pat_list xs => do let v ← __kayo_body_list_elems_to_pat_list xs; pure (.ret_list_elems_to_pat_list v)
def kayo_expr_to_pat_step (r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (s : kayo_expr_to_patIn) := (kayo_expr_to_pat_body s).run r
theorem kayo_expr_to_pat_fuel_mono : FuelMono (runFuel kayo_expr_to_pat_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_expr_to_pat_body)
theorem kayo_expr_to_pat_step_eq (__r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (e : KExpr) :
    kayo_expr_to_pat_step __r (.call_expr_to_pat e) =
      KayoProg.run (do let v ← __kayo_body_expr_to_pat e; pure (.ret_expr_to_pat v)) __r := rfl
abbrev kayo_exprs_to_pat_listIn := kayo_expr_to_patIn
abbrev kayo_exprs_to_pat_listOut := kayo_expr_to_patOut
abbrev kayo_exprs_to_pat_list_step := kayo_expr_to_pat_step
theorem kayo_exprs_to_pat_list_fuel_mono : FuelMono (runFuel kayo_exprs_to_pat_list_step) := kayo_expr_to_pat_fuel_mono
theorem kayo_exprs_to_pat_list_step_eq (__r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (xs : (List KExpr)) :
    kayo_exprs_to_pat_list_step __r (.call_exprs_to_pat_list xs) =
      KayoProg.run (do let v ← __kayo_body_exprs_to_pat_list xs; pure (.ret_exprs_to_pat_list v)) __r := rfl
abbrev kayo_inits_to_field_pat_listIn := kayo_expr_to_patIn
abbrev kayo_inits_to_field_pat_listOut := kayo_expr_to_patOut
abbrev kayo_inits_to_field_pat_list_step := kayo_expr_to_pat_step
theorem kayo_inits_to_field_pat_list_fuel_mono : FuelMono (runFuel kayo_inits_to_field_pat_list_step) := kayo_expr_to_pat_fuel_mono
theorem kayo_inits_to_field_pat_list_step_eq (__r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (xs : (List KFieldInit)) :
    kayo_inits_to_field_pat_list_step __r (.call_inits_to_field_pat_list xs) =
      KayoProg.run (do let v ← __kayo_body_inits_to_field_pat_list xs; pure (.ret_inits_to_field_pat_list v)) __r := rfl
abbrev kayo_list_elem_to_patIn := kayo_expr_to_patIn
abbrev kayo_list_elem_to_patOut := kayo_expr_to_patOut
abbrev kayo_list_elem_to_pat_step := kayo_expr_to_pat_step
theorem kayo_list_elem_to_pat_fuel_mono : FuelMono (runFuel kayo_list_elem_to_pat_step) := kayo_expr_to_pat_fuel_mono
theorem kayo_list_elem_to_pat_step_eq (__r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (el : KListElem) :
    kayo_list_elem_to_pat_step __r (.call_list_elem_to_pat el) =
      KayoProg.run (do let v ← __kayo_body_list_elem_to_pat el; pure (.ret_list_elem_to_pat v)) __r := rfl
abbrev kayo_list_elems_to_pat_listIn := kayo_expr_to_patIn
abbrev kayo_list_elems_to_pat_listOut := kayo_expr_to_patOut
abbrev kayo_list_elems_to_pat_list_step := kayo_expr_to_pat_step
theorem kayo_list_elems_to_pat_list_fuel_mono : FuelMono (runFuel kayo_list_elems_to_pat_list_step) := kayo_expr_to_pat_fuel_mono
theorem kayo_list_elems_to_pat_list_step_eq (__r : kayo_expr_to_patIn → Outcome kayo_expr_to_patOut) (xs : (List KListElem)) :
    kayo_list_elems_to_pat_list_step __r (.call_list_elems_to_pat_list xs) =
      KayoProg.run (do let v ← __kayo_body_list_elems_to_pat_list xs; pure (.ret_list_elems_to_pat_list v)) __r := rfl
def __kayo_fn_expr_to_pat_fuel (fuel : Nat) (e : KExpr) : Outcome KPat := do
  match ← runFuel kayo_expr_to_pat_step fuel (.call_expr_to_pat e) with
  | .ret_expr_to_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_expr_to_pat := @__kayo_fn_expr_to_pat_fuel
def __kayo_fn_expr_to_pat (e : KExpr) : Outcome KPat := __kayo_fn_expr_to_pat_fuel defaultFuel e
def __kayo_fn_exprs_to_pat_list_fuel (fuel : Nat) (xs : (List KExpr)) : Outcome KPatList := do
  match ← runFuel kayo_expr_to_pat_step fuel (.call_exprs_to_pat_list xs) with
  | .ret_exprs_to_pat_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_exprs_to_pat_list := @__kayo_fn_exprs_to_pat_list_fuel
def __kayo_fn_exprs_to_pat_list (xs : (List KExpr)) : Outcome KPatList := __kayo_fn_exprs_to_pat_list_fuel defaultFuel xs
def __kayo_fn_inits_to_field_pat_list_fuel (fuel : Nat) (xs : (List KFieldInit)) : Outcome KFieldPatList := do
  match ← runFuel kayo_expr_to_pat_step fuel (.call_inits_to_field_pat_list xs) with
  | .ret_inits_to_field_pat_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_inits_to_field_pat_list := @__kayo_fn_inits_to_field_pat_list_fuel
def __kayo_fn_inits_to_field_pat_list (xs : (List KFieldInit)) : Outcome KFieldPatList := __kayo_fn_inits_to_field_pat_list_fuel defaultFuel xs
def __kayo_fn_list_elem_to_pat_fuel (fuel : Nat) (el : KListElem) : Outcome KListPatElem := do
  match ← runFuel kayo_expr_to_pat_step fuel (.call_list_elem_to_pat el) with
  | .ret_list_elem_to_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_list_elem_to_pat := @__kayo_fn_list_elem_to_pat_fuel
def __kayo_fn_list_elem_to_pat (el : KListElem) : Outcome KListPatElem := __kayo_fn_list_elem_to_pat_fuel defaultFuel el
def __kayo_fn_list_elems_to_pat_list_fuel (fuel : Nat) (xs : (List KListElem)) : Outcome KListPatElemList := do
  match ← runFuel kayo_expr_to_pat_step fuel (.call_list_elems_to_pat_list xs) with
  | .ret_list_elems_to_pat_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_list_elems_to_pat_list := @__kayo_fn_list_elems_to_pat_list_fuel
def __kayo_fn_list_elems_to_pat_list (xs : (List KListElem)) : Outcome KListPatElemList := __kayo_fn_list_elems_to_pat_list_fuel defaultFuel xs
end
def __kayo_fn_tape_or_inits_to_diffs (xs : (List KTapeOrInit)) : Outcome (List KTapeDiff) :=
  ((match xs with | [] => (pure ([] : List KTapeDiff)) | (h :: t) => (do let __k_lv_2 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (do let __k_ca_0 ← (KayoBody.lift (__kayo_fn_expr_to_pat e)); pure (KTapeDiff.Read n __k_ca_0)) | (KTapeOrInit.ReadWild n) => (pure (KTapeDiff.Read n KPat.Wild)) | (KTapeOrInit.WriteExpr n lhs rhs) => (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_expr_to_pat lhs)); pure (KTapeDiff.Write n __k_ca_1 rhs)) | (KTapeOrInit.WriteWild n rhs) => (pure (KTapeDiff.Write n KPat.Wild rhs))); (let d := __k_lv_2; (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs t)); pure ([d] ++ __k_b_3))))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
@[expose] def __kayo_fn_rule_body_diffs (rb : KRuleBody) : Outcome (List KTapeDiff) :=
  ((match rb with | (KRuleBody.Plain ds) => (pure ds) | (KRuleBody.TransTuple _ _ _ ds) => (pure ds) | (KRuleBody.TransIf _ _ _ _ ds) => (pure ds) | (KRuleBody.TransMatch _ _ _ ds) => (pure ds) | (KRuleBody.TransBrace _ _ first tail) => (match tail with | (KRuleSecondBrace.None ) => (KayoBody.lift (__kayo_fn_tape_or_inits_to_diffs first)) | (KRuleSecondBrace.Diffs ds) => (pure ds))) : KayoBody Unit Unit Empty (List KTapeDiff)).run (fun _ => .timeout)
def __kayo_fn_tape_or_inits_to_field_inits (xs : (List KTapeOrInit)) : KayoRes (List KFieldInit) :=
  (match xs with | [] => (pure ([] : List KFieldInit)) | (h :: t) => (do let __k_lv_0 ← (match h with | (KTapeOrInit.ReadOrInit n e) => (pure (KFieldInit.Init n e)) | _ => (pure (KFieldInit.Shorthand "_"))); (let fi := __k_lv_0; (do let __k_b_1 ← (KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits t)); pure ([fi] ++ __k_b_1)))))
@[expose] def __kayo_fn_rule_body_trans (rb : KRuleBody) : KayoRes (Option (KStatePat × KStateExpr)) :=
  (match rb with | (KRuleBody.Plain _) => (pure Option.none) | (KRuleBody.TransTuple «from» «to» args _) => (pure (Option.some («from», (KStateExpr.Tuple «to» args)))) | (KRuleBody.TransIf «from» c t f _) => (pure (Option.some («from», (KStateExpr.If c t f)))) | (KRuleBody.TransMatch «from» scr arms _) => (pure (Option.some («from», (KStateExpr.Match scr arms)))) | (KRuleBody.TransBrace «from» «to» first tail) => (match tail with | (KRuleSecondBrace.None ) => (pure (Option.some («from», (KStateExpr.Unit «to»)))) | (KRuleSecondBrace.Diffs _) => (do let __k_arg_2 ← (do let __k_t2_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_fn_tape_or_inits_to_field_inits first)); pure (KStateExpr.Struct «to» __k_ca_0)); pure («from», __k_t2_1)); pure (Option.some __k_arg_2))))
@[expose] def __kayo_fn_id_list_vec (xs : KIdList) : (List String) :=
  (match xs with | (KIdList.Nil ) => [] | (KIdList.Single x) => [x] | (KIdList.Cons x rest) => (x :: (__kayo_fn_id_list_vec rest)))
termination_by structural xs
@[expose] def __kayo_fn_v2_param_list (ps : KGenericParamList) : (List KGenericParam) :=
  (match ps with | (KGenericParamList.Single p) => [p] | (KGenericParamList.Cons p rest) => (p :: (__kayo_fn_v2_param_list rest)))
termination_by structural ps
@[expose] def __kayo_fn_v2_generic_params (g : KGenericParams) : (List KGenericParam) :=
  (match g with | (KGenericParams.None ) => [] | (KGenericParams.Some ps) => (__kayo_fn_v2_param_list ps))
@[expose] def __kayo_fn_strip_inst (e : KExpr) : KExpr :=
  (match e with | (KExpr.Inst _ x) => x | (KExpr.Turbofish n ts tail) => (match (__kayo_fn_turbofish_inst n ts tail) with | (KExpr.Inst _ x) => x | x => x) | _ => e)
@[expose] def __kayo_fn_rule_params_vec (ps : (Option KOptRuleParams)) : KayoRes (List KParam) :=
  (match ps with | (Option.some (KOptRuleParams.Params xs)) => (pure xs) | Option.none => (pure ([] : List KParam)))
@[expose] section
inductive kayo_escape_canon_str_loopIn where
  | call_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64)
inductive kayo_escape_canon_str_loopOut where
  | ret_escape_canon_str_loop : String → kayo_escape_canon_str_loopOut
abbrev __kayo_req_escape_canon_str_loop {ε : Type} (s : String) (start : UInt64) (idx : UInt64) : KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut ε String :=
  KayoBody.bind (KayoBody.request (.call_escape_canon_str_loop s start idx)) fun
    | .ret_escape_canon_str_loop v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty String :=
  (if (decide (idx >= (UInt64.ofNat (s).utf8ByteSize))) then (pure (kayoStrSlice s start idx)) else (do let __k_lv_1 ← (let __k_scrut_0 := (kayoStrByteAt s idx); (match __k_scrut_0 with | (Option.some 92) => (pure "\\\\") | (Option.some 34) => (pure "\\\"") | (Option.some 10) => (pure "\\n") | (Option.some 13) => (pure "\\r") | (Option.some 9) => (pure "\\t") | (Option.some 0) => (pure "\\0") | _ => (pure ""))); (let piece := __k_lv_1; (if (piece == "") then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_escape_canon_str_loop s start __k_arg_2)) else (do let __k_b_5 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_escape_canon_str_loop s __k_arg_3 __k_arg_4)); pure (KayoConcat.kConcat (KayoConcat.kConcat (kayoStrSlice s start idx) piece) __k_b_5))))))
def kayo_escape_canon_str_loop_body : kayo_escape_canon_str_loopIn → KayoBody kayo_escape_canon_str_loopIn kayo_escape_canon_str_loopOut Empty kayo_escape_canon_str_loopOut
  | .call_escape_canon_str_loop s start idx => do let v ← __kayo_body_escape_canon_str_loop s start idx; pure (.ret_escape_canon_str_loop v)
def kayo_escape_canon_str_loop_step (r : kayo_escape_canon_str_loopIn → Outcome kayo_escape_canon_str_loopOut) (s : kayo_escape_canon_str_loopIn) := (kayo_escape_canon_str_loop_body s).run r
theorem kayo_escape_canon_str_loop_fuel_mono : FuelMono (runFuel kayo_escape_canon_str_loop_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_escape_canon_str_loop_body)
def __kayo_fn_escape_canon_str_loop_fuel (fuel : Nat) (s : String) (start : UInt64) (idx : UInt64) : Outcome String := do
  match ← runFuel kayo_escape_canon_str_loop_step fuel (.call_escape_canon_str_loop s start idx) with
  | .ret_escape_canon_str_loop v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_escape_canon_str_loop := @__kayo_fn_escape_canon_str_loop_fuel
def __kayo_fn_escape_canon_str_loop (s : String) (start : UInt64) (idx : UInt64) : Outcome String := __kayo_fn_escape_canon_str_loop_fuel defaultFuel s start idx
end
def __kayo_fn_join_strs (xs : (List String)) (sep : String) : KayoRes String :=
  (match xs with | [] => (pure "") | [x] => (pure x) | (x :: rest) => (do let __k_b_0 ← (KayoLift.kLift (__kayo_fn_join_strs rest sep)); pure (KayoConcat.kConcat (KayoConcat.kConcat x sep) __k_b_0)))
@[expose] section
inductive kayo_format_bytes_decIn where
  | call_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String))
inductive kayo_format_bytes_decOut where
  | ret_format_bytes_dec : String → kayo_format_bytes_decOut
abbrev __kayo_req_format_bytes_dec {ε : Type} (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_bytes_dec bs idx len acc)) fun
    | .ret_format_bytes_dec v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty String :=
  (if (decide (idx >= len)) then (KayoLift.kLift (__kayo_fn_join_strs acc ", ")) else (let b := (KayoBytes.getOr bs idx (0 : UInt8)); (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd idx (1 : UInt64))); (__kayo_req_format_bytes_dec bs __k_arg_1 len (acc ++ [(toString (b : UInt8))])))))
def kayo_format_bytes_dec_body : kayo_format_bytes_decIn → KayoBody kayo_format_bytes_decIn kayo_format_bytes_decOut Empty kayo_format_bytes_decOut
  | .call_format_bytes_dec bs idx len acc => do let v ← __kayo_body_format_bytes_dec bs idx len acc; pure (.ret_format_bytes_dec v)
def kayo_format_bytes_dec_step (r : kayo_format_bytes_decIn → Outcome kayo_format_bytes_decOut) (s : kayo_format_bytes_decIn) := (kayo_format_bytes_dec_body s).run r
theorem kayo_format_bytes_dec_fuel_mono : FuelMono (runFuel kayo_format_bytes_dec_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_bytes_dec_body)
def __kayo_fn_format_bytes_dec_fuel (fuel : Nat) (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := do
  match ← runFuel kayo_format_bytes_dec_step fuel (.call_format_bytes_dec bs idx len acc) with
  | .ret_format_bytes_dec v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_bytes_dec := @__kayo_fn_format_bytes_dec_fuel
def __kayo_fn_format_bytes_dec (bs : KayoBytes) (idx : UInt64) (len : UInt64) (acc : (List String)) : Outcome String := __kayo_fn_format_bytes_dec_fuel defaultFuel bs idx len acc
end
def __kayo_fn_hex_digit_lower (d : Int) : String :=
  (match d with | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4" | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | 9 => "9" | 10 => "a" | 11 => "b" | 12 => "c" | 13 => "d" | 14 => "e" | _ => "f")
@[expose] section
inductive kayo_hex_fixed_lowerIn where
  | call_hex_fixed_lower (n : Int) (digits : Int)
inductive kayo_hex_fixed_lowerOut where
  | ret_hex_fixed_lower : String → kayo_hex_fixed_lowerOut
abbrev __kayo_req_hex_fixed_lower {ε : Type} (n : Int) (digits : Int) : KayoBody kayo_hex_fixed_lowerIn kayo_hex_fixed_lowerOut ε String :=
  KayoBody.bind (KayoBody.request (.call_hex_fixed_lower n digits)) fun
    | .ret_hex_fixed_lower v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_hex_fixed_lower (n : Int) (digits : Int) : KayoBody kayo_hex_fixed_lowerIn kayo_hex_fixed_lowerOut Empty String :=
  (if (decide (digits <= (0 : Int))) then (pure "") else (do let __k_a_2 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv n (16 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub digits (1 : Int))); (__kayo_req_hex_fixed_lower __k_arg_0 __k_arg_1)); let __k_b_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kRem n (16 : Int))); pure (__kayo_fn_hex_digit_lower __k_arg_3)); pure (KayoConcat.kConcat __k_a_2 __k_b_4)))
def kayo_hex_fixed_lower_body : kayo_hex_fixed_lowerIn → KayoBody kayo_hex_fixed_lowerIn kayo_hex_fixed_lowerOut Empty kayo_hex_fixed_lowerOut
  | .call_hex_fixed_lower n digits => do let v ← __kayo_body_hex_fixed_lower n digits; pure (.ret_hex_fixed_lower v)
def kayo_hex_fixed_lower_step (r : kayo_hex_fixed_lowerIn → Outcome kayo_hex_fixed_lowerOut) (s : kayo_hex_fixed_lowerIn) := (kayo_hex_fixed_lower_body s).run r
theorem kayo_hex_fixed_lower_fuel_mono : FuelMono (runFuel kayo_hex_fixed_lower_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_hex_fixed_lower_body)
def __kayo_fn_hex_fixed_lower_fuel (fuel : Nat) (n : Int) (digits : Int) : Outcome String := do
  match ← runFuel kayo_hex_fixed_lower_step fuel (.call_hex_fixed_lower n digits) with
  | .ret_hex_fixed_lower v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_hex_fixed_lower := @__kayo_fn_hex_fixed_lower_fuel
def __kayo_fn_hex_fixed_lower (n : Int) (digits : Int) : Outcome String := __kayo_fn_hex_fixed_lower_fuel defaultFuel n digits
end
@[expose] section
inductive kayo_format_map_entriesIn where
  | call_format_map_entries (ord : DeclOrder) (entries : (List (KVal × KVal)))
  | call_format_ntuple (ord : DeclOrder) (xs : (List KVal))
  | call_format_pool_entries (ord : DeclOrder) (entries : (List (Int × KVal)))
  | call_format_pool_item (ord : DeclOrder) (v : KVal)
  | call_format_set_entries (ord : DeclOrder) (entries : (List (KVal × Bool)))
  | call_format_struct_fields (ord : DeclOrder) (entries : (List (String × KVal)))
  | call_format_val (ord : DeclOrder) (v : KVal)
  | call_format_val_list (ord : DeclOrder) (xs : (List KVal))
inductive kayo_format_map_entriesOut where
  | ret_format_map_entries : String → kayo_format_map_entriesOut
  | ret_format_ntuple : String → kayo_format_map_entriesOut
  | ret_format_pool_entries : String → kayo_format_map_entriesOut
  | ret_format_pool_item : String → kayo_format_map_entriesOut
  | ret_format_set_entries : String → kayo_format_map_entriesOut
  | ret_format_struct_fields : String → kayo_format_map_entriesOut
  | ret_format_val : String → kayo_format_map_entriesOut
  | ret_format_val_list : String → kayo_format_map_entriesOut
abbrev __kayo_req_format_map_entries {ε : Type} (ord : DeclOrder) (entries : (List (KVal × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_map_entries ord entries)) fun
    | .ret_format_map_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_ntuple {ε : Type} (ord : DeclOrder) (xs : (List KVal)) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_ntuple ord xs)) fun
    | .ret_format_ntuple v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_pool_entries {ε : Type} (ord : DeclOrder) (entries : (List (Int × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_pool_entries ord entries)) fun
    | .ret_format_pool_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_pool_item {ε : Type} (ord : DeclOrder) (v : KVal) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_pool_item ord v)) fun
    | .ret_format_pool_item v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_set_entries {ε : Type} (ord : DeclOrder) (entries : (List (KVal × Bool))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_set_entries ord entries)) fun
    | .ret_format_set_entries v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_struct_fields {ε : Type} (ord : DeclOrder) (entries : (List (String × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_struct_fields ord entries)) fun
    | .ret_format_struct_fields v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_val {ε : Type} (ord : DeclOrder) (v : KVal) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_val ord v)) fun
    | .ret_format_val v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_format_val_list {ε : Type} (ord : DeclOrder) (xs : (List KVal)) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut ε String :=
  KayoBody.bind (KayoBody.request (.call_format_val_list ord xs)) fun
    | .ret_format_val_list v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_format_map_entries (ord : DeclOrder) (entries : (List (KVal × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (do let __k_arg_7 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_6 ← (match p with | (k, v) => (do let __k_a_4 ← (do let __k_a_3 ← ((__kayo_req_format_val ord k)); pure (KayoConcat.kConcat __k_a_3 " => ")); let __k_b_5 ← ((__kayo_req_format_val ord v)); pure (KayoConcat.kConcat __k_a_4 __k_b_5))); pure (__fold_acc_0 ++ [__k_e_6])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_7 ", "))
def __kayo_body_format_ntuple (ord : DeclOrder) (xs : (List KVal)) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (match xs with | [] => (pure "unit") | [x] => ((__kayo_req_format_val ord x)) | (x :: rest) => (do let __k_a_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_b_0 ← ((__kayo_req_format_val ord x)); pure (KayoConcat.kConcat "tuple(" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ", ")); let __k_b_3 ← ((__kayo_req_format_ntuple ord rest)); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")))
def __kayo_body_format_pool_entries (ord : DeclOrder) (entries : (List (Int × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (do let __k_arg_5 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_4 ← (match p with | (k, v) => (do let __k_b_3 ← ((__kayo_req_format_pool_item ord v)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "int(" (toString (k : Int))) ") => ") __k_b_3))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_5 ", "))
def __kayo_body_format_pool_item (ord : DeclOrder) (v : KVal) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (match v with | (KVal.List steps) => (let __k_scrut_0 := (steps).reverse; (match __k_scrut_0 with | ((KVal.Step mname tps st _) :: _) => (match st with | (KVal.Unit ) => (do let __k_a_2 ← (do let __k_b_1 ← ((__kayo_req_format_struct_fields ord (tps).entries)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" mname) "__Inst{") __k_b_1)); pure (KayoConcat.kConcat __k_a_2 "})")) | (KVal.Ctor en vn _) => (let with_st := (KayoMap.insert tps "__state" (KVal.Ctor (KayoConcat.kConcat en "__State") vn ([] : List KVal))); (do let __k_a_5 ← (do let __k_b_4 ← ((__kayo_req_format_struct_fields ord (with_st).entries)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" mname) "__Inst{") __k_b_4)); pure (KayoConcat.kConcat __k_a_5 "})"))) | _ => ((__kayo_req_format_val ord v))) | _ => ((__kayo_req_format_val ord v)))) | _ => ((__kayo_req_format_val ord v)))
def __kayo_body_format_set_entries (ord : DeclOrder) (entries : (List (KVal × Bool))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (match p with | (k, _) => ((__kayo_req_format_val ord k))); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_4 ", "))
def __kayo_body_format_struct_fields (ord : DeclOrder) (entries : (List (String × KVal))) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (do let __k_arg_5 ← (do let __k_fl_0 ← (pure entries); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_4 ← (match p with | (k, v) => (do let __k_b_3 ← ((__kayo_req_format_val ord v)); pure (KayoConcat.kConcat (KayoConcat.kConcat k ": ") __k_b_3))); pure (__fold_acc_0 ++ [__k_e_4])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_5 ", "))
def __kayo_body_format_val (ord : DeclOrder) (v : KVal) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (match v with | (KVal.Unit ) => (pure "unit") | (KVal.Bool b) => (if b then (pure "bool(true)") else (pure "bool(false)")) | (KVal.Int _ n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "int(" (toString (n : Int))) ")")) | (KVal.U256Val u) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "int(" (KayoU256.toStr u)) ")")) | (KVal.F32Val f) => (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_hex_fixed_lower (Int.ofNat (KayoF32.toBits f).toNat) (8 : Int))); pure (KayoConcat.kConcat "f32(0x" __k_b_0)); pure (KayoConcat.kConcat __k_a_1 ")")) | (KVal.F64Val f) => (do let __k_a_3 ← (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_hex_fixed_lower (Int.ofNat (KayoF64.toBits f).toNat) (16 : Int))); pure (KayoConcat.kConcat "f64(0x" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 ")")) | (KVal.Str s) => (do let __k_a_5 ← (do let __k_b_4 ← (KayoBody.lift (__kayo_fn_escape_canon_str_loop s (0 : UInt64) (0 : UInt64))); pure (KayoConcat.kConcat "str(\"" __k_b_4)); pure (KayoConcat.kConcat __k_a_5 "\")")) | (KVal.Bytes bs) => (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_format_bytes_dec bs (0 : UInt64) (KayoBytes.len bs) ([] : List String))); pure (KayoConcat.kConcat "bytes([" __k_b_6)); pure (KayoConcat.kConcat __k_a_7 "])")) | (KVal.NoneVal ) => (pure "none") | (KVal.SomeVal inner) => (do let __k_a_9 ← (do let __k_b_8 ← ((__kayo_req_format_val ord inner)); pure (KayoConcat.kConcat "some(" __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ")")) | (KVal.OkVal inner) => (do let __k_a_11 ← (do let __k_b_10 ← ((__kayo_req_format_val ord inner)); pure (KayoConcat.kConcat "ok(" __k_b_10)); pure (KayoConcat.kConcat __k_a_11 ")")) | (KVal.ErrVal inner) => (do let __k_a_13 ← (do let __k_b_12 ← ((__kayo_req_format_val ord inner)); pure (KayoConcat.kConcat "err(" __k_b_12)); pure (KayoConcat.kConcat __k_a_13 ")")) | (KVal.Tuple a b) => (do let __k_a_18 ← (do let __k_a_16 ← (do let __k_a_15 ← (do let __k_b_14 ← ((__kayo_req_format_val ord a)); pure (KayoConcat.kConcat "tuple(" __k_b_14)); pure (KayoConcat.kConcat __k_a_15 ", ")); let __k_b_17 ← ((__kayo_req_format_val ord b)); pure (KayoConcat.kConcat __k_a_16 __k_b_17)); pure (KayoConcat.kConcat __k_a_18 ")")) | (KVal.NTuple xs) => ((__kayo_req_format_ntuple ord xs)) | (KVal.List xs) => (do let __k_a_20 ← (do let __k_b_19 ← ((__kayo_req_format_val_list ord xs)); pure (KayoConcat.kConcat "list([" __k_b_19)); pure (KayoConcat.kConcat __k_a_20 "])")) | (KVal.Map m) => (do let __k_a_23 ← (do let __k_b_22 ← (do let __k_arg_21 ← (KayoBody.lift (__kayo_fn_ordered_entries ord m)); (__kayo_req_format_map_entries ord __k_arg_21)); pure (KayoConcat.kConcat "map({" __k_b_22)); pure (KayoConcat.kConcat __k_a_23 "})")) | (KVal.Set s) => (do let __k_a_26 ← (do let __k_b_25 ← (do let __k_arg_24 ← (KayoBody.lift (__kayo_fn_ordered_entries ord s)); (__kayo_req_format_set_entries ord __k_arg_24)); pure (KayoConcat.kConcat "set({" __k_b_25)); pure (KayoConcat.kConcat __k_a_26 "})")) | (KVal.Struct name fs) => (do let __k_a_28 ← (do let __k_b_27 ← ((__kayo_req_format_struct_fields ord (fs).entries)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(" name) "{") __k_b_27)); pure (KayoConcat.kConcat __k_a_28 "})")) | (KVal.Ctor en vn args) => (if ((UInt64.ofNat (args).length) == (0 : UInt64)) then (pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor(" en) "::") vn) ")")) else (do let __k_a_30 ← (do let __k_b_29 ← ((__kayo_req_format_val_list ord args)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor(" en) "::") vn) "(") __k_b_29)); pure (KayoConcat.kConcat __k_a_30 "))"))) | (KVal.CtorStruct en vn fs) => (do let __k_a_32 ← (do let __k_b_31 ← ((__kayo_req_format_struct_fields ord (fs).entries)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "ctor_struct(" en) "::") vn) "{") __k_b_31)); pure (KayoConcat.kConcat __k_a_32 "})")) | (KVal.Step m tps st ev) => (do let __k_a_40 ← (do let __k_a_38 ← (do let __k_a_37 ← (do let __k_a_35 ← (do let __k_a_34 ← (do let __k_b_33 ← ((__kayo_req_format_val ord st)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "step(" m) ", state=") __k_b_33)); pure (KayoConcat.kConcat __k_a_34 ", tapes={")); let __k_b_36 ← ((__kayo_req_format_struct_fields ord ((__kayo_fn_declared_tapes tps)).entries)); pure (KayoConcat.kConcat __k_a_35 __k_b_36)); pure (KayoConcat.kConcat __k_a_37 "}, event=")); let __k_b_39 ← ((__kayo_req_format_val ord ev)); pure (KayoConcat.kConcat __k_a_38 __k_b_39)); pure (KayoConcat.kConcat __k_a_40 ")")) | (KVal.Pool m next_id items) => (do let __k_a_44 ← (do let __k_a_43 ← (do let __k_a_42 ← (do let __k_b_41 ← ((__kayo_req_format_pool_entries ord (items).entries)); pure (KayoConcat.kConcat (KayoConcat.kConcat (KayoConcat.kConcat "struct(Pool__" m) "{items: map({") __k_b_41)); pure (KayoConcat.kConcat __k_a_42 "}), next_id: int(")); pure (KayoConcat.kConcat __k_a_43 (toString (next_id : Int)))); pure (KayoConcat.kConcat __k_a_44 ")})")) | (KVal.Closure _ _ _) => (pure "closure"))
def __kayo_body_format_val_list (ord : DeclOrder) (xs : (List KVal)) : KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty String :=
  (do let __k_arg_4 ← (do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let v := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_format_val ord v)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join_strs __k_arg_4 ", "))
def kayo_format_map_entries_body : kayo_format_map_entriesIn → KayoBody kayo_format_map_entriesIn kayo_format_map_entriesOut Empty kayo_format_map_entriesOut
  | .call_format_map_entries ord entries => do let v ← __kayo_body_format_map_entries ord entries; pure (.ret_format_map_entries v)
  | .call_format_ntuple ord xs => do let v ← __kayo_body_format_ntuple ord xs; pure (.ret_format_ntuple v)
  | .call_format_pool_entries ord entries => do let v ← __kayo_body_format_pool_entries ord entries; pure (.ret_format_pool_entries v)
  | .call_format_pool_item ord v => do let v ← __kayo_body_format_pool_item ord v; pure (.ret_format_pool_item v)
  | .call_format_set_entries ord entries => do let v ← __kayo_body_format_set_entries ord entries; pure (.ret_format_set_entries v)
  | .call_format_struct_fields ord entries => do let v ← __kayo_body_format_struct_fields ord entries; pure (.ret_format_struct_fields v)
  | .call_format_val ord v => do let v ← __kayo_body_format_val ord v; pure (.ret_format_val v)
  | .call_format_val_list ord xs => do let v ← __kayo_body_format_val_list ord xs; pure (.ret_format_val_list v)
def kayo_format_map_entries_step (r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (s : kayo_format_map_entriesIn) := (kayo_format_map_entries_body s).run r
theorem kayo_format_map_entries_fuel_mono : FuelMono (runFuel kayo_format_map_entries_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_format_map_entries_body)
theorem kayo_format_map_entries_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (entries : (List (KVal × KVal))) :
    kayo_format_map_entries_step __r (.call_format_map_entries ord entries) =
      KayoProg.run (do let v ← __kayo_body_format_map_entries ord entries; pure (.ret_format_map_entries v)) __r := rfl
abbrev kayo_format_ntupleIn := kayo_format_map_entriesIn
abbrev kayo_format_ntupleOut := kayo_format_map_entriesOut
abbrev kayo_format_ntuple_step := kayo_format_map_entries_step
theorem kayo_format_ntuple_fuel_mono : FuelMono (runFuel kayo_format_ntuple_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_ntuple_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (xs : (List KVal)) :
    kayo_format_ntuple_step __r (.call_format_ntuple ord xs) =
      KayoProg.run (do let v ← __kayo_body_format_ntuple ord xs; pure (.ret_format_ntuple v)) __r := rfl
abbrev kayo_format_pool_entriesIn := kayo_format_map_entriesIn
abbrev kayo_format_pool_entriesOut := kayo_format_map_entriesOut
abbrev kayo_format_pool_entries_step := kayo_format_map_entries_step
theorem kayo_format_pool_entries_fuel_mono : FuelMono (runFuel kayo_format_pool_entries_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_pool_entries_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (entries : (List (Int × KVal))) :
    kayo_format_pool_entries_step __r (.call_format_pool_entries ord entries) =
      KayoProg.run (do let v ← __kayo_body_format_pool_entries ord entries; pure (.ret_format_pool_entries v)) __r := rfl
abbrev kayo_format_pool_itemIn := kayo_format_map_entriesIn
abbrev kayo_format_pool_itemOut := kayo_format_map_entriesOut
abbrev kayo_format_pool_item_step := kayo_format_map_entries_step
theorem kayo_format_pool_item_fuel_mono : FuelMono (runFuel kayo_format_pool_item_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_pool_item_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (v : KVal) :
    kayo_format_pool_item_step __r (.call_format_pool_item ord v) =
      KayoProg.run (do let v ← __kayo_body_format_pool_item ord v; pure (.ret_format_pool_item v)) __r := rfl
abbrev kayo_format_set_entriesIn := kayo_format_map_entriesIn
abbrev kayo_format_set_entriesOut := kayo_format_map_entriesOut
abbrev kayo_format_set_entries_step := kayo_format_map_entries_step
theorem kayo_format_set_entries_fuel_mono : FuelMono (runFuel kayo_format_set_entries_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_set_entries_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (entries : (List (KVal × Bool))) :
    kayo_format_set_entries_step __r (.call_format_set_entries ord entries) =
      KayoProg.run (do let v ← __kayo_body_format_set_entries ord entries; pure (.ret_format_set_entries v)) __r := rfl
abbrev kayo_format_struct_fieldsIn := kayo_format_map_entriesIn
abbrev kayo_format_struct_fieldsOut := kayo_format_map_entriesOut
abbrev kayo_format_struct_fields_step := kayo_format_map_entries_step
theorem kayo_format_struct_fields_fuel_mono : FuelMono (runFuel kayo_format_struct_fields_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_struct_fields_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (entries : (List (String × KVal))) :
    kayo_format_struct_fields_step __r (.call_format_struct_fields ord entries) =
      KayoProg.run (do let v ← __kayo_body_format_struct_fields ord entries; pure (.ret_format_struct_fields v)) __r := rfl
abbrev kayo_format_valIn := kayo_format_map_entriesIn
abbrev kayo_format_valOut := kayo_format_map_entriesOut
abbrev kayo_format_val_step := kayo_format_map_entries_step
theorem kayo_format_val_fuel_mono : FuelMono (runFuel kayo_format_val_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_val_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (v : KVal) :
    kayo_format_val_step __r (.call_format_val ord v) =
      KayoProg.run (do let v ← __kayo_body_format_val ord v; pure (.ret_format_val v)) __r := rfl
abbrev kayo_format_val_listIn := kayo_format_map_entriesIn
abbrev kayo_format_val_listOut := kayo_format_map_entriesOut
abbrev kayo_format_val_list_step := kayo_format_map_entries_step
theorem kayo_format_val_list_fuel_mono : FuelMono (runFuel kayo_format_val_list_step) := kayo_format_map_entries_fuel_mono
theorem kayo_format_val_list_step_eq (__r : kayo_format_map_entriesIn → Outcome kayo_format_map_entriesOut) (ord : DeclOrder) (xs : (List KVal)) :
    kayo_format_val_list_step __r (.call_format_val_list ord xs) =
      KayoProg.run (do let v ← __kayo_body_format_val_list ord xs; pure (.ret_format_val_list v)) __r := rfl
def __kayo_fn_format_map_entries_fuel (fuel : Nat) (ord : DeclOrder) (entries : (List (KVal × KVal))) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_map_entries ord entries) with
  | .ret_format_map_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_map_entries := @__kayo_fn_format_map_entries_fuel
def __kayo_fn_format_map_entries (ord : DeclOrder) (entries : (List (KVal × KVal))) : Outcome String := __kayo_fn_format_map_entries_fuel defaultFuel ord entries
def __kayo_fn_format_ntuple_fuel (fuel : Nat) (ord : DeclOrder) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_ntuple ord xs) with
  | .ret_format_ntuple v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_ntuple := @__kayo_fn_format_ntuple_fuel
def __kayo_fn_format_ntuple (ord : DeclOrder) (xs : (List KVal)) : Outcome String := __kayo_fn_format_ntuple_fuel defaultFuel ord xs
def __kayo_fn_format_pool_entries_fuel (fuel : Nat) (ord : DeclOrder) (entries : (List (Int × KVal))) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_pool_entries ord entries) with
  | .ret_format_pool_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_pool_entries := @__kayo_fn_format_pool_entries_fuel
def __kayo_fn_format_pool_entries (ord : DeclOrder) (entries : (List (Int × KVal))) : Outcome String := __kayo_fn_format_pool_entries_fuel defaultFuel ord entries
def __kayo_fn_format_pool_item_fuel (fuel : Nat) (ord : DeclOrder) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_pool_item ord v) with
  | .ret_format_pool_item v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_pool_item := @__kayo_fn_format_pool_item_fuel
def __kayo_fn_format_pool_item (ord : DeclOrder) (v : KVal) : Outcome String := __kayo_fn_format_pool_item_fuel defaultFuel ord v
def __kayo_fn_format_set_entries_fuel (fuel : Nat) (ord : DeclOrder) (entries : (List (KVal × Bool))) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_set_entries ord entries) with
  | .ret_format_set_entries v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_set_entries := @__kayo_fn_format_set_entries_fuel
def __kayo_fn_format_set_entries (ord : DeclOrder) (entries : (List (KVal × Bool))) : Outcome String := __kayo_fn_format_set_entries_fuel defaultFuel ord entries
def __kayo_fn_format_struct_fields_fuel (fuel : Nat) (ord : DeclOrder) (entries : (List (String × KVal))) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_struct_fields ord entries) with
  | .ret_format_struct_fields v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_struct_fields := @__kayo_fn_format_struct_fields_fuel
def __kayo_fn_format_struct_fields (ord : DeclOrder) (entries : (List (String × KVal))) : Outcome String := __kayo_fn_format_struct_fields_fuel defaultFuel ord entries
def __kayo_fn_format_val_fuel (fuel : Nat) (ord : DeclOrder) (v : KVal) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_val ord v) with
  | .ret_format_val v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_val := @__kayo_fn_format_val_fuel
def __kayo_fn_format_val (ord : DeclOrder) (v : KVal) : Outcome String := __kayo_fn_format_val_fuel defaultFuel ord v
def __kayo_fn_format_val_list_fuel (fuel : Nat) (ord : DeclOrder) (xs : (List KVal)) : Outcome String := do
  match ← runFuel kayo_format_map_entries_step fuel (.call_format_val_list ord xs) with
  | .ret_format_val_list v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_format_val_list := @__kayo_fn_format_val_list_fuel
def __kayo_fn_format_val_list (ord : DeclOrder) (xs : (List KVal)) : Outcome String := __kayo_fn_format_val_list_fuel defaultFuel ord xs
end
def __kayo_fn_opt_with_binds (wh : (Option KOptWith)) : KayoRes (List KHookBind) :=
  (match wh with | (Option.some (KOptWith.With bs)) => (pure bs) | Option.none => (pure ([] : List KHookBind)))

end KayoSpec
