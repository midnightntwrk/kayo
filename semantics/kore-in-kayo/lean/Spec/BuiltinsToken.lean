module
public import Spec.Types
public import Spec.Ast
public import Spec.Signature
public import Spec.Theory
public import Spec.Pretty
public import Spec.Values
public import Spec.BuiltinsInt
public import Spec.BuiltinsScalar
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_is_token_key (key : String) : Bool :=
  Id.run ((do let __k_sc_3 ← (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "BYTES.decodeBytes") then pure true else (pure (key == "BYTES.encodeBytes"))); if __k_sc_0 then pure true else (pure (key == "BYTES.bytes2hex"))); if __k_sc_1 then pure true else (pure (key == "STRING.string2token"))); if __k_sc_2 then pure true else (pure (key == "STRING.token2string"))); if __k_sc_3 then pure true else (pure (kayoStrStartsWith key "BUFFER."))) : Id Bool)
def __kayo_fn_codes_at (th : Theory) (p : KorePattern) (domain : String) : Outcome (Option (List Int)) :=
  ((match p with | (KorePattern.Dv s raw) => (if ((__kayo_fn_dv_domain th s) == (Option.some domain)) then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (Option.some __k_arg_0)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option (List Int))).run (fun _ => .timeout)
def __kayo_fn_hook_on (th : Theory) (p : KorePattern) : String :=
  Id.run ((match p with | (KorePattern.App (KoreApp.App f _ _)) => (pure (KayoMap.getOr (th).hooks f "")) | _ => (pure "")) : Id String)
@[expose] def __kayo_fn_buffer_text (th : Theory) (p : KorePattern) : Outcome (Option (List Int)) :=
  ((let __k_scrut_0 := ((__kayo_fn_hook_on th p), p); (match __k_scrut_0 with | ("BUFFER.empty", _) => (pure (Option.some ([] : List Int))) | ("BUFFER.concat", (KorePattern.App (KoreApp.App _ _ (b :: [t])))) => (if ((__kayo_fn_hook_on th b) == "BUFFER.empty") then (KayoBody.lift (__kayo_fn_codes_at th t STRING)) else (pure Option.none)) | _ => (pure Option.none))) : KayoBody Unit Unit Empty (Option (List Int))).run (fun _ => .timeout)
def __kayo_fn_buffer_answer (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) : Outcome HookResult :=
  ((match args with | [b] => (do let __k_scrut_1 ← (do let __k_t2_0 ← (KayoBody.lift (__kayo_fn_buffer_text th b)); pure (key, __k_t2_0)); (match __k_scrut_1 with | ("BUFFER.toString", (Option.some cs)) => (do let __k_ca_2 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.S cs))); pure (HookResult.Value __k_ca_2)) | _ => (pure HookResult.Past))) | (b :: [t]) => (do let __k_scrut_6 ← (do let __k_t1_3 ← (KayoBody.lift (__kayo_fn_codes_at th t STRING)); let __k_t2_5 ← (do let __k_t1_4 ← (KayoBody.lift (__kayo_fn_buffer_text th b)); pure (__k_t1_4, b)); pure (__k_t1_3, __k_t2_5)); (match __k_scrut_6 with | ((Option.some []), ((Option.some _), _)) => (pure (HookResult.Value b)) | ((Option.some more), ((Option.some cs), (KorePattern.App (KoreApp.App _ _ (e :: [(KorePattern.Dv s _)]))))) => (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_ca_8 ← (do let __k_el_7 ← (KayoLift.kLift (__kayo_fn_encode s (HVal.S (cs ++ more)))); pure [e, __k_el_7]); pure (KoreApp.App f ss __k_ca_8)); pure (KorePattern.App __k_ca_9)); pure (HookResult.Value __k_ca_10)) | _ => (pure HookResult.Past))) | _ => (pure HookResult.Past)) : KayoBody Unit Unit Empty HookResult).run (fun _ => .timeout)
def __kayo_fn_codec_name (name : (List Int)) : KayoRes String :=
  (do let __k_arg_0 ← (KayoLift.kLift (__kayo_fn_codes_lit name)); KayoLift.kLift (__kayo_fn_lit_body __k_arg_0))
@[expose] section
inductive kayo_code_unitsIn where
  | call_code_units (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int))
inductive kayo_code_unitsOut where
  | ret_code_units : (List Int) → kayo_code_unitsOut
abbrev __kayo_req_code_units {ε : Type} (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) : KayoBody kayo_code_unitsIn kayo_code_unitsOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_code_units order width bs acc)) fun
    | .ret_code_units v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_code_units (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) : KayoBody kayo_code_unitsIn kayo_code_unitsOut Empty (List Int) :=
  (match bs with | [] => (pure (acc).reverse) | _ => (let here := (kayoListTake bs (UInt64.ofInt width)); (do let __k_lv_1 ← (if (order == WIDE_BE) then (pure here) else (pure (here).reverse)); (let msb := __k_lv_1; (do let __k_arg_7 ← (do let __k_a_6 ← (do let __k_el_5 ← (do let __k_fl_2 ← (pure msb); let __k_fi_3 ← (pure (0 : Int)); __k_fl_2.foldlM (fun n b => (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kMul n (256 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_4 b))) __k_fi_3); pure [__k_el_5]); pure (__k_a_6 ++ acc)); (__kayo_req_code_units order width (kayoListDrop bs (UInt64.ofInt width)) __k_arg_7))))))
def kayo_code_units_body : kayo_code_unitsIn → KayoBody kayo_code_unitsIn kayo_code_unitsOut Empty kayo_code_unitsOut
  | .call_code_units order width bs acc => do let v ← __kayo_body_code_units order width bs acc; pure (.ret_code_units v)
def kayo_code_units_step (r : kayo_code_unitsIn → Outcome kayo_code_unitsOut) (s : kayo_code_unitsIn) := (kayo_code_units_body s).run r
theorem kayo_code_units_fuel_mono : FuelMono (runFuel kayo_code_units_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_code_units_body)
def __kayo_fn_code_units_fuel (fuel : Nat) (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_code_units_step fuel (.call_code_units order width bs acc) with
  | .ret_code_units v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_code_units := @__kayo_fn_code_units_fuel
def __kayo_fn_code_units (order : Int) (width : Int) (bs : (List Int)) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_code_units_fuel defaultFuel order width bs acc
end
def __kayo_fn_codec_order (name : String) : Int :=
  Id.run ((do let __k_if_0 ← (if (name == "UTF-16BE") then pure true else (pure (name == "UTF-32BE"))); if __k_if_0 then (pure WIDE_BE) else (pure WIDE_LE)) : Id Int)
def __kayo_fn_codec_width (name : String) : Int :=
  Id.run ((if (name == "UTF-8") then (pure (1 : Int)) else (do let __k_if_0 ← (if (name == "UTF-16LE") then pure true else (pure (name == "UTF-16BE"))); if __k_if_0 then (pure (2 : Int)) else (pure (4 : Int)))) : Id Int)
def __kayo_fn_trail (b : Int) : Bool :=
  Id.run ((if (decide (b >= (128 : Int))) then (pure (decide (b <= (191 : Int)))) else pure false) : Id Bool)
def __kayo_fn_trail_join (high : Int) (b : Int) : Int :=
  ((((((high : Int) * (64 : Int)) : Int) + b) : Int) - (128 : Int))
def __kayo_checked_trail_join (high : Int) (b : Int) : KayoRes Int :=
  (do let __k_a_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kMul high (64 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_0 b)); KayoLift.kLift (KayoInt.kSub __k_a_1 (128 : Int)))
@[expose] section
inductive kayo_octet_codesIn where
  | call_octet_codes (bs : (List Int)) (acc : (List Int))
inductive kayo_octet_codesOut where
  | ret_octet_codes : (Option (List Int)) → kayo_octet_codesOut
abbrev __kayo_req_octet_codes {ε : Type} (bs : (List Int)) (acc : (List Int)) : KayoBody kayo_octet_codesIn kayo_octet_codesOut ε (Option (List Int)) :=
  KayoBody.bind (KayoBody.request (.call_octet_codes bs acc)) fun
    | .ret_octet_codes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_octet_codes (bs : (List Int)) (acc : (List Int)) : KayoBody kayo_octet_codesIn kayo_octet_codesOut Empty (Option (List Int)) :=
  (match bs with | [] => (pure (Option.some (acc).reverse)) | (a :: r1) => (if (decide (a < (128 : Int))) then ((__kayo_req_octet_codes r1 ([a] ++ acc))) else (match r1 with | (b :: r2) => (do let __k_if_1 ← (do let __k_sc_0 ← (if (decide (a >= (194 : Int))) then (pure (decide (a <= (223 : Int)))) else pure false); if __k_sc_0 then (pure (__kayo_fn_trail b)) else pure false); if __k_if_1 then (do let __k_arg_5 ← (do let __k_a_4 ← (do let __k_el_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub a (192 : Int))); KayoLift.kLift (__kayo_checked_trail_join __k_arg_2 b)); pure [__k_el_3]); pure (__k_a_4 ++ acc)); (__kayo_req_octet_codes r2 __k_arg_5)) else (match r2 with | (c :: r3) => (do let __k_if_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (do let __k_sc_6 ← (if (decide (a >= (224 : Int))) then (pure (decide (a <= (239 : Int)))) else pure false); if __k_sc_6 then (pure (__kayo_fn_trail b)) else pure false); if __k_sc_7 then (pure (__kayo_fn_trail c)) else pure false); if __k_sc_8 then (if (a != (224 : Int)) then pure true else (pure (decide (b >= (160 : Int))))) else pure false); if __k_sc_9 then (if (a != (237 : Int)) then pure true else (pure (decide (b <= (159 : Int))))) else pure false); if __k_if_10 then (do let __k_arg_15 ← (do let __k_a_14 ← (do let __k_el_13 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (KayoInt.kSub a (224 : Int))); KayoLift.kLift (__kayo_checked_trail_join __k_arg_11 b)); KayoLift.kLift (__kayo_checked_trail_join __k_arg_12 c)); pure [__k_el_13]); pure (__k_a_14 ++ acc)); (__kayo_req_octet_codes r3 __k_arg_15)) else (match r3 with | (d :: r4) => (do let __k_if_21 ← (do let __k_sc_20 ← (do let __k_sc_19 ← (do let __k_sc_18 ← (do let __k_sc_17 ← (do let __k_sc_16 ← (if (decide (a >= (240 : Int))) then (pure (decide (a <= (244 : Int)))) else pure false); if __k_sc_16 then (pure (__kayo_fn_trail b)) else pure false); if __k_sc_17 then (pure (__kayo_fn_trail c)) else pure false); if __k_sc_18 then (pure (__kayo_fn_trail d)) else pure false); if __k_sc_19 then (if (a != (240 : Int)) then pure true else (pure (decide (b >= (144 : Int))))) else pure false); if __k_sc_20 then (if (a != (244 : Int)) then pure true else (pure (decide (b <= (143 : Int))))) else pure false); if __k_if_21 then (do let __k_arg_27 ← (do let __k_a_26 ← (do let __k_el_25 ← (do let __k_arg_24 ← (do let __k_arg_23 ← (do let __k_arg_22 ← (KayoLift.kLift (KayoInt.kSub a (240 : Int))); KayoLift.kLift (__kayo_checked_trail_join __k_arg_22 b)); KayoLift.kLift (__kayo_checked_trail_join __k_arg_23 c)); KayoLift.kLift (__kayo_checked_trail_join __k_arg_24 d)); pure [__k_el_25]); pure (__k_a_26 ++ acc)); (__kayo_req_octet_codes r4 __k_arg_27)) else (pure Option.none)) | [] => (pure Option.none))) | [] => (pure Option.none))) | [] => (pure Option.none))))
def kayo_octet_codes_body : kayo_octet_codesIn → KayoBody kayo_octet_codesIn kayo_octet_codesOut Empty kayo_octet_codesOut
  | .call_octet_codes bs acc => do let v ← __kayo_body_octet_codes bs acc; pure (.ret_octet_codes v)
def kayo_octet_codes_step (r : kayo_octet_codesIn → Outcome kayo_octet_codesOut) (s : kayo_octet_codesIn) := (kayo_octet_codes_body s).run r
theorem kayo_octet_codes_fuel_mono : FuelMono (runFuel kayo_octet_codes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_octet_codes_body)
def __kayo_fn_octet_codes_fuel (fuel : Nat) (bs : (List Int)) (acc : (List Int)) : Outcome (Option (List Int)) := do
  match ← runFuel kayo_octet_codes_step fuel (.call_octet_codes bs acc) with
  | .ret_octet_codes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_octet_codes := @__kayo_fn_octet_codes_fuel
def __kayo_fn_octet_codes (bs : (List Int)) (acc : (List Int)) : Outcome (Option (List Int)) := __kayo_fn_octet_codes_fuel defaultFuel bs acc
end
def __kayo_fn_pair_code (u : Int) (v : Int) : Int :=
  (((((((65536 : Int) : Int) + ((((u : Int) - (55296 : Int)) : Int) * (1024 : Int))) : Int) + v) : Int) - (56320 : Int))
def __kayo_checked_pair_code (u : Int) (v : Int) : KayoRes Int :=
  (do let __k_a_3 ← (do let __k_a_2 ← (do let __k_b_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub u (55296 : Int))); KayoLift.kLift (KayoInt.kMul __k_a_0 (1024 : Int))); KayoLift.kLift (KayoInt.kAdd (65536 : Int) __k_b_1)); KayoLift.kLift (KayoInt.kAdd __k_a_2 v)); KayoLift.kLift (KayoInt.kSub __k_a_3 (56320 : Int)))
@[expose] section
inductive kayo_paired_unitsIn where
  | call_paired_units (us : (List Int)) (acc : (List Int))
inductive kayo_paired_unitsOut where
  | ret_paired_units : (Option (List Int)) → kayo_paired_unitsOut
abbrev __kayo_req_paired_units {ε : Type} (us : (List Int)) (acc : (List Int)) : KayoBody kayo_paired_unitsIn kayo_paired_unitsOut ε (Option (List Int)) :=
  KayoBody.bind (KayoBody.request (.call_paired_units us acc)) fun
    | .ret_paired_units v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_paired_units (us : (List Int)) (acc : (List Int)) : KayoBody kayo_paired_unitsIn kayo_paired_unitsOut Empty (Option (List Int)) :=
  (match us with | [] => (pure (Option.some (acc).reverse)) | (u :: rest) => (do let __k_if_0 ← (if (decide (u < (55296 : Int))) then pure true else (pure (decide (u > (57343 : Int))))); if __k_if_0 then ((__kayo_req_paired_units rest ([u] ++ acc))) else (match rest with | (v :: more) => (do let __k_if_2 ← (do let __k_sc_1 ← (if (decide (u <= (56319 : Int))) then (pure (decide (v >= (56320 : Int)))) else pure false); if __k_sc_1 then (pure (decide (v <= (57343 : Int)))) else pure false); if __k_if_2 then (do let __k_arg_5 ← (do let __k_a_4 ← (do let __k_el_3 ← (KayoLift.kLift (__kayo_checked_pair_code u v)); pure [__k_el_3]); pure (__k_a_4 ++ acc)); (__kayo_req_paired_units more __k_arg_5)) else (pure Option.none)) | [] => (pure Option.none))))
def kayo_paired_units_body : kayo_paired_unitsIn → KayoBody kayo_paired_unitsIn kayo_paired_unitsOut Empty kayo_paired_unitsOut
  | .call_paired_units us acc => do let v ← __kayo_body_paired_units us acc; pure (.ret_paired_units v)
def kayo_paired_units_step (r : kayo_paired_unitsIn → Outcome kayo_paired_unitsOut) (s : kayo_paired_unitsIn) := (kayo_paired_units_body s).run r
theorem kayo_paired_units_fuel_mono : FuelMono (runFuel kayo_paired_units_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_paired_units_body)
def __kayo_fn_paired_units_fuel (fuel : Nat) (us : (List Int)) (acc : (List Int)) : Outcome (Option (List Int)) := do
  match ← runFuel kayo_paired_units_step fuel (.call_paired_units us acc) with
  | .ret_paired_units v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_paired_units := @__kayo_fn_paired_units_fuel
def __kayo_fn_paired_units (us : (List Int)) (acc : (List Int)) : Outcome (Option (List Int)) := __kayo_fn_paired_units_fuel defaultFuel us acc
end
@[expose] def __kayo_fn_scalar_value (c : Int) : Bool :=
  Id.run ((do let __k_sc_0 ← (if (decide (c >= (0 : Int))) then (pure (decide (c <= (1114111 : Int)))) else pure false); if __k_sc_0 then (do let __k_nb_1 ← (if (decide (c >= (55296 : Int))) then (pure (decide (c <= (57343 : Int)))) else pure false); pure (!__k_nb_1)) else pure false) : Id Bool)
def __kayo_fn_codec_text (name : String) (bs : (List Int)) : Outcome (Option (List Int)) :=
  ((let width := (__kayo_fn_codec_width name); (if (width == (1 : Int)) then (KayoBody.lift (__kayo_fn_octet_codes bs ([] : List Int))) else (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_code_units (__kayo_fn_codec_order name) width bs ([] : List Int))); (let us := __k_lv_1; (if (width == (2 : Int)) then (KayoBody.lift (__kayo_fn_paired_units us ([] : List Int))) else (do let __k_if_4 ← (do let __k_fl_2 ← (pure us); let __k_fi_3 ← (pure true); __k_fl_2.foldlM (fun acc u => (if acc then (pure (__kayo_fn_scalar_value u)) else pure false)) __k_fi_3); if __k_if_4 then (pure (Option.some us)) else (pure Option.none))))))) : KayoBody Unit Unit Empty (Option (List Int))).run (fun _ => .timeout)
def __kayo_fn_listed_codec (name : String) : Bool :=
  Id.run ((do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (name == "UTF-8") then pure true else (pure (name == "UTF-16LE"))); if __k_sc_0 then pure true else (pure (name == "UTF-16BE"))); if __k_sc_1 then pure true else (pure (name == "UTF-32LE"))); if __k_sc_2 then pure true else (pure (name == "UTF-32BE"))) : Id Bool)
def __kayo_fn_codec_read (name : String) (bs : (List Int)) : Outcome Answer :=
  ((if (!(__kayo_fn_listed_codec name)) then (pure Answer.NoValue) else (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kRem (__kayo_fn_size bs) (__kayo_fn_codec_width name))); pure (__k_cmp_0 != (0 : Int))); if __k_if_1 then (pure Answer.NoValue) else (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_codec_text name bs)); (match __k_scrut_2 with | (Option.some cs) => (pure (Answer.Val (HVal.S cs))) | Option.none => (pure (__kayo_fn_pick "decodebytes-ill-formed-input" "no-value" Answer.NoValue)))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_trail_octet (n : Int) : Int :=
  (((128 : Int) : Int) + ((n : Int) % (64 : Int)))
def __kayo_checked_trail_octet (n : Int) : KayoRes Int :=
  (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kRem n (64 : Int))); KayoLift.kLift (KayoInt.kAdd (128 : Int) __k_b_0))
def __kayo_fn_code_octets (c : Int) : (List Int) :=
  Id.run ((if (decide (c < (128 : Int))) then (pure [c]) else (if (decide (c < (2048 : Int))) then (pure [(((192 : Int) : Int) + ((c : Int) / (64 : Int))), (__kayo_fn_trail_octet c)]) else (if (decide (c < (65536 : Int))) then (pure [(((224 : Int) : Int) + ((c : Int) / (4096 : Int))), (__kayo_fn_trail_octet ((c : Int) / (64 : Int))), (__kayo_fn_trail_octet c)]) else (pure [(((240 : Int) : Int) + ((c : Int) / (262144 : Int))), (__kayo_fn_trail_octet ((c : Int) / (4096 : Int))), (__kayo_fn_trail_octet ((c : Int) / (64 : Int))), (__kayo_fn_trail_octet c)])))) : Id (List Int))
def __kayo_checked_code_octets (c : Int) : KayoRes (List Int) :=
  (if (decide (c < (128 : Int))) then (pure [c]) else (if (decide (c < (2048 : Int))) then (do let __k_el_1 ← (do let __k_b_0 ← (KayoLift.kLift (KayoInt.kDiv c (64 : Int))); KayoLift.kLift (KayoInt.kAdd (192 : Int) __k_b_0)); let __k_el_2 ← (KayoLift.kLift (__kayo_checked_trail_octet c)); pure [__k_el_1, __k_el_2]) else (if (decide (c < (65536 : Int))) then (do let __k_el_4 ← (do let __k_b_3 ← (KayoLift.kLift (KayoInt.kDiv c (4096 : Int))); KayoLift.kLift (KayoInt.kAdd (224 : Int) __k_b_3)); let __k_el_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kDiv c (64 : Int))); KayoLift.kLift (__kayo_checked_trail_octet __k_arg_5)); let __k_el_7 ← (KayoLift.kLift (__kayo_checked_trail_octet c)); pure [__k_el_4, __k_el_6, __k_el_7]) else (do let __k_el_9 ← (do let __k_b_8 ← (KayoLift.kLift (KayoInt.kDiv c (262144 : Int))); KayoLift.kLift (KayoInt.kAdd (240 : Int) __k_b_8)); let __k_el_11 ← (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kDiv c (4096 : Int))); KayoLift.kLift (__kayo_checked_trail_octet __k_arg_10)); let __k_el_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kDiv c (64 : Int))); KayoLift.kLift (__kayo_checked_trail_octet __k_arg_12)); let __k_el_14 ← (KayoLift.kLift (__kayo_checked_trail_octet c)); pure [__k_el_9, __k_el_11, __k_el_13, __k_el_14]))))
def __kayo_fn_pair_first (c : Int) : Int :=
  (((55296 : Int) : Int) + ((((c : Int) - (65536 : Int)) : Int) / (1024 : Int)))
def __kayo_checked_pair_first (c : Int) : KayoRes Int :=
  (do let __k_b_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub c (65536 : Int))); KayoLift.kLift (KayoInt.kDiv __k_a_0 (1024 : Int))); KayoLift.kLift (KayoInt.kAdd (55296 : Int) __k_b_1))
def __kayo_fn_pair_second (c : Int) : Int :=
  (((56320 : Int) : Int) + ((((c : Int) - (65536 : Int)) : Int) % (1024 : Int)))
def __kayo_checked_pair_second (c : Int) : KayoRes Int :=
  (do let __k_b_1 ← (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub c (65536 : Int))); KayoLift.kLift (KayoInt.kRem __k_a_0 (1024 : Int))); KayoLift.kLift (KayoInt.kAdd (56320 : Int) __k_b_1))
def __kayo_fn_unit_bytes (order : Int) (width : Int) (u : Int) : (List Int) :=
  Id.run ((let low := [((u : Int) % (256 : Int)), ((((u : Int) / (256 : Int)) : Int) % (256 : Int))]; (do let __k_lv_1 ← (if (width == (2 : Int)) then (pure low) else (pure (low ++ [((((u : Int) / (65536 : Int)) : Int) % (256 : Int)), ((((u : Int) / (16777216 : Int)) : Int) % (256 : Int))]))); (let le := __k_lv_1; (if (order == WIDE_BE) then (pure (le).reverse) else (pure le))))) : Id (List Int))
def __kayo_checked_unit_bytes (order : Int) (width : Int) (u : Int) : KayoRes (List Int) :=
  (do let __k_lv_3 ← (do let __k_el_0 ← (KayoLift.kLift (KayoInt.kRem u (256 : Int))); let __k_el_2 ← (do let __k_a_1 ← (KayoLift.kLift (KayoInt.kDiv u (256 : Int))); KayoLift.kLift (KayoInt.kRem __k_a_1 (256 : Int))); pure [__k_el_0, __k_el_2]); (let low := __k_lv_3; (do let __k_lv_9 ← (if (width == (2 : Int)) then (pure low) else (do let __k_b_8 ← (do let __k_el_5 ← (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kDiv u (65536 : Int))); KayoLift.kLift (KayoInt.kRem __k_a_4 (256 : Int))); let __k_el_7 ← (do let __k_a_6 ← (KayoLift.kLift (KayoInt.kDiv u (16777216 : Int))); KayoLift.kLift (KayoInt.kRem __k_a_6 (256 : Int))); pure [__k_el_5, __k_el_7]); pure (low ++ __k_b_8))); (let le := __k_lv_9; (if (order == WIDE_BE) then (pure (le).reverse) else (pure le))))))
def __kayo_fn_code_bytes (name : String) (c : Int) : (List Int) :=
  Id.run ((let width := (__kayo_fn_codec_width name); (let order := (__kayo_fn_codec_order name); (if (width == (1 : Int)) then (pure (__kayo_fn_code_octets c)) else (do let __k_if_2 ← (if (width == (2 : Int)) then (pure (decide (c >= (65536 : Int)))) else pure false); if __k_if_2 then (pure ((__kayo_fn_unit_bytes order (2 : Int) (__kayo_fn_pair_first c)) ++ (__kayo_fn_unit_bytes order (2 : Int) (__kayo_fn_pair_second c)))) else (pure (__kayo_fn_unit_bytes order width c)))))) : Id (List Int))
def __kayo_checked_code_bytes (name : String) (c : Int) : KayoRes (List Int) :=
  (let width := (__kayo_fn_codec_width name); (let order := (__kayo_fn_codec_order name); (if (width == (1 : Int)) then (KayoLift.kLift (__kayo_checked_code_octets c)) else (do let __k_if_2 ← (if (width == (2 : Int)) then (pure (decide (c >= (65536 : Int)))) else pure false); if __k_if_2 then (do let __k_a_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_pair_first c)); KayoLift.kLift (__kayo_checked_unit_bytes order (2 : Int) __k_arg_3)); let __k_b_6 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_checked_pair_second c)); KayoLift.kLift (__kayo_checked_unit_bytes order (2 : Int) __k_arg_5)); pure (__k_a_4 ++ __k_b_6)) else (KayoLift.kLift (__kayo_checked_unit_bytes order width c))))))
def __kayo_fn_codec_write (name : String) (cs : (List Int)) : Answer :=
  Id.run ((if (!(__kayo_fn_listed_codec name)) then (pure Answer.NoValue) else (do let __k_if_2 ← (do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc c => (if acc then (pure (__kayo_fn_scalar_value c)) else pure false)) __k_fi_1); if __k_if_2 then (do let __k_ca_6 ← (do let __k_ca_5 ← (do let __k_fl_3 ← (pure cs); let __k_fi_4 ← (pure ([] : List Int)); __k_fl_3.foldlM (fun acc c => (pure (acc ++ (__kayo_fn_code_bytes name c)))) __k_fi_4); pure (HVal.Y __k_ca_5)); pure (Answer.Val __k_ca_6)) else (pure Answer.Past))) : Id Answer)
def __kayo_checked_codec_write (name : String) (cs : (List Int)) : KayoRes Answer :=
  (if (!(__kayo_fn_listed_codec name)) then (pure Answer.NoValue) else (do let __k_if_2 ← (do let __k_fl_0 ← (pure cs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc c => (if acc then (pure (__kayo_fn_scalar_value c)) else pure false)) __k_fi_1); if __k_if_2 then (do let __k_ca_7 ← (do let __k_ca_6 ← (do let __k_fl_3 ← (pure cs); let __k_fi_4 ← (pure ([] : List Int)); __k_fl_3.foldlM (fun acc c => (do let __k_b_5 ← (KayoLift.kLift (__kayo_checked_code_bytes name c)); pure (acc ++ __k_b_5))) __k_fi_4); pure (HVal.Y __k_ca_6)); pure (Answer.Val __k_ca_7)) else (pure Answer.Past)))
def __kayo_fn_hex_answer (bs : (List Int)) : Answer :=
  Id.run ((do let __k_if_3 ← (do let __k_fl_0 ← (pure bs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc b => (do let __k_sc_2 ← (if acc then (pure (decide (((b : Int) / (16 : Int)) <= (9 : Int)))) else pure false); if __k_sc_2 then (pure (decide (((b : Int) % (16 : Int)) <= (9 : Int)))) else pure false)) __k_fi_1); if __k_if_3 then (do let __k_ca_7 ← (do let __k_ca_6 ← (do let __k_fl_4 ← (pure bs); let __k_fi_5 ← (pure ([] : List Int)); __k_fl_4.foldlM (fun acc b => (pure (acc ++ [(((48 : Int) : Int) + ((b : Int) / (16 : Int))), (((48 : Int) : Int) + ((b : Int) % (16 : Int)))]))) __k_fi_5); pure (HVal.S __k_ca_6)); pure (Answer.Val __k_ca_7)) else (pure Answer.Past)) : Id Answer)
def __kayo_checked_hex_answer (bs : (List Int)) : KayoRes Answer :=
  (do let __k_if_5 ← (do let __k_fl_0 ← (pure bs); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc b => (do let __k_sc_3 ← (if acc then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kDiv b (16 : Int))); pure (decide (__k_cmp_2 <= (9 : Int)))) else pure false); if __k_sc_3 then (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kRem b (16 : Int))); pure (decide (__k_cmp_4 <= (9 : Int)))) else pure false)) __k_fi_1); if __k_if_5 then (do let __k_ca_14 ← (do let __k_ca_13 ← (do let __k_fl_6 ← (pure bs); let __k_fi_7 ← (pure ([] : List Int)); __k_fl_6.foldlM (fun acc b => (do let __k_b_12 ← (do let __k_el_9 ← (do let __k_b_8 ← (KayoLift.kLift (KayoInt.kDiv b (16 : Int))); KayoLift.kLift (KayoInt.kAdd (48 : Int) __k_b_8)); let __k_el_11 ← (do let __k_b_10 ← (KayoLift.kLift (KayoInt.kRem b (16 : Int))); KayoLift.kLift (KayoInt.kAdd (48 : Int) __k_b_10)); pure [__k_el_9, __k_el_11]); pure (acc ++ __k_b_12))) __k_fi_7); pure (HVal.S __k_ca_13)); pure (Answer.Val __k_ca_14)) else (pure Answer.Past))
def __kayo_fn_token_bearing (th : Theory) (s : KoreSort) : Bool :=
  Id.run ((match s with | (KoreSort.App n []) => (do let __k_fl_0 ← (pure (th).sentences); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc x => (if acc then pure true else (match x with | (KoreSentence.SortDecl m _ attrs) => (if (m == n) then (do let __k_fl_2 ← (pure attrs); let __k_fi_3 ← (pure false); __k_fl_2.foldlM (fun b a => (if b then pure true else (match a with | (KoreApp.App "hasDomainValues" _ _) => (pure true) | _ => (pure false)))) __k_fi_3) else pure false) | _ => (pure false)))) __k_fi_1) | _ => (pure false)) : Id Bool)
def __kayo_fn_word_letter (c : Int) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_sc_0 then pure true else (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false)); if __k_sc_1 then pure true else (pure (c == (95 : Int)))) : Id Bool)
def __kayo_fn_variable_name (cs : (List Int)) : KayoRes Bool :=
  (match cs with | (c :: more) => (if (__kayo_fn_word_letter c) then (do let __k_fl_0 ← (pure more); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc d => (if acc then (do let __k_sc_2 ← (if (__kayo_fn_word_letter d) then pure true else (if (decide (d >= (48 : Int))) then (pure (decide (d <= (57 : Int)))) else pure false)); if __k_sc_2 then pure true else (pure (d == (39 : Int)))) else pure false)) __k_fi_1) else pure false) | [] => (pure false))
def __kayo_fn_token_answer (th : Theory) (r : KoreSort) (raw : String) : Outcome HookResult :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_fn_lit_body raw)); (let text := __k_lv_0; (let __k_scrut_1 := (__kayo_fn_dv_domain th r); (match __k_scrut_1 with | (Option.some d) => (if (d == "INT.Int") then (do let __k_scrut_2 ← (KayoBody.lift (__kayo_fn_int_literal text)); (match __k_scrut_2 with | (Option.some n) => (do let __k_ca_3 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.I n))); pure (HookResult.Value __k_ca_3)) | Option.none => (pure HookResult.Past))) else (if (d == "BOOL.Bool") then (let __k_scrut_4 := (__kayo_fn_bool_literal text); (match __k_scrut_4 with | (Option.some b) => (do let __k_ca_5 ← (KayoLift.kLift (__kayo_fn_encode r (HVal.B b))); pure (HookResult.Value __k_ca_5)) | Option.none => (pure HookResult.Past))) else (do let __k_if_7 ← (if (d == "KVAR.KVar") then (do let __k_arg_6 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); KayoLift.kLift (__kayo_fn_variable_name __k_arg_6)) else pure false); if __k_if_7 then (do let __k_ca_10 ← (do let __k_ca_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); KayoLift.kLift (__kayo_fn_codes_lit __k_arg_8)); pure (KorePattern.Dv r __k_ca_9)); pure (HookResult.Value __k_ca_10)) else (pure HookResult.Past)))) | Option.none => (if (__kayo_fn_token_bearing th r) then (do let __k_ca_13 ← (do let __k_ca_12 ← (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); KayoLift.kLift (__kayo_fn_codes_lit __k_arg_11)); pure (KorePattern.Dv r __k_ca_12)); pure (HookResult.Value __k_ca_13)) else (pure HookResult.Past)))))) : KayoBody Unit Unit Empty HookResult).run (fun _ => .timeout)
@[expose] def __kayo_fn_token_hook (th : Theory) (key : String) (f : String) (ss : (List KoreSort)) (args : (List KorePattern)) : Outcome HookResult :=
  ((let __k_scrut_0 := (KayoMap.get (th).syms f); (match __k_scrut_0 with | Option.none => (pure HookResult.Unimplemented) | (Option.some (SymInfo.Sym ps _ r0)) => (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_subst_sort ps ss r0)); (let r := __k_lv_1; (if (kayoStrStartsWith key "BUFFER.") then (KayoBody.lift (__kayo_fn_buffer_answer th key f ss r args)) else (if (key == "STRING.string2token") then (match args with | [(KorePattern.Dv s raw)] => (if ((__kayo_fn_dv_domain th s) == (Option.some STRING)) then (KayoBody.lift (__kayo_fn_token_answer th r raw)) else (pure HookResult.Past)) | _ => (pure HookResult.Past)) else (if (key == "STRING.token2string") then (match args with | [(KorePattern.Dv s raw)] => (do let __k_if_2 ← (if ((__kayo_fn_dv_domain th s) == Option.none) then (pure ((__kayo_fn_dv_domain th r) == (Option.some STRING))) else pure false); if __k_if_2 then (do let __k_ca_5 ← (do let __k_arg_4 ← (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); pure (HVal.S __k_ca_3)); KayoLift.kLift (__kayo_fn_encode r __k_arg_4)); pure (HookResult.Value __k_ca_5)) else (pure HookResult.Past)) | _ => (pure HookResult.Past)) else (match args with | (n :: [b]) => (do let __k_scrut_10 ← (do let __k_t1_6 ← (KayoBody.lift (__kayo_fn_codes_at th n STRING)); let __k_t2_9 ← (do let __k_t1_7 ← (KayoBody.lift (__kayo_fn_codes_at th b BYTES)); let __k_t2_8 ← (KayoBody.lift (__kayo_fn_codes_at th b STRING)); pure (__k_t1_7, __k_t2_8)); pure (__k_t1_6, __k_t2_9)); (match __k_scrut_10 with | ((Option.some name), ((Option.some bs), _)) => (if (key == "BYTES.decodeBytes") then (do let __k_arg_13 ← (do let __k_arg_12 ← (do let __k_arg_11 ← (KayoLift.kLift (__kayo_fn_codec_name name)); KayoBody.lift (__kayo_fn_codec_read __k_arg_11 bs)); KayoBody.lift (__kayo_fn_settle (th).readings __k_arg_12)); KayoLift.kLift (__kayo_fn_answer_result r __k_arg_13)) else (pure HookResult.Past)) | ((Option.some name), (_, (Option.some cs))) => (if (key == "BYTES.encodeBytes") then (do let __k_arg_15 ← (do let __k_arg_14 ← (KayoLift.kLift (__kayo_fn_codec_name name)); KayoLift.kLift (__kayo_checked_codec_write __k_arg_14 cs)); KayoLift.kLift (__kayo_fn_answer_result r __k_arg_15)) else (pure HookResult.Past)) | _ => (pure HookResult.Past))) | [b] => (do let __k_scrut_16 ← (KayoBody.lift (__kayo_fn_codes_at th b BYTES)); (match __k_scrut_16 with | (Option.some bs) => (if (th).explicit then (pure HookResult.Unimplemented) else (if (key == "BYTES.bytes2hex") then (do let __k_arg_17 ← (KayoLift.kLift (__kayo_checked_hex_answer bs)); KayoLift.kLift (__kayo_fn_answer_result r __k_arg_17)) else (pure HookResult.Past))) | Option.none => (pure HookResult.Past))) | _ => (pure HookResult.Past))))))))) : KayoBody Unit Unit Empty HookResult).run (fun _ => .timeout)
def __kayo_law_surrogates_are_not_scalar_values (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (if (__kayo_fn_scalar_value c) then (if (decide (c < (55296 : Int))) then pure true else (pure (decide (c > (57343 : Int))))) else pure true)

def law_surrogates_are_not_scalar_values : Prop :=
  ∀ (c : Int), __kayo_law_surrogates_are_not_scalar_values __KayoHooks.empty c = Outcome.ok true

def __kayo_law_trail_octet_round_trips (__kayo_hooks : __KayoHooks) (n : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_trail_octet n)); pure (__kayo_fn_trail __k_arg_0)); if __k_sc_1 then (do let __k_cmp_4 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kDiv n (64 : Int))); let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_trail_octet n)); KayoLift.kLift (__kayo_checked_trail_join __k_arg_2 __k_arg_3)); pure (__k_cmp_4 == n)) else pure false)

def law_trail_octet_round_trips : Prop :=
  ∀ (n : Int), __kayo_law_trail_octet_round_trips __KayoHooks.empty n = Outcome.ok true

def __kayo_law_trail_join_is_injective (__kayo_hooks : __KayoHooks) (x : Int) (y : Int) (b : Int) (c : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_sc_0 ← (if (__kayo_fn_trail b) then (pure (__kayo_fn_trail c)) else pure false); if __k_sc_0 then (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_trail_join x b)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_trail_join y c)); pure (__k_cmp_1 == __k_cmp_2)) else pure false); if __k_sc_3 then (if (x == y) then (pure (b == c)) else pure false) else pure true)

def law_trail_join_is_injective : Prop :=
  ∀ (x : Int) (y : Int) (b : Int) (c : Int), __kayo_law_trail_join_is_injective __KayoHooks.empty x y b c = Outcome.ok true

def __kayo_law_surrogate_pair_round_trips (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (c >= (65536 : Int))) then (pure (decide (c <= (1114111 : Int)))) else pure false); if __k_sc_0 then (do let __k_sc_8 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_pair_first c)); pure (decide (__k_cmp_1 >= (55296 : Int)))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_pair_first c)); pure (decide (__k_cmp_3 <= (56319 : Int)))) else pure false); if __k_sc_4 then (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_pair_second c)); pure (decide (__k_cmp_5 >= (56320 : Int)))) else pure false); if __k_sc_6 then (do let __k_cmp_7 ← (KayoLift.kLift (__kayo_checked_pair_second c)); pure (decide (__k_cmp_7 <= (57343 : Int)))) else pure false); if __k_sc_8 then (do let __k_cmp_11 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_checked_pair_first c)); let __k_arg_10 ← (KayoLift.kLift (__kayo_checked_pair_second c)); KayoLift.kLift (__kayo_checked_pair_code __k_arg_9 __k_arg_10)); pure (__k_cmp_11 == c)) else pure false) else pure true)

def law_surrogate_pair_round_trips : Prop :=
  ∀ (c : Int), __kayo_law_surrogate_pair_round_trips __KayoHooks.empty c = Outcome.ok true

def __kayo_law_surrogate_pair_reads_a_supplementary_scalar (__kayo_hooks : __KayoHooks) (u : Int) (v : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (u >= (55296 : Int))) then (pure (decide (u <= (56319 : Int)))) else pure false); if __k_sc_0 then (pure (decide (v >= (56320 : Int)))) else pure false); if __k_sc_1 then (pure (decide (v <= (57343 : Int)))) else pure false); if __k_sc_2 then (do let __k_sc_9 ← (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_pair_code u v)); pure (decide (__k_cmp_3 >= (65536 : Int)))); if __k_sc_4 then (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_pair_code u v)); pure (decide (__k_cmp_5 <= (1114111 : Int)))) else pure false); if __k_sc_6 then (do let __k_cmp_8 ← (do let __k_arg_7 ← (KayoLift.kLift (__kayo_checked_pair_code u v)); KayoLift.kLift (__kayo_checked_pair_first __k_arg_7)); pure (__k_cmp_8 == u)) else pure false); if __k_sc_9 then (do let __k_cmp_11 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_checked_pair_code u v)); KayoLift.kLift (__kayo_checked_pair_second __k_arg_10)); pure (__k_cmp_11 == v)) else pure false) else pure true)

def law_surrogate_pair_reads_a_supplementary_scalar : Prop :=
  ∀ (u : Int) (v : Int), __kayo_law_surrogate_pair_reads_a_supplementary_scalar __KayoHooks.empty u v = Outcome.ok true

def __kayo_law_scalar_value_is_exact (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_cmp_1 ← (do let __k_sc_0 ← (if (decide (c >= (0 : Int))) then (pure (decide (c <= (1114111 : Int)))) else pure false); if __k_sc_0 then (if (decide (c < (55296 : Int))) then pure true else (pure (decide (c > (57343 : Int))))) else pure false); pure ((__kayo_fn_scalar_value c) == __k_cmp_1))

def law_scalar_value_is_exact : Prop :=
  ∀ (c : Int), __kayo_law_scalar_value_is_exact __KayoHooks.empty c = Outcome.ok true

def __kayo_law_variable_letter_is_an_unaccented_letter_or_underscore (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_cmp_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_sc_0 then pure true else (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false)); if __k_sc_1 then pure true else (pure (c == (95 : Int)))); pure ((__kayo_fn_word_letter c) == __k_cmp_2))

def law_variable_letter_is_an_unaccented_letter_or_underscore : Prop :=
  ∀ (c : Int), __kayo_law_variable_letter_is_an_unaccented_letter_or_underscore __KayoHooks.empty c = Outcome.ok true


end KayoSpec
