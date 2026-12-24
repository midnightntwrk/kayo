module
public import Spec.Types
public import Spec.BuiltinsInt
public import Spec.BuiltinsText

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_bytes_signature (key : String) : (Option ((List String) × String)) :=
  Id.run ((if (key == "BYTES.empty") then (pure (Option.some (([] : List String), BYTES_SORT))) else (if (key == "BYTES.length") then (pure (Option.some ([BYTES_SORT], BYTES_INT))) else (if (key == "BYTES.concat") then (pure (Option.some ([BYTES_SORT, BYTES_SORT], BYTES_SORT))) else (if (key == "BYTES.reverse") then (pure (Option.some ([BYTES_SORT], BYTES_SORT))) else (do let __k_if_2 ← (do let __k_sc_1 ← (do let __k_sc_0 ← (if (key == "BYTES.substr") then pure true else (pure (key == "BYTES.update"))); if __k_sc_0 then pure true else (pure (key == "BYTES.padLeft"))); if __k_sc_1 then pure true else (pure (key == "BYTES.padRight"))); if __k_if_2 then (pure (Option.some ([BYTES_SORT, BYTES_INT, BYTES_INT], BYTES_SORT))) else (if (key == "BYTES.get") then (pure (Option.some ([BYTES_SORT, BYTES_INT], BYTES_INT))) else (if (key == "BYTES.replaceAt") then (pure (Option.some ([BYTES_SORT, BYTES_INT, BYTES_SORT], BYTES_SORT))) else (if (key == "BYTES.memset") then (pure (Option.some ([BYTES_SORT, BYTES_INT, BYTES_INT, BYTES_INT], BYTES_SORT))) else (if (key == "BYTES.bytes2string") then (pure (Option.some ([BYTES_SORT], BYTES_STR))) else (if (key == "BYTES.string2bytes") then (pure (Option.some ([BYTES_STR], BYTES_SORT))) else (if (key == "BYTES.int2bytes") then (pure (Option.some ([BYTES_INT, BYTES_INT, ENDIANNESS], BYTES_SORT))) else (if (key == "BYTES.bytes2int") then (pure (Option.some ([BYTES_SORT, ENDIANNESS, SIGNEDNESS], BYTES_INT))) else (pure Option.none))))))))))))) : Id (Option ((List String) × String)))
def __kayo_fn_bval (b : (List Int)) : Answer :=
  (Answer.Val (HVal.Y b))
def __kayo_fn_by_constants (es : (List String)) (a : Answer) : Answer :=
  Id.run ((do let __k_lv_3 ← (do let __k_if_2 ← (do let __k_fl_0 ← (pure es); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc e => (if acc then pure true else (pure (e == "")))) __k_fi_1); if __k_if_2 then (pure (__kayo_fn_pick "bytes-conversion-added-enum-constructor" "described" a)) else (pure a)); (let inner := __k_lv_3; (pure (__kayo_fn_pick "hook-constant-recognition" "by-id" inner)))) : Id Answer)
@[expose] def __kayo_fn_bytes_to_int (b : (List Int)) (big : Bool) (signed : Bool) : Outcome Int :=
  ((do let __k_lv_0 ← (if big then (pure b) else (pure (b).reverse)); (let be := __k_lv_0; (do let __k_lv_4 ← (do let __k_fl_1 ← (pure be); let __k_fi_2 ← (pure (0 : Int)); __k_fl_1.foldlM (fun acc x => (do let __k_a_3 ← (KayoLift.kLift (KayoInt.kMul acc (256 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_3 x))) __k_fi_2); (let u := __k_lv_4; (do let __k_lv_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kMul (__kayo_fn_size b) (8 : Int))); KayoBody.lift (__kayo_fn_pow2 __k_arg_5)); (let top := __k_lv_6; (do let __k_if_8 ← (if signed then (do let __k_cmp_7 ← (KayoLift.kLift (KayoInt.kMul u (2 : Int))); pure (decide (__k_cmp_7 >= top))) else pure false); if __k_if_8 then (KayoLift.kLift (KayoInt.kSub u top)) else (pure u)))))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
def __kayo_fn_bytes2int_one (b : (List Int)) (e : String) (g : String) : Outcome Answer :=
  ((if ((__kayo_fn_size b) == (0 : Int)) then (pure (__kayo_fn_pick "bytes-to-int-empty" "zero" (__kayo_fn_ival (0 : Int)))) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_bytes_to_int b (e == "bigEndianBytes") (g == "signedBytes"))); pure (__kayo_fn_ival __k_arg_0))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] section
inductive kayo_bytes2intIn where
  | call_bytes2int (b : (List Int)) (e : String) (g : String)
inductive kayo_bytes2intOut where
  | ret_bytes2int : Answer → kayo_bytes2intOut
abbrev __kayo_req_bytes2int {ε : Type} (b : (List Int)) (e : String) (g : String) : KayoBody kayo_bytes2intIn kayo_bytes2intOut ε Answer :=
  KayoBody.bind (KayoBody.request (.call_bytes2int b e g)) fun
    | .ret_bytes2int v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_bytes2int (b : (List Int)) (e : String) (g : String) : KayoBody kayo_bytes2intIn kayo_bytes2intOut Empty Answer :=
  (do let __k_lv_0 ← (if (e == "littleEndianBytes") then pure true else (pure (e == "bigEndianBytes"))); (let endian := __k_lv_0; (do let __k_lv_1 ← (if (g == "signedBytes") then pure true else (pure (g == "unsignedBytes"))); (let sign := __k_lv_1; (do let __k_if_5 ← (do let __k_sc_3 ← (do let __k_nb_2 ← (if endian then pure true else (pure (e == ""))); pure (!__k_nb_2)); if __k_sc_3 then pure true else (do let __k_nb_4 ← (if sign then pure true else (pure (g == ""))); pure (!__k_nb_4))); if __k_if_5 then (pure (Answer.Ticket "bytes-enum")) else (if (e == "") then (do let __k_lv_6 ← ((__kayo_req_bytes2int b "littleEndianBytes" g)); (let a := __k_lv_6; (do let __k_if_8 ← (do let __k_cmp_7 ← ((__kayo_req_bytes2int b "bigEndianBytes" g)); pure (a == __k_cmp_7)); if __k_if_8 then (pure a) else (pure (Answer.Ticket "unnamed"))))) else (if (g == "") then (do let __k_lv_9 ← (KayoBody.lift (__kayo_fn_bytes2int_one b e "signedBytes")); (let a := __k_lv_9; (do let __k_if_11 ← (do let __k_cmp_10 ← (KayoBody.lift (__kayo_fn_bytes2int_one b e "unsignedBytes")); pure (a == __k_cmp_10)); if __k_if_11 then (pure a) else (pure (Answer.Ticket "unnamed"))))) else (KayoBody.lift (__kayo_fn_bytes2int_one b e g)))))))))
def kayo_bytes2int_body : kayo_bytes2intIn → KayoBody kayo_bytes2intIn kayo_bytes2intOut Empty kayo_bytes2intOut
  | .call_bytes2int b e g => do let v ← __kayo_body_bytes2int b e g; pure (.ret_bytes2int v)
def kayo_bytes2int_step (r : kayo_bytes2intIn → Outcome kayo_bytes2intOut) (s : kayo_bytes2intIn) := (kayo_bytes2int_body s).run r
theorem kayo_bytes2int_fuel_mono : FuelMono (runFuel kayo_bytes2int_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_bytes2int_body)
def __kayo_fn_bytes2int_fuel (fuel : Nat) (b : (List Int)) (e : String) (g : String) : Outcome Answer := do
  match ← runFuel kayo_bytes2int_step fuel (.call_bytes2int b e g) with
  | .ret_bytes2int v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_bytes2int := @__kayo_fn_bytes2int_fuel
def __kayo_fn_bytes2int (b : (List Int)) (e : String) (g : String) : Outcome Answer := __kayo_fn_bytes2int_fuel defaultFuel b e g
end
def __kayo_fn_get_byte (s : (List Int)) (i : Int) : Answer :=
  Id.run ((do let __k_if_0 ← (if (decide (i < (0 : Int))) then pure true else (pure (decide (i >= (__kayo_fn_size s))))); if __k_if_0 then (pure Answer.NoValue) else (pure (__kayo_fn_ival (kayoListGetOr s (UInt64.ofInt i) (0 : Int))))) : Id Answer)
def __kayo_fn_in_byte (v : Int) : Bool :=
  Id.run ((if (decide (v >= (0 : Int))) then (pure (decide (v <= (255 : Int)))) else pure false) : Id Bool)
@[expose] section
inductive kayo_le_bytesIn where
  | call_le_bytes (i : Int) (n : Int) (acc : (List Int))
inductive kayo_le_bytesOut where
  | ret_le_bytes : (List Int) → kayo_le_bytesOut
abbrev __kayo_req_le_bytes {ε : Type} (i : Int) (n : Int) (acc : (List Int)) : KayoBody kayo_le_bytesIn kayo_le_bytesOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_le_bytes i n acc)) fun
    | .ret_le_bytes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_le_bytes (i : Int) (n : Int) (acc : (List Int)) : KayoBody kayo_le_bytesIn kayo_le_bytesOut Empty (List Int) :=
  (if (decide (n <= (0 : Int))) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv i (256 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); let __k_arg_3 ← (do let __k_e_2 ← (KayoLift.kLift (KayoInt.kRem i (256 : Int))); pure (acc ++ [__k_e_2])); (__kayo_req_le_bytes __k_arg_0 __k_arg_1 __k_arg_3)))
def kayo_le_bytes_body : kayo_le_bytesIn → KayoBody kayo_le_bytesIn kayo_le_bytesOut Empty kayo_le_bytesOut
  | .call_le_bytes i n acc => do let v ← __kayo_body_le_bytes i n acc; pure (.ret_le_bytes v)
def kayo_le_bytes_step (r : kayo_le_bytesIn → Outcome kayo_le_bytesOut) (s : kayo_le_bytesIn) := (kayo_le_bytes_body s).run r
theorem kayo_le_bytes_fuel_mono : FuelMono (runFuel kayo_le_bytes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_le_bytes_body)
def __kayo_fn_le_bytes_fuel (fuel : Nat) (i : Int) (n : Int) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_le_bytes_step fuel (.call_le_bytes i n acc) with
  | .ret_le_bytes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_le_bytes := @__kayo_fn_le_bytes_fuel
def __kayo_fn_le_bytes (i : Int) (n : Int) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_le_bytes_fuel defaultFuel i n acc
end
@[expose] def __kayo_fn_int_to_bytes (n : Int) (i : Int) (big : Bool) : Outcome (List Int) :=
  ((do let __k_lv_3 ← (do let __k_arg_2 ← (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kMul n (8 : Int))); KayoBody.lift (__kayo_fn_pow2 __k_arg_0)); KayoLift.kLift (KayoInt.kRem i __k_b_1)); KayoBody.lift (__kayo_fn_le_bytes __k_arg_2 n ([] : List Int))); (let le := __k_lv_3; (if big then (pure (le).reverse) else (pure le)))) : KayoBody Unit Unit Empty (List Int)).run (fun _ => .timeout)
def __kayo_fn_int2bytes_one (n : Int) (i : Int) (big : Bool) : Outcome Answer :=
  ((if (decide (n < (0 : Int))) then (pure (Answer.Ticket "silent")) else (if (decide (n > BYTES_CAP)) then (pure Answer.Past) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_int_to_bytes n i big)); pure (__kayo_fn_bval __k_arg_0)))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_int2bytes (n : Int) (i : Int) (e : String) : Outcome Answer :=
  ((do let __k_if_0 ← (if (e == "littleEndianBytes") then pure true else (pure (e == "bigEndianBytes"))); if __k_if_0 then (KayoBody.lift (__kayo_fn_int2bytes_one n i (e == "bigEndianBytes"))) else (if (e == "") then (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_int2bytes_one n i false)); (let a := __k_lv_1; (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoBody.lift (__kayo_fn_int2bytes_one n i true)); pure (a == __k_cmp_2)); if __k_if_3 then (pure a) else (pure (Answer.Ticket "unnamed"))))) else (pure (Answer.Ticket "bytes-enum")))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_ms_byte (v : Int) : KayoRes Bool :=
  (do let __k_sc_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (128 : Int))); pure (decide (v >= __k_cmp_0))); if __k_sc_1 then (pure (decide (v <= (127 : Int)))) else pure false)
@[expose] section
inductive kayo_repeat_codeIn where
  | call_repeat_code (v : Int) (n : Int) (acc : (List Int))
inductive kayo_repeat_codeOut where
  | ret_repeat_code : (List Int) → kayo_repeat_codeOut
abbrev __kayo_req_repeat_code {ε : Type} (v : Int) (n : Int) (acc : (List Int)) : KayoBody kayo_repeat_codeIn kayo_repeat_codeOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_repeat_code v n acc)) fun
    | .ret_repeat_code v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_repeat_code (v : Int) (n : Int) (acc : (List Int)) : KayoBody kayo_repeat_codeIn kayo_repeat_codeOut Empty (List Int) :=
  (if (decide (n <= (0 : Int))) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); (__kayo_req_repeat_code v __k_arg_0 (acc ++ [v]))))
def kayo_repeat_code_body : kayo_repeat_codeIn → KayoBody kayo_repeat_codeIn kayo_repeat_codeOut Empty kayo_repeat_codeOut
  | .call_repeat_code v n acc => do let v ← __kayo_body_repeat_code v n acc; pure (.ret_repeat_code v)
def kayo_repeat_code_step (r : kayo_repeat_codeIn → Outcome kayo_repeat_codeOut) (s : kayo_repeat_codeIn) := (kayo_repeat_code_body s).run r
theorem kayo_repeat_code_fuel_mono : FuelMono (runFuel kayo_repeat_code_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_repeat_code_body)
def __kayo_fn_repeat_code_fuel (fuel : Nat) (v : Int) (n : Int) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_repeat_code_step fuel (.call_repeat_code v n acc) with
  | .ret_repeat_code v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_repeat_code := @__kayo_fn_repeat_code_fuel
def __kayo_fn_repeat_code (v : Int) (n : Int) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_repeat_code_fuel defaultFuel v n acc
end
def __kayo_fn_unsigned_byte (v : Int) : Int :=
  (if (decide (v < (0 : Int))) then ((v : Int) + (256 : Int)) else v)
def __kayo_checked_unsigned_byte (v : Int) : KayoRes Int :=
  (if (decide (v < (0 : Int))) then (KayoLift.kLift (KayoInt.kAdd v (256 : Int))) else (pure v))
def __kayo_fn_memset (d : (List Int)) (i : Int) (c : Int) (v : Int) : Outcome Answer :=
  ((let l := (__kayo_fn_size d); (if (decide (c < (0 : Int))) then (pure (__kayo_fn_pick "memset-negative-count" "no-value" Answer.NoValue)) else (do let __k_if_4 ← (do let __k_sc_3 ← (do let __k_sc_1 ← (if (decide (c > (0 : Int))) then (pure (decide (i >= (0 : Int)))) else pure false); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kAdd i c)); pure (decide (__k_cmp_2 <= l))) else pure false); if __k_sc_3 then (KayoLift.kLift (__kayo_fn_ms_byte v)) else pure false); if __k_if_4 then (do let __k_lv_5 ← (KayoLift.kLift (__kayo_checked_unsigned_byte v)); (let b := __k_lv_5; (do let __k_arg_10 ← (do let __k_a_7 ← (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_repeat_code b c ([] : List Int))); pure ((__kayo_fn_prefix_of d i) ++ __k_b_6)); let __k_b_9 ← (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kAdd i c)); pure (__kayo_fn_suffix_from d __k_arg_8)); pure (__k_a_7 ++ __k_b_9)); pure (__kayo_fn_bval __k_arg_10)))) else (do let __k_if_13 ← (do let __k_sc_11 ← (if (decide (c > (0 : Int))) then (pure (decide (i >= (0 : Int)))) else pure false); if __k_sc_11 then (do let __k_cmp_12 ← (KayoLift.kLift (KayoInt.kAdd i c)); pure (decide (__k_cmp_12 <= l))) else pure false); if __k_if_13 then (pure (__kayo_fn_pick "memset-value-range" "letter" Answer.NoValue)) else (do let __k_if_18 ← (do let __k_sc_16 ← (do let __k_sc_14 ← (if (decide (c > (0 : Int))) then (pure (decide (i < (0 : Int)))) else pure false); if __k_sc_14 then (do let __k_cmp_15 ← (KayoLift.kLift (KayoInt.kAdd i c)); pure (decide (__k_cmp_15 >= (0 : Int)))) else pure false); if __k_sc_16 then (do let __k_cmp_17 ← (KayoLift.kLift (KayoInt.kAdd i c)); pure (decide (__k_cmp_17 < l))) else pure false); if __k_if_18 then (pure (__kayo_fn_pick "bytes-negative-start" "no-value" Answer.NoValue)) else (if (decide (c > (0 : Int))) then (pure (__kayo_fn_pick "memset-bounds" "no-value" Answer.NoValue)) else (do let __k_if_20 ← (do let __k_sc_19 ← (if (decide (i >= (0 : Int))) then (pure (decide (i < l))) else pure false); if __k_sc_19 then (KayoLift.kLift (__kayo_fn_ms_byte v)) else pure false); if __k_if_20 then (pure (__kayo_fn_bval d)) else (do let __k_if_21 ← (if (decide (i >= (0 : Int))) then (pure (decide (i < l))) else pure false); if __k_if_21 then (pure (__kayo_fn_pick "memset-empty-value-range" "letter" Answer.NoValue)) else (do let __k_if_22 ← (KayoLift.kLift (__kayo_fn_ms_byte v)); if __k_if_22 then (pure (__kayo_fn_pick "memset-empty-off-range" "description" (__kayo_fn_bval d))) else (pure (Answer.Ticket "memset-empty-off"))))))))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_pad (on_left : Bool) (b : (List Int)) (n : Int) (v : Int) : Outcome Answer :=
  ((do let __k_if_0 ← (if (decide (n < (0 : Int))) then pure true else (pure (!(__kayo_fn_in_byte v)))); if __k_if_0 then (pure Answer.NoValue) else (if (decide (n <= (__kayo_fn_size b))) then (pure (__kayo_fn_pick "bytes-pad-added-length" "fewest" (__kayo_fn_bval b))) else (if (decide (n > BYTES_CAP)) then (pure Answer.Past) else (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (__kayo_fn_size b))); KayoBody.lift (__kayo_fn_repeat_code v __k_arg_1 ([] : List Int))); (let fill := __k_lv_2; (do let __k_arg_4 ← (do let __k_arg_3 ← (if on_left then (pure (fill ++ b)) else (pure (b ++ fill))); pure (__kayo_fn_bval __k_arg_3)); pure (__kayo_fn_pick "bytes-pad-added-length" "fewest" __k_arg_4))))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_replace_at (d : (List Int)) (i : Int) (s : (List Int)) : Answer :=
  Id.run ((let l := (__kayo_fn_size d); (let n := (__kayo_fn_size s); (do let __k_if_2 ← (if (decide (i >= (0 : Int))) then (pure (decide (((i : Int) + n) < l))) else pure false); if __k_if_2 then (pure (__kayo_fn_bval (((__kayo_fn_prefix_of d i) ++ s) ++ (__kayo_fn_suffix_from d ((i : Int) + n))))) else (do let __k_if_3 ← (if (decide (i >= (0 : Int))) then (pure (((i : Int) + n) == l)) else pure false); if __k_if_3 then (pure (__kayo_fn_pick "replaceat-end-bound" "description" (__kayo_fn_bval ((__kayo_fn_prefix_of d i) ++ s)))) else (do let __k_if_4 ← (if (decide (i >= (0 : Int))) then (pure (decide (n > (0 : Int)))) else pure false); if __k_if_4 then (pure Answer.NoValue) else (if (n == (0 : Int)) then (pure (__kayo_fn_pick "replaceat-empty-off-range" "description" (__kayo_fn_bval d))) else (do let __k_if_5 ← (if (decide (((i : Int) + n) >= (0 : Int))) then (pure (decide (((i : Int) + n) < l))) else pure false); if __k_if_5 then (pure (__kayo_fn_pick "bytes-negative-start" "no-value" Answer.NoValue)) else (pure Answer.NoValue)))))))) : Id Answer)
def __kayo_checked_replace_at (d : (List Int)) (i : Int) (s : (List Int)) : KayoRes Answer :=
  (let l := (__kayo_fn_size d); (let n := (__kayo_fn_size s); (do let __k_if_3 ← (if (decide (i >= (0 : Int))) then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kAdd i n)); pure (decide (__k_cmp_2 < l))) else pure false); if __k_if_3 then (do let __k_arg_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd i n)); pure (__kayo_fn_suffix_from d __k_arg_4)); pure (((__kayo_fn_prefix_of d i) ++ s) ++ __k_b_5)); pure (__kayo_fn_bval __k_arg_6)) else (do let __k_if_8 ← (if (decide (i >= (0 : Int))) then (do let __k_cmp_7 ← (KayoLift.kLift (KayoInt.kAdd i n)); pure (__k_cmp_7 == l)) else pure false); if __k_if_8 then (pure (__kayo_fn_pick "replaceat-end-bound" "description" (__kayo_fn_bval ((__kayo_fn_prefix_of d i) ++ s)))) else (do let __k_if_9 ← (if (decide (i >= (0 : Int))) then (pure (decide (n > (0 : Int)))) else pure false); if __k_if_9 then (pure Answer.NoValue) else (if (n == (0 : Int)) then (pure (__kayo_fn_pick "replaceat-empty-off-range" "description" (__kayo_fn_bval d))) else (do let __k_if_13 ← (do let __k_sc_11 ← (do let __k_cmp_10 ← (KayoLift.kLift (KayoInt.kAdd i n)); pure (decide (__k_cmp_10 >= (0 : Int)))); if __k_sc_11 then (do let __k_cmp_12 ← (KayoLift.kLift (KayoInt.kAdd i n)); pure (decide (__k_cmp_12 < l))) else pure false); if __k_if_13 then (pure (__kayo_fn_pick "bytes-negative-start" "no-value" Answer.NoValue)) else (pure Answer.NoValue))))))))
def __kayo_fn_substr_bytes (s : (List Int)) (b : Int) (e : Int) : Answer :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (decide (b < (0 : Int))) then pure true else (pure (decide (e < b)))); if __k_sc_0 then pure true else (pure (decide ((__kayo_fn_size s) < e)))); if __k_if_1 then (pure Answer.NoValue) else (pure (__kayo_fn_bval (__kayo_fn_slice_codes s b e)))) : Id Answer)
def __kayo_checked_substr_bytes (s : (List Int)) (b : Int) (e : Int) : KayoRes Answer :=
  (do let __k_if_1 ← (do let __k_sc_0 ← (if (decide (b < (0 : Int))) then pure true else (pure (decide (e < b)))); if __k_sc_0 then pure true else (pure (decide ((__kayo_fn_size s) < e)))); if __k_if_1 then (pure Answer.NoValue) else (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_slice_codes s b e)); pure (__kayo_fn_bval __k_arg_2)))
def __kayo_fn_update_byte (s : (List Int)) (i : Int) (v : Int) : Answer :=
  Id.run ((do let __k_if_1 ← (do let __k_sc_0 ← (if (decide (i < (0 : Int))) then pure true else (pure (decide (i >= (__kayo_fn_size s))))); if __k_sc_0 then pure true else (pure (!(__kayo_fn_in_byte v)))); if __k_if_1 then (pure Answer.NoValue) else (pure (__kayo_fn_bval (kayoListSet s (UInt64.ofInt i) v)))) : Id Answer)
@[expose] def __kayo_fn_bytes_family (key : String) (args : (List HVal)) : Outcome (Option Answer) :=
  ((match args with | [] => (if (key == "BYTES.empty") then (pure (Option.some (__kayo_fn_bval ([] : List Int)))) else (pure Option.none)) | [(HVal.Y a)] => (if (key == "BYTES.length") then (pure (Option.some (__kayo_fn_ival (__kayo_fn_size a)))) else (if (key == "BYTES.reverse") then (pure (Option.some (__kayo_fn_bval (a).reverse))) else (if (key == "BYTES.bytes2string") then (pure (Option.some (Answer.Val (HVal.S a)))) else (pure Option.none)))) | [(HVal.S a)] => (if (key == "BYTES.string2bytes") then (do let __k_if_2 ← (do let __k_fl_0 ← (pure a); let __k_fi_1 ← (pure true); __k_fl_0.foldlM (fun acc c => (if acc then (pure (__kayo_fn_in_byte c)) else pure false)) __k_fi_1); if __k_if_2 then (pure (Option.some (__kayo_fn_bval a))) else (pure (Option.some (Answer.Ticket "silent")))) else (pure Option.none)) | ((HVal.Y a) :: [(HVal.Y b)]) => (if (key == "BYTES.concat") then (pure (Option.some (__kayo_fn_bval (a ++ b)))) else (pure Option.none)) | ((HVal.Y s) :: [(HVal.I i)]) => (if (key == "BYTES.get") then (pure (Option.some (__kayo_fn_get_byte s i))) else (pure Option.none)) | ((HVal.Y s) :: ((HVal.I b) :: [(HVal.I e)])) => (if (key == "BYTES.substr") then (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_substr_bytes s b e)); pure (Option.some __k_arg_3)) else (if (key == "BYTES.update") then (pure (Option.some (__kayo_fn_update_byte s b e))) else (if (key == "BYTES.padLeft") then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_pad true s b e)); pure (Option.some __k_arg_4)) else (if (key == "BYTES.padRight") then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_pad false s b e)); pure (Option.some __k_arg_5)) else (pure Option.none))))) | ((HVal.Y d) :: ((HVal.I i) :: [(HVal.Y s)])) => (if (key == "BYTES.replaceAt") then (do let __k_arg_6 ← (KayoLift.kLift (__kayo_checked_replace_at d i s)); pure (Option.some __k_arg_6)) else (pure Option.none)) | ((HVal.Y d) :: ((HVal.I i) :: ((HVal.I c) :: [(HVal.I v)]))) => (if (key == "BYTES.memset") then (do let __k_arg_7 ← (KayoBody.lift (__kayo_fn_memset d i c v)); pure (Option.some __k_arg_7)) else (pure Option.none)) | ((HVal.I n) :: ((HVal.I i) :: [(HVal.E e)])) => (if (key == "BYTES.int2bytes") then (do let __k_arg_9 ← (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_int2bytes n i e)); pure (__kayo_fn_by_constants [e] __k_arg_8)); pure (Option.some __k_arg_9)) else (pure Option.none)) | ((HVal.Y b) :: ((HVal.E e) :: [(HVal.E g)])) => (if (key == "BYTES.bytes2int") then (do let __k_arg_11 ← (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_bytes2int b e g)); pure (__kayo_fn_by_constants [e, g] __k_arg_10)); pure (Option.some __k_arg_11)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Answer)).run (fun _ => .timeout)
def __kayo_law_signed_and_unsigned_bytes_meet_at_seven_bits (__kayo_hooks : __KayoHooks) (v : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_cmp_0 ← (if (__kayo_fn_in_byte v) then (KayoLift.kLift (__kayo_fn_ms_byte v)) else pure false); let __k_cmp_1 ← (if (decide (v >= (0 : Int))) then (pure (decide (v <= (127 : Int)))) else pure false); pure (__k_cmp_0 == __k_cmp_1)); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_fn_ms_byte v)); let __k_cmp_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd v (128 : Int))); pure (__kayo_fn_in_byte __k_arg_4)); pure (__k_cmp_3 == __k_cmp_5)) else pure false)

def law_signed_and_unsigned_bytes_meet_at_seven_bits : Prop :=
  ∀ (v : Int), __kayo_law_signed_and_unsigned_bytes_meet_at_seven_bits __KayoHooks.empty v = Outcome.ok true

def __kayo_law_unsigned_byte_keeps_the_residue (__kayo_hooks : __KayoHooks) (v : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_ms_byte v)); if __k_sc_0 then (do let __k_sc_5 ← (do let __k_sc_2 ← (do let __k_arg_1 ← (KayoLift.kLift (__kayo_checked_unsigned_byte v)); pure (__kayo_fn_in_byte __k_arg_1)); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_unsigned_byte v)); let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kRem v (256 : Int))); pure (__k_cmp_3 == __k_cmp_4)) else pure false); if __k_sc_5 then (do let __k_cmp_7 ← (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_unsigned_byte v)); pure (decide (__k_cmp_6 >= (128 : Int)))); pure (__k_cmp_7 == (decide (v < (0 : Int))))) else pure false) else pure true)

def law_unsigned_byte_keeps_the_residue : Prop :=
  ∀ (v : Int), __kayo_law_unsigned_byte_keeps_the_residue __KayoHooks.empty v = Outcome.ok true


end KayoSpec
