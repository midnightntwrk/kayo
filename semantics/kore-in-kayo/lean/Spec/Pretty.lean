module
public import Spec.Types
public import Spec.Ast
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
def __kayo_fn_byte (s : String) (i : UInt64) : Int :=
  Id.run ((let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | (Option.some b) => (pure (Int.ofNat b.toNat)) | Option.none => (pure (0 : Int)))) : Id Int)
@[expose] def __kayo_fn_hex_value (b : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (decide (b >= (48 : Int))) then (pure (decide (b <= (57 : Int)))) else pure false); if __k_if_0 then (pure ((b : Int) - (48 : Int))) else (do let __k_if_1 ← (if (decide (b >= (97 : Int))) then (pure (decide (b <= (102 : Int)))) else pure false); if __k_if_1 then (pure ((b : Int) - (87 : Int))) else (do let __k_if_2 ← (if (decide (b >= (65 : Int))) then (pure (decide (b <= (70 : Int)))) else pure false); if __k_if_2 then (pure ((b : Int) - (55 : Int))) else (pure (0 : Int))))) : Id Int)
@[expose] def __kayo_checked_hex_value (b : Int) : KayoRes Int :=
  (do let __k_if_0 ← (if (decide (b >= (48 : Int))) then (pure (decide (b <= (57 : Int)))) else pure false); if __k_if_0 then (KayoLift.kLift (KayoInt.kSub b (48 : Int))) else (do let __k_if_1 ← (if (decide (b >= (97 : Int))) then (pure (decide (b <= (102 : Int)))) else pure false); if __k_if_1 then (KayoLift.kLift (KayoInt.kSub b (87 : Int))) else (do let __k_if_2 ← (if (decide (b >= (65 : Int))) then (pure (decide (b <= (70 : Int)))) else pure false); if __k_if_2 then (KayoLift.kLift (KayoInt.kSub b (55 : Int))) else (pure (0 : Int)))))
def __kayo_fn_hex_at (s : String) (i : UInt64) (count : UInt64) (acc : Int) : KayoRes Int :=
  (do let __raw ← (pure count); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if (count == (0 : UInt64)) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub count (1 : UInt64))); let __k_arg_4 ← (do let __k_a_2 ← (KayoLift.kLift (KayoInt.kMul acc (16 : Int))); let __k_b_3 ← (KayoLift.kLift (__kayo_checked_hex_value (__kayo_fn_byte s i))); KayoLift.kLift (KayoInt.kAdd __k_a_2 __k_b_3)); (if __lt : 0 ≤ KayoMeasure.kMeasure __k_arg_1 ∧ KayoMeasure.kMeasure __k_arg_1 < KayoMeasure.kMeasure count then KayoLift.kLift (__kayo_fn_hex_at s __k_arg_0 __k_arg_1 __k_arg_4) else KayoLift.kRefuse (if KayoMeasure.kMeasure __k_arg_1 < 0 then "decreases-negative" else "decreases-not-decreasing")))))
termination_by (KayoMeasure.kMeasure count).toNat
decreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]
def __kayo_fn_escape_value (s : String) (i : UInt64) (kind : Int) : KayoRes Int :=
  (if (kind == (120 : Int)) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); KayoLift.kLift (__kayo_fn_hex_at s __k_arg_0 (2 : UInt64) (0 : Int))) else (if (kind == (117 : Int)) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); KayoLift.kLift (__kayo_fn_hex_at s __k_arg_1 (4 : UInt64) (0 : Int))) else (if (kind == (85 : Int)) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (2 : UInt64))); KayoLift.kLift (__kayo_fn_hex_at s __k_arg_2 (8 : UInt64) (0 : Int))) else (if (kind == (116 : Int)) then (pure (9 : Int)) else (if (kind == (110 : Int)) then (pure (10 : Int)) else (if (kind == (102 : Int)) then (pure (12 : Int)) else (if (kind == (114 : Int)) then (pure (13 : Int)) else (pure kind))))))))
@[expose] def __kayo_fn_escape_width (kind : Int) : UInt64 :=
  (if (kind == (120 : Int)) then (4 : UInt64) else (if (kind == (117 : Int)) then (6 : UInt64) else (if (kind == (85 : Int)) then (10 : UInt64) else (2 : UInt64))))
def __kayo_fn_utf8_tail (s : String) (i : UInt64) (count : UInt64) (acc : Int) : KayoRes Int :=
  (do let __raw ← (pure count); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if (count == (0 : UInt64)) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub count (1 : UInt64))); let __k_arg_4 ← (do let __k_a_2 ← (KayoLift.kLift (KayoInt.kMul acc (64 : Int))); let __k_b_3 ← (KayoLift.kLift (KayoInt.kRem (__kayo_fn_byte s i) (64 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_2 __k_b_3)); (if __lt : 0 ≤ KayoMeasure.kMeasure __k_arg_1 ∧ KayoMeasure.kMeasure __k_arg_1 < KayoMeasure.kMeasure count then KayoLift.kLift (__kayo_fn_utf8_tail s __k_arg_0 __k_arg_1 __k_arg_4) else KayoLift.kRefuse (if KayoMeasure.kMeasure __k_arg_1 < 0 then "decreases-negative" else "decreases-not-decreasing")))))
termination_by (KayoMeasure.kMeasure count).toNat
decreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]
def __kayo_fn_utf8_code (s : String) (i : UInt64) (width : UInt64) : KayoRes Int :=
  (let lead := (__kayo_fn_byte s i); (do let __k_lv_1 ← (if (width == (2 : UInt64)) then (KayoLift.kLift (KayoInt.kRem lead (32 : Int))) else (if (width == (3 : UInt64)) then (KayoLift.kLift (KayoInt.kRem lead (16 : Int))) else (if (width == (4 : UInt64)) then (KayoLift.kLift (KayoInt.kRem lead (8 : Int))) else (pure lead)))); (let head := __k_lv_1; (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_3 ← (KayoLift.kLift (KayoInt.kSub width (1 : UInt64))); KayoLift.kLift (__kayo_fn_utf8_tail s __k_arg_2 __k_arg_3 head)))))
@[expose] def __kayo_fn_utf8_width (lead : Int) : UInt64 :=
  (if (decide (lead ≥ (240 : Int))) then (4 : UInt64) else (if (decide (lead ≥ (224 : Int))) then (3 : UInt64) else (if (decide (lead ≥ (192 : Int))) then (2 : UInt64) else (1 : UInt64))))
@[expose] section
inductive kayo_body_codesIn where
  | call_body_codes (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int)
inductive kayo_body_codesOut where
  | ret_body_codes : (List Int) → kayo_body_codesOut
abbrev __kayo_req_body_codes {ε : Type} (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) : KayoBody kayo_body_codesIn kayo_body_codesOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_body_codes s i stop acc __prev)) fun
    | .ret_body_codes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_body_codes (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) : KayoBody kayo_body_codesIn kayo_body_codesOut Empty (List Int) :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub stop i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (if (decide (i >= stop)) then (pure acc) else (let b := (__kayo_fn_byte s i); (if (b == (92 : Int)) then (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (__kayo_fn_byte s __k_arg_1)); (let kind := __k_lv_2; (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (__kayo_fn_escape_width kind))); let __k_arg_5 ← (do let __k_e_4 ← (KayoLift.kLift (__kayo_fn_escape_value s i kind)); pure (acc ++ [__k_e_4])); (__kayo_req_body_codes s __k_arg_3 stop __k_arg_5 (Option.some __dec))))) else (if (decide (b >= (128 : Int))) then (let w := (__kayo_fn_utf8_width b); (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kAdd i w)); let __k_arg_9 ← (do let __k_e_8 ← (KayoLift.kLift (__kayo_fn_utf8_code s i w)); pure (acc ++ [__k_e_8])); (__kayo_req_body_codes s __k_arg_7 stop __k_arg_9 (Option.some __dec)))) else (do let __k_arg_10 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_body_codes s __k_arg_10 stop (acc ++ [b]) (Option.some __dec)))))))))
def kayo_body_codes_body : kayo_body_codesIn → KayoBody kayo_body_codesIn kayo_body_codesOut Empty kayo_body_codesOut
  | .call_body_codes s i stop acc __prev => do let v ← __kayo_body_body_codes s i stop acc __prev; pure (.ret_body_codes v)
def kayo_body_codes_step (r : kayo_body_codesIn → Outcome kayo_body_codesOut) (s : kayo_body_codesIn) := (kayo_body_codes_body s).run r
theorem kayo_body_codes_fuel_mono : FuelMono (runFuel kayo_body_codes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_body_codes_body)
def __kayo_worker_body_codes (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) : Outcome (List Int) := do
  match ← runFuel kayo_body_codes_step fuel (.call_body_codes s i stop acc __prev) with
  | .ret_body_codes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_body_codes_fuel (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) : Outcome (List Int) := __kayo_worker_body_codes fuel s i stop acc Option.none
def __kayo_fn_body_codes (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_body_codes_fuel defaultFuel s i stop acc
end
@[expose] def __kayo_fn_lit_codes (raw : String) : Outcome (List Int) :=
  ((let n := (UInt64.ofNat (raw).utf8ByteSize); (if (decide (n < (2 : UInt64))) then (pure ([] : List Int)) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); KayoBody.lift (__kayo_fn_body_codes raw (1 : UInt64) __k_arg_1 ([] : List Int))))) : KayoBody Unit Unit Empty (List Int)).run (fun _ => .timeout)
def __kayo_fn_hex_pad (width : UInt64) (n : Int) : KayoRes String :=
  (do let __raw ← (pure width); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if (width == (0 : UInt64)) then (pure "") else (do let __k_a_2 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub width (1 : UInt64))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kDiv n (16 : Int))); (if __lt : 0 ≤ KayoMeasure.kMeasure __k_arg_0 ∧ KayoMeasure.kMeasure __k_arg_0 < KayoMeasure.kMeasure width then KayoLift.kLift (__kayo_fn_hex_pad __k_arg_0 __k_arg_1) else KayoLift.kRefuse (if KayoMeasure.kMeasure __k_arg_0 < 0 then "decreases-negative" else "decreases-not-decreasing"))); let __k_b_8 ← (do let __k_a_4 ← (do let __k_iv_3 ← (KayoLift.kLift (KayoInt.kRem n (16 : Int))); pure (UInt64.ofInt __k_iv_3)); let __k_b_7 ← (do let __k_iv_6 ← (do let __k_a_5 ← (KayoLift.kLift (KayoInt.kRem n (16 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_5 (1 : Int))); pure (UInt64.ofInt __k_iv_6)); pure (kayoStrSlice HEX_DIGITS __k_a_4 __k_b_7)); pure (KayoConcat.kConcat __k_a_2 __k_b_8))))
termination_by (KayoMeasure.kMeasure width).toNat
decreasing_by all_goals first | omega | simp [KayoMeasure.kMeasure]
@[expose] def __kayo_fn_escape_code (n : Int) : KayoRes String :=
  (if (n == (34 : Int)) then (pure "\\\"") else (if (n == (92 : Int)) then (pure "\\\\") else (if (n == (10 : Int)) then (pure "\\n") else (if (n == (9 : Int)) then (pure "\\t") else (if (n == (13 : Int)) then (pure "\\r") else (if (n == (12 : Int)) then (pure "\\f") else (do let __k_if_0 ← (if (decide (n >= (32 : Int))) then (pure (decide (n <= (126 : Int)))) else pure false); if __k_if_0 then (do let __k_a_2 ← (do let __k_iv_1 ← (KayoLift.kLift (KayoInt.kSub n (32 : Int))); pure (UInt64.ofInt __k_iv_1)); let __k_b_4 ← (do let __k_iv_3 ← (KayoLift.kLift (KayoInt.kSub n (31 : Int))); pure (UInt64.ofInt __k_iv_3)); pure (kayoStrSlice PRINTABLE __k_a_2 __k_b_4)) else (if (decide (n < (256 : Int))) then (do let __k_b_5 ← (KayoLift.kLift (__kayo_fn_hex_pad (2 : UInt64) n)); pure (KayoConcat.kConcat "\\x" __k_b_5)) else (if (decide (n < (65536 : Int))) then (do let __k_b_6 ← (KayoLift.kLift (__kayo_fn_hex_pad (4 : UInt64) n)); pure (KayoConcat.kConcat "\\u" __k_b_6)) else (do let __k_b_7 ← (KayoLift.kLift (__kayo_fn_hex_pad (8 : UInt64) n)); pure (KayoConcat.kConcat "\\U" __k_b_7)))))))))))
@[expose] def __kayo_fn_codes_lit (codes : (List Int)) : KayoRes String :=
  (do let __k_a_4 ← (do let __k_b_3 ← (do let __k_fl_0 ← (pure codes); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc c => (do let __k_b_2 ← (KayoLift.kLift (__kayo_fn_escape_code c)); pure (KayoConcat.kConcat acc __k_b_2))) __k_fi_1); pure (KayoConcat.kConcat "\"" __k_b_3)); pure (KayoConcat.kConcat __k_a_4 "\""))
@[expose] section
inductive kayo_print_sortIn where
  | call_print_sort (s : KoreSort)
inductive kayo_print_sortOut where
  | ret_print_sort : String → kayo_print_sortOut
abbrev __kayo_req_print_sort {ε : Type} (s : KoreSort) : KayoBody kayo_print_sortIn kayo_print_sortOut ε String :=
  KayoBody.bind (KayoBody.request (.call_print_sort s)) fun
    | .ret_print_sort v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_print_sort (s : KoreSort) : KayoBody kayo_print_sortIn kayo_print_sortOut Empty String :=
  (match s with | (KoreSort.Var n) => (pure n) | (KoreSort.App n ss) => (do let __k_a_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_print_sort x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join __k_arg_4 ",")); pure (KayoConcat.kConcat (KayoConcat.kConcat n "{") __k_b_5)); pure (KayoConcat.kConcat __k_a_6 "}")))
def kayo_print_sort_body : kayo_print_sortIn → KayoBody kayo_print_sortIn kayo_print_sortOut Empty kayo_print_sortOut
  | .call_print_sort s => do let v ← __kayo_body_print_sort s; pure (.ret_print_sort v)
def kayo_print_sort_step (r : kayo_print_sortIn → Outcome kayo_print_sortOut) (s : kayo_print_sortIn) := (kayo_print_sort_body s).run r
theorem kayo_print_sort_fuel_mono : FuelMono (runFuel kayo_print_sort_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_print_sort_body)
def __kayo_fn_print_sort_fuel (fuel : Nat) (s : KoreSort) : Outcome String := do
  match ← runFuel kayo_print_sort_step fuel (.call_print_sort s) with
  | .ret_print_sort v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_print_sort := @__kayo_fn_print_sort_fuel
def __kayo_fn_print_sort (s : KoreSort) : Outcome String := __kayo_fn_print_sort_fuel defaultFuel s
end
def __kayo_fn_plain_byte (b : Int) : Bool :=
  Id.run ((do let __k_sc_1 ← (do let __k_sc_0 ← (if (decide (b >= (32 : Int))) then (pure (decide (b <= (126 : Int)))) else pure false); if __k_sc_0 then (pure (b != (34 : Int))) else pure false); if __k_sc_1 then (pure (b != (92 : Int))) else pure false) : Id Bool)
@[expose] section
inductive kayo_plain_runIn where
  | call_plain_run (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int)
inductive kayo_plain_runOut where
  | ret_plain_run : UInt64 → kayo_plain_runOut
abbrev __kayo_req_plain_run {ε : Type} (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) : KayoBody kayo_plain_runIn kayo_plain_runOut ε UInt64 :=
  KayoBody.bind (KayoBody.request (.call_plain_run s i stop __prev)) fun
    | .ret_plain_run v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_plain_run (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) : KayoBody kayo_plain_runIn kayo_plain_runOut Empty UInt64 :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub stop i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (do let __k_if_0 ← (if (decide (i >= stop)) then pure true else (pure (!(__kayo_fn_plain_byte (__kayo_fn_byte s i))))); if __k_if_0 then (pure i) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_plain_run s __k_arg_1 stop (Option.some __dec))))))
def kayo_plain_run_body : kayo_plain_runIn → KayoBody kayo_plain_runIn kayo_plain_runOut Empty kayo_plain_runOut
  | .call_plain_run s i stop __prev => do let v ← __kayo_body_plain_run s i stop __prev; pure (.ret_plain_run v)
def kayo_plain_run_step (r : kayo_plain_runIn → Outcome kayo_plain_runOut) (s : kayo_plain_runIn) := (kayo_plain_run_body s).run r
theorem kayo_plain_run_fuel_mono : FuelMono (runFuel kayo_plain_run_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_plain_run_body)
def __kayo_worker_plain_run (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) : Outcome UInt64 := do
  match ← runFuel kayo_plain_run_step fuel (.call_plain_run s i stop __prev) with
  | .ret_plain_run v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_plain_run_fuel (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) : Outcome UInt64 := __kayo_worker_plain_run fuel s i stop Option.none
def __kayo_fn_plain_run (s : String) (i : UInt64) (stop : UInt64) : Outcome UInt64 := __kayo_fn_plain_run_fuel defaultFuel s i stop
end
@[expose] section
inductive kayo_canonical_bodyIn where
  | call_canonical_body (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int)
inductive kayo_canonical_bodyOut where
  | ret_canonical_body : String → kayo_canonical_bodyOut
abbrev __kayo_req_canonical_body {ε : Type} (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) : KayoBody kayo_canonical_bodyIn kayo_canonical_bodyOut ε String :=
  KayoBody.bind (KayoBody.request (.call_canonical_body s i stop acc __prev)) fun
    | .ret_canonical_body v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_canonical_body (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) : KayoBody kayo_canonical_bodyIn kayo_canonical_bodyOut Empty String :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub stop i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (if (decide (i >= stop)) then (pure acc) else (let b := (__kayo_fn_byte s i); (if (b == (92 : Int)) then (do let __k_lv_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); pure (__kayo_fn_byte s __k_arg_1)); (let kind := __k_lv_2; (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd i (__kayo_fn_escape_width kind))); let __k_arg_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_fn_escape_value s i kind)); KayoLift.kLift (__kayo_fn_escape_code __k_arg_4)); pure (KayoConcat.kConcat acc __k_b_5)); (__kayo_req_canonical_body s __k_arg_3 stop __k_arg_6 (Option.some __dec))))) else (if (decide (b >= (128 : Int))) then (let w := (__kayo_fn_utf8_width b); (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kAdd i w)); let __k_arg_11 ← (do let __k_b_10 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_fn_utf8_code s i w)); KayoLift.kLift (__kayo_fn_escape_code __k_arg_9)); pure (KayoConcat.kConcat acc __k_b_10)); (__kayo_req_canonical_body s __k_arg_8 stop __k_arg_11 (Option.some __dec)))) else (if (__kayo_fn_plain_byte b) then (do let __k_lv_13 ← (do let __k_arg_12 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); KayoBody.lift (__kayo_fn_plain_run s __k_arg_12 stop)); (let j := __k_lv_13; ((__kayo_req_canonical_body s j stop (KayoConcat.kConcat acc (kayoStrSlice s i j)) (Option.some __dec))))) else (do let __k_arg_14 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_16 ← (do let __k_b_15 ← (KayoLift.kLift (__kayo_fn_escape_code b)); pure (KayoConcat.kConcat acc __k_b_15)); (__kayo_req_canonical_body s __k_arg_14 stop __k_arg_16 (Option.some __dec))))))))))
def kayo_canonical_body_body : kayo_canonical_bodyIn → KayoBody kayo_canonical_bodyIn kayo_canonical_bodyOut Empty kayo_canonical_bodyOut
  | .call_canonical_body s i stop acc __prev => do let v ← __kayo_body_canonical_body s i stop acc __prev; pure (.ret_canonical_body v)
def kayo_canonical_body_step (r : kayo_canonical_bodyIn → Outcome kayo_canonical_bodyOut) (s : kayo_canonical_bodyIn) := (kayo_canonical_body_body s).run r
theorem kayo_canonical_body_fuel_mono : FuelMono (runFuel kayo_canonical_body_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_canonical_body_body)
def __kayo_worker_canonical_body (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) (__prev : Option Int) : Outcome String := do
  match ← runFuel kayo_canonical_body_step fuel (.call_canonical_body s i stop acc __prev) with
  | .ret_canonical_body v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_canonical_body_fuel (fuel : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : String) : Outcome String := __kayo_worker_canonical_body fuel s i stop acc Option.none
def __kayo_fn_canonical_body (s : String) (i : UInt64) (stop : UInt64) (acc : String) : Outcome String := __kayo_fn_canonical_body_fuel defaultFuel s i stop acc
end
@[expose] def __kayo_fn_print_lit (raw : String) : Outcome String :=
  ((let n := (UInt64.ofNat (raw).utf8ByteSize); (if (decide (n < (2 : UInt64))) then (pure raw) else (do let __k_a_3 ← (do let __k_b_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub n (1 : UInt64))); KayoBody.lift (__kayo_fn_canonical_body raw (1 : UInt64) __k_arg_1 "")); pure (KayoConcat.kConcat "\"" __k_b_2)); pure (KayoConcat.kConcat __k_a_3 "\"")))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_print_sorts (ss : (List KoreSort)) : Outcome String :=
  ((do let __k_a_6 ← (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ss); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_print_sort x)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoLift.kLift (__kayo_fn_join __k_arg_4 ",")); pure (KayoConcat.kConcat "{" __k_b_5)); pure (KayoConcat.kConcat __k_a_6 "}")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_applied (head : String) (ss : (List KoreSort)) (args : (List String)) : Outcome String :=
  ((do let __k_a_4 ← (do let __k_a_2 ← (do let __k_a_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_print_sorts ss)); pure (KayoConcat.kConcat head __k_b_0)); pure (KayoConcat.kConcat __k_a_1 "(")); let __k_b_3 ← (KayoLift.kLift (__kayo_fn_join args ",")); pure (KayoConcat.kConcat __k_a_2 __k_b_3)); pure (KayoConcat.kConcat __k_a_4 ")")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_print_elem_var (x : KoreElemVar) : Outcome String :=
  ((match x with | (KoreElemVar.ElemVar n s) => (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_print_sort s)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_0))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
def __kayo_fn_print_set_var (x : KoreSetVar) : Outcome String :=
  ((match x with | (KoreSetVar.SetVar n s) => (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_print_sort s)); pure (KayoConcat.kConcat (KayoConcat.kConcat n ":") __k_b_0))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] section
inductive kayo_print_appIn where
  | call_print_app (a : KoreApp)
  | call_print_pat (p : KorePattern)
inductive kayo_print_appOut where
  | ret_print_app : String → kayo_print_appOut
  | ret_print_pat : String → kayo_print_appOut
abbrev __kayo_req_print_app {ε : Type} (a : KoreApp) : KayoBody kayo_print_appIn kayo_print_appOut ε String :=
  KayoBody.bind (KayoBody.request (.call_print_app a)) fun
    | .ret_print_app v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_req_print_pat {ε : Type} (p : KorePattern) : KayoBody kayo_print_appIn kayo_print_appOut ε String :=
  KayoBody.bind (KayoBody.request (.call_print_pat p)) fun
    | .ret_print_pat v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_print_app (a : KoreApp) : KayoBody kayo_print_appIn kayo_print_appOut Empty String :=
  (match a with | (KoreApp.App f ss ps) => (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← ((__kayo_req_print_pat p)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoBody.lift (__kayo_fn_applied f ss __k_arg_4)))
def __kayo_body_print_pat (p : KorePattern) : KayoBody kayo_print_appIn kayo_print_appOut Empty String :=
  (match p with | (KorePattern.ElemVar x) => (KayoBody.lift (__kayo_fn_print_elem_var x)) | (KorePattern.SetVar x) => (KayoBody.lift (__kayo_fn_print_set_var x)) | (KorePattern.App a) => ((__kayo_req_print_app a)) | (KorePattern.StrLit s) => (KayoBody.lift (__kayo_fn_print_lit s)) | (KorePattern.Top s) => (KayoBody.lift (__kayo_fn_applied "\\top" [s] ([] : List String))) | (KorePattern.Bottom s) => (KayoBody.lift (__kayo_fn_applied "\\bottom" [s] ([] : List String))) | (KorePattern.Not s x) => (do let __k_arg_1 ← (do let __k_el_0 ← ((__kayo_req_print_pat x)); pure [__k_el_0]); KayoBody.lift (__kayo_fn_applied "\\not" [s] __k_arg_1)) | (KorePattern.And s xs) => (do let __k_arg_6 ← (do let __k_fl_2 ← (pure xs); let __k_fi_3 ← (pure ([] : List String)); __k_fl_2.foldlM (fun __fold_acc_0 __fold_el_1 => (let x := __fold_el_1; (do let __k_e_5 ← ((__kayo_req_print_pat x)); pure (__fold_acc_0 ++ [__k_e_5])))) __k_fi_3); KayoBody.lift (__kayo_fn_applied "\\and" [s] __k_arg_6)) | (KorePattern.Or s xs) => (do let __k_arg_11 ← (do let __k_fl_7 ← (pure xs); let __k_fi_8 ← (pure ([] : List String)); __k_fl_7.foldlM (fun __fold_acc_2 __fold_el_3 => (let x := __fold_el_3; (do let __k_e_10 ← ((__kayo_req_print_pat x)); pure (__fold_acc_2 ++ [__k_e_10])))) __k_fi_8); KayoBody.lift (__kayo_fn_applied "\\or" [s] __k_arg_11)) | (KorePattern.Implies s x y) => (do let __k_arg_14 ← (do let __k_el_12 ← ((__kayo_req_print_pat x)); let __k_el_13 ← ((__kayo_req_print_pat y)); pure [__k_el_12, __k_el_13]); KayoBody.lift (__kayo_fn_applied "\\implies" [s] __k_arg_14)) | (KorePattern.Iff s x y) => (do let __k_arg_17 ← (do let __k_el_15 ← ((__kayo_req_print_pat x)); let __k_el_16 ← ((__kayo_req_print_pat y)); pure [__k_el_15, __k_el_16]); KayoBody.lift (__kayo_fn_applied "\\iff" [s] __k_arg_17)) | (KorePattern.Exists s v x) => (do let __k_arg_20 ← (do let __k_el_18 ← (KayoBody.lift (__kayo_fn_print_elem_var v)); let __k_el_19 ← ((__kayo_req_print_pat x)); pure [__k_el_18, __k_el_19]); KayoBody.lift (__kayo_fn_applied "\\exists" [s] __k_arg_20)) | (KorePattern.Forall s v x) => (do let __k_arg_23 ← (do let __k_el_21 ← (KayoBody.lift (__kayo_fn_print_elem_var v)); let __k_el_22 ← ((__kayo_req_print_pat x)); pure [__k_el_21, __k_el_22]); KayoBody.lift (__kayo_fn_applied "\\forall" [s] __k_arg_23)) | (KorePattern.Mu v x) => (do let __k_arg_26 ← (do let __k_el_24 ← (KayoBody.lift (__kayo_fn_print_set_var v)); let __k_el_25 ← ((__kayo_req_print_pat x)); pure [__k_el_24, __k_el_25]); KayoBody.lift (__kayo_fn_applied "\\mu" ([] : List KoreSort) __k_arg_26)) | (KorePattern.Nu v x) => (do let __k_arg_29 ← (do let __k_el_27 ← (KayoBody.lift (__kayo_fn_print_set_var v)); let __k_el_28 ← ((__kayo_req_print_pat x)); pure [__k_el_27, __k_el_28]); KayoBody.lift (__kayo_fn_applied "\\nu" ([] : List KoreSort) __k_arg_29)) | (KorePattern.Ceil a r x) => (do let __k_arg_31 ← (do let __k_el_30 ← ((__kayo_req_print_pat x)); pure [__k_el_30]); KayoBody.lift (__kayo_fn_applied "\\ceil" [a, r] __k_arg_31)) | (KorePattern.Floor a r x) => (do let __k_arg_33 ← (do let __k_el_32 ← ((__kayo_req_print_pat x)); pure [__k_el_32]); KayoBody.lift (__kayo_fn_applied "\\floor" [a, r] __k_arg_33)) | (KorePattern.Equals a r x y) => (do let __k_arg_36 ← (do let __k_el_34 ← ((__kayo_req_print_pat x)); let __k_el_35 ← ((__kayo_req_print_pat y)); pure [__k_el_34, __k_el_35]); KayoBody.lift (__kayo_fn_applied "\\equals" [a, r] __k_arg_36)) | (KorePattern.In a r x y) => (do let __k_arg_39 ← (do let __k_el_37 ← ((__kayo_req_print_pat x)); let __k_el_38 ← ((__kayo_req_print_pat y)); pure [__k_el_37, __k_el_38]); KayoBody.lift (__kayo_fn_applied "\\in" [a, r] __k_arg_39)) | (KorePattern.Next s x) => (do let __k_arg_41 ← (do let __k_el_40 ← ((__kayo_req_print_pat x)); pure [__k_el_40]); KayoBody.lift (__kayo_fn_applied "\\next" [s] __k_arg_41)) | (KorePattern.Rewrites s x y) => (do let __k_arg_44 ← (do let __k_el_42 ← ((__kayo_req_print_pat x)); let __k_el_43 ← ((__kayo_req_print_pat y)); pure [__k_el_42, __k_el_43]); KayoBody.lift (__kayo_fn_applied "\\rewrites" [s] __k_arg_44)) | (KorePattern.Dv s v) => (do let __k_arg_46 ← (do let __k_el_45 ← (KayoBody.lift (__kayo_fn_print_lit v)); pure [__k_el_45]); KayoBody.lift (__kayo_fn_applied "\\dv" [s] __k_arg_46)) | (KorePattern.LeftAssoc a) => (do let __k_a_48 ← (do let __k_b_47 ← ((__kayo_req_print_app a)); pure (KayoConcat.kConcat "\\left-assoc{}(" __k_b_47)); pure (KayoConcat.kConcat __k_a_48 ")")) | (KorePattern.RightAssoc a) => (do let __k_a_50 ← (do let __k_b_49 ← ((__kayo_req_print_app a)); pure (KayoConcat.kConcat "\\right-assoc{}(" __k_b_49)); pure (KayoConcat.kConcat __k_a_50 ")")))
def kayo_print_app_body : kayo_print_appIn → KayoBody kayo_print_appIn kayo_print_appOut Empty kayo_print_appOut
  | .call_print_app a => do let v ← __kayo_body_print_app a; pure (.ret_print_app v)
  | .call_print_pat p => do let v ← __kayo_body_print_pat p; pure (.ret_print_pat v)
def kayo_print_app_step (r : kayo_print_appIn → Outcome kayo_print_appOut) (s : kayo_print_appIn) := (kayo_print_app_body s).run r
theorem kayo_print_app_fuel_mono : FuelMono (runFuel kayo_print_app_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_print_app_body)
theorem kayo_print_app_step_eq (__r : kayo_print_appIn → Outcome kayo_print_appOut) (a : KoreApp) :
    kayo_print_app_step __r (.call_print_app a) =
      KayoProg.run (do let v ← __kayo_body_print_app a; pure (.ret_print_app v)) __r := rfl
abbrev kayo_print_patIn := kayo_print_appIn
abbrev kayo_print_patOut := kayo_print_appOut
abbrev kayo_print_pat_step := kayo_print_app_step
theorem kayo_print_pat_fuel_mono : FuelMono (runFuel kayo_print_pat_step) := kayo_print_app_fuel_mono
theorem kayo_print_pat_step_eq (__r : kayo_print_appIn → Outcome kayo_print_appOut) (p : KorePattern) :
    kayo_print_pat_step __r (.call_print_pat p) =
      KayoProg.run (do let v ← __kayo_body_print_pat p; pure (.ret_print_pat v)) __r := rfl
def __kayo_fn_print_app_fuel (fuel : Nat) (a : KoreApp) : Outcome String := do
  match ← runFuel kayo_print_app_step fuel (.call_print_app a) with
  | .ret_print_app v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_print_app := @__kayo_fn_print_app_fuel
def __kayo_fn_print_app (a : KoreApp) : Outcome String := __kayo_fn_print_app_fuel defaultFuel a
def __kayo_fn_print_pat_fuel (fuel : Nat) (p : KorePattern) : Outcome String := do
  match ← runFuel kayo_print_app_step fuel (.call_print_pat p) with
  | .ret_print_pat v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_print_pat := @__kayo_fn_print_pat_fuel
def __kayo_fn_print_pat (p : KorePattern) : Outcome String := __kayo_fn_print_pat_fuel defaultFuel p
end
@[expose] def __kayo_fn_bracket_list (xs : (List String)) : Outcome String :=
  ((do let __k_a_2 ← (do let __k_b_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_sort_uniq xs)); KayoLift.kLift (__kayo_fn_join __k_arg_0 ", ")); pure (KayoConcat.kConcat "[" __k_b_1)); pure (KayoConcat.kConcat __k_a_2 "]")) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_print_end (e : KoreEnd) : Outcome String :=
  ((match e with | (KoreEnd.Finals ps) => (do let __k_b_5 ← (do let __k_arg_4 ← (do let __k_fl_0 ← (pure ps); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun __fold_acc_0 __fold_el_1 => (let p := __fold_el_1; (do let __k_e_3 ← (KayoBody.lift (__kayo_fn_print_pat p)); pure (__fold_acc_0 ++ [__k_e_3])))) __k_fi_1); KayoBody.lift (__kayo_fn_bracket_list __k_arg_4)); pure (KayoConcat.kConcat "finals:" __k_b_5)) | (KoreEnd.NoModel ids) => (do let __k_b_6 ← (KayoBody.lift (__kayo_fn_bracket_list ids)); pure (KayoConcat.kConcat "nomodel:" __k_b_6)) | (KoreEnd.Open ids) => (do let __k_b_7 ← (KayoBody.lift (__kayo_fn_bracket_list ids)); pure (KayoConcat.kConcat "open:" __k_b_7)) | (KoreEnd.Undetermined entry) => (pure (KayoConcat.kConcat "undetermined:" entry)) | (KoreEnd.Unwritable s entry) => (do let __k_a_10 ← (do let __k_a_9 ← (do let __k_b_8 ← (KayoBody.lift (__kayo_fn_print_sort s)); pure (KayoConcat.kConcat "unwritable:" __k_b_8)); pure (KayoConcat.kConcat __k_a_9 ":")); pure (KayoConcat.kConcat __k_a_10 entry)) | (KoreEnd.Refused code) => (pure (KayoConcat.kConcat "refused:" code)) | (KoreEnd.Unsupported ticket) => (pure (KayoConcat.kConcat "unsupported:" ticket))) : KayoBody Unit Unit Empty String).run (fun _ => .timeout)
@[expose] def __kayo_fn_end_result (e : KoreEnd) : Outcome (Except String String) :=
  ((match e with | (KoreEnd.Refused code) => (pure (Except.error code)) | _ => (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_print_end e)); pure (Except.ok __k_arg_0))) : KayoBody Unit Unit Empty (Except String String)).run (fun _ => .timeout)
def __kayo_law_plain_byte_is_one_unescaped_ascii_octet (__kayo_hooks : __KayoHooks) (b : Int) : Outcome Bool :=
  (if (__kayo_fn_plain_byte b) then (do let __k_sc_1 ← (do let __k_sc_0 ← (if ((__kayo_fn_utf8_width b) == (1 : UInt64)) then (pure (b != (34 : Int))) else pure false); if __k_sc_0 then (pure (b != (92 : Int))) else pure false); if __k_sc_1 then (do let __k_nb_2 ← (if (decide (b < (32 : Int))) then pure true else (pure (decide (b >= (127 : Int))))); pure (!__k_nb_2)) else pure false) else pure true)

def law_plain_byte_is_one_unescaped_ascii_octet : Prop :=
  ∀ (b : Int), __kayo_law_plain_byte_is_one_unescaped_ascii_octet __KayoHooks.empty b = Outcome.ok true


end KayoSpec
