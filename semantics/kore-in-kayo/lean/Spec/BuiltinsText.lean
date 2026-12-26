module
public import Spec.BuiltinsInt
public import Spec.Pretty

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] def __kayo_fn_encode_text (v : HVal) : KayoRes String :=
  (match v with | (HVal.S codes) => (KayoLift.kLift (__kayo_fn_codes_lit codes)) | (HVal.Y codes) => (KayoLift.kLift (__kayo_fn_codes_lit codes)) | (HVal.I n) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "\"" (toString (n : Int))) "\"")) | (HVal.B _) => (pure "\"\"") | (HVal.E t) => (pure (KayoConcat.kConcat (KayoConcat.kConcat "\"" t) "\"")))
@[expose] section
inductive kayo_text_codesIn where
  | call_text_codes (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int)
inductive kayo_text_codesOut where
  | ret_text_codes : (List Int) → kayo_text_codesOut
abbrev __kayo_req_text_codes {ε : Type} (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) : KayoBody kayo_text_codesIn kayo_text_codesOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_text_codes t i acc __prev)) fun
    | .ret_text_codes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_text_codes (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) : KayoBody kayo_text_codesIn kayo_text_codesOut Empty (List Int) :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (t).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt t i); (match __k_scrut_0 with | Option.none => (pure acc) | (Option.some b) => (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_text_codes t __k_arg_1 (acc ++ [(Int.ofNat b.toNat)]) (Option.some __dec)))))))
def kayo_text_codes_body : kayo_text_codesIn → KayoBody kayo_text_codesIn kayo_text_codesOut Empty kayo_text_codesOut
  | .call_text_codes t i acc __prev => do let v ← __kayo_body_text_codes t i acc __prev; pure (.ret_text_codes v)
def kayo_text_codes_step (r : kayo_text_codesIn → Outcome kayo_text_codesOut) (s : kayo_text_codesIn) := (kayo_text_codes_body s).run r
theorem kayo_text_codes_fuel_mono : FuelMono (runFuel kayo_text_codes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_text_codes_body)
def __kayo_worker_text_codes (fuel : Nat) (t : String) (i : UInt64) (acc : (List Int)) (__prev : Option Int) : Outcome (List Int) := do
  match ← runFuel kayo_text_codes_step fuel (.call_text_codes t i acc __prev) with
  | .ret_text_codes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_text_codes_fuel (fuel : Nat) (t : String) (i : UInt64) (acc : (List Int)) : Outcome (List Int) := __kayo_worker_text_codes fuel t i acc Option.none
def __kayo_fn_text_codes (t : String) (i : UInt64) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_text_codes_fuel defaultFuel t i acc
end
@[expose] def __kayo_fn_codes_of (s : String) : Outcome (List Int) :=
  ((KayoBody.lift (__kayo_fn_text_codes s (0 : UInt64) ([] : List Int))) : KayoBody Unit Unit Empty (List Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_decode_text (domain : String) (raw : String) : Outcome (Option HVal) :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_lit_codes raw)); (let codes := __k_lv_0; (if (domain == STRING) then (pure (Option.some (HVal.S codes))) else (do let __k_if_3 ← (if (domain == BYTES) then (do let __k_fl_1 ← (pure codes); let __k_fi_2 ← (pure true); __k_fl_1.foldlM (fun acc c => (if acc then (pure (decide (c <= (255 : Int)))) else pure false)) __k_fi_2) else pure false); if __k_if_3 then (pure (Option.some (HVal.Y codes))) else (pure Option.none))))) : KayoBody Unit Unit Empty (Option HVal)).run (fun _ => .timeout)
@[expose] def __kayo_fn_text_signature (key : String) : (Option ((List String) × String)) :=
  Id.run ((if (key == "STRING.concat") then (pure (Option.some ([STRING, STRING], STRING))) else (if (key == "STRING.countAllOccurrences") then (pure (Option.some ([STRING, STRING], TEXT_INT))) else (do let __k_if_1 ← (do let __k_sc_0 ← (if (key == "STRING.length") then pure true else (pure (key == "STRING.ord"))); if __k_sc_0 then pure true else (pure (key == "STRING.string2int"))); if __k_if_1 then (pure (Option.some ([STRING], TEXT_INT))) else (do let __k_if_2 ← (if (key == "STRING.chr") then pure true else (pure (key == "STRING.int2string"))); if __k_if_2 then (pure (Option.some ([TEXT_INT], STRING))) else (if (key == "STRING.category") then (pure (Option.some ([STRING], STRING))) else (if (key == "STRING.substr") then (pure (Option.some ([STRING, TEXT_INT, TEXT_INT], STRING))) else (do let __k_if_5 ← (do let __k_sc_4 ← (do let __k_sc_3 ← (if (key == "STRING.find") then pure true else (pure (key == "STRING.rfind"))); if __k_sc_3 then pure true else (pure (key == "STRING.findChar"))); if __k_sc_4 then pure true else (pure (key == "STRING.rfindChar"))); if __k_if_5 then (pure (Option.some ([STRING, STRING, TEXT_INT], TEXT_INT))) else (if (key == "STRING.replace") then (pure (Option.some ([STRING, STRING, STRING, TEXT_INT], STRING))) else (do let __k_if_6 ← (if (key == "STRING.replaceAll") then pure true else (pure (key == "STRING.replaceFirst"))); if __k_if_6 then (pure (Option.some ([STRING, STRING, STRING], STRING))) else (if (key == "STRING.base2string") then (pure (Option.some ([TEXT_INT, TEXT_INT], STRING))) else (if (key == "STRING.string2base") then (pure (Option.some ([STRING, TEXT_INT], TEXT_INT))) else (do let __k_if_11 ← (do let __k_sc_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (do let __k_sc_7 ← (if (key == "STRING.eq") then pure true else (pure (key == "STRING.ne"))); if __k_sc_7 then pure true else (pure (key == "STRING.lt"))); if __k_sc_8 then pure true else (pure (key == "STRING.le"))); if __k_sc_9 then pure true else (pure (key == "STRING.gt"))); if __k_sc_10 then pure true else (pure (key == "STRING.ge"))); if __k_if_11 then (pure (Option.some ([STRING, STRING], TEXT_BOOL))) else (pure Option.none))))))))))))) : Id (Option ((List String) × String)))
@[expose] def __kayo_fn_size (xs : (List Int)) : Int :=
  Id.run ((pure (Int.ofNat (UInt64.ofNat (xs).length).toNat)) : Id Int)
@[expose] def __kayo_fn_prefix_of (s : (List Int)) (n : Int) : (List Int) :=
  Id.run ((if (decide (n <= (0 : Int))) then (pure ([] : List Int)) else (pure (kayoListTake s (UInt64.ofInt n)))) : Id (List Int))
@[expose] def __kayo_fn_suffix_from (s : (List Int)) (n : Int) : (List Int) :=
  Id.run ((if (decide (n >= (__kayo_fn_size s))) then (pure ([] : List Int)) else (if (decide (n <= (0 : Int))) then (pure s) else (pure (kayoListDrop s (UInt64.ofInt n))))) : Id (List Int))
@[expose] def __kayo_fn_slice_codes (s : (List Int)) (b : Int) (e : Int) : (List Int) :=
  Id.run ((pure (__kayo_fn_prefix_of (__kayo_fn_suffix_from s b) ((e : Int) - b))) : Id (List Int))
@[expose] def __kayo_checked_slice_codes (s : (List Int)) (b : Int) (e : Int) : KayoRes (List Int) :=
  (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub e b)); pure (__kayo_fn_prefix_of (__kayo_fn_suffix_from s b) __k_arg_0))
def __kayo_fn_digit_code (d : Int) : Int :=
  (if (decide (d < (10 : Int))) then (((48 : Int) : Int) + d) else (((87 : Int) : Int) + d))
def __kayo_checked_digit_code (d : Int) : KayoRes Int :=
  (if (decide (d < (10 : Int))) then (KayoLift.kLift (KayoInt.kAdd (48 : Int) d)) else (KayoLift.kLift (KayoInt.kAdd (87 : Int) d)))
@[expose] section
inductive kayo_base_digitsIn where
  | call_base_digits (n : Int) (b : Int) (acc : (List Int))
inductive kayo_base_digitsOut where
  | ret_base_digits : (List Int) → kayo_base_digitsOut
abbrev __kayo_req_base_digits {ε : Type} (n : Int) (b : Int) (acc : (List Int)) : KayoBody kayo_base_digitsIn kayo_base_digitsOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_base_digits n b acc)) fun
    | .ret_base_digits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_base_digits (n : Int) (b : Int) (acc : (List Int)) : KayoBody kayo_base_digitsIn kayo_base_digitsOut Empty (List Int) :=
  (if (decide (n < b)) then (do let __k_a_1 ← (do let __k_el_0 ← (KayoLift.kLift (__kayo_checked_digit_code n)); pure [__k_el_0]); pure (__k_a_1 ++ acc)) else (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kDiv n b)); let __k_arg_6 ← (do let __k_a_5 ← (do let __k_el_4 ← (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kRem n b)); KayoLift.kLift (__kayo_checked_digit_code __k_arg_3)); pure [__k_el_4]); pure (__k_a_5 ++ acc)); (__kayo_req_base_digits __k_arg_2 b __k_arg_6)))
def kayo_base_digits_body : kayo_base_digitsIn → KayoBody kayo_base_digitsIn kayo_base_digitsOut Empty kayo_base_digitsOut
  | .call_base_digits n b acc => do let v ← __kayo_body_base_digits n b acc; pure (.ret_base_digits v)
def kayo_base_digits_step (r : kayo_base_digitsIn → Outcome kayo_base_digitsOut) (s : kayo_base_digitsIn) := (kayo_base_digits_body s).run r
theorem kayo_base_digits_fuel_mono : FuelMono (runFuel kayo_base_digits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_base_digits_body)
def __kayo_fn_base_digits_fuel (fuel : Nat) (n : Int) (b : Int) (acc : (List Int)) : Outcome (List Int) := do
  match ← runFuel kayo_base_digits_step fuel (.call_base_digits n b acc) with
  | .ret_base_digits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_base_digits := @__kayo_fn_base_digits_fuel
def __kayo_fn_base_digits (n : Int) (b : Int) (acc : (List Int)) : Outcome (List Int) := __kayo_fn_base_digits_fuel defaultFuel n b acc
end
def __kayo_fn_radix_in (b : Int) : Bool :=
  Id.run ((if (decide (b >= (2 : Int))) then (pure (decide (b <= (36 : Int)))) else pure false) : Id Bool)
def __kayo_fn_str_val (s : (List Int)) : Answer :=
  (Answer.Val (HVal.S s))
@[expose] def __kayo_fn_base2string_answer (i : Int) (b : Int) : Outcome Answer :=
  ((if (!(__kayo_fn_radix_in b)) then (pure Answer.NoValue) else (do let __k_lv_1 ← (do let __k_arg_0 ← (if (decide (i < (0 : Int))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) i)) else (pure i)); KayoBody.lift (__kayo_fn_base_digits __k_arg_0 b ([] : List Int))); (let mag := __k_lv_1; (do let __k_lv_2 ← (if (decide (i < (0 : Int))) then (pure ([(45 : Int)] ++ mag)) else (pure mag)); (let text := __k_lv_2; (do let __k_if_5 ← (do let __k_fl_3 ← (pure mag); let __k_fi_4 ← (pure false); __k_fl_3.foldlM (fun acc c => (if acc then pure true else (pure (decide (c >= (97 : Int)))))) __k_fi_4); if __k_if_5 then (pure (__kayo_fn_pick "base2string-letter-case" "lowercase" (__kayo_fn_str_val text))) else (pure (__kayo_fn_str_val text)))))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_chr_answer (v : Int) : Answer :=
  Id.run ((do let __k_if_0 ← (if (decide (v < (0 : Int))) then pure true else (pure (decide (v > MAX_CODE)))); if __k_if_0 then (pure Answer.NoValue) else (do let __k_if_1 ← (if (decide (v >= (55296 : Int))) then (pure (decide (v <= (57343 : Int)))) else pure false); if __k_if_1 then (pure (Answer.Choice "string-surrogate-code-points" [("scalar-values-only", Answer.NoValue), ("surrogates-are-characters", Answer.Past)])) else (pure (__kayo_fn_str_val [v])))) : Id Answer)
@[expose] section
inductive kayo_starts_with_codesIn where
  | call_starts_with_codes (s : (List Int)) (t : (List Int))
inductive kayo_starts_with_codesOut where
  | ret_starts_with_codes : Bool → kayo_starts_with_codesOut
abbrev __kayo_req_starts_with_codes {ε : Type} (s : (List Int)) (t : (List Int)) : KayoBody kayo_starts_with_codesIn kayo_starts_with_codesOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_starts_with_codes s t)) fun
    | .ret_starts_with_codes v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_starts_with_codes (s : (List Int)) (t : (List Int)) : KayoBody kayo_starts_with_codesIn kayo_starts_with_codesOut Empty Bool :=
  (let __k_scrut_0 := (s, t); (match __k_scrut_0 with | (_, []) => (pure true) | ([], _) => (pure false) | ((x :: xs), (y :: ys)) => (if (x == y) then ((__kayo_req_starts_with_codes xs ys)) else pure false)))
def kayo_starts_with_codes_body : kayo_starts_with_codesIn → KayoBody kayo_starts_with_codesIn kayo_starts_with_codesOut Empty kayo_starts_with_codesOut
  | .call_starts_with_codes s t => do let v ← __kayo_body_starts_with_codes s t; pure (.ret_starts_with_codes v)
def kayo_starts_with_codes_step (r : kayo_starts_with_codesIn → Outcome kayo_starts_with_codesOut) (s : kayo_starts_with_codesIn) := (kayo_starts_with_codes_body s).run r
theorem kayo_starts_with_codes_fuel_mono : FuelMono (runFuel kayo_starts_with_codes_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_starts_with_codes_body)
def __kayo_fn_starts_with_codes_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) : Outcome Bool := do
  match ← runFuel kayo_starts_with_codes_step fuel (.call_starts_with_codes s t) with
  | .ret_starts_with_codes v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_starts_with_codes := @__kayo_fn_starts_with_codes_fuel
def __kayo_fn_starts_with_codes (s : (List Int)) (t : (List Int)) : Outcome Bool := __kayo_fn_starts_with_codes_fuel defaultFuel s t
end
@[expose] section
inductive kayo_find_fromIn where
  | call_find_from (s : (List Int)) (t : (List Int)) (i : Int)
inductive kayo_find_fromOut where
  | ret_find_from : Int → kayo_find_fromOut
abbrev __kayo_req_find_from {ε : Type} (s : (List Int)) (t : (List Int)) (i : Int) : KayoBody kayo_find_fromIn kayo_find_fromOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_find_from s t i)) fun
    | .ret_find_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_find_from (s : (List Int)) (t : (List Int)) (i : Int) : KayoBody kayo_find_fromIn kayo_find_fromOut Empty Int :=
  (if (decide (i > (__kayo_fn_size s))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_starts_with_codes (__kayo_fn_suffix_from s i) t)); if __k_if_0 then (pure i) else (if (decide (i >= (__kayo_fn_size s))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_find_from s t __k_arg_1)))))
def kayo_find_from_body : kayo_find_fromIn → KayoBody kayo_find_fromIn kayo_find_fromOut Empty kayo_find_fromOut
  | .call_find_from s t i => do let v ← __kayo_body_find_from s t i; pure (.ret_find_from v)
def kayo_find_from_step (r : kayo_find_fromIn → Outcome kayo_find_fromOut) (s : kayo_find_fromIn) := (kayo_find_from_body s).run r
theorem kayo_find_from_fuel_mono : FuelMono (runFuel kayo_find_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_find_from_body)
def __kayo_fn_find_from_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Int := do
  match ← runFuel kayo_find_from_step fuel (.call_find_from s t i) with
  | .ret_find_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_find_from := @__kayo_fn_find_from_fuel
def __kayo_fn_find_from (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Int := __kayo_fn_find_from_fuel defaultFuel s t i
end
@[expose] def __kayo_fn_first_at (s : (List Int)) (t : (List Int)) : Outcome Int :=
  ((if ((__kayo_fn_size s) == (0 : Int)) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (KayoBody.lift (__kayo_fn_find_from s t (0 : Int)))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] section
inductive kayo_count_nIn where
  | call_count_n (s : (List Int)) (t : (List Int)) (c : Int)
inductive kayo_count_nOut where
  | ret_count_n : Int → kayo_count_nOut
abbrev __kayo_req_count_n {ε : Type} (s : (List Int)) (t : (List Int)) (c : Int) : KayoBody kayo_count_nIn kayo_count_nOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_count_n s t c)) fun
    | .ret_count_n v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_count_n (s : (List Int)) (t : (List Int)) (c : Int) : KayoBody kayo_count_nIn kayo_count_nOut Empty Int :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_first_at s t)); (let «at» := __k_lv_0; (if (decide («at» < (0 : Int))) then (pure c) else (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd «at» (__kayo_fn_size t))); pure (__kayo_fn_suffix_from s __k_arg_1)); let __k_arg_3 ← (KayoLift.kLift (KayoInt.kAdd c (1 : Int))); (__kayo_req_count_n __k_arg_2 t __k_arg_3)))))
def kayo_count_n_body : kayo_count_nIn → KayoBody kayo_count_nIn kayo_count_nOut Empty kayo_count_nOut
  | .call_count_n s t c => do let v ← __kayo_body_count_n s t c; pure (.ret_count_n v)
def kayo_count_n_step (r : kayo_count_nIn → Outcome kayo_count_nOut) (s : kayo_count_nIn) := (kayo_count_n_body s).run r
theorem kayo_count_n_fuel_mono : FuelMono (runFuel kayo_count_n_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_count_n_body)
def __kayo_fn_count_n_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (c : Int) : Outcome Int := do
  match ← runFuel kayo_count_n_step fuel (.call_count_n s t c) with
  | .ret_count_n v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_count_n := @__kayo_fn_count_n_fuel
def __kayo_fn_count_n (s : (List Int)) (t : (List Int)) (c : Int) : Outcome Int := __kayo_fn_count_n_fuel defaultFuel s t c
end
@[expose] section
inductive kayo_overlap_fromIn where
  | call_overlap_from (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int)
inductive kayo_overlap_fromOut where
  | ret_overlap_from : Bool → kayo_overlap_fromOut
abbrev __kayo_req_overlap_from {ε : Type} (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) : KayoBody kayo_overlap_fromIn kayo_overlap_fromOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_overlap_from s t prev i)) fun
    | .ret_overlap_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_overlap_from (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) : KayoBody kayo_overlap_fromIn kayo_overlap_fromOut Empty Bool :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_find_from s t i)); (let «at» := __k_lv_0; (do let __k_if_1 ← (if (decide («at» < (0 : Int))) then pure true else (pure (decide («at» >= (__kayo_fn_size s))))); if __k_if_1 then (pure false) else (do let __k_if_3 ← (if (decide (prev >= (0 : Int))) then (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kSub «at» prev)); pure (decide (__k_cmp_2 < (__kayo_fn_size t)))) else pure false); if __k_if_3 then (pure true) else (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd «at» (1 : Int))); (__kayo_req_overlap_from s t «at» __k_arg_4))))))
def kayo_overlap_from_body : kayo_overlap_fromIn → KayoBody kayo_overlap_fromIn kayo_overlap_fromOut Empty kayo_overlap_fromOut
  | .call_overlap_from s t prev i => do let v ← __kayo_body_overlap_from s t prev i; pure (.ret_overlap_from v)
def kayo_overlap_from_step (r : kayo_overlap_fromIn → Outcome kayo_overlap_fromOut) (s : kayo_overlap_fromIn) := (kayo_overlap_from_body s).run r
theorem kayo_overlap_from_fuel_mono : FuelMono (runFuel kayo_overlap_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_overlap_from_body)
def __kayo_fn_overlap_from_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) : Outcome Bool := do
  match ← runFuel kayo_overlap_from_step fuel (.call_overlap_from s t prev i) with
  | .ret_overlap_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_overlap_from := @__kayo_fn_overlap_from_fuel
def __kayo_fn_overlap_from (s : (List Int)) (t : (List Int)) (prev : Int) (i : Int) : Outcome Bool := __kayo_fn_overlap_from_fuel defaultFuel s t prev i
end
@[expose] def __kayo_fn_overlap_in (s : (List Int)) (t : (List Int)) : Outcome Bool :=
  ((do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); KayoBody.lift (__kayo_fn_overlap_from s t __k_arg_0 (0 : Int))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
def __kayo_fn_count_answer (s : (List Int)) (t : (List Int)) : Outcome Answer :=
  ((if ((__kayo_fn_size t) == (0 : Int)) then (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd (__kayo_fn_size s) (1 : Int))); pure (__kayo_fn_ival __k_arg_0)); pure (__kayo_fn_pick "count-empty-needle" "description" __k_arg_1)) else (do let __k_if_2 ← (KayoBody.lift (__kayo_fn_overlap_in s t)); if __k_if_2 then (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_count_n s t (0 : Int))); pure (__kayo_fn_ival __k_arg_3)); pure (__kayo_fn_pick "string-count-overlapping-occurrences" "left-to-right" __k_arg_4)) else (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_count_n s t (0 : Int))); pure (__kayo_fn_ival __k_arg_5)))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_find_answer (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Answer :=
  ((let n := (__kayo_fn_size s); (do let __k_lv_1 ← (if (decide (i < (0 : Int))) then (pure (0 : Int)) else (pure i)); (let j := __k_lv_1; (if (decide (j > n)) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_2)) else (do let __k_if_3 ← (if (j == n) then (pure ((__kayo_fn_size t) == (0 : Int))) else pure false); if __k_if_3 then (pure (__kayo_fn_pick "search-at-length" "occurs-at-length" (__kayo_fn_ival n))) else (if (j == n) then (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_4)) else (if ((__kayo_fn_size t) == (0 : Int)) then (pure (__kayo_fn_ival j)) else (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_find_from s t j)); pure (__kayo_fn_ival __k_arg_5))))))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] section
inductive kayo_any_char_fromIn where
  | call_any_char_from (s : (List Int)) (t : (List Int)) (i : Int)
inductive kayo_any_char_fromOut where
  | ret_any_char_from : Int → kayo_any_char_fromOut
abbrev __kayo_req_any_char_from {ε : Type} (s : (List Int)) (t : (List Int)) (i : Int) : KayoBody kayo_any_char_fromIn kayo_any_char_fromOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_any_char_from s t i)) fun
    | .ret_any_char_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_any_char_from (s : (List Int)) (t : (List Int)) (i : Int) : KayoBody kayo_any_char_fromIn kayo_any_char_fromOut Empty Int :=
  (if (decide (i >= (__kayo_fn_size s))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (do let __k_if_4 ← (do let __k_fl_0 ← (pure t); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (do let __k_cmp_3 ← (do let __k_d_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (kayoListGetOr s (UInt64.ofInt i) __k_d_2)); pure (__k_cmp_3 == c)))) __k_fi_1); if __k_if_4 then (pure i) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kAdd i (1 : Int))); (__kayo_req_any_char_from s t __k_arg_5))))
def kayo_any_char_from_body : kayo_any_char_fromIn → KayoBody kayo_any_char_fromIn kayo_any_char_fromOut Empty kayo_any_char_fromOut
  | .call_any_char_from s t i => do let v ← __kayo_body_any_char_from s t i; pure (.ret_any_char_from v)
def kayo_any_char_from_step (r : kayo_any_char_fromIn → Outcome kayo_any_char_fromOut) (s : kayo_any_char_fromIn) := (kayo_any_char_from_body s).run r
theorem kayo_any_char_from_fuel_mono : FuelMono (runFuel kayo_any_char_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_any_char_from_body)
def __kayo_fn_any_char_from_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Int := do
  match ← runFuel kayo_any_char_from_step fuel (.call_any_char_from s t i) with
  | .ret_any_char_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_any_char_from := @__kayo_fn_any_char_from_fuel
def __kayo_fn_any_char_from (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Int := __kayo_fn_any_char_from_fuel defaultFuel s t i
end
def __kayo_fn_find_char_answer (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Answer :=
  ((do let __k_lv_0 ← (if (decide (i < (0 : Int))) then (pure (0 : Int)) else (pure i)); (let j := __k_lv_0; (do let __k_if_1 ← (if ((__kayo_fn_size t) == (0 : Int)) then pure true else (pure (decide (j >= (__kayo_fn_size s))))); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_2)) else (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_any_char_from s t j)); pure (__kayo_fn_ival __k_arg_3))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int2string_codes (n : Int) : Outcome (List Int) :=
  ((KayoBody.lift (__kayo_fn_codes_of (toString (n : Int)))) : KayoBody Unit Unit Empty (List Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_ord_answer (s : (List Int)) : Answer :=
  (match s with | [c] => (__kayo_fn_ival c) | _ => (Answer.NoValue ))
@[expose] section
inductive kayo_before_eachIn where
  | call_before_each (s : (List Int)) (r : (List Int)) (k : Int)
inductive kayo_before_eachOut where
  | ret_before_each : (List Int) → kayo_before_eachOut
abbrev __kayo_req_before_each {ε : Type} (s : (List Int)) (r : (List Int)) (k : Int) : KayoBody kayo_before_eachIn kayo_before_eachOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_before_each s r k)) fun
    | .ret_before_each v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_before_each (s : (List Int)) (r : (List Int)) (k : Int) : KayoBody kayo_before_eachIn kayo_before_eachOut Empty (List Int) :=
  (if (decide (k <= (0 : Int))) then (pure s) else (match s with | [] => (pure r) | (c :: rest) => (do let __k_b_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kSub k (1 : Int))); (__kayo_req_before_each rest r __k_arg_0)); pure ((r ++ [c]) ++ __k_b_1))))
def kayo_before_each_body : kayo_before_eachIn → KayoBody kayo_before_eachIn kayo_before_eachOut Empty kayo_before_eachOut
  | .call_before_each s r k => do let v ← __kayo_body_before_each s r k; pure (.ret_before_each v)
def kayo_before_each_step (r : kayo_before_eachIn → Outcome kayo_before_eachOut) (s : kayo_before_eachIn) := (kayo_before_each_body s).run r
theorem kayo_before_each_fuel_mono : FuelMono (runFuel kayo_before_each_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_before_each_body)
def __kayo_fn_before_each_fuel (fuel : Nat) (s : (List Int)) (r : (List Int)) (k : Int) : Outcome (List Int) := do
  match ← runFuel kayo_before_each_step fuel (.call_before_each s r k) with
  | .ret_before_each v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_before_each := @__kayo_fn_before_each_fuel
def __kayo_fn_before_each (s : (List Int)) (r : (List Int)) (k : Int) : Outcome (List Int) := __kayo_fn_before_each_fuel defaultFuel s r k
end
def __kayo_fn_replace_empty (s : (List Int)) (r : (List Int)) (k : Int) : Outcome Answer :=
  ((if (decide (k <= (0 : Int))) then (pure (__kayo_fn_str_val s)) else (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_before_each s r k)); pure (__kayo_fn_str_val __k_arg_0)); pure (__kayo_fn_pick "replace-empty-needle" "description" __k_arg_1))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] section
inductive kayo_replace_nIn where
  | call_replace_n (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int)
inductive kayo_replace_nOut where
  | ret_replace_n : (List Int) → kayo_replace_nOut
abbrev __kayo_req_replace_n {ε : Type} (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) : KayoBody kayo_replace_nIn kayo_replace_nOut ε (List Int) :=
  KayoBody.bind (KayoBody.request (.call_replace_n s t r n)) fun
    | .ret_replace_n v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_replace_n (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) : KayoBody kayo_replace_nIn kayo_replace_nOut Empty (List Int) :=
  (do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_first_at s t)); (let «at» := __k_lv_0; (do let __k_if_1 ← (if (decide (n <= (0 : Int))) then pure true else (pure (decide («at» < (0 : Int))))); if __k_if_1 then (pure s) else (do let __k_b_5 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd «at» (__kayo_fn_size t))); pure (__kayo_fn_suffix_from s __k_arg_2)); let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); (__kayo_req_replace_n __k_arg_3 t r __k_arg_4)); pure (((__kayo_fn_prefix_of s «at») ++ r) ++ __k_b_5)))))
def kayo_replace_n_body : kayo_replace_nIn → KayoBody kayo_replace_nIn kayo_replace_nOut Empty kayo_replace_nOut
  | .call_replace_n s t r n => do let v ← __kayo_body_replace_n s t r n; pure (.ret_replace_n v)
def kayo_replace_n_step (r : kayo_replace_nIn → Outcome kayo_replace_nOut) (s : kayo_replace_nIn) := (kayo_replace_n_body s).run r
theorem kayo_replace_n_fuel_mono : FuelMono (runFuel kayo_replace_n_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_replace_n_body)
def __kayo_fn_replace_n_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) : Outcome (List Int) := do
  match ← runFuel kayo_replace_n_step fuel (.call_replace_n s t r n) with
  | .ret_replace_n v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_replace_n := @__kayo_fn_replace_n_fuel
def __kayo_fn_replace_n (s : (List Int)) (t : (List Int)) (r : (List Int)) (n : Int) : Outcome (List Int) := __kayo_fn_replace_n_fuel defaultFuel s t r n
end
def __kayo_fn_replace_all_answer (s : (List Int)) (t : (List Int)) (r : (List Int)) : Outcome Answer :=
  ((if (decide ((__kayo_fn_size t) > (0 : Int))) then (do let __k_arg_1 ← (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_count_n s t (0 : Int))); KayoBody.lift (__kayo_fn_replace_n s t r __k_arg_0)); pure (__kayo_fn_str_val __k_arg_1)) else (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd (__kayo_fn_size s) (1 : Int))); KayoBody.lift (__kayo_fn_replace_empty s r __k_arg_2)); pure (__kayo_fn_pick "count-empty-needle" "description" __k_arg_3))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_replace_answer (s : (List Int)) (t : (List Int)) (r : (List Int)) (k : Int) : Outcome Answer :=
  ((if (decide (k < (0 : Int))) then (pure (__kayo_fn_pick "replace-negative-count" "no-value" Answer.NoValue)) else (do let __k_if_0 ← (if (decide (k > (0 : Int))) then (pure ((__kayo_fn_size t) == (0 : Int))) else pure false); if __k_if_0 then (KayoBody.lift (__kayo_fn_replace_empty s r k)) else (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_replace_n s t r k)); pure (__kayo_fn_str_val __k_arg_1)))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_replace_first_answer (s : (List Int)) (t : (List Int)) (r : (List Int)) : Outcome Answer :=
  ((do let __k_if_0 ← (if ((__kayo_fn_size t) == (0 : Int)) then (pure (decide ((__kayo_fn_size s) > (0 : Int)))) else pure false); if __k_if_0 then (pure (__kayo_fn_str_val (r ++ s))) else (if ((__kayo_fn_size t) == (0 : Int)) then (pure (__kayo_fn_pick "search-at-length" "occurs-at-length" (__kayo_fn_str_val r))) else (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_replace_n s t r (1 : Int))); pure (__kayo_fn_str_val __k_arg_1)))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_direction (whole : Int) (bounded : Int) (i : Int) : KayoRes Answer :=
  (do let __k_lv_0 ← (if (decide (whole >= i)) then (pure whole) else (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int)))); (let after := __k_lv_0; (if (after == bounded) then (pure (__kayo_fn_ival bounded)) else (pure (Answer.Choice "rfind-direction" [("at-or-before", (__kayo_fn_ival bounded)), ("at-or-after", (__kayo_fn_ival after))])))))
@[expose] section
inductive kayo_last_up_toIn where
  | call_last_up_to (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int)
inductive kayo_last_up_toOut where
  | ret_last_up_to : Int → kayo_last_up_toOut
abbrev __kayo_req_last_up_to {ε : Type} (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) : KayoBody kayo_last_up_toIn kayo_last_up_toOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_last_up_to s t j p b)) fun
    | .ret_last_up_to v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_last_up_to (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) : KayoBody kayo_last_up_toIn kayo_last_up_toOut Empty Int :=
  (do let __k_if_0 ← (if (decide (j >= (__kayo_fn_size s))) then pure true else (pure (decide (j > b)))); if __k_if_0 then (pure p) else (do let __k_lv_1 ← (KayoBody.lift (__kayo_fn_find_from s t j)); (let f := __k_lv_1; (do let __k_if_3 ← (do let __k_sc_2 ← (if (decide (f < (0 : Int))) then pure true else (pure (decide (f > b)))); if __k_sc_2 then pure true else (pure (decide (f >= (__kayo_fn_size s))))); if __k_if_3 then (pure p) else (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kAdd f (1 : Int))); (__kayo_req_last_up_to s t __k_arg_4 f b))))))
def kayo_last_up_to_body : kayo_last_up_toIn → KayoBody kayo_last_up_toIn kayo_last_up_toOut Empty kayo_last_up_toOut
  | .call_last_up_to s t j p b => do let v ← __kayo_body_last_up_to s t j p b; pure (.ret_last_up_to v)
def kayo_last_up_to_step (r : kayo_last_up_toIn → Outcome kayo_last_up_toOut) (s : kayo_last_up_toIn) := (kayo_last_up_to_body s).run r
theorem kayo_last_up_to_fuel_mono : FuelMono (runFuel kayo_last_up_to_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_last_up_to_body)
def __kayo_fn_last_up_to_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) : Outcome Int := do
  match ← runFuel kayo_last_up_to_step fuel (.call_last_up_to s t j p b) with
  | .ret_last_up_to v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_last_up_to := @__kayo_fn_last_up_to_fuel
def __kayo_fn_last_up_to (s : (List Int)) (t : (List Int)) (j : Int) (p : Int) (b : Int) : Outcome Int := __kayo_fn_last_up_to_fuel defaultFuel s t j p b
end
def __kayo_fn_rfind_answer (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Answer :=
  ((let n := (__kayo_fn_size s); (if (decide (i < (0 : Int))) then (do let __k_arg_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_1)); pure (__kayo_fn_pick "rfind-below-zero" "bound-at-or-before" __k_arg_2)) else (do let __k_if_3 ← (if ((__kayo_fn_size t) == (0 : Int)) then (pure (decide (i >= n))) else pure false); if __k_if_3 then (do let __k_ca_6 ← (do let __k_el_5 ← (do let __k_t2_4 ← (KayoLift.kLift (__kayo_fn_direction n n i)); pure ("occurs-at-length", __k_t2_4)); pure [__k_el_5]); pure (Answer.Choice "search-at-length" __k_ca_6)) else (if ((__kayo_fn_size t) == (0 : Int)) then (KayoLift.kLift (__kayo_fn_direction n i i)) else (do let __k_arg_8 ← (do let __k_arg_7 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); KayoBody.lift (__kayo_fn_last_up_to s t (0 : Int) __k_arg_7 n)); let __k_arg_10 ← (do let __k_arg_9 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); KayoBody.lift (__kayo_fn_last_up_to s t (0 : Int) __k_arg_9 (__kayo_fn_int_min i n))); KayoLift.kLift (__kayo_fn_direction __k_arg_8 __k_arg_10 i)))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] section
inductive kayo_char_last_up_toIn where
  | call_char_last_up_to (s : (List Int)) (t : (List Int)) (p : Int)
inductive kayo_char_last_up_toOut where
  | ret_char_last_up_to : Int → kayo_char_last_up_toOut
abbrev __kayo_req_char_last_up_to {ε : Type} (s : (List Int)) (t : (List Int)) (p : Int) : KayoBody kayo_char_last_up_toIn kayo_char_last_up_toOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_char_last_up_to s t p)) fun
    | .ret_char_last_up_to v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_char_last_up_to (s : (List Int)) (t : (List Int)) (p : Int) : KayoBody kayo_char_last_up_toIn kayo_char_last_up_toOut Empty Int :=
  (if (decide (p < (0 : Int))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (do let __k_if_4 ← (do let __k_fl_0 ← (pure t); let __k_fi_1 ← (pure false); __k_fl_0.foldlM (fun acc c => (if acc then pure true else (do let __k_cmp_3 ← (do let __k_d_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (kayoListGetOr s (UInt64.ofInt p) __k_d_2)); pure (__k_cmp_3 == c)))) __k_fi_1); if __k_if_4 then (pure p) else (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub p (1 : Int))); (__kayo_req_char_last_up_to s t __k_arg_5))))
def kayo_char_last_up_to_body : kayo_char_last_up_toIn → KayoBody kayo_char_last_up_toIn kayo_char_last_up_toOut Empty kayo_char_last_up_toOut
  | .call_char_last_up_to s t p => do let v ← __kayo_body_char_last_up_to s t p; pure (.ret_char_last_up_to v)
def kayo_char_last_up_to_step (r : kayo_char_last_up_toIn → Outcome kayo_char_last_up_toOut) (s : kayo_char_last_up_toIn) := (kayo_char_last_up_to_body s).run r
theorem kayo_char_last_up_to_fuel_mono : FuelMono (runFuel kayo_char_last_up_to_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_char_last_up_to_body)
def __kayo_fn_char_last_up_to_fuel (fuel : Nat) (s : (List Int)) (t : (List Int)) (p : Int) : Outcome Int := do
  match ← runFuel kayo_char_last_up_to_step fuel (.call_char_last_up_to s t p) with
  | .ret_char_last_up_to v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_char_last_up_to := @__kayo_fn_char_last_up_to_fuel
def __kayo_fn_char_last_up_to (s : (List Int)) (t : (List Int)) (p : Int) : Outcome Int := __kayo_fn_char_last_up_to_fuel defaultFuel s t p
end
def __kayo_fn_rfind_char_answer (s : (List Int)) (t : (List Int)) (i : Int) : Outcome Answer :=
  ((let n := (__kayo_fn_size s); (if ((__kayo_fn_size t) == (0 : Int)) then (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_1)) else (if (decide (i < (0 : Int))) then (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__kayo_fn_ival __k_arg_2)); pure (__kayo_fn_pick "rfind-below-zero" "bound-at-or-before" __k_arg_3)) else (do let __k_arg_5 ← (do let __k_arg_4 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); KayoBody.lift (__kayo_fn_char_last_up_to s t __k_arg_4)); let __k_arg_8 ← (do let __k_arg_7 ← (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kSub n (1 : Int))); pure (__kayo_fn_int_min i __k_arg_6)); KayoBody.lift (__kayo_fn_char_last_up_to s t __k_arg_7)); KayoLift.kLift (__kayo_fn_direction __k_arg_5 __k_arg_8 i))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
def __kayo_fn_digit_of (c : Int) : Int :=
  Id.run ((do let __k_if_0 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); if __k_if_0 then (pure ((c : Int) - (48 : Int))) else (do let __k_if_1 ← (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false); if __k_if_1 then (pure ((c : Int) - (87 : Int))) else (do let __k_if_2 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_if_2 then (pure ((c : Int) - (55 : Int))) else (pure (((0 : Int) : Int) - (1 : Int)))))) : Id Int)
def __kayo_checked_digit_of (c : Int) : KayoRes Int :=
  (do let __k_if_0 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); if __k_if_0 then (KayoLift.kLift (KayoInt.kSub c (48 : Int))) else (do let __k_if_1 ← (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false); if __k_if_1 then (KayoLift.kLift (KayoInt.kSub c (87 : Int))) else (do let __k_if_2 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_if_2 then (KayoLift.kLift (KayoInt.kSub c (55 : Int))) else (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))))))
def __kayo_fn_digits_value_in (ds : (List Int)) (b : Int) : (Option Int) :=
  Id.run ((do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure (Option.some (0 : Int))); __k_fl_0.foldlM (fun acc c => (match acc with | Option.none => (pure Option.none) | (Option.some v) => (let d := (__kayo_fn_digit_of c); (do let __k_if_3 ← (if (decide (d >= (0 : Int))) then (pure (decide (d < b))) else pure false); if __k_if_3 then (pure (Option.some ((((v : Int) * b) : Int) + d))) else (pure Option.none))))) __k_fi_1) : Id (Option Int))
def __kayo_checked_digits_value_in (ds : (List Int)) (b : Int) : KayoRes (Option Int) :=
  (do let __k_fl_0 ← (pure ds); let __k_fi_1 ← (pure (Option.some (0 : Int))); __k_fl_0.foldlM (fun acc c => (match acc with | Option.none => (pure Option.none) | (Option.some v) => (do let __k_lv_2 ← (KayoLift.kLift (__kayo_checked_digit_of c)); (let d := __k_lv_2; (do let __k_if_3 ← (if (decide (d >= (0 : Int))) then (pure (decide (d < b))) else pure false); if __k_if_3 then (do let __k_arg_5 ← (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kMul v b)); KayoLift.kLift (KayoInt.kAdd __k_a_4 d)); pure (Option.some __k_arg_5)) else (pure Option.none)))))) __k_fi_1)
@[expose] def __kayo_fn_string2base_answer (s : (List Int)) (b : Int) : KayoRes Answer :=
  (if (!(__kayo_fn_radix_in b)) then (pure Answer.NoValue) else (do let __k_lv_1 ← (match s with | (c :: rest) => (if (c == (45 : Int)) then (do let __k_t1_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__k_t1_0, rest)) else (if (c == (43 : Int)) then (pure ((1 : Int), rest)) else (pure ((1 : Int), s)))) | [] => (pure ((1 : Int), s))); (let __k_p1_4 := (__k_lv_1).1; let __k_p2_5 := (__k_lv_1).2; (let sign := __k_p1_4; (let ds := __k_p2_5; (if ((__kayo_fn_size ds) == (0 : Int)) then (pure Answer.NoValue) else (do let __k_scrut_2 ← (KayoLift.kLift (__kayo_checked_digits_value_in ds b)); (match __k_scrut_2 with | (Option.some v) => (do let __k_arg_3 ← (KayoLift.kLift (KayoInt.kMul sign v)); pure (__kayo_fn_ival __k_arg_3)) | Option.none => (pure Answer.NoValue)))))))))
def __kayo_fn_ascii_text (s : (List Int)) : String :=
  Id.run ((do let __k_fl_0 ← (pure s); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc c => (do let __k_b_3 ← (do let __k_if_2 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); if __k_if_2 then (pure (toString (((c : Int) - (48 : Int)) : Int))) else (if (c == (43 : Int)) then (pure "+") else (if (c == (45 : Int)) then (pure "-") else (pure "?")))); pure (KayoConcat.kConcat acc __k_b_3))) __k_fi_1) : Id String)
def __kayo_checked_ascii_text (s : (List Int)) : KayoRes String :=
  (do let __k_fl_0 ← (pure s); let __k_fi_1 ← (pure ""); __k_fl_0.foldlM (fun acc c => (do let __k_b_4 ← (do let __k_if_2 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); if __k_if_2 then (do let __k_iv_3 ← (KayoLift.kLift (KayoInt.kSub c (48 : Int))); pure (toString (__k_iv_3 : Int))) else (if (c == (43 : Int)) then (pure "+") else (if (c == (45 : Int)) then (pure "-") else (pure "?")))); pure (KayoConcat.kConcat acc __k_b_4))) __k_fi_1)
@[expose] def __kayo_fn_string2int_answer (s : (List Int)) : Outcome Answer :=
  ((do let __k_scrut_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_ascii_text s)); KayoBody.lift (__kayo_fn_int_literal __k_arg_0)); (match __k_scrut_1 with | (Option.some n) => (pure (__kayo_fn_ival n)) | Option.none => (pure Answer.NoValue))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_substr_answer (s : (List Int)) (b : Int) (e : Int) : Answer :=
  Id.run ((let n := (__kayo_fn_size s); (do let __k_lv_1 ← (if (decide (n > (0 : Int))) then (if (b == (0 : Int)) then pure true else (pure (b == n))) else pure false); (let edge := __k_lv_1; (if (decide (b > e)) then (pure (__kayo_fn_pick "substr-start-after-end" "empty-string" (__kayo_fn_str_val ([] : List Int)))) else (do let __k_if_2 ← (if (b == e) then (pure (!edge)) else pure false); if __k_if_2 then (pure (__kayo_fn_pick "substr-empty-range-inside" "empty-range" (__kayo_fn_str_val ([] : List Int)))) else (if (b == e) then (pure (__kayo_fn_str_val ([] : List Int))) else (if (decide (b < (0 : Int))) then (pure (__kayo_fn_pick "substr-negative-start" "characters-in-range" (__kayo_fn_str_val (__kayo_fn_prefix_of s (__kayo_fn_int_min e n))))) else (if (decide (e > n)) then (pure (__kayo_fn_pick "substr-end-past-length" "characters-in-range" (__kayo_fn_str_val (__kayo_fn_suffix_from s b)))) else (pure (__kayo_fn_str_val (__kayo_fn_slice_codes s b e))))))))))) : Id Answer)
@[expose] def __kayo_checked_substr_answer (s : (List Int)) (b : Int) (e : Int) : KayoRes Answer :=
  (let n := (__kayo_fn_size s); (do let __k_lv_1 ← (if (decide (n > (0 : Int))) then (if (b == (0 : Int)) then pure true else (pure (b == n))) else pure false); (let edge := __k_lv_1; (if (decide (b > e)) then (pure (__kayo_fn_pick "substr-start-after-end" "empty-string" (__kayo_fn_str_val ([] : List Int)))) else (do let __k_if_2 ← (if (b == e) then (pure (!edge)) else pure false); if __k_if_2 then (pure (__kayo_fn_pick "substr-empty-range-inside" "empty-range" (__kayo_fn_str_val ([] : List Int)))) else (if (b == e) then (pure (__kayo_fn_str_val ([] : List Int))) else (if (decide (b < (0 : Int))) then (pure (__kayo_fn_pick "substr-negative-start" "characters-in-range" (__kayo_fn_str_val (__kayo_fn_prefix_of s (__kayo_fn_int_min e n))))) else (if (decide (e > n)) then (pure (__kayo_fn_pick "substr-end-past-length" "characters-in-range" (__kayo_fn_str_val (__kayo_fn_suffix_from s b)))) else (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_slice_codes s b e)); pure (__kayo_fn_str_val __k_arg_3))))))))))
@[expose] section
inductive kayo_codes_ltIn where
  | call_codes_lt (a : (List Int)) (b : (List Int))
inductive kayo_codes_ltOut where
  | ret_codes_lt : Bool → kayo_codes_ltOut
abbrev __kayo_req_codes_lt {ε : Type} (a : (List Int)) (b : (List Int)) : KayoBody kayo_codes_ltIn kayo_codes_ltOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_codes_lt a b)) fun
    | .ret_codes_lt v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_codes_lt (a : (List Int)) (b : (List Int)) : KayoBody kayo_codes_ltIn kayo_codes_ltOut Empty Bool :=
  (let __k_scrut_0 := (a, b); (match __k_scrut_0 with | (_, []) => (pure false) | ([], _) => (pure true) | ((x :: xs), (y :: ys)) => (if (x == y) then ((__kayo_req_codes_lt xs ys)) else (pure (decide (x < y))))))
def kayo_codes_lt_body : kayo_codes_ltIn → KayoBody kayo_codes_ltIn kayo_codes_ltOut Empty kayo_codes_ltOut
  | .call_codes_lt a b => do let v ← __kayo_body_codes_lt a b; pure (.ret_codes_lt v)
def kayo_codes_lt_step (r : kayo_codes_ltIn → Outcome kayo_codes_ltOut) (s : kayo_codes_ltIn) := (kayo_codes_lt_body s).run r
theorem kayo_codes_lt_fuel_mono : FuelMono (runFuel kayo_codes_lt_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_codes_lt_body)
def __kayo_fn_codes_lt_fuel (fuel : Nat) (a : (List Int)) (b : (List Int)) : Outcome Bool := do
  match ← runFuel kayo_codes_lt_step fuel (.call_codes_lt a b) with
  | .ret_codes_lt v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_codes_lt := @__kayo_fn_codes_lt_fuel
def __kayo_fn_codes_lt (a : (List Int)) (b : (List Int)) : Outcome Bool := __kayo_fn_codes_lt_fuel defaultFuel a b
end
def __kayo_fn_text_compare (key : String) (a : (List Int)) (b : (List Int)) : Outcome (Option Bool) :=
  ((if (key == "STRING.eq") then (pure (Option.some (a == b))) else (if (key == "STRING.ne") then (pure (Option.some (a != b))) else (if (key == "STRING.lt") then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_codes_lt a b)); pure (Option.some __k_arg_0)) else (if (key == "STRING.le") then (do let __k_arg_2 ← (do let __k_nb_1 ← (KayoBody.lift (__kayo_fn_codes_lt b a)); pure (!__k_nb_1)); pure (Option.some __k_arg_2)) else (if (key == "STRING.gt") then (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_codes_lt b a)); pure (Option.some __k_arg_3)) else (if (key == "STRING.ge") then (do let __k_arg_5 ← (do let __k_nb_4 ← (KayoBody.lift (__kayo_fn_codes_lt a b)); pure (!__k_nb_4)); pure (Option.some __k_arg_5)) else (pure Option.none))))))) : KayoBody Unit Unit Empty (Option Bool)).run (fun _ => .timeout)
@[expose] def __kayo_fn_text_family (key : String) (args : (List HVal)) : Outcome (Option Answer) :=
  ((match args with | ((HVal.S a) :: [(HVal.S b)]) => (if (key == "STRING.concat") then (pure (Option.some (__kayo_fn_str_val (a ++ b)))) else (if (key == "STRING.countAllOccurrences") then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_count_answer a b)); pure (Option.some __k_arg_0)) else (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_text_compare key a b)); (match __k_scrut_1 with | (Option.some r) => (pure (Option.some (Answer.Val (HVal.B r)))) | Option.none => (pure Option.none))))) | [(HVal.S a)] => (if (key == "STRING.length") then (pure (Option.some (__kayo_fn_ival (__kayo_fn_size a)))) else (if (key == "STRING.ord") then (pure (Option.some (__kayo_fn_ord_answer a))) else (if (key == "STRING.string2int") then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_string2int_answer a)); pure (Option.some __k_arg_2)) else (if (key == "STRING.category") then (pure (Option.some (Answer.Choice "string-category-results" [("closure-none", Answer.NoValue), ("any-member", Answer.Past), ("rest", (Answer.Ticket "hook-arg"))]))) else (pure Option.none))))) | [(HVal.I v)] => (if (key == "STRING.chr") then (pure (Option.some (__kayo_fn_chr_answer v))) else (if (key == "STRING.int2string") then (do let __k_arg_4 ← (do let __k_arg_3 ← (KayoBody.lift (__kayo_fn_int2string_codes v)); pure (__kayo_fn_str_val __k_arg_3)); pure (Option.some __k_arg_4)) else (pure Option.none))) | ((HVal.I v) :: [(HVal.I b)]) => (if (key == "STRING.base2string") then (do let __k_arg_5 ← (KayoBody.lift (__kayo_fn_base2string_answer v b)); pure (Option.some __k_arg_5)) else (pure Option.none)) | ((HVal.S s) :: [(HVal.I b)]) => (if (key == "STRING.string2base") then (do let __k_arg_6 ← (KayoLift.kLift (__kayo_fn_string2base_answer s b)); pure (Option.some __k_arg_6)) else (pure Option.none)) | ((HVal.S s) :: ((HVal.I b) :: [(HVal.I e)])) => (if (key == "STRING.substr") then (do let __k_arg_7 ← (KayoLift.kLift (__kayo_checked_substr_answer s b e)); pure (Option.some __k_arg_7)) else (pure Option.none)) | ((HVal.S s) :: ((HVal.S t) :: [(HVal.I i)])) => (if (key == "STRING.find") then (do let __k_arg_8 ← (KayoBody.lift (__kayo_fn_find_answer s t i)); pure (Option.some __k_arg_8)) else (if (key == "STRING.rfind") then (do let __k_arg_9 ← (KayoBody.lift (__kayo_fn_rfind_answer s t i)); pure (Option.some __k_arg_9)) else (if (key == "STRING.findChar") then (do let __k_arg_10 ← (KayoBody.lift (__kayo_fn_find_char_answer s t i)); pure (Option.some __k_arg_10)) else (if (key == "STRING.rfindChar") then (do let __k_arg_11 ← (KayoBody.lift (__kayo_fn_rfind_char_answer s t i)); pure (Option.some __k_arg_11)) else (pure Option.none))))) | ((HVal.S s) :: ((HVal.S t) :: [(HVal.S r)])) => (if (key == "STRING.replaceAll") then (do let __k_arg_12 ← (KayoBody.lift (__kayo_fn_replace_all_answer s t r)); pure (Option.some __k_arg_12)) else (if (key == "STRING.replaceFirst") then (do let __k_arg_13 ← (KayoBody.lift (__kayo_fn_replace_first_answer s t r)); pure (Option.some __k_arg_13)) else (pure Option.none))) | ((HVal.S s) :: ((HVal.S t) :: ((HVal.S r) :: [(HVal.I k)]))) => (if (key == "STRING.replace") then (do let __k_arg_14 ← (KayoBody.lift (__kayo_fn_replace_answer s t r k)); pure (Option.some __k_arg_14)) else (pure Option.none)) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Answer)).run (fun _ => .timeout)
def __kayo_law_base_digit_round_trips (__kayo_hooks : __KayoHooks) (d : Int) : Outcome Bool :=
  (do let __k_sc_2 ← (do let __k_sc_1 ← (if (decide (d >= (0 : Int))) then (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd d (1 : Int))); pure (__kayo_fn_radix_in __k_arg_0)) else pure false); if __k_sc_1 then pure true else (pure (d == (0 : Int)))); if __k_sc_2 then (do let __k_cmp_4 ← (do let __k_arg_3 ← (KayoLift.kLift (__kayo_checked_digit_code d)); KayoLift.kLift (__kayo_checked_digit_of __k_arg_3)); pure (__k_cmp_4 == d)) else pure true)

def law_base_digit_round_trips : Prop :=
  ∀ (d : Int), __kayo_law_base_digit_round_trips __KayoHooks.empty d = Outcome.ok true

def __kayo_law_digit_value_ignores_letter_case (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_sc_0 ← (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false); if __k_sc_0 then (do let __k_sc_6 ← (do let __k_sc_4 ← (do let __k_cmp_1 ← (KayoLift.kLift (__kayo_checked_digit_of c)); let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd c (32 : Int))); KayoLift.kLift (__kayo_checked_digit_of __k_arg_2)); pure (__k_cmp_1 == __k_cmp_3)); if __k_sc_4 then (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_digit_of c)); pure (decide (__k_cmp_5 >= (10 : Int)))) else pure false); if __k_sc_6 then (do let __k_arg_8 ← (do let __k_a_7 ← (KayoLift.kLift (__kayo_checked_digit_of c)); KayoLift.kLift (KayoInt.kAdd __k_a_7 (1 : Int))); pure (__kayo_fn_radix_in __k_arg_8)) else pure false) else pure true)

def law_digit_value_ignores_letter_case : Prop :=
  ∀ (c : Int), __kayo_law_digit_value_ignores_letter_case __KayoHooks.empty c = Outcome.ok true

def __kayo_law_digit_value_is_below_the_greatest_radix (__kayo_hooks : __KayoHooks) (c : Int) : Outcome Bool :=
  (do let __k_sc_4 ← (do let __k_sc_2 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_digit_of c)); let __k_cmp_1 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (decide (__k_cmp_0 >= __k_cmp_1))); if __k_sc_2 then (do let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_digit_of c)); pure (decide (__k_cmp_3 < (36 : Int)))) else pure false); if __k_sc_4 then (do let __k_cmp_7 ← (do let __k_cmp_5 ← (KayoLift.kLift (__kayo_checked_digit_of c)); let __k_cmp_6 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (__k_cmp_5 == __k_cmp_6)); let __k_cmp_11 ← (do let __k_nb_10 ← (do let __k_sc_9 ← (do let __k_sc_8 ← (if (decide (c >= (48 : Int))) then (pure (decide (c <= (57 : Int)))) else pure false); if __k_sc_8 then pure true else (if (decide (c >= (65 : Int))) then (pure (decide (c <= (90 : Int)))) else pure false)); if __k_sc_9 then pure true else (if (decide (c >= (97 : Int))) then (pure (decide (c <= (122 : Int)))) else pure false)); pure (!__k_nb_10)); pure (__k_cmp_7 == __k_cmp_11)) else pure false)

def law_digit_value_is_below_the_greatest_radix : Prop :=
  ∀ (c : Int), __kayo_law_digit_value_is_below_the_greatest_radix __KayoHooks.empty c = Outcome.ok true


end KayoSpec
