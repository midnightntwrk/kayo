module
public import Spec.BuiltinsIntDecls
public import Spec.BuiltinsIntCmp
public import Spec.BuiltinsIntCanon
public import Spec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_int_powIn where
  | call_int_pow (a : Int) (b : Int)
inductive kayo_int_powOut where
  | ret_int_pow : Int → kayo_int_powOut
abbrev __kayo_req_int_pow {ε : Type} (a : Int) (b : Int) : KayoBody kayo_int_powIn kayo_int_powOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_int_pow a b)) fun
    | .ret_int_pow v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_int_pow (a : Int) (b : Int) : KayoBody kayo_int_powIn kayo_int_powOut Empty Int :=
  (if (decide (b <= (0 : Int))) then (pure (1 : Int)) else (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv b (2 : Int))); (__kayo_req_int_pow a __k_arg_0)); (let half := __k_lv_1; (do let __k_if_3 ← (do let __k_cmp_2 ← (KayoLift.kLift (KayoInt.kRem b (2 : Int))); pure (__k_cmp_2 == (0 : Int))); if __k_if_3 then (KayoLift.kLift (KayoInt.kMul half half)) else (do let __k_a_4 ← (KayoLift.kLift (KayoInt.kMul half half)); KayoLift.kLift (KayoInt.kMul __k_a_4 a))))))
def kayo_int_pow_body : kayo_int_powIn → KayoBody kayo_int_powIn kayo_int_powOut Empty kayo_int_powOut
  | .call_int_pow a b => do let v ← __kayo_body_int_pow a b; pure (.ret_int_pow v)
def kayo_int_pow_step (r : kayo_int_powIn → Outcome kayo_int_powOut) (s : kayo_int_powIn) := (kayo_int_pow_body s).run r
theorem kayo_int_pow_fuel_mono : FuelMono (runFuel kayo_int_pow_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_int_pow_body)
def __kayo_fn_int_pow_fuel (fuel : Nat) (a : Int) (b : Int) : Outcome Int := do
  match ← runFuel kayo_int_pow_step fuel (.call_int_pow a b) with
  | .ret_int_pow v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_int_pow := @__kayo_fn_int_pow_fuel
def __kayo_fn_int_pow (a : Int) (b : Int) : Outcome Int := __kayo_fn_int_pow_fuel defaultFuel a b
end
@[expose] def __kayo_fn_pow2 (n : Int) : Outcome Int :=
  ((KayoBody.lift (__kayo_fn_int_pow (2 : Int) n)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_abs (a : Int) : Int :=
  (if (decide (a < (0 : Int))) then (((0 : Int) : Int) - a) else a)
@[expose] def __kayo_checked_int_abs (a : Int) : KayoRes Int :=
  (if (decide (a < (0 : Int))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) a)) else (pure a))
@[expose] def __kayo_fn_int_max (a : Int) (b : Int) : Int :=
  (if (decide (a ≥ b)) then a else b)
@[expose] section
inductive kayo_small_bitsIn where
  | call_small_bits (a : Int) (acc : Int)
inductive kayo_small_bitsOut where
  | ret_small_bits : Int → kayo_small_bitsOut
abbrev __kayo_req_small_bits {ε : Type} (a : Int) (acc : Int) : KayoBody kayo_small_bitsIn kayo_small_bitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_small_bits a acc)) fun
    | .ret_small_bits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_small_bits (a : Int) (acc : Int) : KayoBody kayo_small_bitsIn kayo_small_bitsOut Empty Int :=
  (if (a == (0 : Int)) then (pure acc) else (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv a (2 : Int))); let __k_arg_1 ← (KayoLift.kLift (KayoInt.kAdd acc (1 : Int))); (__kayo_req_small_bits __k_arg_0 __k_arg_1)))
def kayo_small_bits_body : kayo_small_bitsIn → KayoBody kayo_small_bitsIn kayo_small_bitsOut Empty kayo_small_bitsOut
  | .call_small_bits a acc => do let v ← __kayo_body_small_bits a acc; pure (.ret_small_bits v)
def kayo_small_bits_step (r : kayo_small_bitsIn → Outcome kayo_small_bitsOut) (s : kayo_small_bitsIn) := (kayo_small_bits_body s).run r
theorem kayo_small_bits_fuel_mono : FuelMono (runFuel kayo_small_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_small_bits_body)
def __kayo_fn_small_bits_fuel (fuel : Nat) (a : Int) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_small_bits_step fuel (.call_small_bits a acc) with
  | .ret_small_bits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_small_bits := @__kayo_fn_small_bits_fuel
def __kayo_fn_small_bits (a : Int) (acc : Int) : Outcome Int := __kayo_fn_small_bits_fuel defaultFuel a acc
end
@[expose] section
inductive kayo_magnitude_bitsIn where
  | call_magnitude_bits (a : Int) (acc : Int)
inductive kayo_magnitude_bitsOut where
  | ret_magnitude_bits : Int → kayo_magnitude_bitsOut
abbrev __kayo_req_magnitude_bits {ε : Type} (a : Int) (acc : Int) : KayoBody kayo_magnitude_bitsIn kayo_magnitude_bitsOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_magnitude_bits a acc)) fun
    | .ret_magnitude_bits v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_magnitude_bits (a : Int) (acc : Int) : KayoBody kayo_magnitude_bitsIn kayo_magnitude_bitsOut Empty Int :=
  (if (decide (a < CHUNK)) then (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_small_bits a (0 : Int))); KayoLift.kLift (KayoInt.kAdd acc __k_b_0)) else (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kDiv a CHUNK)); let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd acc (32 : Int))); (__kayo_req_magnitude_bits __k_arg_1 __k_arg_2)))
def kayo_magnitude_bits_body : kayo_magnitude_bitsIn → KayoBody kayo_magnitude_bitsIn kayo_magnitude_bitsOut Empty kayo_magnitude_bitsOut
  | .call_magnitude_bits a acc => do let v ← __kayo_body_magnitude_bits a acc; pure (.ret_magnitude_bits v)
def kayo_magnitude_bits_step (r : kayo_magnitude_bitsIn → Outcome kayo_magnitude_bitsOut) (s : kayo_magnitude_bitsIn) := (kayo_magnitude_bits_body s).run r
theorem kayo_magnitude_bits_fuel_mono : FuelMono (runFuel kayo_magnitude_bits_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_magnitude_bits_body)
def __kayo_fn_magnitude_bits_fuel (fuel : Nat) (a : Int) (acc : Int) : Outcome Int := do
  match ← runFuel kayo_magnitude_bits_step fuel (.call_magnitude_bits a acc) with
  | .ret_magnitude_bits v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_magnitude_bits := @__kayo_fn_magnitude_bits_fuel
def __kayo_fn_magnitude_bits (a : Int) (acc : Int) : Outcome Int := __kayo_fn_magnitude_bits_fuel defaultFuel a acc
end
@[expose] def __kayo_fn_int_bits (a : Int) : Outcome Int :=
  ((do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); KayoBody.lift (__kayo_fn_magnitude_bits __k_arg_0 (0 : Int))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_bool_literal (text : String) : (Option Bool) :=
  (if (text == "true") then (Option.some true) else (if (text == "false") then (Option.some false) else Option.none))
@[expose] section
inductive kayo_digits_valueIn where
  | call_digits_value (s : String) (i : UInt64) (acc : Int) (__prev : Option Int)
inductive kayo_digits_valueOut where
  | ret_digits_value : (Option Int) → kayo_digits_valueOut
abbrev __kayo_req_digits_value {ε : Type} (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : KayoBody kayo_digits_valueIn kayo_digits_valueOut ε (Option Int) :=
  KayoBody.bind (KayoBody.request (.call_digits_value s i acc __prev)) fun
    | .ret_digits_value v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_digits_value (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : KayoBody kayo_digits_valueIn kayo_digits_valueOut Empty (Option Int) :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (s).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt s i); (match __k_scrut_0 with | Option.none => (pure (Option.some acc)) | (Option.some b) => (do let __k_if_1 ← (if (decide (b >= (48 : UInt8))) then (pure (decide (b <= (57 : UInt8)))) else pure false); if __k_if_1 then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); let __k_arg_5 ← (do let __k_a_4 ← (do let __k_a_3 ← (KayoLift.kLift (KayoInt.kMul acc (10 : Int))); KayoLift.kLift (KayoInt.kAdd __k_a_3 (Int.ofNat b.toNat))); KayoLift.kLift (KayoInt.kSub __k_a_4 (48 : Int))); (__kayo_req_digits_value s __k_arg_2 __k_arg_5 (Option.some __dec))) else (pure Option.none))))))
def kayo_digits_value_body : kayo_digits_valueIn → KayoBody kayo_digits_valueIn kayo_digits_valueOut Empty kayo_digits_valueOut
  | .call_digits_value s i acc __prev => do let v ← __kayo_body_digits_value s i acc __prev; pure (.ret_digits_value v)
def kayo_digits_value_step (r : kayo_digits_valueIn → Outcome kayo_digits_valueOut) (s : kayo_digits_valueIn) := (kayo_digits_value_body s).run r
theorem kayo_digits_value_fuel_mono : FuelMono (runFuel kayo_digits_value_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_digits_value_body)
def __kayo_worker_digits_value (fuel : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) : Outcome (Option Int) := do
  match ← runFuel kayo_digits_value_step fuel (.call_digits_value s i acc __prev) with
  | .ret_digits_value v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_digits_value_fuel (fuel : Nat) (s : String) (i : UInt64) (acc : Int) : Outcome (Option Int) := __kayo_worker_digits_value fuel s i acc Option.none
def __kayo_fn_digits_value (s : String) (i : UInt64) (acc : Int) : Outcome (Option Int) := __kayo_fn_digits_value_fuel defaultFuel s i acc
end
@[expose] def __kayo_fn_unsigned_literal (s : String) : Outcome (Option Int) :=
  ((if ((UInt64.ofNat (s).utf8ByteSize) == (0 : UInt64)) then (pure Option.none) else (KayoBody.lift (__kayo_fn_digits_value s (0 : UInt64) (0 : Int)))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_literal (text : String) : Outcome (Option Int) :=
  ((let __k_scrut_0 := (kayoStrStripPrefix text "-"); (match __k_scrut_0 with | (Option.some r) => (do let __k_scrut_1 ← (KayoBody.lift (__kayo_fn_unsigned_literal r)); (match __k_scrut_1 with | (Option.some n) => (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) n)); pure (Option.some __k_arg_2)) | Option.none => (pure Option.none))) | Option.none => (let __k_scrut_3 := (kayoStrStripPrefix text "+"); (match __k_scrut_3 with | (Option.some r) => (KayoBody.lift (__kayo_fn_unsigned_literal r)) | Option.none => (KayoBody.lift (__kayo_fn_unsigned_literal text)))))) : KayoBody Unit Unit Empty (Option Int)).run (fun _ => .timeout)
@[expose] def __kayo_fn_bool_text (b : Bool) : String :=
  (if b then "true" else "false")
@[expose] def __kayo_fn_int_min (a : Int) (b : Int) : Int :=
  (if (decide (a ≤ b)) then a else b)
@[expose] def __kayo_fn_pick (param : String) (reading : String) (a : Answer) : Answer :=
  (Answer.Choice param [(reading, a)])
@[expose] def __kayo_fn_ival (n : Int) : Answer :=
  (Answer.Val (HVal.I n))
@[expose] def __kayo_fn_bool_binary (key : String) (a : Bool) (b : Bool) : (Option Bool) :=
  Id.run ((do let __k_if_0 ← (if (key == "BOOL.and") then pure true else (pure (key == "BOOL.andThen"))); if __k_if_0 then (do let __k_arg_1 ← (if a then (pure b) else pure false); pure (Option.some __k_arg_1)) else (do let __k_if_2 ← (if (key == "BOOL.or") then pure true else (pure (key == "BOOL.orElse"))); if __k_if_2 then (do let __k_arg_3 ← (if a then pure true else (pure b)); pure (Option.some __k_arg_3)) else (do let __k_if_4 ← (if (key == "BOOL.xor") then pure true else (pure (key == "BOOL.ne"))); if __k_if_4 then (pure (Option.some (a != b))) else (if (key == "BOOL.eq") then (pure (Option.some (a == b))) else (if (key == "BOOL.implies") then (do let __k_arg_5 ← (if (!a) then pure true else (pure b)); pure (Option.some __k_arg_5)) else (pure Option.none)))))) : Id (Option Bool))
@[expose] def __kayo_fn_bool_unary (key : String) (a : Bool) : (Option Bool) :=
  Id.run ((if (key == "BOOL.not") then (pure (Option.some (!a))) else (pure Option.none)) : Id (Option Bool))
@[expose] def __kayo_fn_from_int_answer (a : IntAnswer) : Answer :=
  (match a with | (IntAnswer.Value n) => (Answer.Val (HVal.I n)) | (IntAnswer.NoValue ) => (Answer.NoValue ) | (IntAnswer.Past ) => (Answer.Past ))
def __kayo_fn_chunk_op (op : Int) (a : UInt64) (b : UInt64) : UInt64 :=
  Id.run ((if (op == OP_AND) then (pure (KayoInt.kBitAnd a b)) else (if (op == OP_OR) then (pure (KayoInt.kBitOr a b)) else (pure (KayoInt.kBitXor a b)))) : Id UInt64)
def __kayo_fn_is_sign (a : Int) : KayoRes Bool :=
  (if (a == (0 : Int)) then pure true else (do let __k_cmp_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))); pure (a == __k_cmp_0)))
def __kayo_fn_sign_op (op : Int) (a : Int) (b : Int) : Int :=
  Id.run ((let x := (decide (a < (0 : Int))); (let y := (decide (b < (0 : Int))); (do let __k_lv_2 ← (if (op == OP_AND) then (if x then (pure y) else pure false) else (if (op == OP_OR) then (if x then pure true else (pure y)) else (pure (x != y)))); (let set := __k_lv_2; (if set then (pure (((0 : Int) : Int) - (1 : Int))) else (pure (0 : Int))))))) : Id Int)
def __kayo_checked_sign_op (op : Int) (a : Int) (b : Int) : KayoRes Int :=
  (let x := (decide (a < (0 : Int))); (let y := (decide (b < (0 : Int))); (do let __k_lv_2 ← (if (op == OP_AND) then (if x then (pure y) else pure false) else (if (op == OP_OR) then (if x then pure true else (pure y)) else (pure (x != y)))); (let set := __k_lv_2; (if set then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (pure (0 : Int)))))))
@[expose] section
inductive kayo_int_bitwiseIn where
  | call_int_bitwise (op : Int) (a : Int) (b : Int)
inductive kayo_int_bitwiseOut where
  | ret_int_bitwise : Int → kayo_int_bitwiseOut
abbrev __kayo_req_int_bitwise {ε : Type} (op : Int) (a : Int) (b : Int) : KayoBody kayo_int_bitwiseIn kayo_int_bitwiseOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_int_bitwise op a b)) fun
    | .ret_int_bitwise v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_int_bitwise (op : Int) (a : Int) (b : Int) : KayoBody kayo_int_bitwiseIn kayo_int_bitwiseOut Empty Int :=
  (do let __k_if_1 ← (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_is_sign a)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_is_sign b)) else pure false); if __k_if_1 then (KayoLift.kLift (__kayo_checked_sign_op op a b)) else (do let __k_lv_7 ← (do let __k_w0_6 ← (do let __k_arg_3 ← (do let __k_iv_2 ← (KayoLift.kLift (KayoInt.kRem a CHUNK)); pure (UInt64.ofInt __k_iv_2)); let __k_arg_5 ← (do let __k_iv_4 ← (KayoLift.kLift (KayoInt.kRem b CHUNK)); pure (UInt64.ofInt __k_iv_4)); pure (__kayo_fn_chunk_op op __k_arg_3 __k_arg_5)); pure (Int.ofNat __k_w0_6.toNat)); (let low := __k_lv_7; (do let __k_a_11 ← (do let __k_a_10 ← (do let __k_arg_8 ← (KayoLift.kLift (KayoInt.kDiv a CHUNK)); let __k_arg_9 ← (KayoLift.kLift (KayoInt.kDiv b CHUNK)); (__kayo_req_int_bitwise op __k_arg_8 __k_arg_9)); KayoLift.kLift (KayoInt.kMul __k_a_10 CHUNK)); KayoLift.kLift (KayoInt.kAdd __k_a_11 low)))))
def kayo_int_bitwise_body : kayo_int_bitwiseIn → KayoBody kayo_int_bitwiseIn kayo_int_bitwiseOut Empty kayo_int_bitwiseOut
  | .call_int_bitwise op a b => do let v ← __kayo_body_int_bitwise op a b; pure (.ret_int_bitwise v)
def kayo_int_bitwise_step (r : kayo_int_bitwiseIn → Outcome kayo_int_bitwiseOut) (s : kayo_int_bitwiseIn) := (kayo_int_bitwise_body s).run r
theorem kayo_int_bitwise_fuel_mono : FuelMono (runFuel kayo_int_bitwise_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_int_bitwise_body)
def __kayo_fn_int_bitwise_fuel (fuel : Nat) (op : Int) (a : Int) (b : Int) : Outcome Int := do
  match ← runFuel kayo_int_bitwise_step fuel (.call_int_bitwise op a b) with
  | .ret_int_bitwise v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_int_bitwise := @__kayo_fn_int_bitwise_fuel
def __kayo_fn_int_bitwise (op : Int) (a : Int) (b : Int) : Outcome Int := __kayo_fn_int_bitwise_fuel defaultFuel op a b
end
@[expose] def __kayo_fn_pow_bits (a : Int) (b : Int) : Outcome Int :=
  ((do let __k_lv_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); (let m := __k_lv_0; (do let __k_if_3 ← (if (decide (m > (0 : Int))) then (do let __k_cmp_2 ← (do let __k_arg_1 ← (KayoLift.kLift (KayoInt.kSub m (1 : Int))); KayoBody.lift (__kayo_fn_int_bitwise OP_AND m __k_arg_1)); pure (__k_cmp_2 == (0 : Int))) else pure false); if __k_if_3 then (do let __k_a_6 ← (do let __k_a_5 ← (do let __k_a_4 ← (KayoBody.lift (__kayo_fn_int_bits m)); KayoLift.kLift (KayoInt.kSub __k_a_4 (1 : Int))); KayoLift.kLift (KayoInt.kMul __k_a_5 b)); KayoLift.kLift (KayoInt.kAdd __k_a_6 (1 : Int))) else (if (b == (0 : Int)) then (pure (1 : Int)) else (do let __k_a_7 ← (KayoBody.lift (__kayo_fn_int_bits m)); KayoLift.kLift (KayoInt.kMul __k_a_7 b)))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_answer_pow (a : Int) (b : Int) : Outcome IntAnswer :=
  ((if (decide (b < (0 : Int))) then (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (__k_cmp_0 == (1 : Int))); if __k_if_1 then (do let __k_ca_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) b)); KayoBody.lift (__kayo_fn_int_pow a __k_arg_2)); pure (IntAnswer.Value __k_ca_3)) else (pure IntAnswer.NoValue)) else (do let __k_if_7 ← (do let __k_sc_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (decide (__k_cmp_4 > (1 : Int)))); if __k_sc_5 then (do let __k_cmp_6 ← (KayoBody.lift (__kayo_fn_pow_bits a b)); pure (decide (__k_cmp_6 > HOST_INT_BITS))) else pure false); if __k_if_7 then (pure IntAnswer.Past) else (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_int_pow a b)); pure (IntAnswer.Value __k_ca_8)))) : KayoBody Unit Unit Empty IntAnswer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_shl (a : Int) (n : Int) : Outcome Int :=
  ((do let __k_b_0 ← (KayoBody.lift (__kayo_fn_pow2 n)); KayoLift.kLift (KayoInt.kMul a __k_b_0)) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_answer_shl (a : Int) (n : Int) : Outcome IntAnswer :=
  ((if (decide (n < (0 : Int))) then (pure IntAnswer.NoValue) else (if (a == (0 : Int)) then (pure (IntAnswer.Value (0 : Int))) else (do let __k_if_2 ← (do let __k_cmp_1 ← (do let __k_b_0 ← (KayoBody.lift (__kayo_fn_int_bits a)); KayoLift.kLift (KayoInt.kAdd n __k_b_0)); pure (decide (__k_cmp_1 > HOST_INT_BITS))); if __k_if_2 then (pure IntAnswer.Past) else (do let __k_ca_3 ← (KayoBody.lift (__kayo_fn_int_shl a n)); pure (IntAnswer.Value __k_ca_3))))) : KayoBody Unit Unit Empty IntAnswer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_ediv (a : Int) (b : Int) : Int :=
  (if (b == (0 : Int)) then (0 : Int) else ((a : Int) / b))
@[expose] def __kayo_checked_int_ediv (a : Int) (b : Int) : KayoRes Int :=
  (if (b == (0 : Int)) then (pure (0 : Int)) else (KayoLift.kLift (KayoInt.kDiv a b)))
@[expose] def __kayo_fn_int_emod (a : Int) (b : Int) : Int :=
  (if (b == (0 : Int)) then a else ((a : Int) % b))
@[expose] def __kayo_checked_int_emod (a : Int) (b : Int) : KayoRes Int :=
  (if (b == (0 : Int)) then (pure a) else (KayoLift.kLift (KayoInt.kRem a b)))
@[expose] def __kayo_fn_int_tdiv (a : Int) (b : Int) : Int :=
  (if (b == (0 : Int)) then (0 : Int) else (Int.tdiv (a : Int) b))
@[expose] def __kayo_checked_int_tdiv (a : Int) (b : Int) : KayoRes Int :=
  (if (b == (0 : Int)) then (pure (0 : Int)) else (KayoLift.kLift (KayoInt.kTruncDiv a b)))
@[expose] def __kayo_fn_int_tmod (a : Int) (b : Int) : Int :=
  (if (b == (0 : Int)) then a else (Int.tmod (a : Int) b))
@[expose] def __kayo_checked_int_tmod (a : Int) (b : Int) : KayoRes Int :=
  (if (b == (0 : Int)) then (pure a) else (KayoLift.kLift (KayoInt.kTruncRem a b)))
def __kayo_fn_division (key : String) (a : Int) (b : Int) : (Option IntAnswer) :=
  (if (b == (0 : Int)) then (Option.some (IntAnswer.NoValue )) else (if (key == "INT.tdiv") then (Option.some (IntAnswer.Value (__kayo_fn_int_tdiv a b))) else (if (key == "INT.tmod") then (Option.some (IntAnswer.Value (__kayo_fn_int_tmod a b))) else (if (key == "INT.ediv") then (Option.some (IntAnswer.Value (__kayo_fn_int_ediv a b))) else (Option.some (IntAnswer.Value (__kayo_fn_int_emod a b)))))))
def __kayo_checked_division (key : String) (a : Int) (b : Int) : KayoRes (Option IntAnswer) :=
  (if (b == (0 : Int)) then (pure (Option.some IntAnswer.NoValue)) else (if (key == "INT.tdiv") then (do let __k_arg_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_checked_int_tdiv a b)); pure (IntAnswer.Value __k_ca_0)); pure (Option.some __k_arg_1)) else (if (key == "INT.tmod") then (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoLift.kLift (__kayo_checked_int_tmod a b)); pure (IntAnswer.Value __k_ca_2)); pure (Option.some __k_arg_3)) else (if (key == "INT.ediv") then (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoLift.kLift (__kayo_checked_int_ediv a b)); pure (IntAnswer.Value __k_ca_4)); pure (Option.some __k_arg_5)) else (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); pure (IntAnswer.Value __k_ca_6)); pure (Option.some __k_arg_7))))))
@[expose] def __kayo_fn_int_shr (a : Int) (n : Int) : Outcome Int :=
  ((do let __k_if_1 ← (do let __k_cmp_0 ← (KayoBody.lift (__kayo_fn_int_bits a)); pure (decide (n > __k_cmp_0))); if __k_if_1 then (if (decide (a < (0 : Int))) then (KayoLift.kLift (KayoInt.kSub (0 : Int) (1 : Int))) else (pure (0 : Int))) else (do let __k_b_2 ← (KayoBody.lift (__kayo_fn_pow2 n)); KayoLift.kLift (KayoInt.kDiv a __k_b_2))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_binary (key : String) (a : Int) (b : Int) : Outcome (Option IntAnswer) :=
  ((if (key == "INT.add") then (do let __k_arg_1 ← (do let __k_ca_0 ← (KayoLift.kLift (KayoInt.kAdd a b)); pure (IntAnswer.Value __k_ca_0)); pure (Option.some __k_arg_1)) else (if (key == "INT.sub") then (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoLift.kLift (KayoInt.kSub a b)); pure (IntAnswer.Value __k_ca_2)); pure (Option.some __k_arg_3)) else (if (key == "INT.mul") then (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoLift.kLift (KayoInt.kMul a b)); pure (IntAnswer.Value __k_ca_4)); pure (Option.some __k_arg_5)) else (if (key == "INT.min") then (pure (Option.some (IntAnswer.Value (__kayo_fn_int_min a b)))) else (if (key == "INT.max") then (pure (Option.some (IntAnswer.Value (__kayo_fn_int_max a b)))) else (if (key == "INT.and") then (do let __k_arg_7 ← (do let __k_ca_6 ← (KayoBody.lift (__kayo_fn_int_bitwise OP_AND a b)); pure (IntAnswer.Value __k_ca_6)); pure (Option.some __k_arg_7)) else (if (key == "INT.or") then (do let __k_arg_9 ← (do let __k_ca_8 ← (KayoBody.lift (__kayo_fn_int_bitwise OP_OR a b)); pure (IntAnswer.Value __k_ca_8)); pure (Option.some __k_arg_9)) else (if (key == "INT.xor") then (do let __k_arg_11 ← (do let __k_ca_10 ← (KayoBody.lift (__kayo_fn_int_bitwise OP_XOR a b)); pure (IntAnswer.Value __k_ca_10)); pure (Option.some __k_arg_11)) else (do let __k_if_14 ← (do let __k_sc_13 ← (do let __k_sc_12 ← (if (key == "INT.tdiv") then pure true else (pure (key == "INT.tmod"))); if __k_sc_12 then pure true else (pure (key == "INT.ediv"))); if __k_sc_13 then pure true else (pure (key == "INT.emod"))); if __k_if_14 then (KayoLift.kLift (__kayo_checked_division key a b)) else (if (key == "INT.shr") then (if (decide (b < (0 : Int))) then (pure (Option.some IntAnswer.NoValue)) else (do let __k_arg_16 ← (do let __k_ca_15 ← (KayoBody.lift (__kayo_fn_int_shr a b)); pure (IntAnswer.Value __k_ca_15)); pure (Option.some __k_arg_16))) else (if (key == "INT.shl") then (do let __k_arg_17 ← (KayoBody.lift (__kayo_fn_answer_shl a b)); pure (Option.some __k_arg_17)) else (if (key == "INT.pow") then (do let __k_arg_18 ← (KayoBody.lift (__kayo_fn_answer_pow a b)); pure (Option.some __k_arg_18)) else (pure Option.none))))))))))))) : KayoBody Unit Unit Empty (Option IntAnswer)).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_compare (key : String) (a : Int) (b : Int) : (Option Bool) :=
  (if (key == "INT.eq") then (Option.some (a == b)) else (if (key == "INT.ne") then (Option.some (a != b)) else (if (key == "INT.lt") then (Option.some (decide (a < b))) else (if (key == "INT.le") then (Option.some (decide (a ≤ b))) else (if (key == "INT.gt") then (Option.some (decide (a > b))) else (if (key == "INT.ge") then (Option.some (decide (a ≥ b))) else Option.none))))))
@[expose] def __kayo_fn_int_bit_range (i : Int) (idx : Int) (len : Int) : Outcome Int :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_int_shr i idx)); (let s := __k_lv_0; (do let __k_if_2 ← (if (decide (s >= (0 : Int))) then (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_int_bits s)); pure (decide (__k_cmp_1 <= len))) else pure false); if __k_if_2 then (pure s) else (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_pow2 len)); KayoLift.kLift (KayoInt.kRem s __k_b_3))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_answer_bit_range (i : Int) (idx : Int) (len : Int) : Outcome IntAnswer :=
  ((do let __k_if_0 ← (if (decide (idx < (0 : Int))) then pure true else (pure (decide (len < (0 : Int))))); if __k_if_0 then (pure IntAnswer.NoValue) else (do let __k_if_1 ← (if (decide (i < (0 : Int))) then (pure (decide (len > HOST_INT_BITS))) else pure false); if __k_if_1 then (pure IntAnswer.Past) else (do let __k_ca_2 ← (KayoBody.lift (__kayo_fn_int_bit_range i idx len)); pure (IntAnswer.Value __k_ca_2)))) : KayoBody Unit Unit Empty IntAnswer).run (fun _ => .timeout)
@[expose] section
inductive kayo_int_modpowIn where
  | call_int_modpow (a : Int) (b : Int) (m : Int)
inductive kayo_int_modpowOut where
  | ret_int_modpow : Int → kayo_int_modpowOut
abbrev __kayo_req_int_modpow {ε : Type} (a : Int) (b : Int) (m : Int) : KayoBody kayo_int_modpowIn kayo_int_modpowOut ε Int :=
  KayoBody.bind (KayoBody.request (.call_int_modpow a b m)) fun
    | .ret_int_modpow v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_int_modpow (a : Int) (b : Int) (m : Int) : KayoBody kayo_int_modpowIn kayo_int_modpowOut Empty Int :=
  (if (decide (b <= (0 : Int))) then (KayoLift.kLift (KayoInt.kRem (1 : Int) m)) else (do let __k_lv_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kDiv b (2 : Int))); (__kayo_req_int_modpow a __k_arg_0 m)); (let half := __k_lv_1; (do let __k_lv_3 ← (do let __k_a_2 ← (KayoLift.kLift (KayoInt.kMul half half)); KayoLift.kLift (KayoInt.kRem __k_a_2 m)); (let sq := __k_lv_3; (do let __k_if_5 ← (do let __k_cmp_4 ← (KayoLift.kLift (KayoInt.kRem b (2 : Int))); pure (__k_cmp_4 == (0 : Int))); if __k_if_5 then (pure sq) else (do let __k_a_7 ← (do let __k_b_6 ← (KayoLift.kLift (KayoInt.kRem a m)); KayoLift.kLift (KayoInt.kMul sq __k_b_6)); KayoLift.kLift (KayoInt.kRem __k_a_7 m))))))))
def kayo_int_modpow_body : kayo_int_modpowIn → KayoBody kayo_int_modpowIn kayo_int_modpowOut Empty kayo_int_modpowOut
  | .call_int_modpow a b m => do let v ← __kayo_body_int_modpow a b m; pure (.ret_int_modpow v)
def kayo_int_modpow_step (r : kayo_int_modpowIn → Outcome kayo_int_modpowOut) (s : kayo_int_modpowIn) := (kayo_int_modpow_body s).run r
theorem kayo_int_modpow_fuel_mono : FuelMono (runFuel kayo_int_modpow_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_int_modpow_body)
def __kayo_fn_int_modpow_fuel (fuel : Nat) (a : Int) (b : Int) (m : Int) : Outcome Int := do
  match ← runFuel kayo_int_modpow_step fuel (.call_int_modpow a b m) with
  | .ret_int_modpow v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
abbrev __kayo_worker_int_modpow := @__kayo_fn_int_modpow_fuel
def __kayo_fn_int_modpow (a : Int) (b : Int) (m : Int) : Outcome Int := __kayo_fn_int_modpow_fuel defaultFuel a b m
end
@[expose] def __kayo_fn_answer_powmod (a : Int) (b : Int) (c : Int) : Outcome IntAnswer :=
  ((if (c == (0 : Int)) then (pure IntAnswer.NoValue) else (if (decide (b < (0 : Int))) then (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (__k_cmp_0 == (1 : Int))); if __k_if_1 then (do let __k_ca_4 ← (do let __k_arg_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) b)); KayoBody.lift (__kayo_fn_int_pow a __k_arg_2)); KayoLift.kLift (__kayo_checked_int_tmod __k_arg_3 c)); pure (IntAnswer.Value __k_ca_4)) else (pure IntAnswer.NoValue)) else (do let __k_lv_7 ← (do let __k_arg_5 ← (KayoLift.kLift (__kayo_checked_int_abs a)); let __k_arg_6 ← (KayoLift.kLift (__kayo_checked_int_abs c)); KayoBody.lift (__kayo_fn_int_modpow __k_arg_5 b __k_arg_6)); (let r := __k_lv_7; (do let __k_if_9 ← (if (decide (a < (0 : Int))) then (do let __k_cmp_8 ← (KayoLift.kLift (KayoInt.kRem b (2 : Int))); pure (__k_cmp_8 == (1 : Int))) else pure false); if __k_if_9 then (do let __k_ca_10 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) r)); pure (IntAnswer.Value __k_ca_10)) else (pure (IntAnswer.Value r))))))) : KayoBody Unit Unit Empty IntAnswer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_sign_extend (i : Int) (idx : Int) (len : Int) : Outcome Int :=
  ((do let __k_lv_0 ← (KayoBody.lift (__kayo_fn_int_shr i idx)); (let s := __k_lv_0; (do let __k_if_2 ← (do let __k_cmp_1 ← (KayoBody.lift (__kayo_fn_int_bits s)); pure (decide (__k_cmp_1 < len))); if __k_if_2 then (pure s) else (do let __k_lv_4 ← (do let __k_b_3 ← (KayoBody.lift (__kayo_fn_pow2 len)); KayoLift.kLift (KayoInt.kRem s __k_b_3)); (let v := __k_lv_4; (do let __k_if_7 ← (do let __k_cmp_6 ← (do let __k_arg_5 ← (KayoLift.kLift (KayoInt.kSub len (1 : Int))); KayoBody.lift (__kayo_fn_pow2 __k_arg_5)); pure (decide (v >= __k_cmp_6))); if __k_if_7 then (do let __k_b_8 ← (KayoBody.lift (__kayo_fn_pow2 len)); KayoLift.kLift (KayoInt.kSub v __k_b_8)) else (pure v))))))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_answer_sign_extend (i : Int) (idx : Int) (len : Int) : Outcome IntAnswer :=
  ((do let __k_if_0 ← (if (decide (idx < (0 : Int))) then pure true else (pure (decide (len <= (0 : Int))))); if __k_if_0 then (pure IntAnswer.NoValue) else (do let __k_ca_1 ← (KayoBody.lift (__kayo_fn_int_sign_extend i idx len)); pure (IntAnswer.Value __k_ca_1))) : KayoBody Unit Unit Empty IntAnswer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_ternary (key : String) (a : Int) (b : Int) (c : Int) : Outcome (Option IntAnswer) :=
  ((if (key == "INT.powmod") then (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_answer_powmod a b c)); pure (Option.some __k_arg_0)) else (if (key == "INT.bitRange") then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_answer_bit_range a b c)); pure (Option.some __k_arg_1)) else (if (key == "INT.signExtendBitRange") then (do let __k_arg_2 ← (KayoBody.lift (__kayo_fn_answer_sign_extend a b c)); pure (Option.some __k_arg_2)) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option IntAnswer)).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_log2 (a : Int) : Outcome Int :=
  ((do let __k_a_0 ← (KayoBody.lift (__kayo_fn_int_bits a)); KayoLift.kLift (KayoInt.kSub __k_a_0 (1 : Int))) : KayoBody Unit Unit Empty Int).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_not (a : Int) : Int :=
  (((((0 : Int) : Int) - a) : Int) - (1 : Int))
@[expose] def __kayo_checked_int_not (a : Int) : KayoRes Int :=
  (do let __k_a_0 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) a)); KayoLift.kLift (KayoInt.kSub __k_a_0 (1 : Int)))
@[expose] def __kayo_fn_int_unary (key : String) (a : Int) : Outcome (Option IntAnswer) :=
  ((if (key == "INT.not") then (do let __k_arg_1 ← (do let __k_ca_0 ← (KayoLift.kLift (__kayo_checked_int_not a)); pure (IntAnswer.Value __k_ca_0)); pure (Option.some __k_arg_1)) else (if (key == "INT.abs") then (do let __k_arg_3 ← (do let __k_ca_2 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (IntAnswer.Value __k_ca_2)); pure (Option.some __k_arg_3)) else (if (key == "INT.log2") then (if (decide (a <= (0 : Int))) then (pure (Option.some IntAnswer.NoValue)) else (do let __k_arg_5 ← (do let __k_ca_4 ← (KayoBody.lift (__kayo_fn_int_log2 a)); pure (IntAnswer.Value __k_ca_4)); pure (Option.some __k_arg_5))) else (pure Option.none)))) : KayoBody Unit Unit Empty (Option IntAnswer)).run (fun _ => .timeout)
@[expose] def __kayo_fn_pow_negative (param : String) (a : Int) (b : Int) (m : Int) : Outcome Answer :=
  ((do let __k_lv_5 ← (do let __k_if_1 ← (do let __k_cmp_0 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (__k_cmp_0 == (1 : Int))); if __k_if_1 then (do let __k_lv_3 ← (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) b)); KayoBody.lift (__kayo_fn_int_pow a __k_arg_2)); (let v := __k_lv_3; (do let __k_arg_4 ← (if (m == (0 : Int)) then (pure v) else (KayoLift.kLift (__kayo_checked_int_tmod v m))); pure (__kayo_fn_ival __k_arg_4)))) else (pure (Answer.Ticket (KayoConcat.kConcat "reading:" param)))); (let unit := __k_lv_5; (do let __k_lv_8 ← (do let __k_if_7 ← (do let __k_cmp_6 ← (KayoLift.kLift (__kayo_checked_int_abs a)); pure (__k_cmp_6 == (1 : Int))); if __k_if_7 then (pure unit) else (pure Answer.NoValue)); (let policy := __k_lv_8; (pure (Answer.Choice param [("stated-value-else-none", policy), ("integer-power", unit), ("no-value", Answer.NoValue)])))))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_power_answer (a : Int) (b : Int) : Outcome Answer :=
  ((if (decide (b < (0 : Int))) then (KayoBody.lift (__kayo_fn_pow_negative "int-pow-negative" a b (0 : Int))) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_answer_pow a b)); pure (__kayo_fn_from_int_answer __k_arg_0))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_powmod_answer (a : Int) (b : Int) (c : Int) : Outcome Answer :=
  ((if (c == (0 : Int)) then (pure Answer.NoValue) else (if (decide (b < (0 : Int))) then (KayoBody.lift (__kayo_fn_pow_negative "int-powmod-negative" a b c)) else (do let __k_arg_0 ← (KayoBody.lift (__kayo_fn_answer_powmod a b c)); pure (__kayo_fn_from_int_answer __k_arg_0)))) : KayoBody Unit Unit Empty Answer).run (fun _ => .timeout)
@[expose] def __kayo_fn_int_family (key : String) (args : (List HVal)) : Outcome (Option Answer) :=
  ((match args with | [(HVal.I a)] => (do let __k_scrut_0 ← (KayoBody.lift (__kayo_fn_int_unary key a)); (match __k_scrut_0 with | (Option.some r) => (pure (Option.some (__kayo_fn_from_int_answer r))) | Option.none => (pure Option.none))) | ((HVal.I a) :: [(HVal.I b)]) => (if (key == "INT.pow") then (do let __k_arg_1 ← (KayoBody.lift (__kayo_fn_power_answer a b)); pure (Option.some __k_arg_1)) else (let __k_scrut_2 := (__kayo_fn_int_compare key a b); (match __k_scrut_2 with | (Option.some r) => (pure (Option.some (Answer.Val (HVal.B r)))) | Option.none => (do let __k_scrut_3 ← (KayoBody.lift (__kayo_fn_int_binary key a b)); (match __k_scrut_3 with | (Option.some r) => (pure (Option.some (__kayo_fn_from_int_answer r))) | Option.none => (pure Option.none)))))) | ((HVal.I a) :: ((HVal.I b) :: [(HVal.I c)])) => (if (key == "INT.powmod") then (do let __k_arg_4 ← (KayoBody.lift (__kayo_fn_powmod_answer a b c)); pure (Option.some __k_arg_4)) else (do let __k_scrut_5 ← (KayoBody.lift (__kayo_fn_int_ternary key a b c)); (match __k_scrut_5 with | (Option.some r) => (pure (Option.some (__kayo_fn_from_int_answer r))) | Option.none => (pure Option.none)))) | [(HVal.B a)] => (let __k_scrut_6 := (__kayo_fn_bool_unary key a); (match __k_scrut_6 with | (Option.some r) => (pure (Option.some (Answer.Val (HVal.B r)))) | Option.none => (pure Option.none))) | ((HVal.B a) :: [(HVal.B b)]) => (let __k_scrut_7 := (__kayo_fn_bool_binary key a b); (match __k_scrut_7 with | (Option.some r) => (pure (Option.some (Answer.Val (HVal.B r)))) | Option.none => (pure Option.none))) | _ => (pure Option.none)) : KayoBody Unit Unit Empty (Option Answer)).run (fun _ => .timeout)
def __kayo_law_sign_operation_obeys_de_morgan (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_sc_0 ← (KayoLift.kLift (__kayo_fn_is_sign a)); if __k_sc_0 then (KayoLift.kLift (__kayo_fn_is_sign b)) else pure false); if __k_sc_1 then (do let __k_sc_7 ← (do let __k_cmp_3 ← (do let __k_arg_2 ← (KayoLift.kLift (__kayo_checked_sign_op OP_AND a b)); KayoLift.kLift (__kayo_checked_int_not __k_arg_2)); let __k_cmp_6 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_checked_int_not a)); let __k_arg_5 ← (KayoLift.kLift (__kayo_checked_int_not b)); KayoLift.kLift (__kayo_checked_sign_op OP_OR __k_arg_4 __k_arg_5)); pure (__k_cmp_3 == __k_cmp_6)); if __k_sc_7 then (do let __k_cmp_8 ← (KayoLift.kLift (__kayo_checked_sign_op OP_XOR a b)); let __k_cmp_12 ← (do let __k_arg_9 ← (KayoLift.kLift (__kayo_checked_sign_op OP_OR a b)); let __k_arg_11 ← (do let __k_arg_10 ← (KayoLift.kLift (__kayo_checked_sign_op OP_AND a b)); KayoLift.kLift (__kayo_checked_int_not __k_arg_10)); KayoLift.kLift (__kayo_checked_sign_op OP_AND __k_arg_9 __k_arg_11)); pure (__k_cmp_8 == __k_cmp_12)) else pure false) else pure true)

def law_sign_operation_obeys_de_morgan : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_sign_operation_obeys_de_morgan __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_sign_operation_yields_a_sign (__kayo_hooks : __KayoHooks) (op : Int) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_sign_op op a b)); KayoLift.kLift (__kayo_fn_is_sign __k_arg_0)); if __k_sc_1 then (do let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_sign_op op a b)); let __k_cmp_3 ← (KayoLift.kLift (__kayo_checked_sign_op op b a)); pure (__k_cmp_2 == __k_cmp_3)) else pure false)

def law_sign_operation_yields_a_sign : Prop :=
  ∀ (op : Int) (a : Int) (b : Int), __kayo_law_sign_operation_yields_a_sign __KayoHooks.empty op a b = Outcome.ok true

def __kayo_law_magnitude_obeys_the_triangle_inequality (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_11 ← (do let __k_sc_5 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (KayoInt.kAdd a b)); KayoLift.kLift (__kayo_checked_int_abs __k_arg_0)); let __k_cmp_4 ← (do let __k_a_2 ← (KayoLift.kLift (__kayo_checked_int_abs a)); let __k_b_3 ← (KayoLift.kLift (__kayo_checked_int_abs b)); KayoLift.kLift (KayoInt.kAdd __k_a_2 __k_b_3)); pure (decide (__k_cmp_1 <= __k_cmp_4))); if __k_sc_5 then (do let __k_cmp_7 ← (do let __k_arg_6 ← (KayoLift.kLift (KayoInt.kSub a b)); KayoLift.kLift (__kayo_checked_int_abs __k_arg_6)); let __k_cmp_10 ← (do let __k_a_8 ← (KayoLift.kLift (__kayo_checked_int_abs a)); let __k_b_9 ← (KayoLift.kLift (__kayo_checked_int_abs b)); KayoLift.kLift (KayoInt.kSub __k_a_8 __k_b_9)); pure (decide (__k_cmp_7 >= __k_cmp_10))) else pure false); if __k_sc_11 then (do let __k_cmp_12 ← (KayoLift.kLift (__kayo_checked_int_abs a)); let __k_cmp_14 ← (do let __k_arg_13 ← (KayoLift.kLift (KayoInt.kSub (0 : Int) a)); KayoLift.kLift (__kayo_checked_int_abs __k_arg_13)); pure (__k_cmp_12 == __k_cmp_14)) else pure false)

def law_magnitude_obeys_the_triangle_inequality : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_magnitude_obeys_the_triangle_inequality __KayoHooks.empty a b = Outcome.ok true

def __kayo_law_euclidean_remainder_is_its_own_remainder (__kayo_hooks : __KayoHooks) (a : Int) (b : Int) : Outcome Bool :=
  (do let __k_sc_3 ← (do let __k_cmp_1 ← (do let __k_arg_0 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); KayoLift.kLift (__kayo_checked_int_emod __k_arg_0 b)); let __k_cmp_2 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); pure (__k_cmp_1 == __k_cmp_2)); if __k_sc_3 then (do let __k_cmp_5 ← (do let __k_arg_4 ← (KayoLift.kLift (__kayo_checked_int_emod a b)); KayoLift.kLift (__kayo_checked_int_ediv __k_arg_4 b)); pure (__k_cmp_5 == (0 : Int))) else pure false)

def law_euclidean_remainder_is_its_own_remainder : Prop :=
  ∀ (a : Int) (b : Int), __kayo_law_euclidean_remainder_is_its_own_remainder __KayoHooks.empty a b = Outcome.ok true


end KayoSpec
