module
public import Spec.Types

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
@[expose] section
inductive kayo_str_lt_fromIn where
  | call_str_lt_from (a : String) (b : String) (i : UInt64) (__prev : Option Int)
inductive kayo_str_lt_fromOut where
  | ret_str_lt_from : Bool → kayo_str_lt_fromOut
abbrev __kayo_req_str_lt_from {ε : Type} (a : String) (b : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_str_lt_fromIn kayo_str_lt_fromOut ε Bool :=
  KayoBody.bind (KayoBody.request (.call_str_lt_from a b i __prev)) fun
    | .ret_str_lt_from v => pure v
    | _ => KayoLift.kRefuse (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_body_str_lt_from (a : String) (b : String) (i : UInt64) (__prev : Option Int) : KayoBody kayo_str_lt_fromIn kayo_str_lt_fromOut Empty Bool :=
  (do let __raw ← (KayoLift.kLift (KayoInt.kSub (UInt64.ofNat (a).utf8ByteSize) i)); let __dec := KayoMeasure.kMeasure __raw; if __dec < 0 then KayoLift.kRefuse "decreases-negative" else (if __prev.any (fun n => decide (__dec ≥ n)) then KayoLift.kRefuse "decreases-not-decreasing" else (let __k_scrut_0 := (kayoStrByteAt b i); (match __k_scrut_0 with | Option.none => (pure false) | (Option.some y) => (let __k_scrut_1 := (kayoStrByteAt a i); (match __k_scrut_1 with | Option.none => (pure true) | (Option.some x) => (if (x == y) then (do let __k_arg_2 ← (KayoLift.kLift (KayoInt.kAdd i (1 : UInt64))); (__kayo_req_str_lt_from a b __k_arg_2 (Option.some __dec))) else (pure (decide (x < y))))))))))
def kayo_str_lt_from_body : kayo_str_lt_fromIn → KayoBody kayo_str_lt_fromIn kayo_str_lt_fromOut Empty kayo_str_lt_fromOut
  | .call_str_lt_from a b i __prev => do let v ← __kayo_body_str_lt_from a b i __prev; pure (.ret_str_lt_from v)
def kayo_str_lt_from_step (r : kayo_str_lt_fromIn → Outcome kayo_str_lt_fromOut) (s : kayo_str_lt_fromIn) := (kayo_str_lt_from_body s).run r
theorem kayo_str_lt_from_fuel_mono : FuelMono (runFuel kayo_str_lt_from_step) :=
  runFuel_mono_of_step_mono _ (KayoBody.mono kayo_str_lt_from_body)
def __kayo_worker_str_lt_from (fuel : Nat) (a : String) (b : String) (i : UInt64) (__prev : Option Int) : Outcome Bool := do
  match ← runFuel kayo_str_lt_from_step fuel (.call_str_lt_from a b i __prev) with
  | .ret_str_lt_from v => pure v
  | _ => .refused (String.ofList ['i','n','v','a','l','i','d','-','d','i','s','p','a','t','c','h'])
def __kayo_fn_str_lt_from_fuel (fuel : Nat) (a : String) (b : String) (i : UInt64) : Outcome Bool := __kayo_worker_str_lt_from fuel a b i Option.none
def __kayo_fn_str_lt_from (a : String) (b : String) (i : UInt64) : Outcome Bool := __kayo_fn_str_lt_from_fuel defaultFuel a b i
end
@[expose] def __kayo_fn_str_lt (a : String) (b : String) : Outcome Bool :=
  ((KayoBody.lift (__kayo_fn_str_lt_from a b (0 : UInt64))) : KayoBody Unit Unit Empty Bool).run (fun _ => .timeout)
@[expose] def __kayo_fn_unwrap_or {T : Type} [BEq T] [KayoCanon T] [KayoKeyOrd T] [KayoCmp T] (o : (Option T)) (d : T) : T :=
  (match o with | (Option.some v) => v | Option.none => d)
@[expose] def __kayo_fn_join (xs : (List String)) (sep : String) : KayoRes String :=
  (match xs with | [] => (pure "") | (x :: rest) => (do let __k_fl_0 ← (pure rest); let __k_fi_1 ← (pure x); __k_fl_0.foldlM (fun acc y => (pure (KayoConcat.kConcat (KayoConcat.kConcat acc sep) y))) __k_fi_1))
@[expose] def __kayo_fn_insert_sorted_uniq (x : String) (xs : (List String)) : Outcome (List String) :=
  ((match xs with | [] => (pure [x]) | (y :: rest) => (if (x == y) then (pure xs) else (do let __k_if_0 ← (KayoBody.lift (__kayo_fn_str_lt x y)); if __k_if_0 then (pure ([x] ++ xs)) else (do let __k_b_1 ← (KayoBody.lift (__kayo_fn_insert_sorted_uniq x rest)); pure ([y] ++ __k_b_1))))) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)
@[expose] def __kayo_fn_sort_uniq (xs : (List String)) : Outcome (List String) :=
  ((do let __k_fl_0 ← (pure xs); let __k_fi_1 ← (pure ([] : List String)); __k_fl_0.foldlM (fun acc x => (KayoBody.lift (__kayo_fn_insert_sorted_uniq x acc))) __k_fi_1) : KayoBody Unit Unit Empty (List String)).run (fun _ => .timeout)

end KayoSpec
