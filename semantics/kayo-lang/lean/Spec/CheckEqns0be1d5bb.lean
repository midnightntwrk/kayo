module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem open_type_zero (t : KType) (name : String) :
    __kayo_fn_open_type_fuel 0 t name = .timeout := rfl

theorem open_type_raw_succ (__k : Nat) (t : KType) (name : String) :
    runFuel kayo_open_type_step (__k + 1) (.call_open_type t name) =
      tagOutcome kayo_open_typeOut.ret_open_type (KayoProg.run (__kayo_body_open_type t name) (runFuel kayo_open_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_type t name) (runFuel kayo_open_type_step __k) kayo_open_typeOut.ret_open_type

theorem open_type_succ (__k : Nat) (t : KType) (name : String) :
    __kayo_fn_open_type_fuel (__k + 1) t name = KayoProg.run (__kayo_body_open_type t name) (runFuel kayo_open_type_step __k) := by
  unfold __kayo_fn_open_type_fuel
  rw [open_type_raw_succ]
  cases KayoProg.run (__kayo_body_open_type t name) (runFuel kayo_open_type_step __k) <;> rfl

theorem open_type_dispatch (__k : Nat) (t : KType) (name : String) :
    runFuel kayo_open_type_step __k (.call_open_type t name) = tagOutcome kayo_open_typeOut.ret_open_type (__kayo_fn_open_type_fuel __k t name) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_type_raw_succ, open_type_succ]

theorem open_type_return_tag (__k : Nat) (t : KType) (name : String) (__out : kayo_open_typeOut)
    (__h : runFuel kayo_open_type_step __k (.call_open_type t name) = .ok __out) :
    ∃ __v : KType, __out = .ret_open_type __v ∧ __kayo_fn_open_type_fuel __k t name = .ok __v := by
  rw [open_type_dispatch] at __h
  cases __r : __kayo_fn_open_type_fuel __k t name <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_type_request_eval {ε : Type} (__k : Nat) (t : KType) (name : String) :
    KayoProg.eval (__kayo_req_open_type (ε := ε) t name) (runFuel kayo_open_type_step __k) =
      match __kayo_fn_open_type_fuel __k t name with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_type_dispatch]
  cases __kayo_fn_open_type_fuel __k t name <;> rfl

theorem open_type_request_run (__k : Nat) (t : KType) (name : String) :
    KayoProg.run (__kayo_req_open_type (ε := Empty) t name) (runFuel kayo_open_type_step __k) = __kayo_fn_open_type_fuel __k t name := by
  unfold KayoProg.run
  rw [open_type_request_eval]
  cases __kayo_fn_open_type_fuel __k t name <;> rfl


theorem open_types_zero (ts : (List KType)) (name : String) (i : Int) :
    __kayo_fn_open_types_fuel 0 ts name i = .timeout := rfl

theorem open_types_raw_succ (__k : Nat) (ts : (List KType)) (name : String) (i : Int) :
    runFuel kayo_open_type_step (__k + 1) (.call_open_types ts name i) =
      tagOutcome kayo_open_typeOut.ret_open_types (KayoProg.run (__kayo_body_open_types ts name i) (runFuel kayo_open_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_open_types ts name i) (runFuel kayo_open_type_step __k) kayo_open_typeOut.ret_open_types

theorem open_types_succ (__k : Nat) (ts : (List KType)) (name : String) (i : Int) :
    __kayo_fn_open_types_fuel (__k + 1) ts name i = KayoProg.run (__kayo_body_open_types ts name i) (runFuel kayo_open_type_step __k) := by
  unfold __kayo_fn_open_types_fuel
  rw [open_types_raw_succ]
  cases KayoProg.run (__kayo_body_open_types ts name i) (runFuel kayo_open_type_step __k) <;> rfl

theorem open_types_dispatch (__k : Nat) (ts : (List KType)) (name : String) (i : Int) :
    runFuel kayo_open_type_step __k (.call_open_types ts name i) = tagOutcome kayo_open_typeOut.ret_open_types (__kayo_fn_open_types_fuel __k ts name i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [open_types_raw_succ, open_types_succ]

theorem open_types_return_tag (__k : Nat) (ts : (List KType)) (name : String) (i : Int) (__out : kayo_open_typeOut)
    (__h : runFuel kayo_open_type_step __k (.call_open_types ts name i) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_open_types __v ∧ __kayo_fn_open_types_fuel __k ts name i = .ok __v := by
  rw [open_types_dispatch] at __h
  cases __r : __kayo_fn_open_types_fuel __k ts name i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem open_types_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (name : String) (i : Int) :
    KayoProg.eval (__kayo_req_open_types (ε := ε) ts name i) (runFuel kayo_open_type_step __k) =
      match __kayo_fn_open_types_fuel __k ts name i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_open_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, open_types_dispatch]
  cases __kayo_fn_open_types_fuel __k ts name i <;> rfl

theorem open_types_request_run (__k : Nat) (ts : (List KType)) (name : String) (i : Int) :
    KayoProg.run (__kayo_req_open_types (ε := Empty) ts name i) (runFuel kayo_open_type_step __k) = __kayo_fn_open_types_fuel __k ts name i := by
  unfold KayoProg.run
  rw [open_types_request_eval]
  cases __kayo_fn_open_types_fuel __k ts name i <;> rfl


theorem v2_nat_differences_zero (t : KType) :
    __kayo_fn_v2_nat_differences_fuel 0 t = .timeout := rfl

theorem v2_nat_differences_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_differences_step (__k + 1) (.call_v2_nat_differences t) =
      tagOutcome kayo_v2_nat_differencesOut.ret_v2_nat_differences (KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) kayo_v2_nat_differencesOut.ret_v2_nat_differences

theorem v2_nat_differences_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_differences_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) := by
  unfold __kayo_fn_v2_nat_differences_fuel
  rw [v2_nat_differences_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_differences t) (runFuel kayo_v2_nat_differences_step __k) <;> rfl

theorem v2_nat_differences_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_differences_step __k (.call_v2_nat_differences t) = tagOutcome kayo_v2_nat_differencesOut.ret_v2_nat_differences (__kayo_fn_v2_nat_differences_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_differences_raw_succ, v2_nat_differences_succ]

theorem v2_nat_differences_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_differencesOut)
    (__h : runFuel kayo_v2_nat_differences_step __k (.call_v2_nat_differences t) = .ok __out) :
    ∃ __v : (List NatForm_m5check), __out = .ret_v2_nat_differences __v ∧ __kayo_fn_v2_nat_differences_fuel __k t = .ok __v := by
  rw [v2_nat_differences_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_differences_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_differences_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_differences (ε := ε) t) (runFuel kayo_v2_nat_differences_step __k) =
      match __kayo_fn_v2_nat_differences_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_differences KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_differences_dispatch]
  cases __kayo_fn_v2_nat_differences_fuel __k t <;> rfl

theorem v2_nat_differences_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_differences (ε := Empty) t) (runFuel kayo_v2_nat_differences_step __k) = __kayo_fn_v2_nat_differences_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_differences_request_eval]
  cases __kayo_fn_v2_nat_differences_fuel __k t <;> rfl


theorem v2_type_names_zero (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel 0 t acc = .timeout := rfl

theorem v2_type_names_raw_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step (__k + 1) (.call_v2_type_names t acc) =
      tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) kayo_v2_type_namesOut.ret_v2_type_names

theorem v2_type_names_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) := by
  unfold __kayo_fn_v2_type_names_fuel
  rw [v2_type_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) <;> rfl

theorem v2_type_names_dispatch (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (__kayo_fn_v2_type_names_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_names_raw_succ, v2_type_names_succ]

theorem v2_type_names_return_tag (__k : Nat) (t : KType) (acc : (KayoSet String)) (__out : kayo_v2_type_namesOut)
    (__h : runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_type_names __v ∧ __kayo_fn_v2_type_names_fuel __k t acc = .ok __v := by
  rw [v2_type_names_dispatch] at __h
  cases __r : __kayo_fn_v2_type_names_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_names_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_type_names (ε := ε) t acc) (runFuel kayo_v2_type_names_step __k) =
      match __kayo_fn_v2_type_names_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_names_dispatch]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl

theorem v2_type_names_request_run (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_type_names (ε := Empty) t acc) (runFuel kayo_v2_type_names_step __k) = __kayo_fn_v2_type_names_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_names_request_eval]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl


end KayoSpec
