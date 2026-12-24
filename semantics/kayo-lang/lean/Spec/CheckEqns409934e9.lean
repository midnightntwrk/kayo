module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_normal_type_zero (t : KType) :
    __kayo_fn_v2_normal_type_fuel 0 t = .timeout := rfl

theorem v2_normal_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_type t) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_type

theorem v2_normal_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_normal_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_type_fuel
  rw [v2_normal_type_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_type t) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_type (__kayo_fn_v2_normal_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_type_raw_succ, v2_normal_type_succ]

theorem v2_normal_type_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_type t) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_normal_type __v ∧ __kayo_fn_v2_normal_type_fuel __k t = .ok __v := by
  rw [v2_normal_type_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_normal_type (ε := ε) t) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_type_dispatch]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl

theorem v2_normal_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_normal_type (ε := Empty) t) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_type_fuel __k t := by
  unfold KayoProg.run
  rw [v2_normal_type_request_eval]
  cases __kayo_fn_v2_normal_type_fuel __k t <;> rfl


theorem v2_normal_types_zero (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel 0 ts = .timeout := rfl

theorem v2_normal_types_raw_succ (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step (__k + 1) (.call_v2_normal_types ts) =
      tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) kayo_v2_normal_typeOut.ret_v2_normal_types

theorem v2_normal_types_succ (__k : Nat) (ts : KTypeList) :
    __kayo_fn_v2_normal_types_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) := by
  unfold __kayo_fn_v2_normal_types_fuel
  rw [v2_normal_types_raw_succ]
  cases KayoProg.run (__kayo_body_v2_normal_types ts) (runFuel kayo_v2_normal_type_step __k) <;> rfl

theorem v2_normal_types_dispatch (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = tagOutcome kayo_v2_normal_typeOut.ret_v2_normal_types (__kayo_fn_v2_normal_types_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_normal_types_raw_succ, v2_normal_types_succ]

theorem v2_normal_types_return_tag (__k : Nat) (ts : KTypeList) (__out : kayo_v2_normal_typeOut)
    (__h : runFuel kayo_v2_normal_type_step __k (.call_v2_normal_types ts) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_normal_types __v ∧ __kayo_fn_v2_normal_types_fuel __k ts = .ok __v := by
  rw [v2_normal_types_dispatch] at __h
  cases __r : __kayo_fn_v2_normal_types_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_normal_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) :
    KayoProg.eval (__kayo_req_v2_normal_types (ε := ε) ts) (runFuel kayo_v2_normal_type_step __k) =
      match __kayo_fn_v2_normal_types_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_normal_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_normal_types_dispatch]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl

theorem v2_normal_types_request_run (__k : Nat) (ts : KTypeList) :
    KayoProg.run (__kayo_req_v2_normal_types (ε := Empty) ts) (runFuel kayo_v2_normal_type_step __k) = __kayo_fn_v2_normal_types_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_normal_types_request_eval]
  cases __kayo_fn_v2_normal_types_fuel __k ts <;> rfl


theorem v2_is_nat_arg_zero (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_arg_raw_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step (__k + 1) (.call_v2_is_nat_arg t consts) =
      tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) kayo_v2_is_nat_argOut.ret_v2_is_nat_arg

theorem v2_is_nat_arg_succ (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_is_nat_arg_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) := by
  unfold __kayo_fn_v2_is_nat_arg_fuel
  rw [v2_is_nat_arg_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) <;> rfl

theorem v2_is_nat_arg_dispatch (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (__kayo_fn_v2_is_nat_arg_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_arg_raw_succ, v2_is_nat_arg_succ]

theorem v2_is_nat_arg_return_tag (__k : Nat) (t : KType) (consts : (KayoMap String Int)) (__out : kayo_v2_is_nat_argOut)
    (__h : runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_arg __v ∧ __kayo_fn_v2_is_nat_arg_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_arg_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_arg_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_is_nat_arg (ε := ε) t consts) (runFuel kayo_v2_is_nat_arg_step __k) =
      match __kayo_fn_v2_is_nat_arg_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_arg_dispatch]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl

theorem v2_is_nat_arg_request_run (__k : Nat) (t : KType) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_is_nat_arg (ε := Empty) t consts) (runFuel kayo_v2_is_nat_arg_step __k) = __kayo_fn_v2_is_nat_arg_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_arg_request_eval]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl


theorem v2_reach_zero (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel 0 todo g seen = .timeout := rfl

theorem v2_reach_raw_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step (__k + 1) (.call_v2_reach todo g seen) =
      tagOutcome kayo_v2_reachOut.ret_v2_reach (KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) kayo_v2_reachOut.ret_v2_reach

theorem v2_reach_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) := by
  unfold __kayo_fn_v2_reach_fuel
  rw [v2_reach_raw_succ]
  cases KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) <;> rfl

theorem v2_reach_dispatch (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = tagOutcome kayo_v2_reachOut.ret_v2_reach (__kayo_fn_v2_reach_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_reach_raw_succ, v2_reach_succ]

theorem v2_reach_return_tag (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) (__out : kayo_v2_reachOut)
    (__h : runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_reach __v ∧ __kayo_fn_v2_reach_fuel __k todo g seen = .ok __v := by
  rw [v2_reach_dispatch] at __h
  cases __r : __kayo_fn_v2_reach_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_reach_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_reach (ε := ε) todo g seen) (runFuel kayo_v2_reach_step __k) =
      match __kayo_fn_v2_reach_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_reach_dispatch]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl

theorem v2_reach_request_run (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_reach (ε := Empty) todo g seen) (runFuel kayo_v2_reach_step __k) = __kayo_fn_v2_reach_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_reach_request_eval]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl


end KayoSpec
