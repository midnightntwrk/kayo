module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem select_instance_zero (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    __kayo_fn_select_instance_fuel 0 ps ts outer = .timeout := rfl

theorem select_instance_raw_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    runFuel kayo_select_instance_step (__k + 1) (.call_select_instance ps ts outer) =
      tagOutcome kayo_select_instanceOut.ret_select_instance (KayoProg.run (__kayo_body_select_instance ps ts outer) (runFuel kayo_select_instance_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_select_instance ps ts outer) (runFuel kayo_select_instance_step __k) kayo_select_instanceOut.ret_select_instance

theorem select_instance_succ (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    __kayo_fn_select_instance_fuel (__k + 1) ps ts outer = KayoProg.run (__kayo_body_select_instance ps ts outer) (runFuel kayo_select_instance_step __k) := by
  unfold __kayo_fn_select_instance_fuel
  rw [select_instance_raw_succ]
  cases KayoProg.run (__kayo_body_select_instance ps ts outer) (runFuel kayo_select_instance_step __k) <;> rfl

theorem select_instance_dispatch (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    runFuel kayo_select_instance_step __k (.call_select_instance ps ts outer) = tagOutcome kayo_select_instanceOut.ret_select_instance (__kayo_fn_select_instance_fuel __k ps ts outer) := by
  cases __k with
  | zero => rfl
  | succ k => rw [select_instance_raw_succ, select_instance_succ]

theorem select_instance_return_tag (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) (__out : kayo_select_instanceOut)
    (__h : runFuel kayo_select_instance_step __k (.call_select_instance ps ts outer) = .ok __out) :
    ∃ __v : (Except String (KayoMap String KType)), __out = .ret_select_instance __v ∧ __kayo_fn_select_instance_fuel __k ps ts outer = .ok __v := by
  rw [select_instance_dispatch] at __h
  cases __r : __kayo_fn_select_instance_fuel __k ps ts outer <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem select_instance_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_select_instance (ε := ε) ps ts outer) (runFuel kayo_select_instance_step __k) =
      match __kayo_fn_select_instance_fuel __k ps ts outer with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_select_instance KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, select_instance_dispatch]
  cases __kayo_fn_select_instance_fuel __k ps ts outer <;> rfl

theorem select_instance_request_run (__k : Nat) (ps : (List KGenericParam)) (ts : (List KType)) (outer : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_select_instance (ε := Empty) ps ts outer) (runFuel kayo_select_instance_step __k) = __kayo_fn_select_instance_fuel __k ps ts outer := by
  unfold KayoProg.run
  rw [select_instance_request_eval]
  cases __kayo_fn_select_instance_fuel __k ps ts outer <;> rfl


theorem eval_consts_zero (items : (List KTopItem)) (w : EvalWorld) :
    __kayo_fn_eval_consts_fuel 0 items w = .timeout := rfl

theorem eval_consts_raw_succ (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) :
    runFuel kayo_eval_consts_step (__k + 1) (.call_eval_consts items w) =
      tagOutcome kayo_eval_constsOut.ret_eval_consts (KayoProg.run (__kayo_body_eval_consts items w) (runFuel kayo_eval_consts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_consts items w) (runFuel kayo_eval_consts_step __k) kayo_eval_constsOut.ret_eval_consts

theorem eval_consts_succ (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) :
    __kayo_fn_eval_consts_fuel (__k + 1) items w = KayoProg.run (__kayo_body_eval_consts items w) (runFuel kayo_eval_consts_step __k) := by
  unfold __kayo_fn_eval_consts_fuel
  rw [eval_consts_raw_succ]
  cases KayoProg.run (__kayo_body_eval_consts items w) (runFuel kayo_eval_consts_step __k) <;> rfl

theorem eval_consts_dispatch (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) :
    runFuel kayo_eval_consts_step __k (.call_eval_consts items w) = tagOutcome kayo_eval_constsOut.ret_eval_consts (__kayo_fn_eval_consts_fuel __k items w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_consts_raw_succ, eval_consts_succ]

theorem eval_consts_return_tag (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) (__out : kayo_eval_constsOut)
    (__h : runFuel kayo_eval_consts_step __k (.call_eval_consts items w) = .ok __out) :
    ∃ __v : (Except String EvalWorld), __out = .ret_eval_consts __v ∧ __kayo_fn_eval_consts_fuel __k items w = .ok __v := by
  rw [eval_consts_dispatch] at __h
  cases __r : __kayo_fn_eval_consts_fuel __k items w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_consts_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_consts (ε := ε) items w) (runFuel kayo_eval_consts_step __k) =
      match __kayo_fn_eval_consts_fuel __k items w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_consts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_consts_dispatch]
  cases __kayo_fn_eval_consts_fuel __k items w <;> rfl

theorem eval_consts_request_run (__k : Nat) (items : (List KTopItem)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_consts (ε := Empty) items w) (runFuel kayo_eval_consts_step __k) = __kayo_fn_eval_consts_fuel __k items w := by
  unfold KayoProg.run
  rw [eval_consts_request_eval]
  cases __kayo_fn_eval_consts_fuel __k items w <;> rfl


theorem eval_machine_or_compose_init_zero (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_eval_machine_or_compose_init_fuel 0 mname ts fm w = .timeout := rfl

theorem eval_machine_or_compose_init_raw_succ (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_eval_machine_or_compose_init_step (__k + 1) (.call_eval_machine_or_compose_init mname ts fm w) =
      tagOutcome kayo_eval_machine_or_compose_initOut.ret_eval_machine_or_compose_init (KayoProg.run (__kayo_body_eval_machine_or_compose_init mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_machine_or_compose_init mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k) kayo_eval_machine_or_compose_initOut.ret_eval_machine_or_compose_init

theorem eval_machine_or_compose_init_succ (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    __kayo_fn_eval_machine_or_compose_init_fuel (__k + 1) mname ts fm w = KayoProg.run (__kayo_body_eval_machine_or_compose_init mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k) := by
  unfold __kayo_fn_eval_machine_or_compose_init_fuel
  rw [eval_machine_or_compose_init_raw_succ]
  cases KayoProg.run (__kayo_body_eval_machine_or_compose_init mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k) <;> rfl

theorem eval_machine_or_compose_init_dispatch (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    runFuel kayo_eval_machine_or_compose_init_step __k (.call_eval_machine_or_compose_init mname ts fm w) = tagOutcome kayo_eval_machine_or_compose_initOut.ret_eval_machine_or_compose_init (__kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_machine_or_compose_init_raw_succ, eval_machine_or_compose_init_succ]

theorem eval_machine_or_compose_init_return_tag (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) (__out : kayo_eval_machine_or_compose_initOut)
    (__h : runFuel kayo_eval_machine_or_compose_init_step __k (.call_eval_machine_or_compose_init mname ts fm w) = .ok __out) :
    ∃ __v : EvalFlow, __out = .ret_eval_machine_or_compose_init __v ∧ __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w = .ok __v := by
  rw [eval_machine_or_compose_init_dispatch] at __h
  cases __r : __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_machine_or_compose_init_request_eval {ε : Type} (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.eval (__kayo_req_eval_machine_or_compose_init (ε := ε) mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k) =
      match __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_machine_or_compose_init KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_machine_or_compose_init_dispatch]
  cases __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w <;> rfl

theorem eval_machine_or_compose_init_request_run (__k : Nat) (mname : String) (ts : (List KType)) (fm : (KayoMap String KVal)) (w : EvalWorld) :
    KayoProg.run (__kayo_req_eval_machine_or_compose_init (ε := Empty) mname ts fm w) (runFuel kayo_eval_machine_or_compose_init_step __k) = __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w := by
  unfold KayoProg.run
  rw [eval_machine_or_compose_init_request_eval]
  cases __kayo_fn_eval_machine_or_compose_init_fuel __k mname ts fm w <;> rfl


end KayoSpec
