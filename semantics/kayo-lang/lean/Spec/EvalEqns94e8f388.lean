module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem mark_self_tail_block_zero (f : String) (b : KBlock) :
    __kayo_fn_mark_self_tail_block_fuel 0 f b = .timeout := rfl

theorem mark_self_tail_block_raw_succ (__k : Nat) (f : String) (b : KBlock) :
    runFuel kayo_mark_self_tail_block_step (__k + 1) (.call_mark_self_tail_block f b) =
      tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_block (KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) kayo_mark_self_tail_blockOut.ret_mark_self_tail_block

theorem mark_self_tail_block_succ (__k : Nat) (f : String) (b : KBlock) :
    __kayo_fn_mark_self_tail_block_fuel (__k + 1) f b = KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) := by
  unfold __kayo_fn_mark_self_tail_block_fuel
  rw [mark_self_tail_block_raw_succ]
  cases KayoProg.run (__kayo_body_mark_self_tail_block f b) (runFuel kayo_mark_self_tail_block_step __k) <;> rfl

theorem mark_self_tail_block_dispatch (__k : Nat) (f : String) (b : KBlock) :
    runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_block f b) = tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_block (__kayo_fn_mark_self_tail_block_fuel __k f b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mark_self_tail_block_raw_succ, mark_self_tail_block_succ]

theorem mark_self_tail_block_return_tag (__k : Nat) (f : String) (b : KBlock) (__out : kayo_mark_self_tail_blockOut)
    (__h : runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_block f b) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_mark_self_tail_block __v ∧ __kayo_fn_mark_self_tail_block_fuel __k f b = .ok __v := by
  rw [mark_self_tail_block_dispatch] at __h
  cases __r : __kayo_fn_mark_self_tail_block_fuel __k f b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mark_self_tail_block_request_eval {ε : Type} (__k : Nat) (f : String) (b : KBlock) :
    KayoProg.eval (__kayo_req_mark_self_tail_block (ε := ε) f b) (runFuel kayo_mark_self_tail_block_step __k) =
      match __kayo_fn_mark_self_tail_block_fuel __k f b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mark_self_tail_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mark_self_tail_block_dispatch]
  cases __kayo_fn_mark_self_tail_block_fuel __k f b <;> rfl

theorem mark_self_tail_block_request_run (__k : Nat) (f : String) (b : KBlock) :
    KayoProg.run (__kayo_req_mark_self_tail_block (ε := Empty) f b) (runFuel kayo_mark_self_tail_block_step __k) = __kayo_fn_mark_self_tail_block_fuel __k f b := by
  unfold KayoProg.run
  rw [mark_self_tail_block_request_eval]
  cases __kayo_fn_mark_self_tail_block_fuel __k f b <;> rfl


theorem mark_self_tail_expr_zero (f : String) (e : KExpr) :
    __kayo_fn_mark_self_tail_expr_fuel 0 f e = .timeout := rfl

theorem mark_self_tail_expr_raw_succ (__k : Nat) (f : String) (e : KExpr) :
    runFuel kayo_mark_self_tail_block_step (__k + 1) (.call_mark_self_tail_expr f e) =
      tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr (KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr

theorem mark_self_tail_expr_succ (__k : Nat) (f : String) (e : KExpr) :
    __kayo_fn_mark_self_tail_expr_fuel (__k + 1) f e = KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) := by
  unfold __kayo_fn_mark_self_tail_expr_fuel
  rw [mark_self_tail_expr_raw_succ]
  cases KayoProg.run (__kayo_body_mark_self_tail_expr f e) (runFuel kayo_mark_self_tail_block_step __k) <;> rfl

theorem mark_self_tail_expr_dispatch (__k : Nat) (f : String) (e : KExpr) :
    runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_expr f e) = tagOutcome kayo_mark_self_tail_blockOut.ret_mark_self_tail_expr (__kayo_fn_mark_self_tail_expr_fuel __k f e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mark_self_tail_expr_raw_succ, mark_self_tail_expr_succ]

theorem mark_self_tail_expr_return_tag (__k : Nat) (f : String) (e : KExpr) (__out : kayo_mark_self_tail_blockOut)
    (__h : runFuel kayo_mark_self_tail_block_step __k (.call_mark_self_tail_expr f e) = .ok __out) :
    ∃ __v : KExpr, __out = .ret_mark_self_tail_expr __v ∧ __kayo_fn_mark_self_tail_expr_fuel __k f e = .ok __v := by
  rw [mark_self_tail_expr_dispatch] at __h
  cases __r : __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mark_self_tail_expr_request_eval {ε : Type} (__k : Nat) (f : String) (e : KExpr) :
    KayoProg.eval (__kayo_req_mark_self_tail_expr (ε := ε) f e) (runFuel kayo_mark_self_tail_block_step __k) =
      match __kayo_fn_mark_self_tail_expr_fuel __k f e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mark_self_tail_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mark_self_tail_expr_dispatch]
  cases __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rfl

theorem mark_self_tail_expr_request_run (__k : Nat) (f : String) (e : KExpr) :
    KayoProg.run (__kayo_req_mark_self_tail_expr (ε := Empty) f e) (runFuel kayo_mark_self_tail_block_step __k) = __kayo_fn_mark_self_tail_expr_fuel __k f e := by
  unfold KayoProg.run
  rw [mark_self_tail_expr_request_eval]
  cases __kayo_fn_mark_self_tail_expr_fuel __k f e <;> rfl


end KayoSpec
