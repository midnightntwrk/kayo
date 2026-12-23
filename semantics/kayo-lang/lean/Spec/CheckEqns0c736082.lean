module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_check_written_nats_zero (ts : (List KType)) :
    __kayo_fn_v2_check_written_nats_fuel 0 ts = .timeout := rfl

theorem v2_check_written_nats_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_written_nats_step (__k + 1) (.call_v2_check_written_nats ts) =
      tagOutcome kayo_v2_check_written_natsOut.ret_v2_check_written_nats (KayoProg.run (__kayo_body_v2_check_written_nats ts) (runFuel kayo_v2_check_written_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_check_written_nats ts) (runFuel kayo_v2_check_written_nats_step __k) kayo_v2_check_written_natsOut.ret_v2_check_written_nats

theorem v2_check_written_nats_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_v2_check_written_nats_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_check_written_nats ts) (runFuel kayo_v2_check_written_nats_step __k) := by
  unfold __kayo_fn_v2_check_written_nats_fuel
  rw [v2_check_written_nats_raw_succ]
  cases KayoProg.run (__kayo_body_v2_check_written_nats ts) (runFuel kayo_v2_check_written_nats_step __k) <;> rfl

theorem v2_check_written_nats_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_v2_check_written_nats_step __k (.call_v2_check_written_nats ts) = tagOutcome kayo_v2_check_written_natsOut.ret_v2_check_written_nats (__kayo_fn_v2_check_written_nats_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_check_written_nats_raw_succ, v2_check_written_nats_succ]

theorem v2_check_written_nats_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_v2_check_written_natsOut)
    (__h : runFuel kayo_v2_check_written_nats_step __k (.call_v2_check_written_nats ts) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_check_written_nats __v ∧ __kayo_fn_v2_check_written_nats_fuel __k ts = .ok __v := by
  rw [v2_check_written_nats_dispatch] at __h
  cases __r : __kayo_fn_v2_check_written_nats_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_check_written_nats_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_v2_check_written_nats (ε := ε) ts) (runFuel kayo_v2_check_written_nats_step __k) =
      match __kayo_fn_v2_check_written_nats_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_check_written_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_check_written_nats_dispatch]
  cases __kayo_fn_v2_check_written_nats_fuel __k ts <;> rfl

theorem v2_check_written_nats_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_v2_check_written_nats (ε := Empty) ts) (runFuel kayo_v2_check_written_nats_step __k) = __kayo_fn_v2_check_written_nats_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_check_written_nats_request_eval]
  cases __kayo_fn_v2_check_written_nats_fuel __k ts <;> rfl


theorem desugar_machine_items_pipes_zero (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel 0 items = .timeout := rfl

theorem desugar_machine_items_pipes_raw_succ (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step (__k + 1) (.call_desugar_machine_items_pipes items) =
      tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes

theorem desugar_machine_items_pipes_succ (__k : Nat) (items : (List KMachineItem)) :
    __kayo_fn_desugar_machine_items_pipes_fuel (__k + 1) items = KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_machine_items_pipes_fuel
  rw [desugar_machine_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_machine_items_pipes items) (runFuel kayo_desugar_machine_items_pipes_step __k) <;> rfl

theorem desugar_machine_items_pipes_dispatch (__k : Nat) (items : (List KMachineItem)) :
    runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = tagOutcome kayo_desugar_machine_items_pipesOut.ret_desugar_machine_items_pipes (__kayo_fn_desugar_machine_items_pipes_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_machine_items_pipes_raw_succ, desugar_machine_items_pipes_succ]

theorem desugar_machine_items_pipes_return_tag (__k : Nat) (items : (List KMachineItem)) (__out : kayo_desugar_machine_items_pipesOut)
    (__h : runFuel kayo_desugar_machine_items_pipes_step __k (.call_desugar_machine_items_pipes items) = .ok __out) :
    ∃ __v : (Except String (List KMachineItem)), __out = .ret_desugar_machine_items_pipes __v ∧ __kayo_fn_desugar_machine_items_pipes_fuel __k items = .ok __v := by
  rw [desugar_machine_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_machine_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.eval (__kayo_req_desugar_machine_items_pipes (ε := ε) items) (runFuel kayo_desugar_machine_items_pipes_step __k) =
      match __kayo_fn_desugar_machine_items_pipes_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_machine_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_machine_items_pipes_dispatch]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl

theorem desugar_machine_items_pipes_request_run (__k : Nat) (items : (List KMachineItem)) :
    KayoProg.run (__kayo_req_desugar_machine_items_pipes (ε := Empty) items) (runFuel kayo_desugar_machine_items_pipes_step __k) = __kayo_fn_desugar_machine_items_pipes_fuel __k items := by
  unfold KayoProg.run
  rw [desugar_machine_items_pipes_request_eval]
  cases __kayo_fn_desugar_machine_items_pipes_fuel __k items <;> rfl


theorem try_ok_tape_or_inits_zero (xs : (List KTapeOrInit)) :
    __kayo_fn_try_ok_tape_or_inits_fuel 0 xs = .timeout := rfl

theorem try_ok_tape_or_inits_raw_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_try_ok_tape_or_inits_step (__k + 1) (.call_try_ok_tape_or_inits xs) =
      tagOutcome kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits (KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits

theorem try_ok_tape_or_inits_succ (__k : Nat) (xs : (List KTapeOrInit)) :
    __kayo_fn_try_ok_tape_or_inits_fuel (__k + 1) xs = KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) := by
  unfold __kayo_fn_try_ok_tape_or_inits_fuel
  rw [try_ok_tape_or_inits_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_or_inits xs) (runFuel kayo_try_ok_tape_or_inits_step __k) <;> rfl

theorem try_ok_tape_or_inits_dispatch (__k : Nat) (xs : (List KTapeOrInit)) :
    runFuel kayo_try_ok_tape_or_inits_step __k (.call_try_ok_tape_or_inits xs) = tagOutcome kayo_try_ok_tape_or_initsOut.ret_try_ok_tape_or_inits (__kayo_fn_try_ok_tape_or_inits_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_or_inits_raw_succ, try_ok_tape_or_inits_succ]

theorem try_ok_tape_or_inits_return_tag (__k : Nat) (xs : (List KTapeOrInit)) (__out : kayo_try_ok_tape_or_initsOut)
    (__h : runFuel kayo_try_ok_tape_or_inits_step __k (.call_try_ok_tape_or_inits xs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_or_inits __v ∧ __kayo_fn_try_ok_tape_or_inits_fuel __k xs = .ok __v := by
  rw [try_ok_tape_or_inits_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_or_inits_request_eval {ε : Type} (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.eval (__kayo_req_try_ok_tape_or_inits (ε := ε) xs) (runFuel kayo_try_ok_tape_or_inits_step __k) =
      match __kayo_fn_try_ok_tape_or_inits_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_or_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_or_inits_dispatch]
  cases __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rfl

theorem try_ok_tape_or_inits_request_run (__k : Nat) (xs : (List KTapeOrInit)) :
    KayoProg.run (__kayo_req_try_ok_tape_or_inits (ε := Empty) xs) (runFuel kayo_try_ok_tape_or_inits_step __k) = __kayo_fn_try_ok_tape_or_inits_fuel __k xs := by
  unfold KayoProg.run
  rw [try_ok_tape_or_inits_request_eval]
  cases __kayo_fn_try_ok_tape_or_inits_fuel __k xs <;> rfl


theorem v2_rule_names_zero (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel 0 r acc = .timeout := rfl

theorem v2_rule_names_raw_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step (__k + 1) (.call_v2_rule_names r acc) =
      tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) kayo_v2_rule_namesOut.ret_v2_rule_names

theorem v2_rule_names_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel (__k + 1) r acc = KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) := by
  unfold __kayo_fn_v2_rule_names_fuel
  rw [v2_rule_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) <;> rfl

theorem v2_rule_names_dispatch (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (__kayo_fn_v2_rule_names_fuel __k r acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_rule_names_raw_succ, v2_rule_names_succ]

theorem v2_rule_names_return_tag (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) (__out : kayo_v2_rule_namesOut)
    (__h : runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_rule_names __v ∧ __kayo_fn_v2_rule_names_fuel __k r acc = .ok __v := by
  rw [v2_rule_names_dispatch] at __h
  cases __r : __kayo_fn_v2_rule_names_fuel __k r acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_rule_names_request_eval {ε : Type} (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_rule_names (ε := ε) r acc) (runFuel kayo_v2_rule_names_step __k) =
      match __kayo_fn_v2_rule_names_fuel __k r acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_rule_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_rule_names_dispatch]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl

theorem v2_rule_names_request_run (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_rule_names (ε := Empty) r acc) (runFuel kayo_v2_rule_names_step __k) = __kayo_fn_v2_rule_names_fuel __k r acc := by
  unfold KayoProg.run
  rw [v2_rule_names_request_eval]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl


theorem try_ok_law_zero (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel 0 l = .timeout := rfl

theorem try_ok_law_raw_succ (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step (__k + 1) (.call_try_ok_law l) =
      tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) kayo_try_ok_lawOut.ret_try_ok_law

theorem try_ok_law_succ (__k : Nat) (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel (__k + 1) l = KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) := by
  unfold __kayo_fn_try_ok_law_fuel
  rw [try_ok_law_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) <;> rfl

theorem try_ok_law_dispatch (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (__kayo_fn_try_ok_law_fuel __k l) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_law_raw_succ, try_ok_law_succ]

theorem try_ok_law_return_tag (__k : Nat) (l : KLawDecl) (__out : kayo_try_ok_lawOut)
    (__h : runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_law __v ∧ __kayo_fn_try_ok_law_fuel __k l = .ok __v := by
  rw [try_ok_law_dispatch] at __h
  cases __r : __kayo_fn_try_ok_law_fuel __k l <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_law_request_eval {ε : Type} (__k : Nat) (l : KLawDecl) :
    KayoProg.eval (__kayo_req_try_ok_law (ε := ε) l) (runFuel kayo_try_ok_law_step __k) =
      match __kayo_fn_try_ok_law_fuel __k l with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_law KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_law_dispatch]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl

theorem try_ok_law_request_run (__k : Nat) (l : KLawDecl) :
    KayoProg.run (__kayo_req_try_ok_law (ε := Empty) l) (runFuel kayo_try_ok_law_step __k) = __kayo_fn_try_ok_law_fuel __k l := by
  unfold KayoProg.run
  rw [try_ok_law_request_eval]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl


end KayoSpec
