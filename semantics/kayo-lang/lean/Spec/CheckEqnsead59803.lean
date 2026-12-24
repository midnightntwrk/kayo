module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem v2_args_match_zero (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_args_match_fuel 0 ps args consts = .timeout := rfl

theorem v2_args_match_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_args_match_step (__k + 1) (.call_v2_args_match ps args consts) =
      tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) kayo_v2_args_matchOut.ret_v2_args_match

theorem v2_args_match_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_args_match_fuel (__k + 1) ps args consts = KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) := by
  unfold __kayo_fn_v2_args_match_fuel
  rw [v2_args_match_raw_succ]
  cases KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) <;> rfl

theorem v2_args_match_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (__kayo_fn_v2_args_match_fuel __k ps args consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_args_match_raw_succ, v2_args_match_succ]

theorem v2_args_match_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) (__out : kayo_v2_args_matchOut)
    (__h : runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_args_match __v ∧ __kayo_fn_v2_args_match_fuel __k ps args consts = .ok __v := by
  rw [v2_args_match_dispatch] at __h
  cases __r : __kayo_fn_v2_args_match_fuel __k ps args consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_args_match_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_args_match (ε := ε) ps args consts) (runFuel kayo_v2_args_match_step __k) =
      match __kayo_fn_v2_args_match_fuel __k ps args consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_args_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_args_match_dispatch]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl

theorem v2_args_match_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_args_match (ε := Empty) ps args consts) (runFuel kayo_v2_args_match_step __k) = __kayo_fn_v2_args_match_fuel __k ps args consts := by
  unfold KayoProg.run
  rw [v2_args_match_request_eval]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl


end KayoSpec
