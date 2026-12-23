module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_types_and_guards_zero (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel 0 ds env gctx cur_nt_ty = .timeout := rfl

theorem check_grammar_types_and_guards_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step (__k + 1) (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) =
      tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards

theorem check_grammar_types_and_guards_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    __kayo_fn_check_grammar_types_and_guards_fuel (__k + 1) ds env gctx cur_nt_ty = KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) := by
  unfold __kayo_fn_check_grammar_types_and_guards_fuel
  rw [check_grammar_types_and_guards_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_types_and_guards ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) <;> rfl

theorem check_grammar_types_and_guards_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = tagOutcome kayo_check_grammar_types_and_guardsOut.ret_check_grammar_types_and_guards (__kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_types_and_guards_raw_succ, check_grammar_types_and_guards_succ]

theorem check_grammar_types_and_guards_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) (__out : kayo_check_grammar_types_and_guardsOut)
    (__h : runFuel kayo_check_grammar_types_and_guards_step __k (.call_check_grammar_types_and_guards ds env gctx cur_nt_ty) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_types_and_guards __v ∧ __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty = .ok __v := by
  rw [check_grammar_types_and_guards_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_types_and_guards_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.eval (__kayo_req_check_grammar_types_and_guards (ε := ε) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) =
      match __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_types_and_guards KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_types_and_guards_dispatch]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl

theorem check_grammar_types_and_guards_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (env : CheckEnv) (gctx : GrammarCheckCtx) (cur_nt_ty : KType) :
    KayoProg.run (__kayo_req_check_grammar_types_and_guards (ε := Empty) ds env gctx cur_nt_ty) (runFuel kayo_check_grammar_types_and_guards_step __k) = __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty := by
  unfold KayoProg.run
  rw [check_grammar_types_and_guards_request_eval]
  cases __kayo_fn_check_grammar_types_and_guards_fuel __k ds env gctx cur_nt_ty <;> rfl


theorem v2_is_nat_arg_zero (t : KType) (consts : (KayoSet String)) :
    __kayo_fn_v2_is_nat_arg_fuel 0 t consts = .timeout := rfl

theorem v2_is_nat_arg_raw_succ (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    runFuel kayo_v2_is_nat_arg_step (__k + 1) (.call_v2_is_nat_arg t consts) =
      tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) kayo_v2_is_nat_argOut.ret_v2_is_nat_arg

theorem v2_is_nat_arg_succ (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    __kayo_fn_v2_is_nat_arg_fuel (__k + 1) t consts = KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) := by
  unfold __kayo_fn_v2_is_nat_arg_fuel
  rw [v2_is_nat_arg_raw_succ]
  cases KayoProg.run (__kayo_body_v2_is_nat_arg t consts) (runFuel kayo_v2_is_nat_arg_step __k) <;> rfl

theorem v2_is_nat_arg_dispatch (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = tagOutcome kayo_v2_is_nat_argOut.ret_v2_is_nat_arg (__kayo_fn_v2_is_nat_arg_fuel __k t consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_is_nat_arg_raw_succ, v2_is_nat_arg_succ]

theorem v2_is_nat_arg_return_tag (__k : Nat) (t : KType) (consts : (KayoSet String)) (__out : kayo_v2_is_nat_argOut)
    (__h : runFuel kayo_v2_is_nat_arg_step __k (.call_v2_is_nat_arg t consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_is_nat_arg __v ∧ __kayo_fn_v2_is_nat_arg_fuel __k t consts = .ok __v := by
  rw [v2_is_nat_arg_dispatch] at __h
  cases __r : __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_is_nat_arg_request_eval {ε : Type} (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_is_nat_arg (ε := ε) t consts) (runFuel kayo_v2_is_nat_arg_step __k) =
      match __kayo_fn_v2_is_nat_arg_fuel __k t consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_is_nat_arg KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_is_nat_arg_dispatch]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl

theorem v2_is_nat_arg_request_run (__k : Nat) (t : KType) (consts : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_is_nat_arg (ε := Empty) t consts) (runFuel kayo_v2_is_nat_arg_step __k) = __kayo_fn_v2_is_nat_arg_fuel __k t consts := by
  unfold KayoProg.run
  rw [v2_is_nat_arg_request_eval]
  cases __kayo_fn_v2_is_nat_arg_fuel __k t consts <;> rfl


theorem collect_machine_item_tape_names_zero (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel 0 mitems seen_groups acc = .timeout := rfl

theorem collect_machine_item_tape_names_raw_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step (__k + 1) (.call_collect_machine_item_tape_names mitems seen_groups acc) =
      tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names

theorem collect_machine_item_tape_names_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel (__k + 1) mitems seen_groups acc = KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) := by
  unfold __kayo_fn_collect_machine_item_tape_names_fuel
  rw [collect_machine_item_tape_names_raw_succ]
  cases KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) <;> rfl

theorem collect_machine_item_tape_names_dispatch (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (__kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_machine_item_tape_names_raw_succ, collect_machine_item_tape_names_succ]

theorem collect_machine_item_tape_names_return_tag (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) (__out : kayo_collect_machine_item_tape_namesOut)
    (__h : runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_collect_machine_item_tape_names __v ∧ __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc = .ok __v := by
  rw [collect_machine_item_tape_names_dispatch] at __h
  cases __r : __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_machine_item_tape_names_request_eval {ε : Type} (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.eval (__kayo_req_collect_machine_item_tape_names (ε := ε) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) =
      match __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_machine_item_tape_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_machine_item_tape_names_dispatch]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl

theorem collect_machine_item_tape_names_request_run (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.run (__kayo_req_collect_machine_item_tape_names (ε := Empty) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) = __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc := by
  unfold KayoProg.run
  rw [collect_machine_item_tape_names_request_eval]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl


end KayoSpec
