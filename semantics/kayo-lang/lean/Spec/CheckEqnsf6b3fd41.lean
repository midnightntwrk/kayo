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

theorem v2_find_tape_zero (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    __kayo_fn_v2_find_tape_fuel 0 ts x groups seen = .timeout := rfl

theorem v2_find_tape_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    runFuel kayo_v2_find_tape_step (__k + 1) (.call_v2_find_tape ts x groups seen) =
      tagOutcome kayo_v2_find_tapeOut.ret_v2_find_tape (KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) kayo_v2_find_tapeOut.ret_v2_find_tape

theorem v2_find_tape_succ (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    __kayo_fn_v2_find_tape_fuel (__k + 1) ts x groups seen = KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) := by
  unfold __kayo_fn_v2_find_tape_fuel
  rw [v2_find_tape_raw_succ]
  cases KayoProg.run (__kayo_body_v2_find_tape ts x groups seen) (runFuel kayo_v2_find_tape_step __k) <;> rfl

theorem v2_find_tape_dispatch (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    runFuel kayo_v2_find_tape_step __k (.call_v2_find_tape ts x groups seen) = tagOutcome kayo_v2_find_tapeOut.ret_v2_find_tape (__kayo_fn_v2_find_tape_fuel __k ts x groups seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_find_tape_raw_succ, v2_find_tape_succ]

theorem v2_find_tape_return_tag (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) (__out : kayo_v2_find_tapeOut)
    (__h : runFuel kayo_v2_find_tape_step __k (.call_v2_find_tape ts x groups seen) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_v2_find_tape __v ∧ __kayo_fn_v2_find_tape_fuel __k ts x groups seen = .ok __v := by
  rw [v2_find_tape_dispatch] at __h
  cases __r : __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_find_tape_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_find_tape (ε := ε) ts x groups seen) (runFuel kayo_v2_find_tape_step __k) =
      match __kayo_fn_v2_find_tape_fuel __k ts x groups seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_find_tape KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_find_tape_dispatch]
  cases __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rfl

theorem v2_find_tape_request_run (__k : Nat) (ts : (List KTapeDecl)) (x : String) (groups : (KayoMap String (List KTapeDecl))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_find_tape (ε := Empty) ts x groups seen) (runFuel kayo_v2_find_tape_step __k) = __kayo_fn_v2_find_tape_fuel __k ts x groups seen := by
  unfold KayoProg.run
  rw [v2_find_tape_request_eval]
  cases __kayo_fn_v2_find_tape_fuel __k ts x groups seen <;> rfl


theorem desugar_hook_binds_pipes_zero (hbs : (List KHookBind)) (cs : NatScope) :
    __kayo_fn_desugar_hook_binds_pipes_fuel 0 hbs cs = .timeout := rfl

theorem desugar_hook_binds_pipes_raw_succ (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) :
    runFuel kayo_desugar_hook_binds_pipes_step (__k + 1) (.call_desugar_hook_binds_pipes hbs cs) =
      tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_binds_pipes hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k) kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes

theorem desugar_hook_binds_pipes_succ (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) :
    __kayo_fn_desugar_hook_binds_pipes_fuel (__k + 1) hbs cs = KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_binds_pipes_fuel
  rw [desugar_hook_binds_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_binds_pipes hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k) <;> rfl

theorem desugar_hook_binds_pipes_dispatch (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) :
    runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs cs) = tagOutcome kayo_desugar_hook_binds_pipesOut.ret_desugar_hook_binds_pipes (__kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_binds_pipes_raw_succ, desugar_hook_binds_pipes_succ]

theorem desugar_hook_binds_pipes_return_tag (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) (__out : kayo_desugar_hook_binds_pipesOut)
    (__h : runFuel kayo_desugar_hook_binds_pipes_step __k (.call_desugar_hook_binds_pipes hbs cs) = .ok __out) :
    ∃ __v : (Except String (List KHookBind)), __out = .ret_desugar_hook_binds_pipes __v ∧ __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs = .ok __v := by
  rw [desugar_hook_binds_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_binds_pipes_request_eval {ε : Type} (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_hook_binds_pipes (ε := ε) hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k) =
      match __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_binds_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_binds_pipes_dispatch]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs <;> rfl

theorem desugar_hook_binds_pipes_request_run (__k : Nat) (hbs : (List KHookBind)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_hook_binds_pipes (ε := Empty) hbs cs) (runFuel kayo_desugar_hook_binds_pipes_step __k) = __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs := by
  unfold KayoProg.run
  rw [desugar_hook_binds_pipes_request_eval]
  cases __kayo_fn_desugar_hook_binds_pipes_fuel __k hbs cs <;> rfl


theorem desugar_grammar_items_pipes_zero (items : (List KGrammarItemDecl)) (cs : NatScope) :
    __kayo_fn_desugar_grammar_items_pipes_fuel 0 items cs = .timeout := rfl

theorem desugar_grammar_items_pipes_raw_succ (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) :
    runFuel kayo_desugar_grammar_items_pipes_step (__k + 1) (.call_desugar_grammar_items_pipes items cs) =
      tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (KayoProg.run (__kayo_body_desugar_grammar_items_pipes items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_items_pipes items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k) kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes

theorem desugar_grammar_items_pipes_succ (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) :
    __kayo_fn_desugar_grammar_items_pipes_fuel (__k + 1) items cs = KayoProg.run (__kayo_body_desugar_grammar_items_pipes items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_items_pipes_fuel
  rw [desugar_grammar_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_items_pipes items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k) <;> rfl

theorem desugar_grammar_items_pipes_dispatch (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) :
    runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items cs) = tagOutcome kayo_desugar_grammar_items_pipesOut.ret_desugar_grammar_items_pipes (__kayo_fn_desugar_grammar_items_pipes_fuel __k items cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_items_pipes_raw_succ, desugar_grammar_items_pipes_succ]

theorem desugar_grammar_items_pipes_return_tag (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) (__out : kayo_desugar_grammar_items_pipesOut)
    (__h : runFuel kayo_desugar_grammar_items_pipes_step __k (.call_desugar_grammar_items_pipes items cs) = .ok __out) :
    ∃ __v : (Except String (List KGrammarItemDecl)), __out = .ret_desugar_grammar_items_pipes __v ∧ __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs = .ok __v := by
  rw [desugar_grammar_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_items_pipes_request_eval {ε : Type} (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_grammar_items_pipes (ε := ε) items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k) =
      match __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_items_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs <;> rfl

theorem desugar_grammar_items_pipes_request_run (__k : Nat) (items : (List KGrammarItemDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_grammar_items_pipes (ε := Empty) items cs) (runFuel kayo_desugar_grammar_items_pipes_step __k) = __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs := by
  unfold KayoProg.run
  rw [desugar_grammar_items_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_items_pipes_fuel __k items cs <;> rfl


theorem evaluated_names_zero (it : KTopItem) :
    __kayo_fn_evaluated_names_fuel 0 it = .timeout := rfl

theorem evaluated_names_raw_succ (__k : Nat) (it : KTopItem) :
    runFuel kayo_evaluated_names_step (__k + 1) (.call_evaluated_names it) =
      tagOutcome kayo_evaluated_namesOut.ret_evaluated_names (KayoProg.run (__kayo_body_evaluated_names it) (runFuel kayo_evaluated_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_evaluated_names it) (runFuel kayo_evaluated_names_step __k) kayo_evaluated_namesOut.ret_evaluated_names

theorem evaluated_names_succ (__k : Nat) (it : KTopItem) :
    __kayo_fn_evaluated_names_fuel (__k + 1) it = KayoProg.run (__kayo_body_evaluated_names it) (runFuel kayo_evaluated_names_step __k) := by
  unfold __kayo_fn_evaluated_names_fuel
  rw [evaluated_names_raw_succ]
  cases KayoProg.run (__kayo_body_evaluated_names it) (runFuel kayo_evaluated_names_step __k) <;> rfl

theorem evaluated_names_dispatch (__k : Nat) (it : KTopItem) :
    runFuel kayo_evaluated_names_step __k (.call_evaluated_names it) = tagOutcome kayo_evaluated_namesOut.ret_evaluated_names (__kayo_fn_evaluated_names_fuel __k it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [evaluated_names_raw_succ, evaluated_names_succ]

theorem evaluated_names_return_tag (__k : Nat) (it : KTopItem) (__out : kayo_evaluated_namesOut)
    (__h : runFuel kayo_evaluated_names_step __k (.call_evaluated_names it) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_evaluated_names __v ∧ __kayo_fn_evaluated_names_fuel __k it = .ok __v := by
  rw [evaluated_names_dispatch] at __h
  cases __r : __kayo_fn_evaluated_names_fuel __k it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem evaluated_names_request_eval {ε : Type} (__k : Nat) (it : KTopItem) :
    KayoProg.eval (__kayo_req_evaluated_names (ε := ε) it) (runFuel kayo_evaluated_names_step __k) =
      match __kayo_fn_evaluated_names_fuel __k it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_evaluated_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, evaluated_names_dispatch]
  cases __kayo_fn_evaluated_names_fuel __k it <;> rfl

theorem evaluated_names_request_run (__k : Nat) (it : KTopItem) :
    KayoProg.run (__kayo_req_evaluated_names (ε := Empty) it) (runFuel kayo_evaluated_names_step __k) = __kayo_fn_evaluated_names_fuel __k it := by
  unfold KayoProg.run
  rw [evaluated_names_request_eval]
  cases __kayo_fn_evaluated_names_fuel __k it <;> rfl


end KayoSpec
