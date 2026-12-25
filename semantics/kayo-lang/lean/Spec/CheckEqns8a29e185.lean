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

theorem v2_grammar_names_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel 0 ds acc = .timeout := rfl

theorem v2_grammar_names_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step (__k + 1) (.call_v2_grammar_names ds acc) =
      tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) kayo_v2_grammar_namesOut.ret_v2_grammar_names

theorem v2_grammar_names_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_v2_grammar_names_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) := by
  unfold __kayo_fn_v2_grammar_names_fuel
  rw [v2_grammar_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_grammar_names ds acc) (runFuel kayo_v2_grammar_names_step __k) <;> rfl

theorem v2_grammar_names_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = tagOutcome kayo_v2_grammar_namesOut.ret_v2_grammar_names (__kayo_fn_v2_grammar_names_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_grammar_names_raw_succ, v2_grammar_names_succ]

theorem v2_grammar_names_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_v2_grammar_namesOut)
    (__h : runFuel kayo_v2_grammar_names_step __k (.call_v2_grammar_names ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_grammar_names __v ∧ __kayo_fn_v2_grammar_names_fuel __k ds acc = .ok __v := by
  rw [v2_grammar_names_dispatch] at __h
  cases __r : __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_grammar_names_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_grammar_names (ε := ε) ds acc) (runFuel kayo_v2_grammar_names_step __k) =
      match __kayo_fn_v2_grammar_names_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_grammar_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_grammar_names_dispatch]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl

theorem v2_grammar_names_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_grammar_names (ε := Empty) ds acc) (runFuel kayo_v2_grammar_names_step __k) = __kayo_fn_v2_grammar_names_fuel __k ds acc := by
  unfold KayoProg.run
  rw [v2_grammar_names_request_eval]
  cases __kayo_fn_v2_grammar_names_fuel __k ds acc <;> rfl


theorem resolve_tapes_zero (ts : (List KTapeDecl)) (cs : NatScope) :
    __kayo_fn_resolve_tapes_fuel 0 ts cs = .timeout := rfl

theorem resolve_tapes_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) :
    runFuel kayo_resolve_tapes_step (__k + 1) (.call_resolve_tapes ts cs) =
      tagOutcome kayo_resolve_tapesOut.ret_resolve_tapes (KayoProg.run (__kayo_body_resolve_tapes ts cs) (runFuel kayo_resolve_tapes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_tapes ts cs) (runFuel kayo_resolve_tapes_step __k) kayo_resolve_tapesOut.ret_resolve_tapes

theorem resolve_tapes_succ (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) :
    __kayo_fn_resolve_tapes_fuel (__k + 1) ts cs = KayoProg.run (__kayo_body_resolve_tapes ts cs) (runFuel kayo_resolve_tapes_step __k) := by
  unfold __kayo_fn_resolve_tapes_fuel
  rw [resolve_tapes_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_tapes ts cs) (runFuel kayo_resolve_tapes_step __k) <;> rfl

theorem resolve_tapes_dispatch (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) :
    runFuel kayo_resolve_tapes_step __k (.call_resolve_tapes ts cs) = tagOutcome kayo_resolve_tapesOut.ret_resolve_tapes (__kayo_fn_resolve_tapes_fuel __k ts cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_tapes_raw_succ, resolve_tapes_succ]

theorem resolve_tapes_return_tag (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) (__out : kayo_resolve_tapesOut)
    (__h : runFuel kayo_resolve_tapes_step __k (.call_resolve_tapes ts cs) = .ok __out) :
    ∃ __v : (Except String (List KTapeDecl)), __out = .ret_resolve_tapes __v ∧ __kayo_fn_resolve_tapes_fuel __k ts cs = .ok __v := by
  rw [resolve_tapes_dispatch] at __h
  cases __r : __kayo_fn_resolve_tapes_fuel __k ts cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_tapes_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_tapes (ε := ε) ts cs) (runFuel kayo_resolve_tapes_step __k) =
      match __kayo_fn_resolve_tapes_fuel __k ts cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_tapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_tapes_dispatch]
  cases __kayo_fn_resolve_tapes_fuel __k ts cs <;> rfl

theorem resolve_tapes_request_run (__k : Nat) (ts : (List KTapeDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_tapes (ε := Empty) ts cs) (runFuel kayo_resolve_tapes_step __k) = __kayo_fn_resolve_tapes_fuel __k ts cs := by
  unfold KayoProg.run
  rw [resolve_tapes_request_eval]
  cases __kayo_fn_resolve_tapes_fuel __k ts cs <;> rfl


theorem desugar_tape_diffs_pipes_zero (ds : (List KTapeDiff)) (cs : NatScope) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel 0 ds cs = .timeout := rfl

theorem desugar_tape_diffs_pipes_raw_succ (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) :
    runFuel kayo_desugar_tape_diffs_pipes_step (__k + 1) (.call_desugar_tape_diffs_pipes ds cs) =
      tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_tape_diffs_pipes ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k) kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes

theorem desugar_tape_diffs_pipes_succ (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) :
    __kayo_fn_desugar_tape_diffs_pipes_fuel (__k + 1) ds cs = KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k) := by
  unfold __kayo_fn_desugar_tape_diffs_pipes_fuel
  rw [desugar_tape_diffs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_tape_diffs_pipes ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k) <;> rfl

theorem desugar_tape_diffs_pipes_dispatch (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) :
    runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds cs) = tagOutcome kayo_desugar_tape_diffs_pipesOut.ret_desugar_tape_diffs_pipes (__kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_tape_diffs_pipes_raw_succ, desugar_tape_diffs_pipes_succ]

theorem desugar_tape_diffs_pipes_return_tag (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) (__out : kayo_desugar_tape_diffs_pipesOut)
    (__h : runFuel kayo_desugar_tape_diffs_pipes_step __k (.call_desugar_tape_diffs_pipes ds cs) = .ok __out) :
    ∃ __v : (Except String (List KTapeDiff)), __out = .ret_desugar_tape_diffs_pipes __v ∧ __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs = .ok __v := by
  rw [desugar_tape_diffs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_tape_diffs_pipes_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_tape_diffs_pipes (ε := ε) ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k) =
      match __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_tape_diffs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_tape_diffs_pipes_dispatch]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs <;> rfl

theorem desugar_tape_diffs_pipes_request_run (__k : Nat) (ds : (List KTapeDiff)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_tape_diffs_pipes (ε := Empty) ds cs) (runFuel kayo_desugar_tape_diffs_pipes_step __k) = __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs := by
  unfold KayoProg.run
  rw [desugar_tape_diffs_pipes_request_eval]
  cases __kayo_fn_desugar_tape_diffs_pipes_fuel __k ds cs <;> rfl


theorem note_tapes_group_zero (cs : NatScope) (it : KTopItem) :
    __kayo_fn_note_tapes_group_fuel 0 cs it = .timeout := rfl

theorem note_tapes_group_raw_succ (__k : Nat) (cs : NatScope) (it : KTopItem) :
    runFuel kayo_note_tapes_group_step (__k + 1) (.call_note_tapes_group cs it) =
      tagOutcome kayo_note_tapes_groupOut.ret_note_tapes_group (KayoProg.run (__kayo_body_note_tapes_group cs it) (runFuel kayo_note_tapes_group_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_note_tapes_group cs it) (runFuel kayo_note_tapes_group_step __k) kayo_note_tapes_groupOut.ret_note_tapes_group

theorem note_tapes_group_succ (__k : Nat) (cs : NatScope) (it : KTopItem) :
    __kayo_fn_note_tapes_group_fuel (__k + 1) cs it = KayoProg.run (__kayo_body_note_tapes_group cs it) (runFuel kayo_note_tapes_group_step __k) := by
  unfold __kayo_fn_note_tapes_group_fuel
  rw [note_tapes_group_raw_succ]
  cases KayoProg.run (__kayo_body_note_tapes_group cs it) (runFuel kayo_note_tapes_group_step __k) <;> rfl

theorem note_tapes_group_dispatch (__k : Nat) (cs : NatScope) (it : KTopItem) :
    runFuel kayo_note_tapes_group_step __k (.call_note_tapes_group cs it) = tagOutcome kayo_note_tapes_groupOut.ret_note_tapes_group (__kayo_fn_note_tapes_group_fuel __k cs it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [note_tapes_group_raw_succ, note_tapes_group_succ]

theorem note_tapes_group_return_tag (__k : Nat) (cs : NatScope) (it : KTopItem) (__out : kayo_note_tapes_groupOut)
    (__h : runFuel kayo_note_tapes_group_step __k (.call_note_tapes_group cs it) = .ok __out) :
    ∃ __v : NatScope, __out = .ret_note_tapes_group __v ∧ __kayo_fn_note_tapes_group_fuel __k cs it = .ok __v := by
  rw [note_tapes_group_dispatch] at __h
  cases __r : __kayo_fn_note_tapes_group_fuel __k cs it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem note_tapes_group_request_eval {ε : Type} (__k : Nat) (cs : NatScope) (it : KTopItem) :
    KayoProg.eval (__kayo_req_note_tapes_group (ε := ε) cs it) (runFuel kayo_note_tapes_group_step __k) =
      match __kayo_fn_note_tapes_group_fuel __k cs it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_note_tapes_group KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, note_tapes_group_dispatch]
  cases __kayo_fn_note_tapes_group_fuel __k cs it <;> rfl

theorem note_tapes_group_request_run (__k : Nat) (cs : NatScope) (it : KTopItem) :
    KayoProg.run (__kayo_req_note_tapes_group (ε := Empty) cs it) (runFuel kayo_note_tapes_group_step __k) = __kayo_fn_note_tapes_group_fuel __k cs it := by
  unfold KayoProg.run
  rw [note_tapes_group_request_eval]
  cases __kayo_fn_note_tapes_group_fuel __k cs it <;> rfl


end KayoSpec
