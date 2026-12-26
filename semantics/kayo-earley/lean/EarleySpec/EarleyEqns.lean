module
public import EarleySpec.Earley
public import EarleySpec.NullableEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.EarleySpec

theorem drain_queue_zero (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    __kayo_fn_drain_queue_fuel 0 idx prev_cols col_idx cur_tok work = .timeout := rfl

theorem drain_queue_raw_succ (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    runFuel kayo_drain_queue_step (__k + 1) (.call_drain_queue idx prev_cols col_idx cur_tok work) =
      tagOutcome kayo_drain_queueOut.ret_drain_queue (KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k) kayo_drain_queueOut.ret_drain_queue

theorem drain_queue_succ (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    __kayo_fn_drain_queue_fuel (__k + 1) idx prev_cols col_idx cur_tok work = KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k) := by
  unfold __kayo_fn_drain_queue_fuel
  rw [drain_queue_raw_succ]
  cases KayoProg.run (__kayo_body_drain_queue idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k) <;> rfl

theorem drain_queue_dispatch (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    runFuel kayo_drain_queue_step __k (.call_drain_queue idx prev_cols col_idx cur_tok work) = tagOutcome kayo_drain_queueOut.ret_drain_queue (__kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work) := by
  cases __k with
  | zero => rfl
  | succ k => rw [drain_queue_raw_succ, drain_queue_succ]

theorem drain_queue_return_tag (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) (__out : kayo_drain_queueOut)
    (__h : runFuel kayo_drain_queue_step __k (.call_drain_queue idx prev_cols col_idx cur_tok work) = .ok __out) :
    ∃ __v : ColWork, __out = .ret_drain_queue __v ∧ __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work = .ok __v := by
  rw [drain_queue_dispatch] at __h
  cases __r : __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem drain_queue_request_eval {ε : Type} (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    KayoProg.eval (__kayo_req_drain_queue (ε := ε) idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k) =
      match __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_drain_queue KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, drain_queue_dispatch]
  cases __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work <;> rfl

theorem drain_queue_request_run (__k : Nat) (idx : GrammarIndex) (prev_cols : (List ColState)) (col_idx : Int) (cur_tok : (Option Token)) (work : ColWork) :
    KayoProg.run (__kayo_req_drain_queue (ε := Empty) idx prev_cols col_idx cur_tok work) (runFuel kayo_drain_queue_step __k) = __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work := by
  unfold KayoProg.run
  rw [drain_queue_request_eval]
  cases __kayo_fn_drain_queue_fuel __k idx prev_cols col_idx cur_tok work <;> rfl


theorem run_columns_zero (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    __kayo_fn_run_columns_fuel 0 idx toks n col_idx seeds prev_cols sppf farthest = .timeout := rfl

theorem run_columns_raw_succ (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    runFuel kayo_run_columns_step (__k + 1) (.call_run_columns idx toks n col_idx seeds prev_cols sppf farthest) =
      tagOutcome kayo_run_columnsOut.ret_run_columns (KayoProg.run (__kayo_body_run_columns idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_run_columns idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k) kayo_run_columnsOut.ret_run_columns

theorem run_columns_succ (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    __kayo_fn_run_columns_fuel (__k + 1) idx toks n col_idx seeds prev_cols sppf farthest = KayoProg.run (__kayo_body_run_columns idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k) := by
  unfold __kayo_fn_run_columns_fuel
  rw [run_columns_raw_succ]
  cases KayoProg.run (__kayo_body_run_columns idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k) <;> rfl

theorem run_columns_dispatch (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    runFuel kayo_run_columns_step __k (.call_run_columns idx toks n col_idx seeds prev_cols sppf farthest) = tagOutcome kayo_run_columnsOut.ret_run_columns (__kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest) := by
  cases __k with
  | zero => rfl
  | succ k => rw [run_columns_raw_succ, run_columns_succ]

theorem run_columns_return_tag (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) (__out : kayo_run_columnsOut)
    (__h : runFuel kayo_run_columns_step __k (.call_run_columns idx toks n col_idx seeds prev_cols sppf farthest) = .ok __out) :
    ∃ __v : (SppfState × Int), __out = .ret_run_columns __v ∧ __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest = .ok __v := by
  rw [run_columns_dispatch] at __h
  cases __r : __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem run_columns_request_eval {ε : Type} (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    KayoProg.eval (__kayo_req_run_columns (ε := ε) idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k) =
      match __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_run_columns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, run_columns_dispatch]
  cases __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest <;> rfl

theorem run_columns_request_run (__k : Nat) (idx : GrammarIndex) (toks : (List Token)) (n : Int) (col_idx : Int) (seeds : (List EarleyItem)) (prev_cols : (List ColState)) (sppf : SppfState) (farthest : Int) :
    KayoProg.run (__kayo_req_run_columns (ε := Empty) idx toks n col_idx seeds prev_cols sppf farthest) (runFuel kayo_run_columns_step __k) = __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest := by
  unfold KayoProg.run
  rw [run_columns_request_eval]
  cases __kayo_fn_run_columns_fuel __k idx toks n col_idx seeds prev_cols sppf farthest <;> rfl


end KayoSpec.EarleySpec
