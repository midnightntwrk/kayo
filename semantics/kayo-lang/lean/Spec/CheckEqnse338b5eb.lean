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

theorem any_head_useful_zero (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel 0 hs rows qs env = .timeout := rfl

theorem any_head_useful_raw_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step (__k + 1) (.call_any_head_useful hs rows qs env) =
      tagOutcome kayo_any_head_usefulOut.ret_any_head_useful (KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) kayo_any_head_usefulOut.ret_any_head_useful

theorem any_head_useful_succ (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    __kayo_fn_any_head_useful_fuel (__k + 1) hs rows qs env = KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) := by
  unfold __kayo_fn_any_head_useful_fuel
  rw [any_head_useful_raw_succ]
  cases KayoProg.run (__kayo_body_any_head_useful hs rows qs env) (runFuel kayo_any_head_useful_step __k) <;> rfl

theorem any_head_useful_dispatch (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step __k (.call_any_head_useful hs rows qs env) = tagOutcome kayo_any_head_usefulOut.ret_any_head_useful (__kayo_fn_any_head_useful_fuel __k hs rows qs env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [any_head_useful_raw_succ, any_head_useful_succ]

theorem any_head_useful_return_tag (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) (__out : kayo_any_head_usefulOut)
    (__h : runFuel kayo_any_head_useful_step __k (.call_any_head_useful hs rows qs env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_any_head_useful __v ∧ __kayo_fn_any_head_useful_fuel __k hs rows qs env = .ok __v := by
  rw [any_head_useful_dispatch] at __h
  cases __r : __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem any_head_useful_request_eval {ε : Type} (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_any_head_useful (ε := ε) hs rows qs env) (runFuel kayo_any_head_useful_step __k) =
      match __kayo_fn_any_head_useful_fuel __k hs rows qs env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_any_head_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, any_head_useful_dispatch]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl

theorem any_head_useful_request_run (__k : Nat) (hs : (List String)) (rows : (List ((List MPat) × Bool))) (qs : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_any_head_useful (ε := Empty) hs rows qs env) (runFuel kayo_any_head_useful_step __k) = __kayo_fn_any_head_useful_fuel __k hs rows qs env := by
  unfold KayoProg.run
  rw [any_head_useful_request_eval]
  cases __kayo_fn_any_head_useful_fuel __k hs rows qs env <;> rfl


theorem match_useful_zero (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel 0 rows q env = .timeout := rfl

theorem match_useful_raw_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step (__k + 1) (.call_match_useful rows q env) =
      tagOutcome kayo_any_head_usefulOut.ret_match_useful (KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) kayo_any_head_usefulOut.ret_match_useful

theorem match_useful_succ (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    __kayo_fn_match_useful_fuel (__k + 1) rows q env = KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) := by
  unfold __kayo_fn_match_useful_fuel
  rw [match_useful_raw_succ]
  cases KayoProg.run (__kayo_body_match_useful rows q env) (runFuel kayo_any_head_useful_step __k) <;> rfl

theorem match_useful_dispatch (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    runFuel kayo_any_head_useful_step __k (.call_match_useful rows q env) = tagOutcome kayo_any_head_usefulOut.ret_match_useful (__kayo_fn_match_useful_fuel __k rows q env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_useful_raw_succ, match_useful_succ]

theorem match_useful_return_tag (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) (__out : kayo_any_head_usefulOut)
    (__h : runFuel kayo_any_head_useful_step __k (.call_match_useful rows q env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_match_useful __v ∧ __kayo_fn_match_useful_fuel __k rows q env = .ok __v := by
  rw [match_useful_dispatch] at __h
  cases __r : __kayo_fn_match_useful_fuel __k rows q env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_useful_request_eval {ε : Type} (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_match_useful (ε := ε) rows q env) (runFuel kayo_any_head_useful_step __k) =
      match __kayo_fn_match_useful_fuel __k rows q env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_useful KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_useful_dispatch]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl

theorem match_useful_request_run (__k : Nat) (rows : (List ((List MPat) × Bool))) (q : (List MPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_match_useful (ε := Empty) rows q env) (runFuel kayo_any_head_useful_step __k) = __kayo_fn_match_useful_fuel __k rows q env := by
  unfold KayoProg.run
  rw [match_useful_request_eval]
  cases __kayo_fn_match_useful_fuel __k rows q env <;> rfl


theorem resolve_modules_zero (mods : (List (String × KProgram))) :
    __kayo_fn_resolve_modules_fuel 0 mods = .timeout := rfl

theorem resolve_modules_raw_succ (__k : Nat) (mods : (List (String × KProgram))) :
    runFuel kayo_resolve_modules_step (__k + 1) (.call_resolve_modules mods) =
      tagOutcome kayo_resolve_modulesOut.ret_resolve_modules (KayoProg.run (__kayo_body_resolve_modules mods) (runFuel kayo_resolve_modules_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_modules mods) (runFuel kayo_resolve_modules_step __k) kayo_resolve_modulesOut.ret_resolve_modules

theorem resolve_modules_succ (__k : Nat) (mods : (List (String × KProgram))) :
    __kayo_fn_resolve_modules_fuel (__k + 1) mods = KayoProg.run (__kayo_body_resolve_modules mods) (runFuel kayo_resolve_modules_step __k) := by
  unfold __kayo_fn_resolve_modules_fuel
  rw [resolve_modules_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_modules mods) (runFuel kayo_resolve_modules_step __k) <;> rfl

theorem resolve_modules_dispatch (__k : Nat) (mods : (List (String × KProgram))) :
    runFuel kayo_resolve_modules_step __k (.call_resolve_modules mods) = tagOutcome kayo_resolve_modulesOut.ret_resolve_modules (__kayo_fn_resolve_modules_fuel __k mods) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_modules_raw_succ, resolve_modules_succ]

theorem resolve_modules_return_tag (__k : Nat) (mods : (List (String × KProgram))) (__out : kayo_resolve_modulesOut)
    (__h : runFuel kayo_resolve_modules_step __k (.call_resolve_modules mods) = .ok __out) :
    ∃ __v : (Except String (List (String × KProgram))), __out = .ret_resolve_modules __v ∧ __kayo_fn_resolve_modules_fuel __k mods = .ok __v := by
  rw [resolve_modules_dispatch] at __h
  cases __r : __kayo_fn_resolve_modules_fuel __k mods <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_modules_request_eval {ε : Type} (__k : Nat) (mods : (List (String × KProgram))) :
    KayoProg.eval (__kayo_req_resolve_modules (ε := ε) mods) (runFuel kayo_resolve_modules_step __k) =
      match __kayo_fn_resolve_modules_fuel __k mods with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_modules KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_modules_dispatch]
  cases __kayo_fn_resolve_modules_fuel __k mods <;> rfl

theorem resolve_modules_request_run (__k : Nat) (mods : (List (String × KProgram))) :
    KayoProg.run (__kayo_req_resolve_modules (ε := Empty) mods) (runFuel kayo_resolve_modules_step __k) = __kayo_fn_resolve_modules_fuel __k mods := by
  unfold KayoProg.run
  rw [resolve_modules_request_eval]
  cases __kayo_fn_resolve_modules_fuel __k mods <;> rfl


theorem desugar_top_item_pipes_zero (item : KTopItem) (cs : NatScope) :
    __kayo_fn_desugar_top_item_pipes_fuel 0 item cs = .timeout := rfl

theorem desugar_top_item_pipes_raw_succ (__k : Nat) (item : KTopItem) (cs : NatScope) :
    runFuel kayo_desugar_top_item_pipes_step (__k + 1) (.call_desugar_top_item_pipes item cs) =
      tagOutcome kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes (KayoProg.run (__kayo_body_desugar_top_item_pipes item cs) (runFuel kayo_desugar_top_item_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_top_item_pipes item cs) (runFuel kayo_desugar_top_item_pipes_step __k) kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes

theorem desugar_top_item_pipes_succ (__k : Nat) (item : KTopItem) (cs : NatScope) :
    __kayo_fn_desugar_top_item_pipes_fuel (__k + 1) item cs = KayoProg.run (__kayo_body_desugar_top_item_pipes item cs) (runFuel kayo_desugar_top_item_pipes_step __k) := by
  unfold __kayo_fn_desugar_top_item_pipes_fuel
  rw [desugar_top_item_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_top_item_pipes item cs) (runFuel kayo_desugar_top_item_pipes_step __k) <;> rfl

theorem desugar_top_item_pipes_dispatch (__k : Nat) (item : KTopItem) (cs : NatScope) :
    runFuel kayo_desugar_top_item_pipes_step __k (.call_desugar_top_item_pipes item cs) = tagOutcome kayo_desugar_top_item_pipesOut.ret_desugar_top_item_pipes (__kayo_fn_desugar_top_item_pipes_fuel __k item cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_top_item_pipes_raw_succ, desugar_top_item_pipes_succ]

theorem desugar_top_item_pipes_return_tag (__k : Nat) (item : KTopItem) (cs : NatScope) (__out : kayo_desugar_top_item_pipesOut)
    (__h : runFuel kayo_desugar_top_item_pipes_step __k (.call_desugar_top_item_pipes item cs) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_desugar_top_item_pipes __v ∧ __kayo_fn_desugar_top_item_pipes_fuel __k item cs = .ok __v := by
  rw [desugar_top_item_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_top_item_pipes_fuel __k item cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_top_item_pipes_request_eval {ε : Type} (__k : Nat) (item : KTopItem) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_top_item_pipes (ε := ε) item cs) (runFuel kayo_desugar_top_item_pipes_step __k) =
      match __kayo_fn_desugar_top_item_pipes_fuel __k item cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_top_item_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_top_item_pipes_dispatch]
  cases __kayo_fn_desugar_top_item_pipes_fuel __k item cs <;> rfl

theorem desugar_top_item_pipes_request_run (__k : Nat) (item : KTopItem) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_top_item_pipes (ε := Empty) item cs) (runFuel kayo_desugar_top_item_pipes_step __k) = __kayo_fn_desugar_top_item_pipes_fuel __k item cs := by
  unfold KayoProg.run
  rw [desugar_top_item_pipes_request_eval]
  cases __kayo_fn_desugar_top_item_pipes_fuel __k item cs <;> rfl


end KayoSpec
