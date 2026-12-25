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

theorem check_dropped_zero (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_dropped_fuel 0 p t env floor = .timeout := rfl

theorem check_dropped_raw_succ (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step (__k + 1) (.call_check_dropped p t env floor) =
      tagOutcome kayo_check_droppedOut.ret_check_dropped (KayoProg.run (__kayo_body_check_dropped p t env floor) (runFuel kayo_check_dropped_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_dropped p t env floor) (runFuel kayo_check_dropped_step __k) kayo_check_droppedOut.ret_check_dropped

theorem check_dropped_succ (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_dropped_fuel (__k + 1) p t env floor = KayoProg.run (__kayo_body_check_dropped p t env floor) (runFuel kayo_check_dropped_step __k) := by
  unfold __kayo_fn_check_dropped_fuel
  rw [check_dropped_raw_succ]
  cases KayoProg.run (__kayo_body_check_dropped p t env floor) (runFuel kayo_check_dropped_step __k) <;> rfl

theorem check_dropped_dispatch (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step __k (.call_check_dropped p t env floor) = tagOutcome kayo_check_droppedOut.ret_check_dropped (__kayo_fn_check_dropped_fuel __k p t env floor) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_dropped_raw_succ, check_dropped_succ]

theorem check_dropped_return_tag (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) (__out : kayo_check_droppedOut)
    (__h : runFuel kayo_check_dropped_step __k (.call_check_dropped p t env floor) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_dropped __v ∧ __kayo_fn_check_dropped_fuel __k p t env floor = .ok __v := by
  rw [check_dropped_dispatch] at __h
  cases __r : __kayo_fn_check_dropped_fuel __k p t env floor <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_dropped_request_eval {ε : Type} (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    KayoProg.eval (__kayo_req_check_dropped (ε := ε) p t env floor) (runFuel kayo_check_dropped_step __k) =
      match __kayo_fn_check_dropped_fuel __k p t env floor with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_dropped KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_dropped_dispatch]
  cases __kayo_fn_check_dropped_fuel __k p t env floor <;> rfl

theorem check_dropped_request_run (__k : Nat) (p : KPat) (t : KType) (env : CheckEnv) (floor : String) :
    KayoProg.run (__kayo_req_check_dropped (ε := Empty) p t env floor) (runFuel kayo_check_dropped_step __k) = __kayo_fn_check_dropped_fuel __k p t env floor := by
  unfold KayoProg.run
  rw [check_dropped_request_eval]
  cases __kayo_fn_check_dropped_fuel __k p t env floor <;> rfl


theorem check_each_dropped_zero (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_each_dropped_fuel 0 ps env floor = .timeout := rfl

theorem check_each_dropped_raw_succ (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step (__k + 1) (.call_check_each_dropped ps env floor) =
      tagOutcome kayo_check_droppedOut.ret_check_each_dropped (KayoProg.run (__kayo_body_check_each_dropped ps env floor) (runFuel kayo_check_dropped_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_each_dropped ps env floor) (runFuel kayo_check_dropped_step __k) kayo_check_droppedOut.ret_check_each_dropped

theorem check_each_dropped_succ (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_each_dropped_fuel (__k + 1) ps env floor = KayoProg.run (__kayo_body_check_each_dropped ps env floor) (runFuel kayo_check_dropped_step __k) := by
  unfold __kayo_fn_check_each_dropped_fuel
  rw [check_each_dropped_raw_succ]
  cases KayoProg.run (__kayo_body_check_each_dropped ps env floor) (runFuel kayo_check_dropped_step __k) <;> rfl

theorem check_each_dropped_dispatch (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step __k (.call_check_each_dropped ps env floor) = tagOutcome kayo_check_droppedOut.ret_check_each_dropped (__kayo_fn_check_each_dropped_fuel __k ps env floor) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_each_dropped_raw_succ, check_each_dropped_succ]

theorem check_each_dropped_return_tag (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) (__out : kayo_check_droppedOut)
    (__h : runFuel kayo_check_dropped_step __k (.call_check_each_dropped ps env floor) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_each_dropped __v ∧ __kayo_fn_check_each_dropped_fuel __k ps env floor = .ok __v := by
  rw [check_each_dropped_dispatch] at __h
  cases __r : __kayo_fn_check_each_dropped_fuel __k ps env floor <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_each_dropped_request_eval {ε : Type} (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    KayoProg.eval (__kayo_req_check_each_dropped (ε := ε) ps env floor) (runFuel kayo_check_dropped_step __k) =
      match __kayo_fn_check_each_dropped_fuel __k ps env floor with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_each_dropped KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_each_dropped_dispatch]
  cases __kayo_fn_check_each_dropped_fuel __k ps env floor <;> rfl

theorem check_each_dropped_request_run (__k : Nat) (ps : (List (KPat × KType))) (env : CheckEnv) (floor : String) :
    KayoProg.run (__kayo_req_check_each_dropped (ε := Empty) ps env floor) (runFuel kayo_check_dropped_step __k) = __kayo_fn_check_each_dropped_fuel __k ps env floor := by
  unfold KayoProg.run
  rw [check_each_dropped_request_eval]
  cases __kayo_fn_check_each_dropped_fuel __k ps env floor <;> rfl


theorem check_fields_dropped_zero (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_fields_dropped_fuel 0 fs ds env floor = .timeout := rfl

theorem check_fields_dropped_raw_succ (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step (__k + 1) (.call_check_fields_dropped fs ds env floor) =
      tagOutcome kayo_check_droppedOut.ret_check_fields_dropped (KayoProg.run (__kayo_body_check_fields_dropped fs ds env floor) (runFuel kayo_check_dropped_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_fields_dropped fs ds env floor) (runFuel kayo_check_dropped_step __k) kayo_check_droppedOut.ret_check_fields_dropped

theorem check_fields_dropped_succ (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    __kayo_fn_check_fields_dropped_fuel (__k + 1) fs ds env floor = KayoProg.run (__kayo_body_check_fields_dropped fs ds env floor) (runFuel kayo_check_dropped_step __k) := by
  unfold __kayo_fn_check_fields_dropped_fuel
  rw [check_fields_dropped_raw_succ]
  cases KayoProg.run (__kayo_body_check_fields_dropped fs ds env floor) (runFuel kayo_check_dropped_step __k) <;> rfl

theorem check_fields_dropped_dispatch (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    runFuel kayo_check_dropped_step __k (.call_check_fields_dropped fs ds env floor) = tagOutcome kayo_check_droppedOut.ret_check_fields_dropped (__kayo_fn_check_fields_dropped_fuel __k fs ds env floor) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_fields_dropped_raw_succ, check_fields_dropped_succ]

theorem check_fields_dropped_return_tag (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) (__out : kayo_check_droppedOut)
    (__h : runFuel kayo_check_dropped_step __k (.call_check_fields_dropped fs ds env floor) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_fields_dropped __v ∧ __kayo_fn_check_fields_dropped_fuel __k fs ds env floor = .ok __v := by
  rw [check_fields_dropped_dispatch] at __h
  cases __r : __kayo_fn_check_fields_dropped_fuel __k fs ds env floor <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_fields_dropped_request_eval {ε : Type} (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    KayoProg.eval (__kayo_req_check_fields_dropped (ε := ε) fs ds env floor) (runFuel kayo_check_dropped_step __k) =
      match __kayo_fn_check_fields_dropped_fuel __k fs ds env floor with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_fields_dropped KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_fields_dropped_dispatch]
  cases __kayo_fn_check_fields_dropped_fuel __k fs ds env floor <;> rfl

theorem check_fields_dropped_request_run (__k : Nat) (fs : KFieldPatList) (ds : (List KFieldDecl)) (env : CheckEnv) (floor : String) :
    KayoProg.run (__kayo_req_check_fields_dropped (ε := Empty) fs ds env floor) (runFuel kayo_check_dropped_step __k) = __kayo_fn_check_fields_dropped_fuel __k fs ds env floor := by
  unfold KayoProg.run
  rw [check_fields_dropped_request_eval]
  cases __kayo_fn_check_fields_dropped_fuel __k fs ds env floor <;> rfl


end KayoSpec
