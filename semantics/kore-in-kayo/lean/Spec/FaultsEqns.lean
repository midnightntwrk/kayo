module
public import Spec.Faults
public import Spec.BuiltinsIntEqns

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem raw_fault_from_zero (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    __kayo_worker_raw_fault_from 0 s i acc __prev = .timeout := rfl

theorem raw_fault_from_raw_succ (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    runFuel kayo_raw_fault_from_step (__k + 1) (.call_raw_fault_from s i acc __prev) =
      tagOutcome kayo_raw_fault_fromOut.ret_raw_fault_from (KayoProg.run (__kayo_body_raw_fault_from s i acc __prev) (runFuel kayo_raw_fault_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_raw_fault_from s i acc __prev) (runFuel kayo_raw_fault_from_step __k) kayo_raw_fault_fromOut.ret_raw_fault_from

theorem raw_fault_from_succ (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    __kayo_worker_raw_fault_from (__k + 1) s i acc __prev = KayoProg.run (__kayo_body_raw_fault_from s i acc __prev) (runFuel kayo_raw_fault_from_step __k) := by
  unfold __kayo_worker_raw_fault_from
  rw [raw_fault_from_raw_succ]
  cases KayoProg.run (__kayo_body_raw_fault_from s i acc __prev) (runFuel kayo_raw_fault_from_step __k) <;> rfl

theorem raw_fault_from_dispatch (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    runFuel kayo_raw_fault_from_step __k (.call_raw_fault_from s i acc __prev) = tagOutcome kayo_raw_fault_fromOut.ret_raw_fault_from (__kayo_worker_raw_fault_from __k s i acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [raw_fault_from_raw_succ, raw_fault_from_succ]

theorem raw_fault_from_return_tag (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) (__out : kayo_raw_fault_fromOut)
    (__h : runFuel kayo_raw_fault_from_step __k (.call_raw_fault_from s i acc __prev) = .ok __out) :
    ∃ __v : Int, __out = .ret_raw_fault_from __v ∧ __kayo_worker_raw_fault_from __k s i acc __prev = .ok __v := by
  rw [raw_fault_from_dispatch] at __h
  cases __r : __kayo_worker_raw_fault_from __k s i acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem raw_fault_from_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_raw_fault_from (ε := ε) s i acc __prev) (runFuel kayo_raw_fault_from_step __k) =
      match __kayo_worker_raw_fault_from __k s i acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_raw_fault_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, raw_fault_from_dispatch]
  cases __kayo_worker_raw_fault_from __k s i acc __prev <;> rfl

theorem raw_fault_from_request_run (__k : Nat) (s : String) (i : UInt64) (acc : Int) (__prev : Option Int) :
    KayoProg.run (__kayo_req_raw_fault_from (ε := Empty) s i acc __prev) (runFuel kayo_raw_fault_from_step __k) = __kayo_worker_raw_fault_from __k s i acc __prev := by
  unfold KayoProg.run
  rw [raw_fault_from_request_eval]
  cases __kayo_worker_raw_fault_from __k s i acc __prev <;> rfl


theorem pat_fault_zero (p : KorePattern) :
    __kayo_fn_pat_fault_fuel 0 p = .timeout := rfl

theorem pat_fault_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_pat_fault_step (__k + 1) (.call_pat_fault p) =
      tagOutcome kayo_pat_faultOut.ret_pat_fault (KayoProg.run (__kayo_body_pat_fault p) (runFuel kayo_pat_fault_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_fault p) (runFuel kayo_pat_fault_step __k) kayo_pat_faultOut.ret_pat_fault

theorem pat_fault_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_pat_fault_fuel (__k + 1) p = KayoProg.run (__kayo_body_pat_fault p) (runFuel kayo_pat_fault_step __k) := by
  unfold __kayo_fn_pat_fault_fuel
  rw [pat_fault_raw_succ]
  cases KayoProg.run (__kayo_body_pat_fault p) (runFuel kayo_pat_fault_step __k) <;> rfl

theorem pat_fault_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_pat_fault_step __k (.call_pat_fault p) = tagOutcome kayo_pat_faultOut.ret_pat_fault (__kayo_fn_pat_fault_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_fault_raw_succ, pat_fault_succ]

theorem pat_fault_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_pat_faultOut)
    (__h : runFuel kayo_pat_fault_step __k (.call_pat_fault p) = .ok __out) :
    ∃ __v : Int, __out = .ret_pat_fault __v ∧ __kayo_fn_pat_fault_fuel __k p = .ok __v := by
  rw [pat_fault_dispatch] at __h
  cases __r : __kayo_fn_pat_fault_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_fault_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_pat_fault (ε := ε) p) (runFuel kayo_pat_fault_step __k) =
      match __kayo_fn_pat_fault_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_fault KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_fault_dispatch]
  cases __kayo_fn_pat_fault_fuel __k p <;> rfl

theorem pat_fault_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_pat_fault (ε := Empty) p) (runFuel kayo_pat_fault_step __k) = __kayo_fn_pat_fault_fuel __k p := by
  unfold KayoProg.run
  rw [pat_fault_request_eval]
  cases __kayo_fn_pat_fault_fuel __k p <;> rfl


theorem pats_fault_zero (ps : (List KorePattern)) :
    __kayo_fn_pats_fault_fuel 0 ps = .timeout := rfl

theorem pats_fault_raw_succ (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_pat_fault_step (__k + 1) (.call_pats_fault ps) =
      tagOutcome kayo_pat_faultOut.ret_pats_fault (KayoProg.run (__kayo_body_pats_fault ps) (runFuel kayo_pat_fault_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pats_fault ps) (runFuel kayo_pat_fault_step __k) kayo_pat_faultOut.ret_pats_fault

theorem pats_fault_succ (__k : Nat) (ps : (List KorePattern)) :
    __kayo_fn_pats_fault_fuel (__k + 1) ps = KayoProg.run (__kayo_body_pats_fault ps) (runFuel kayo_pat_fault_step __k) := by
  unfold __kayo_fn_pats_fault_fuel
  rw [pats_fault_raw_succ]
  cases KayoProg.run (__kayo_body_pats_fault ps) (runFuel kayo_pat_fault_step __k) <;> rfl

theorem pats_fault_dispatch (__k : Nat) (ps : (List KorePattern)) :
    runFuel kayo_pat_fault_step __k (.call_pats_fault ps) = tagOutcome kayo_pat_faultOut.ret_pats_fault (__kayo_fn_pats_fault_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pats_fault_raw_succ, pats_fault_succ]

theorem pats_fault_return_tag (__k : Nat) (ps : (List KorePattern)) (__out : kayo_pat_faultOut)
    (__h : runFuel kayo_pat_fault_step __k (.call_pats_fault ps) = .ok __out) :
    ∃ __v : Int, __out = .ret_pats_fault __v ∧ __kayo_fn_pats_fault_fuel __k ps = .ok __v := by
  rw [pats_fault_dispatch] at __h
  cases __r : __kayo_fn_pats_fault_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pats_fault_request_eval {ε : Type} (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_pats_fault (ε := ε) ps) (runFuel kayo_pat_fault_step __k) =
      match __kayo_fn_pats_fault_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pats_fault KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pats_fault_dispatch]
  cases __kayo_fn_pats_fault_fuel __k ps <;> rfl

theorem pats_fault_request_run (__k : Nat) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_pats_fault (ε := Empty) ps) (runFuel kayo_pat_fault_step __k) = __kayo_fn_pats_fault_fuel __k ps := by
  unfold KayoProg.run
  rw [pats_fault_request_eval]
  cases __kayo_fn_pats_fault_fuel __k ps <;> rfl


theorem app_fault_zero (a : KoreApp) :
    __kayo_fn_app_fault_fuel 0 a = .timeout := rfl

theorem app_fault_raw_succ (__k : Nat) (a : KoreApp) :
    runFuel kayo_pat_fault_step (__k + 1) (.call_app_fault a) =
      tagOutcome kayo_pat_faultOut.ret_app_fault (KayoProg.run (__kayo_body_app_fault a) (runFuel kayo_pat_fault_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_app_fault a) (runFuel kayo_pat_fault_step __k) kayo_pat_faultOut.ret_app_fault

theorem app_fault_succ (__k : Nat) (a : KoreApp) :
    __kayo_fn_app_fault_fuel (__k + 1) a = KayoProg.run (__kayo_body_app_fault a) (runFuel kayo_pat_fault_step __k) := by
  unfold __kayo_fn_app_fault_fuel
  rw [app_fault_raw_succ]
  cases KayoProg.run (__kayo_body_app_fault a) (runFuel kayo_pat_fault_step __k) <;> rfl

theorem app_fault_dispatch (__k : Nat) (a : KoreApp) :
    runFuel kayo_pat_fault_step __k (.call_app_fault a) = tagOutcome kayo_pat_faultOut.ret_app_fault (__kayo_fn_app_fault_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [app_fault_raw_succ, app_fault_succ]

theorem app_fault_return_tag (__k : Nat) (a : KoreApp) (__out : kayo_pat_faultOut)
    (__h : runFuel kayo_pat_fault_step __k (.call_app_fault a) = .ok __out) :
    ∃ __v : Int, __out = .ret_app_fault __v ∧ __kayo_fn_app_fault_fuel __k a = .ok __v := by
  rw [app_fault_dispatch] at __h
  cases __r : __kayo_fn_app_fault_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem app_fault_request_eval {ε : Type} (__k : Nat) (a : KoreApp) :
    KayoProg.eval (__kayo_req_app_fault (ε := ε) a) (runFuel kayo_pat_fault_step __k) =
      match __kayo_fn_app_fault_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_app_fault KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, app_fault_dispatch]
  cases __kayo_fn_app_fault_fuel __k a <;> rfl

theorem app_fault_request_run (__k : Nat) (a : KoreApp) :
    KayoProg.run (__kayo_req_app_fault (ε := Empty) a) (runFuel kayo_pat_fault_step __k) = __kayo_fn_app_fault_fuel __k a := by
  unfold KayoProg.run
  rw [app_fault_request_eval]
  cases __kayo_fn_app_fault_fuel __k a <;> rfl


end KayoSpec
