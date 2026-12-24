module
public import Spec.Pretty

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem plain_run_zero (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    __kayo_worker_plain_run 0 s i stop __prev = .timeout := rfl

theorem plain_run_raw_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    runFuel kayo_plain_run_step (__k + 1) (.call_plain_run s i stop __prev) =
      tagOutcome kayo_plain_runOut.ret_plain_run (KayoProg.run (__kayo_body_plain_run s i stop __prev) (runFuel kayo_plain_run_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain_run s i stop __prev) (runFuel kayo_plain_run_step __k) kayo_plain_runOut.ret_plain_run

theorem plain_run_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    __kayo_worker_plain_run (__k + 1) s i stop __prev = KayoProg.run (__kayo_body_plain_run s i stop __prev) (runFuel kayo_plain_run_step __k) := by
  unfold __kayo_worker_plain_run
  rw [plain_run_raw_succ]
  cases KayoProg.run (__kayo_body_plain_run s i stop __prev) (runFuel kayo_plain_run_step __k) <;> rfl

theorem plain_run_dispatch (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    runFuel kayo_plain_run_step __k (.call_plain_run s i stop __prev) = tagOutcome kayo_plain_runOut.ret_plain_run (__kayo_worker_plain_run __k s i stop __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_run_raw_succ, plain_run_succ]

theorem plain_run_return_tag (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) (__out : kayo_plain_runOut)
    (__h : runFuel kayo_plain_run_step __k (.call_plain_run s i stop __prev) = .ok __out) :
    ∃ __v : UInt64, __out = .ret_plain_run __v ∧ __kayo_worker_plain_run __k s i stop __prev = .ok __v := by
  rw [plain_run_dispatch] at __h
  cases __r : __kayo_worker_plain_run __k s i stop __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_run_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_plain_run (ε := ε) s i stop __prev) (runFuel kayo_plain_run_step __k) =
      match __kayo_worker_plain_run __k s i stop __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain_run KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_run_dispatch]
  cases __kayo_worker_plain_run __k s i stop __prev <;> rfl

theorem plain_run_request_run (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (__prev : Option Int) :
    KayoProg.run (__kayo_req_plain_run (ε := Empty) s i stop __prev) (runFuel kayo_plain_run_step __k) = __kayo_worker_plain_run __k s i stop __prev := by
  unfold KayoProg.run
  rw [plain_run_request_eval]
  cases __kayo_worker_plain_run __k s i stop __prev <;> rfl


theorem body_codes_zero (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    __kayo_worker_body_codes 0 s i stop acc __prev = .timeout := rfl

theorem body_codes_raw_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    runFuel kayo_body_codes_step (__k + 1) (.call_body_codes s i stop acc __prev) =
      tagOutcome kayo_body_codesOut.ret_body_codes (KayoProg.run (__kayo_body_body_codes s i stop acc __prev) (runFuel kayo_body_codes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_body_codes s i stop acc __prev) (runFuel kayo_body_codes_step __k) kayo_body_codesOut.ret_body_codes

theorem body_codes_succ (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    __kayo_worker_body_codes (__k + 1) s i stop acc __prev = KayoProg.run (__kayo_body_body_codes s i stop acc __prev) (runFuel kayo_body_codes_step __k) := by
  unfold __kayo_worker_body_codes
  rw [body_codes_raw_succ]
  cases KayoProg.run (__kayo_body_body_codes s i stop acc __prev) (runFuel kayo_body_codes_step __k) <;> rfl

theorem body_codes_dispatch (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    runFuel kayo_body_codes_step __k (.call_body_codes s i stop acc __prev) = tagOutcome kayo_body_codesOut.ret_body_codes (__kayo_worker_body_codes __k s i stop acc __prev) := by
  cases __k with
  | zero => rfl
  | succ k => rw [body_codes_raw_succ, body_codes_succ]

theorem body_codes_return_tag (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) (__out : kayo_body_codesOut)
    (__h : runFuel kayo_body_codes_step __k (.call_body_codes s i stop acc __prev) = .ok __out) :
    ∃ __v : (List Int), __out = .ret_body_codes __v ∧ __kayo_worker_body_codes __k s i stop acc __prev = .ok __v := by
  rw [body_codes_dispatch] at __h
  cases __r : __kayo_worker_body_codes __k s i stop acc __prev <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem body_codes_request_eval {ε : Type} (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    KayoProg.eval (__kayo_req_body_codes (ε := ε) s i stop acc __prev) (runFuel kayo_body_codes_step __k) =
      match __kayo_worker_body_codes __k s i stop acc __prev with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_body_codes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, body_codes_dispatch]
  cases __kayo_worker_body_codes __k s i stop acc __prev <;> rfl

theorem body_codes_request_run (__k : Nat) (s : String) (i : UInt64) (stop : UInt64) (acc : (List Int)) (__prev : Option Int) :
    KayoProg.run (__kayo_req_body_codes (ε := Empty) s i stop acc __prev) (runFuel kayo_body_codes_step __k) = __kayo_worker_body_codes __k s i stop acc __prev := by
  unfold KayoProg.run
  rw [body_codes_request_eval]
  cases __kayo_worker_body_codes __k s i stop acc __prev <;> rfl


theorem print_app_zero (a : KoreApp) :
    __kayo_fn_print_app_fuel 0 a = .timeout := rfl

theorem print_app_raw_succ (__k : Nat) (a : KoreApp) :
    runFuel kayo_print_app_step (__k + 1) (.call_print_app a) =
      tagOutcome kayo_print_appOut.ret_print_app (KayoProg.run (__kayo_body_print_app a) (runFuel kayo_print_app_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_print_app a) (runFuel kayo_print_app_step __k) kayo_print_appOut.ret_print_app

theorem print_app_succ (__k : Nat) (a : KoreApp) :
    __kayo_fn_print_app_fuel (__k + 1) a = KayoProg.run (__kayo_body_print_app a) (runFuel kayo_print_app_step __k) := by
  unfold __kayo_fn_print_app_fuel
  rw [print_app_raw_succ]
  cases KayoProg.run (__kayo_body_print_app a) (runFuel kayo_print_app_step __k) <;> rfl

theorem print_app_dispatch (__k : Nat) (a : KoreApp) :
    runFuel kayo_print_app_step __k (.call_print_app a) = tagOutcome kayo_print_appOut.ret_print_app (__kayo_fn_print_app_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [print_app_raw_succ, print_app_succ]

theorem print_app_return_tag (__k : Nat) (a : KoreApp) (__out : kayo_print_appOut)
    (__h : runFuel kayo_print_app_step __k (.call_print_app a) = .ok __out) :
    ∃ __v : String, __out = .ret_print_app __v ∧ __kayo_fn_print_app_fuel __k a = .ok __v := by
  rw [print_app_dispatch] at __h
  cases __r : __kayo_fn_print_app_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem print_app_request_eval {ε : Type} (__k : Nat) (a : KoreApp) :
    KayoProg.eval (__kayo_req_print_app (ε := ε) a) (runFuel kayo_print_app_step __k) =
      match __kayo_fn_print_app_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_print_app KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, print_app_dispatch]
  cases __kayo_fn_print_app_fuel __k a <;> rfl

theorem print_app_request_run (__k : Nat) (a : KoreApp) :
    KayoProg.run (__kayo_req_print_app (ε := Empty) a) (runFuel kayo_print_app_step __k) = __kayo_fn_print_app_fuel __k a := by
  unfold KayoProg.run
  rw [print_app_request_eval]
  cases __kayo_fn_print_app_fuel __k a <;> rfl


theorem print_pat_zero (p : KorePattern) :
    __kayo_fn_print_pat_fuel 0 p = .timeout := rfl

theorem print_pat_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_print_app_step (__k + 1) (.call_print_pat p) =
      tagOutcome kayo_print_appOut.ret_print_pat (KayoProg.run (__kayo_body_print_pat p) (runFuel kayo_print_app_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_print_pat p) (runFuel kayo_print_app_step __k) kayo_print_appOut.ret_print_pat

theorem print_pat_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_print_pat_fuel (__k + 1) p = KayoProg.run (__kayo_body_print_pat p) (runFuel kayo_print_app_step __k) := by
  unfold __kayo_fn_print_pat_fuel
  rw [print_pat_raw_succ]
  cases KayoProg.run (__kayo_body_print_pat p) (runFuel kayo_print_app_step __k) <;> rfl

theorem print_pat_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_print_app_step __k (.call_print_pat p) = tagOutcome kayo_print_appOut.ret_print_pat (__kayo_fn_print_pat_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [print_pat_raw_succ, print_pat_succ]

theorem print_pat_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_print_appOut)
    (__h : runFuel kayo_print_app_step __k (.call_print_pat p) = .ok __out) :
    ∃ __v : String, __out = .ret_print_pat __v ∧ __kayo_fn_print_pat_fuel __k p = .ok __v := by
  rw [print_pat_dispatch] at __h
  cases __r : __kayo_fn_print_pat_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem print_pat_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_print_pat (ε := ε) p) (runFuel kayo_print_app_step __k) =
      match __kayo_fn_print_pat_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_print_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, print_pat_dispatch]
  cases __kayo_fn_print_pat_fuel __k p <;> rfl

theorem print_pat_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_print_pat (ε := Empty) p) (runFuel kayo_print_app_step __k) = __kayo_fn_print_pat_fuel __k p := by
  unfold KayoProg.run
  rw [print_pat_request_eval]
  cases __kayo_fn_print_pat_fuel __k p <;> rfl


end KayoSpec
