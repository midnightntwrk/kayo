module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_test_names_zero (t : KTestDecl) :
    __kayo_fn_v2_test_names_fuel 0 t = .timeout := rfl

theorem v2_test_names_raw_succ (__k : Nat) (t : KTestDecl) :
    runFuel kayo_v2_test_names_step (__k + 1) (.call_v2_test_names t) =
      tagOutcome kayo_v2_test_namesOut.ret_v2_test_names (KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) kayo_v2_test_namesOut.ret_v2_test_names

theorem v2_test_names_succ (__k : Nat) (t : KTestDecl) :
    __kayo_fn_v2_test_names_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) := by
  unfold __kayo_fn_v2_test_names_fuel
  rw [v2_test_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_test_names t) (runFuel kayo_v2_test_names_step __k) <;> rfl

theorem v2_test_names_dispatch (__k : Nat) (t : KTestDecl) :
    runFuel kayo_v2_test_names_step __k (.call_v2_test_names t) = tagOutcome kayo_v2_test_namesOut.ret_v2_test_names (__kayo_fn_v2_test_names_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_test_names_raw_succ, v2_test_names_succ]

theorem v2_test_names_return_tag (__k : Nat) (t : KTestDecl) (__out : kayo_v2_test_namesOut)
    (__h : runFuel kayo_v2_test_names_step __k (.call_v2_test_names t) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_test_names __v ∧ __kayo_fn_v2_test_names_fuel __k t = .ok __v := by
  rw [v2_test_names_dispatch] at __h
  cases __r : __kayo_fn_v2_test_names_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_test_names_request_eval {ε : Type} (__k : Nat) (t : KTestDecl) :
    KayoProg.eval (__kayo_req_v2_test_names (ε := ε) t) (runFuel kayo_v2_test_names_step __k) =
      match __kayo_fn_v2_test_names_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_test_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_test_names_dispatch]
  cases __kayo_fn_v2_test_names_fuel __k t <;> rfl

theorem v2_test_names_request_run (__k : Nat) (t : KTestDecl) :
    KayoProg.run (__kayo_req_v2_test_names (ε := Empty) t) (runFuel kayo_v2_test_names_step __k) = __kayo_fn_v2_test_names_fuel __k t := by
  unfold KayoProg.run
  rw [v2_test_names_request_eval]
  cases __kayo_fn_v2_test_names_fuel __k t <;> rfl


theorem expand_tapes_guarded_zero (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel 0 ts env acc check_pools visiting = .timeout := rfl

theorem expand_tapes_guarded_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step (__k + 1) (.call_expand_tapes_guarded ts env acc check_pools visiting) =
      tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded

theorem expand_tapes_guarded_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    __kayo_fn_expand_tapes_guarded_fuel (__k + 1) ts env acc check_pools visiting = KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) := by
  unfold __kayo_fn_expand_tapes_guarded_fuel
  rw [expand_tapes_guarded_raw_succ]
  cases KayoProg.run (__kayo_body_expand_tapes_guarded ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) <;> rfl

theorem expand_tapes_guarded_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = tagOutcome kayo_expand_tapes_guardedOut.ret_expand_tapes_guarded (__kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_tapes_guarded_raw_succ, expand_tapes_guarded_succ]

theorem expand_tapes_guarded_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) (__out : kayo_expand_tapes_guardedOut)
    (__h : runFuel kayo_expand_tapes_guarded_step __k (.call_expand_tapes_guarded ts env acc check_pools visiting) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (Bool × KType))), __out = .ret_expand_tapes_guarded __v ∧ __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting = .ok __v := by
  rw [expand_tapes_guarded_dispatch] at __h
  cases __r : __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_tapes_guarded_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.eval (__kayo_req_expand_tapes_guarded (ε := ε) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) =
      match __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_tapes_guarded KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_tapes_guarded_dispatch]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl

theorem expand_tapes_guarded_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (acc : (KayoMap String (Bool × KType))) (check_pools : Bool) (visiting : (KayoSet String)) :
    KayoProg.run (__kayo_req_expand_tapes_guarded (ε := Empty) ts env acc check_pools visiting) (runFuel kayo_expand_tapes_guarded_step __k) = __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting := by
  unfold KayoProg.run
  rw [expand_tapes_guarded_request_eval]
  cases __kayo_fn_expand_tapes_guarded_fuel __k ts env acc check_pools visiting <;> rfl


theorem qualify_import_zero («prefix» : String) (it : KTopItem) :
    __kayo_fn_qualify_import_fuel 0 «prefix» it = .timeout := rfl

theorem qualify_import_raw_succ (__k : Nat) («prefix» : String) (it : KTopItem) :
    runFuel kayo_qualify_import_step (__k + 1) (.call_qualify_import «prefix» it) =
      tagOutcome kayo_qualify_importOut.ret_qualify_import (KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) kayo_qualify_importOut.ret_qualify_import

theorem qualify_import_succ (__k : Nat) («prefix» : String) (it : KTopItem) :
    __kayo_fn_qualify_import_fuel (__k + 1) «prefix» it = KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) := by
  unfold __kayo_fn_qualify_import_fuel
  rw [qualify_import_raw_succ]
  cases KayoProg.run (__kayo_body_qualify_import «prefix» it) (runFuel kayo_qualify_import_step __k) <;> rfl

theorem qualify_import_dispatch (__k : Nat) («prefix» : String) (it : KTopItem) :
    runFuel kayo_qualify_import_step __k (.call_qualify_import «prefix» it) = tagOutcome kayo_qualify_importOut.ret_qualify_import (__kayo_fn_qualify_import_fuel __k «prefix» it) := by
  cases __k with
  | zero => rfl
  | succ k => rw [qualify_import_raw_succ, qualify_import_succ]

theorem qualify_import_return_tag (__k : Nat) («prefix» : String) (it : KTopItem) (__out : kayo_qualify_importOut)
    (__h : runFuel kayo_qualify_import_step __k (.call_qualify_import «prefix» it) = .ok __out) :
    ∃ __v : KTopItem, __out = .ret_qualify_import __v ∧ __kayo_fn_qualify_import_fuel __k «prefix» it = .ok __v := by
  rw [qualify_import_dispatch] at __h
  cases __r : __kayo_fn_qualify_import_fuel __k «prefix» it <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem qualify_import_request_eval {ε : Type} (__k : Nat) («prefix» : String) (it : KTopItem) :
    KayoProg.eval (__kayo_req_qualify_import (ε := ε) «prefix» it) (runFuel kayo_qualify_import_step __k) =
      match __kayo_fn_qualify_import_fuel __k «prefix» it with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_qualify_import KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, qualify_import_dispatch]
  cases __kayo_fn_qualify_import_fuel __k «prefix» it <;> rfl

theorem qualify_import_request_run (__k : Nat) («prefix» : String) (it : KTopItem) :
    KayoProg.run (__kayo_req_qualify_import (ε := Empty) «prefix» it) (runFuel kayo_qualify_import_step __k) = __kayo_fn_qualify_import_fuel __k «prefix» it := by
  unfold KayoProg.run
  rw [qualify_import_request_eval]
  cases __kayo_fn_qualify_import_fuel __k «prefix» it <;> rfl


end KayoSpec
