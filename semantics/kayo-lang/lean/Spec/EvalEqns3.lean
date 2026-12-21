module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem expand_eval_tapes_ro_zero (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    __kayo_fn_expand_eval_tapes_ro_fuel 0 ts groups acc ro = .timeout := rfl

theorem expand_eval_tapes_ro_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    runFuel kayo_expand_eval_tapes_ro_step (__k + 1) (.call_expand_eval_tapes_ro ts groups acc ro) =
      tagOutcome kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro (KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro

theorem expand_eval_tapes_ro_succ (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    __kayo_fn_expand_eval_tapes_ro_fuel (__k + 1) ts groups acc ro = KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) := by
  unfold __kayo_fn_expand_eval_tapes_ro_fuel
  rw [expand_eval_tapes_ro_raw_succ]
  cases KayoProg.run (__kayo_body_expand_eval_tapes_ro ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) <;> rfl

theorem expand_eval_tapes_ro_dispatch (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    runFuel kayo_expand_eval_tapes_ro_step __k (.call_expand_eval_tapes_ro ts groups acc ro) = tagOutcome kayo_expand_eval_tapes_roOut.ret_expand_eval_tapes_ro (__kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro) := by
  cases __k with
  | zero => rfl
  | succ k => rw [expand_eval_tapes_ro_raw_succ, expand_eval_tapes_ro_succ]

theorem expand_eval_tapes_ro_return_tag (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) (__out : kayo_expand_eval_tapes_roOut)
    (__h : runFuel kayo_expand_eval_tapes_ro_step __k (.call_expand_eval_tapes_ro ts groups acc ro) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × (KayoSet String)), __out = .ret_expand_eval_tapes_ro __v ∧ __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro = .ok __v := by
  rw [expand_eval_tapes_ro_dispatch] at __h
  cases __r : __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem expand_eval_tapes_ro_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    KayoProg.eval (__kayo_req_expand_eval_tapes_ro (ε := ε) ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) =
      match __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_expand_eval_tapes_ro KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, expand_eval_tapes_ro_dispatch]
  cases __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rfl

theorem expand_eval_tapes_ro_request_run (__k : Nat) (ts : (List KTapeDecl)) (groups : (KayoMap String (List KTapeDecl))) (acc : (KayoMap String KType)) (ro : (KayoSet String)) :
    KayoProg.run (__kayo_req_expand_eval_tapes_ro (ε := Empty) ts groups acc ro) (runFuel kayo_expand_eval_tapes_ro_step __k) = __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro := by
  unfold KayoProg.run
  rw [expand_eval_tapes_ro_request_eval]
  cases __kayo_fn_expand_eval_tapes_ro_fuel __k ts groups acc ro <;> rfl


end KayoSpec
