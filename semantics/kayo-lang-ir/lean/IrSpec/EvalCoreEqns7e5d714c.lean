module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem annotate_zero (t : CoreTy) (v : CoreVal) :
    __kayo_fn_annotate_fuel 0 t v = .timeout := rfl

theorem annotate_raw_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    runFuel kayo_annotate_step (__k + 1) (.call_annotate t v) =
      tagOutcome kayo_annotateOut.ret_annotate (KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) kayo_annotateOut.ret_annotate

theorem annotate_succ (__k : Nat) (t : CoreTy) (v : CoreVal) :
    __kayo_fn_annotate_fuel (__k + 1) t v = KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) := by
  unfold __kayo_fn_annotate_fuel
  rw [annotate_raw_succ]
  cases KayoProg.run (__kayo_body_annotate t v) (runFuel kayo_annotate_step __k) <;> rfl

theorem annotate_dispatch (__k : Nat) (t : CoreTy) (v : CoreVal) :
    runFuel kayo_annotate_step __k (.call_annotate t v) = tagOutcome kayo_annotateOut.ret_annotate (__kayo_fn_annotate_fuel __k t v) := by
  cases __k with
  | zero => rfl
  | succ k => rw [annotate_raw_succ, annotate_succ]

theorem annotate_return_tag (__k : Nat) (t : CoreTy) (v : CoreVal) (__out : kayo_annotateOut)
    (__h : runFuel kayo_annotate_step __k (.call_annotate t v) = .ok __out) :
    ∃ __v : CoreVal, __out = .ret_annotate __v ∧ __kayo_fn_annotate_fuel __k t v = .ok __v := by
  rw [annotate_dispatch] at __h
  cases __r : __kayo_fn_annotate_fuel __k t v <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem annotate_request_eval {ε : Type} (__k : Nat) (t : CoreTy) (v : CoreVal) :
    KayoProg.eval (__kayo_req_annotate (ε := ε) t v) (runFuel kayo_annotate_step __k) =
      match __kayo_fn_annotate_fuel __k t v with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_annotate KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, annotate_dispatch]
  cases __kayo_fn_annotate_fuel __k t v <;> rfl

theorem annotate_request_run (__k : Nat) (t : CoreTy) (v : CoreVal) :
    KayoProg.run (__kayo_req_annotate (ε := Empty) t v) (runFuel kayo_annotate_step __k) = __kayo_fn_annotate_fuel __k t v := by
  unfold KayoProg.run
  rw [annotate_request_eval]
  cases __kayo_fn_annotate_fuel __k t v <;> rfl


end KayoSpec.IrSpec
