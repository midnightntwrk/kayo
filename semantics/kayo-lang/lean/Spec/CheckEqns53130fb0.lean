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

theorem try_ok_block_zero (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel 0 b t = .timeout := rfl

theorem try_ok_block_raw_succ (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step (__k + 1) (.call_try_ok_block b t) =
      tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) kayo_try_ok_blockOut.ret_try_ok_block

theorem try_ok_block_succ (__k : Nat) (b : KBlock) (t : Bool) :
    __kayo_fn_try_ok_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) := by
  unfold __kayo_fn_try_ok_block_fuel
  rw [try_ok_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_block b t) (runFuel kayo_try_ok_block_step __k) <;> rfl

theorem try_ok_block_dispatch (__k : Nat) (b : KBlock) (t : Bool) :
    runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = tagOutcome kayo_try_ok_blockOut.ret_try_ok_block (__kayo_fn_try_ok_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_block_raw_succ, try_ok_block_succ]

theorem try_ok_block_return_tag (__k : Nat) (b : KBlock) (t : Bool) (__out : kayo_try_ok_blockOut)
    (__h : runFuel kayo_try_ok_block_step __k (.call_try_ok_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_block __v ∧ __kayo_fn_try_ok_block_fuel __k b t = .ok __v := by
  rw [try_ok_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_block_request_eval {ε : Type} (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_block (ε := ε) b t) (runFuel kayo_try_ok_block_step __k) =
      match __kayo_fn_try_ok_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_block_dispatch]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl

theorem try_ok_block_request_run (__k : Nat) (b : KBlock) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_block (ε := Empty) b t) (runFuel kayo_try_ok_block_step __k) = __kayo_fn_try_ok_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_block_request_eval]
  cases __kayo_fn_try_ok_block_fuel __k b t <;> rfl


end KayoSpec
