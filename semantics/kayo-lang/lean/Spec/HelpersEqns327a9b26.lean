module
public import Spec.Helpers

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bit_len_pos_zero (n : Int) :
    __kayo_fn_bit_len_pos_fuel 0 n = .timeout := rfl

theorem bit_len_pos_raw_succ (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step (__k + 1) (.call_bit_len_pos n) =
      tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) kayo_bit_len_posOut.ret_bit_len_pos

theorem bit_len_pos_succ (__k : Nat) (n : Int) :
    __kayo_fn_bit_len_pos_fuel (__k + 1) n = KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) := by
  unfold __kayo_fn_bit_len_pos_fuel
  rw [bit_len_pos_raw_succ]
  cases KayoProg.run (__kayo_body_bit_len_pos n) (runFuel kayo_bit_len_pos_step __k) <;> rfl

theorem bit_len_pos_dispatch (__k : Nat) (n : Int) :
    runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = tagOutcome kayo_bit_len_posOut.ret_bit_len_pos (__kayo_fn_bit_len_pos_fuel __k n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bit_len_pos_raw_succ, bit_len_pos_succ]

theorem bit_len_pos_return_tag (__k : Nat) (n : Int) (__out : kayo_bit_len_posOut)
    (__h : runFuel kayo_bit_len_pos_step __k (.call_bit_len_pos n) = .ok __out) :
    ∃ __v : Int, __out = .ret_bit_len_pos __v ∧ __kayo_fn_bit_len_pos_fuel __k n = .ok __v := by
  rw [bit_len_pos_dispatch] at __h
  cases __r : __kayo_fn_bit_len_pos_fuel __k n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bit_len_pos_request_eval {ε : Type} (__k : Nat) (n : Int) :
    KayoProg.eval (__kayo_req_bit_len_pos (ε := ε) n) (runFuel kayo_bit_len_pos_step __k) =
      match __kayo_fn_bit_len_pos_fuel __k n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bit_len_pos KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bit_len_pos_dispatch]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl

theorem bit_len_pos_request_run (__k : Nat) (n : Int) :
    KayoProg.run (__kayo_req_bit_len_pos (ε := Empty) n) (runFuel kayo_bit_len_pos_step __k) = __kayo_fn_bit_len_pos_fuel __k n := by
  unfold KayoProg.run
  rw [bit_len_pos_request_eval]
  cases __kayo_fn_bit_len_pos_fuel __k n <;> rfl


end KayoSpec
