module
public import RegexSpec.Regex

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.RegexSpec

theorem re_prefix_drive_zero (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    __kayo_fn_re_prefix_drive_fuel 0 has_wb s start len st steps = .timeout := rfl

theorem re_prefix_drive_raw_succ (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    runFuel kayo_re_prefix_drive_step (__k + 1) (.call_re_prefix_drive has_wb s start len st steps) =
      tagOutcome kayo_re_prefix_driveOut.ret_re_prefix_drive (KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) kayo_re_prefix_driveOut.ret_re_prefix_drive

theorem re_prefix_drive_succ (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    __kayo_fn_re_prefix_drive_fuel (__k + 1) has_wb s start len st steps = KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) := by
  unfold __kayo_fn_re_prefix_drive_fuel
  rw [re_prefix_drive_raw_succ]
  cases KayoProg.run (__kayo_body_re_prefix_drive has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) <;> rfl

theorem re_prefix_drive_dispatch (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    runFuel kayo_re_prefix_drive_step __k (.call_re_prefix_drive has_wb s start len st steps) = tagOutcome kayo_re_prefix_driveOut.ret_re_prefix_drive (__kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_prefix_drive_raw_succ, re_prefix_drive_succ]

theorem re_prefix_drive_return_tag (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) (__out : kayo_re_prefix_driveOut)
    (__h : runFuel kayo_re_prefix_drive_step __k (.call_re_prefix_drive has_wb s start len st steps) = .ok __out) :
    ∃ __v : RePrefixRes, __out = .ret_re_prefix_drive __v ∧ __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps = .ok __v := by
  rw [re_prefix_drive_dispatch] at __h
  cases __r : __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_prefix_drive_request_eval {ε : Type} (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    KayoProg.eval (__kayo_req_re_prefix_drive (ε := ε) has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) =
      match __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_prefix_drive KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_prefix_drive_dispatch]
  cases __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rfl

theorem re_prefix_drive_request_run (__k : Nat) (has_wb : Bool) (s : String) (start : UInt64) (len : UInt64) (st : RePrefixState) (steps : UInt64) :
    KayoProg.run (__kayo_req_re_prefix_drive (ε := Empty) has_wb s start len st steps) (runFuel kayo_re_prefix_drive_step __k) = __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps := by
  unfold KayoProg.run
  rw [re_prefix_drive_request_eval]
  cases __kayo_fn_re_prefix_drive_fuel __k has_wb s start len st steps <;> rfl


end KayoSpec.RegexSpec
