module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ctor_enum_name_zero (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel 0 c i n = .timeout := rfl

theorem ctor_enum_name_raw_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step (__k + 1) (.call_ctor_enum_name c i n) =
      tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) kayo_ctor_enum_nameOut.ret_ctor_enum_name

theorem ctor_enum_name_succ (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    __kayo_fn_ctor_enum_name_fuel (__k + 1) c i n = KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) := by
  unfold __kayo_fn_ctor_enum_name_fuel
  rw [ctor_enum_name_raw_succ]
  cases KayoProg.run (__kayo_body_ctor_enum_name c i n) (runFuel kayo_ctor_enum_name_step __k) <;> rfl

theorem ctor_enum_name_dispatch (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = tagOutcome kayo_ctor_enum_nameOut.ret_ctor_enum_name (__kayo_fn_ctor_enum_name_fuel __k c i n) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ctor_enum_name_raw_succ, ctor_enum_name_succ]

theorem ctor_enum_name_return_tag (__k : Nat) (c : String) (i : UInt64) (n : UInt64) (__out : kayo_ctor_enum_nameOut)
    (__h : runFuel kayo_ctor_enum_name_step __k (.call_ctor_enum_name c i n) = .ok __out) :
    ∃ __v : String, __out = .ret_ctor_enum_name __v ∧ __kayo_fn_ctor_enum_name_fuel __k c i n = .ok __v := by
  rw [ctor_enum_name_dispatch] at __h
  cases __r : __kayo_fn_ctor_enum_name_fuel __k c i n <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ctor_enum_name_request_eval {ε : Type} (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.eval (__kayo_req_ctor_enum_name (ε := ε) c i n) (runFuel kayo_ctor_enum_name_step __k) =
      match __kayo_fn_ctor_enum_name_fuel __k c i n with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ctor_enum_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ctor_enum_name_dispatch]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl

theorem ctor_enum_name_request_run (__k : Nat) (c : String) (i : UInt64) (n : UInt64) :
    KayoProg.run (__kayo_req_ctor_enum_name (ε := Empty) c i n) (runFuel kayo_ctor_enum_name_step __k) = __kayo_fn_ctor_enum_name_fuel __k c i n := by
  unfold KayoProg.run
  rw [ctor_enum_name_request_eval]
  cases __kayo_fn_ctor_enum_name_fuel __k c i n <;> rfl


theorem desugar_hook_items_pipes_zero (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel 0 hs = .timeout := rfl

theorem desugar_hook_items_pipes_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step (__k + 1) (.call_desugar_hook_items_pipes hs) =
      tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes

theorem desugar_hook_items_pipes_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_desugar_hook_items_pipes_fuel (__k + 1) hs = KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) := by
  unfold __kayo_fn_desugar_hook_items_pipes_fuel
  rw [desugar_hook_items_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_hook_items_pipes hs) (runFuel kayo_desugar_hook_items_pipes_step __k) <;> rfl

theorem desugar_hook_items_pipes_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = tagOutcome kayo_desugar_hook_items_pipesOut.ret_desugar_hook_items_pipes (__kayo_fn_desugar_hook_items_pipes_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_hook_items_pipes_raw_succ, desugar_hook_items_pipes_succ]

theorem desugar_hook_items_pipes_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_desugar_hook_items_pipesOut)
    (__h : runFuel kayo_desugar_hook_items_pipes_step __k (.call_desugar_hook_items_pipes hs) = .ok __out) :
    ∃ __v : (Except String (List KHookItem)), __out = .ret_desugar_hook_items_pipes __v ∧ __kayo_fn_desugar_hook_items_pipes_fuel __k hs = .ok __v := by
  rw [desugar_hook_items_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_hook_items_pipes_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_desugar_hook_items_pipes (ε := ε) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) =
      match __kayo_fn_desugar_hook_items_pipes_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_hook_items_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_hook_items_pipes_dispatch]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl

theorem desugar_hook_items_pipes_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_desugar_hook_items_pipes (ε := Empty) hs) (runFuel kayo_desugar_hook_items_pipes_step __k) = __kayo_fn_desugar_hook_items_pipes_fuel __k hs := by
  unfold KayoProg.run
  rw [desugar_hook_items_pipes_request_eval]
  cases __kayo_fn_desugar_hook_items_pipes_fuel __k hs <;> rfl


theorem try_ok_tape_diffs_zero (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel 0 ds = .timeout := rfl

theorem try_ok_tape_diffs_raw_succ (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step (__k + 1) (.call_try_ok_tape_diffs ds) =
      tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs

theorem try_ok_tape_diffs_succ (__k : Nat) (ds : (List KTapeDiff)) :
    __kayo_fn_try_ok_tape_diffs_fuel (__k + 1) ds = KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) := by
  unfold __kayo_fn_try_ok_tape_diffs_fuel
  rw [try_ok_tape_diffs_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_tape_diffs ds) (runFuel kayo_try_ok_tape_diffs_step __k) <;> rfl

theorem try_ok_tape_diffs_dispatch (__k : Nat) (ds : (List KTapeDiff)) :
    runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = tagOutcome kayo_try_ok_tape_diffsOut.ret_try_ok_tape_diffs (__kayo_fn_try_ok_tape_diffs_fuel __k ds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_tape_diffs_raw_succ, try_ok_tape_diffs_succ]

theorem try_ok_tape_diffs_return_tag (__k : Nat) (ds : (List KTapeDiff)) (__out : kayo_try_ok_tape_diffsOut)
    (__h : runFuel kayo_try_ok_tape_diffs_step __k (.call_try_ok_tape_diffs ds) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_tape_diffs __v ∧ __kayo_fn_try_ok_tape_diffs_fuel __k ds = .ok __v := by
  rw [try_ok_tape_diffs_dispatch] at __h
  cases __r : __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_tape_diffs_request_eval {ε : Type} (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.eval (__kayo_req_try_ok_tape_diffs (ε := ε) ds) (runFuel kayo_try_ok_tape_diffs_step __k) =
      match __kayo_fn_try_ok_tape_diffs_fuel __k ds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_tape_diffs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_tape_diffs_dispatch]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl

theorem try_ok_tape_diffs_request_run (__k : Nat) (ds : (List KTapeDiff)) :
    KayoProg.run (__kayo_req_try_ok_tape_diffs (ε := Empty) ds) (runFuel kayo_try_ok_tape_diffs_step __k) = __kayo_fn_try_ok_tape_diffs_fuel __k ds := by
  unfold KayoProg.run
  rw [try_ok_tape_diffs_request_eval]
  cases __kayo_fn_try_ok_tape_diffs_fuel __k ds <;> rfl


end KayoSpec
