module
public import IrSpec.EvalCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem text_before_zero (a : String) (b : String) (i : UInt64) :
    __kayo_fn_text_before_fuel 0 a b i = .timeout := rfl

theorem text_before_raw_succ (__k : Nat) (a : String) (b : String) (i : UInt64) :
    runFuel kayo_text_before_step (__k + 1) (.call_text_before a b i) =
      tagOutcome kayo_text_beforeOut.ret_text_before (KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) kayo_text_beforeOut.ret_text_before

theorem text_before_succ (__k : Nat) (a : String) (b : String) (i : UInt64) :
    __kayo_fn_text_before_fuel (__k + 1) a b i = KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) := by
  unfold __kayo_fn_text_before_fuel
  rw [text_before_raw_succ]
  cases KayoProg.run (__kayo_body_text_before a b i) (runFuel kayo_text_before_step __k) <;> rfl

theorem text_before_dispatch (__k : Nat) (a : String) (b : String) (i : UInt64) :
    runFuel kayo_text_before_step __k (.call_text_before a b i) = tagOutcome kayo_text_beforeOut.ret_text_before (__kayo_fn_text_before_fuel __k a b i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [text_before_raw_succ, text_before_succ]

theorem text_before_return_tag (__k : Nat) (a : String) (b : String) (i : UInt64) (__out : kayo_text_beforeOut)
    (__h : runFuel kayo_text_before_step __k (.call_text_before a b i) = .ok __out) :
    ∃ __v : Bool, __out = .ret_text_before __v ∧ __kayo_fn_text_before_fuel __k a b i = .ok __v := by
  rw [text_before_dispatch] at __h
  cases __r : __kayo_fn_text_before_fuel __k a b i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem text_before_request_eval {ε : Type} (__k : Nat) (a : String) (b : String) (i : UInt64) :
    KayoProg.eval (__kayo_req_text_before (ε := ε) a b i) (runFuel kayo_text_before_step __k) =
      match __kayo_fn_text_before_fuel __k a b i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_text_before KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, text_before_dispatch]
  cases __kayo_fn_text_before_fuel __k a b i <;> rfl

theorem text_before_request_run (__k : Nat) (a : String) (b : String) (i : UInt64) :
    KayoProg.run (__kayo_req_text_before (ε := Empty) a b i) (runFuel kayo_text_before_step __k) = __kayo_fn_text_before_fuel __k a b i := by
  unfold KayoProg.run
  rw [text_before_request_eval]
  cases __kayo_fn_text_before_fuel __k a b i <;> rfl


theorem render_bytes_zero (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel 0 bs i = .timeout := rfl

theorem render_bytes_raw_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step (__k + 1) (.call_render_bytes bs i) =
      tagOutcome kayo_render_bytesOut.ret_render_bytes (KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) kayo_render_bytesOut.ret_render_bytes

theorem render_bytes_succ (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    __kayo_fn_render_bytes_fuel (__k + 1) bs i = KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) := by
  unfold __kayo_fn_render_bytes_fuel
  rw [render_bytes_raw_succ]
  cases KayoProg.run (__kayo_body_render_bytes bs i) (runFuel kayo_render_bytes_step __k) <;> rfl

theorem render_bytes_dispatch (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = tagOutcome kayo_render_bytesOut.ret_render_bytes (__kayo_fn_render_bytes_fuel __k bs i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_bytes_raw_succ, render_bytes_succ]

theorem render_bytes_return_tag (__k : Nat) (bs : KayoBytes) (i : UInt64) (__out : kayo_render_bytesOut)
    (__h : runFuel kayo_render_bytes_step __k (.call_render_bytes bs i) = .ok __out) :
    ∃ __v : String, __out = .ret_render_bytes __v ∧ __kayo_fn_render_bytes_fuel __k bs i = .ok __v := by
  rw [render_bytes_dispatch] at __h
  cases __r : __kayo_fn_render_bytes_fuel __k bs i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_bytes_request_eval {ε : Type} (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.eval (__kayo_req_render_bytes (ε := ε) bs i) (runFuel kayo_render_bytes_step __k) =
      match __kayo_fn_render_bytes_fuel __k bs i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_bytes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_bytes_dispatch]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl

theorem render_bytes_request_run (__k : Nat) (bs : KayoBytes) (i : UInt64) :
    KayoProg.run (__kayo_req_render_bytes (ε := Empty) bs i) (runFuel kayo_render_bytes_step __k) = __kayo_fn_render_bytes_fuel __k bs i := by
  unfold KayoProg.run
  rw [render_bytes_request_eval]
  cases __kayo_fn_render_bytes_fuel __k bs i <;> rfl


theorem fw_popcnt_zero (a : Int) :
    __kayo_fn_fw_popcnt_fuel 0 a = .timeout := rfl

theorem fw_popcnt_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step (__k + 1) (.call_fw_popcnt a) =
      tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) kayo_fw_popcntOut.ret_fw_popcnt

theorem fw_popcnt_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_popcnt_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) := by
  unfold __kayo_fn_fw_popcnt_fuel
  rw [fw_popcnt_raw_succ]
  cases KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) <;> rfl

theorem fw_popcnt_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (__kayo_fn_fw_popcnt_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_popcnt_raw_succ, fw_popcnt_succ]

theorem fw_popcnt_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_popcntOut)
    (__h : runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_popcnt __v ∧ __kayo_fn_fw_popcnt_fuel __k a = .ok __v := by
  rw [fw_popcnt_dispatch] at __h
  cases __r : __kayo_fn_fw_popcnt_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_popcnt_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_popcnt (ε := ε) a) (runFuel kayo_fw_popcnt_step __k) =
      match __kayo_fn_fw_popcnt_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_popcnt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_popcnt_dispatch]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl

theorem fw_popcnt_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_popcnt (ε := Empty) a) (runFuel kayo_fw_popcnt_step __k) = __kayo_fn_fw_popcnt_fuel __k a := by
  unfold KayoProg.run
  rw [fw_popcnt_request_eval]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl


end KayoSpec.IrSpec
