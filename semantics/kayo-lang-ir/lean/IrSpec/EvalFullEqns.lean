module
public import IrSpec.EvalFull
public import IrSpec.EvalCoreEqns
import all Init.Data.Int.Repr
import all Init.Data.Repr

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec.IrSpec

theorem run_machine_loop_zero (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel 0 m fuel trace cur w = .timeout := rfl

theorem run_machine_loop_raw_succ (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    runFuel kayo_run_machine_loop_step (__k + 1) (.call_run_machine_loop m fuel trace cur w) =
      tagOutcome kayo_run_machine_loopOut.ret_run_machine_loop (KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) kayo_run_machine_loopOut.ret_run_machine_loop

theorem run_machine_loop_succ (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel (__k + 1) m fuel trace cur w = KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) := by
  unfold __kayo_fn_run_machine_loop_fuel
  rw [run_machine_loop_raw_succ]
  cases KayoProg.run (__kayo_body_run_machine_loop m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) <;> rfl

theorem run_machine_loop_dispatch (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    runFuel kayo_run_machine_loop_step __k (.call_run_machine_loop m fuel trace cur w) = tagOutcome kayo_run_machine_loopOut.ret_run_machine_loop (__kayo_fn_run_machine_loop_fuel __k m fuel trace cur w) := by
  cases __k with
  | zero => rfl
  | succ k => rw [run_machine_loop_raw_succ, run_machine_loop_succ]

theorem run_machine_loop_return_tag (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) (__out : kayo_run_machine_loopOut)
    (__h : runFuel kayo_run_machine_loop_step __k (.call_run_machine_loop m fuel trace cur w) = .ok __out) :
    ∃ __v : (Except String (List CoreStep)), __out = .ret_run_machine_loop __v ∧ __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w = .ok __v := by
  rw [run_machine_loop_dispatch] at __h
  cases __r : __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem run_machine_loop_request_eval {ε : Type} (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    KayoProg.eval (__kayo_req_run_machine_loop (ε := ε) m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) =
      match __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_run_machine_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, run_machine_loop_dispatch]
  cases __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w <;> rfl

theorem run_machine_loop_request_run (__k : Nat) (m : CoreMachine) (fuel : Int) (trace : (List CoreStep)) (cur : CoreStep) (w : World) :
    KayoProg.run (__kayo_req_run_machine_loop (ε := Empty) m fuel trace cur w) (runFuel kayo_run_machine_loop_step __k) = __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w := by
  unfold KayoProg.run
  rw [run_machine_loop_request_eval]
  cases __kayo_fn_run_machine_loop_fuel __k m fuel trace cur w <;> rfl


theorem ordinary_dispatcher_budget : defaultFuel = 4096 := by decide
theorem machine_dispatcher_budget : irMachineDispatcherFuel = 10001 := by decide
theorem machine_step_limit : __kayo_fn_machine_steps_limit = 200000 := rfl

theorem machine_zero_dispatcher (m : CoreMachine) (remaining : Int) (tr : List CoreStep)
    (s : CoreStep) (w : World) :
    __kayo_fn_run_machine_loop_fuel 0 m remaining tr s w = .timeout :=
  run_machine_loop_zero m remaining tr s w

theorem machine_zero_counter (k : Nat) (m : CoreMachine) (tr : List CoreStep) (s : CoreStep) (w : World)
    {next : CoreStep} (ht : __kayo_fn_is_terminal_state m s.cur_state = .ok false)
    (hf : __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)) :
    __kayo_fn_run_machine_loop_fuel (k + 1) m 0 tr s w =
      .ok (.error "incomplete:fuel-exhausted:200000") := by
  rw [run_machine_loop_succ]
  simp only [__kayo_body_run_machine_loop, ht, hf, KayoProg.run_bind, KayoProg.run_kLift,
    KayoBody.lift, KayoProg.run_lift, Bool.false_eq_true, ↓reduceIte]
  rfl

def AlwaysFires (m : CoreMachine) (w : World) : Prop :=
  ∀ s : CoreStep, __kayo_fn_is_terminal_state m s.cur_state = .ok false ∧
    ∃ next, __kayo_fn_try_auto_rules m m.rules s w = .ok (.Fired next)

theorem machine_firing_step (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n k : Nat) (tr : List CoreStep) (s : CoreStep) :
    ∃ next, __kayo_fn_run_machine_loop_fuel (k + 1) m (Int.ofNat (n + 1)) tr s w =
      __kayo_fn_run_machine_loop_fuel k m (Int.ofNat n) (tr ++ [next]) next w := by
  obtain ⟨ht, next, hf⟩ := fires s
  refine ⟨next, ?_⟩
  rw [run_machine_loop_succ]
  have sub : KayoInt.kSub (Int.ofNat (n + 1)) 1 = .ok (Int.ofNat n) := by
    change KayoRes.ok (Int.ofNat (n + 1) - 1) = _
    congr 1
    change ((n : Int) + 1) - 1 = (n : Int)
    omega
  have pos : ¬ Int.ofNat (n + 1) ≤ 0 := by
    change ¬ (n : Int) + 1 ≤ 0
    omega
  simp only [__kayo_body_run_machine_loop, decide_eq_true_eq, pos, ht, hf, sub,
    KayoProg.run_bind, KayoProg.run_kLift, KayoBody.lift, KayoProg.run_lift,
    Bool.false_eq_true, ↓reduceIte, run_machine_loop_request_run]

theorem machine_limit_exact (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel (n + 1) m (Int.ofNat n) tr s w =
      .ok (.error "incomplete:fuel-exhausted:200000") := by
  induction n generalizing tr s with
  | zero =>
    obtain ⟨ht, next, hf⟩ := fires s
    exact machine_zero_counter 0 m tr s w ht hf
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n (n + 1) tr s
    exact h.trans (ih _ _)

theorem machine_limit_one_short (m : CoreMachine) (w : World) (fires : AlwaysFires m w)
    (n : Nat) (tr : List CoreStep) (s : CoreStep) :
    __kayo_fn_run_machine_loop_fuel n m (Int.ofNat n) tr s w = .timeout := by
  induction n generalizing tr s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨next, h⟩ := machine_firing_step m w fires n n tr s
    exact h.trans (ih _ _)

end KayoSpec.IrSpec
