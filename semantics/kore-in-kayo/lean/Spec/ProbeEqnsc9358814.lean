module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem inner_zero (p : KorePattern) :
    __kayo_fn_inner_fuel 0 p = .timeout := rfl

theorem inner_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_inner_step (__k + 1) (.call_inner p) =
      tagOutcome kayo_innerOut.ret_inner (KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inner p) (runFuel kayo_inner_step __k) kayo_innerOut.ret_inner

theorem inner_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_inner_fuel (__k + 1) p = KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k) := by
  unfold __kayo_fn_inner_fuel
  rw [inner_raw_succ]
  cases KayoProg.run (__kayo_body_inner p) (runFuel kayo_inner_step __k) <;> rfl

theorem inner_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_inner_step __k (.call_inner p) = tagOutcome kayo_innerOut.ret_inner (__kayo_fn_inner_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inner_raw_succ, inner_succ]

theorem inner_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_innerOut)
    (__h : runFuel kayo_inner_step __k (.call_inner p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_inner __v ∧ __kayo_fn_inner_fuel __k p = .ok __v := by
  rw [inner_dispatch] at __h
  cases __r : __kayo_fn_inner_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inner_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_inner (ε := ε) p) (runFuel kayo_inner_step __k) =
      match __kayo_fn_inner_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inner_dispatch]
  cases __kayo_fn_inner_fuel __k p <;> rfl

theorem inner_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_inner (ε := Empty) p) (runFuel kayo_inner_step __k) = __kayo_fn_inner_fuel __k p := by
  unfold KayoProg.run
  rw [inner_request_eval]
  cases __kayo_fn_inner_fuel __k p <;> rfl


theorem stands_called_in_zero (a : Ask) («prefix» : String) (p : KorePattern) :
    __kayo_fn_stands_called_in_fuel 0 a «prefix» p = .timeout := rfl

theorem stands_called_in_raw_succ (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) :
    runFuel kayo_stands_called_in_step (__k + 1) (.call_stands_called_in a «prefix» p) =
      tagOutcome kayo_stands_called_inOut.ret_stands_called_in (KayoProg.run (__kayo_body_stands_called_in a «prefix» p) (runFuel kayo_stands_called_in_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_stands_called_in a «prefix» p) (runFuel kayo_stands_called_in_step __k) kayo_stands_called_inOut.ret_stands_called_in

theorem stands_called_in_succ (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) :
    __kayo_fn_stands_called_in_fuel (__k + 1) a «prefix» p = KayoProg.run (__kayo_body_stands_called_in a «prefix» p) (runFuel kayo_stands_called_in_step __k) := by
  unfold __kayo_fn_stands_called_in_fuel
  rw [stands_called_in_raw_succ]
  cases KayoProg.run (__kayo_body_stands_called_in a «prefix» p) (runFuel kayo_stands_called_in_step __k) <;> rfl

theorem stands_called_in_dispatch (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) :
    runFuel kayo_stands_called_in_step __k (.call_stands_called_in a «prefix» p) = tagOutcome kayo_stands_called_inOut.ret_stands_called_in (__kayo_fn_stands_called_in_fuel __k a «prefix» p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [stands_called_in_raw_succ, stands_called_in_succ]

theorem stands_called_in_return_tag (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) (__out : kayo_stands_called_inOut)
    (__h : runFuel kayo_stands_called_in_step __k (.call_stands_called_in a «prefix» p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_stands_called_in __v ∧ __kayo_fn_stands_called_in_fuel __k a «prefix» p = .ok __v := by
  rw [stands_called_in_dispatch] at __h
  cases __r : __kayo_fn_stands_called_in_fuel __k a «prefix» p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem stands_called_in_request_eval {ε : Type} (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_stands_called_in (ε := ε) a «prefix» p) (runFuel kayo_stands_called_in_step __k) =
      match __kayo_fn_stands_called_in_fuel __k a «prefix» p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_stands_called_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, stands_called_in_dispatch]
  cases __kayo_fn_stands_called_in_fuel __k a «prefix» p <;> rfl

theorem stands_called_in_request_run (__k : Nat) (a : Ask) («prefix» : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_stands_called_in (ε := Empty) a «prefix» p) (runFuel kayo_stands_called_in_step __k) = __kayo_fn_stands_called_in_fuel __k a «prefix» p := by
  unfold KayoProg.run
  rw [stands_called_in_request_eval]
  cases __kayo_fn_stands_called_in_fuel __k a «prefix» p <;> rfl


theorem asks_value_zero (p : KorePattern) :
    __kayo_fn_asks_value_fuel 0 p = .timeout := rfl

theorem asks_value_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_asks_value_step (__k + 1) (.call_asks_value p) =
      tagOutcome kayo_asks_valueOut.ret_asks_value (KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) kayo_asks_valueOut.ret_asks_value

theorem asks_value_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_asks_value_fuel (__k + 1) p = KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) := by
  unfold __kayo_fn_asks_value_fuel
  rw [asks_value_raw_succ]
  cases KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) <;> rfl

theorem asks_value_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_asks_value_step __k (.call_asks_value p) = tagOutcome kayo_asks_valueOut.ret_asks_value (__kayo_fn_asks_value_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [asks_value_raw_succ, asks_value_succ]

theorem asks_value_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_asks_valueOut)
    (__h : runFuel kayo_asks_value_step __k (.call_asks_value p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_asks_value __v ∧ __kayo_fn_asks_value_fuel __k p = .ok __v := by
  rw [asks_value_dispatch] at __h
  cases __r : __kayo_fn_asks_value_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem asks_value_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_asks_value (ε := ε) p) (runFuel kayo_asks_value_step __k) =
      match __kayo_fn_asks_value_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_asks_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, asks_value_dispatch]
  cases __kayo_fn_asks_value_fuel __k p <;> rfl

theorem asks_value_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_asks_value (ε := Empty) p) (runFuel kayo_asks_value_step __k) = __kayo_fn_asks_value_fuel __k p := by
  unfold KayoProg.run
  rw [asks_value_request_eval]
  cases __kayo_fn_asks_value_fuel __k p <;> rfl


theorem plain_reads_zero (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_plain_reads_fuel 0 a ps = .timeout := rfl

theorem plain_reads_raw_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_plain_reads_step (__k + 1) (.call_plain_reads a ps) =
      tagOutcome kayo_plain_readsOut.ret_plain_reads (KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) kayo_plain_readsOut.ret_plain_reads

theorem plain_reads_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_plain_reads_fuel (__k + 1) a ps = KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) := by
  unfold __kayo_fn_plain_reads_fuel
  rw [plain_reads_raw_succ]
  cases KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) <;> rfl

theorem plain_reads_dispatch (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_plain_reads_step __k (.call_plain_reads a ps) = tagOutcome kayo_plain_readsOut.ret_plain_reads (__kayo_fn_plain_reads_fuel __k a ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_reads_raw_succ, plain_reads_succ]

theorem plain_reads_return_tag (__k : Nat) (a : Ask) (ps : (List KoreParam)) (__out : kayo_plain_readsOut)
    (__h : runFuel kayo_plain_reads_step __k (.call_plain_reads a ps) = .ok __out) :
    ∃ __v : Bool, __out = .ret_plain_reads __v ∧ __kayo_fn_plain_reads_fuel __k a ps = .ok __v := by
  rw [plain_reads_dispatch] at __h
  cases __r : __kayo_fn_plain_reads_fuel __k a ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_reads_request_eval {ε : Type} (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.eval (__kayo_req_plain_reads (ε := ε) a ps) (runFuel kayo_plain_reads_step __k) =
      match __kayo_fn_plain_reads_fuel __k a ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain_reads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_reads_dispatch]
  cases __kayo_fn_plain_reads_fuel __k a ps <;> rfl

theorem plain_reads_request_run (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.run (__kayo_req_plain_reads (ε := Empty) a ps) (runFuel kayo_plain_reads_step __k) = __kayo_fn_plain_reads_fuel __k a ps := by
  unfold KayoProg.run
  rw [plain_reads_request_eval]
  cases __kayo_fn_plain_reads_fuel __k a ps <;> rfl


end KayoSpec
