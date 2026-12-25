module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_open_body_zero (p : KorePattern) :
    __kayo_fn_fc_open_body_fuel 0 p = .timeout := rfl

theorem fc_open_body_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_open_body_step (__k + 1) (.call_fc_open_body p) =
      tagOutcome kayo_fc_open_bodyOut.ret_fc_open_body (KayoProg.run (__kayo_body_fc_open_body p) (runFuel kayo_fc_open_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_open_body p) (runFuel kayo_fc_open_body_step __k) kayo_fc_open_bodyOut.ret_fc_open_body

theorem fc_open_body_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_fc_open_body_fuel (__k + 1) p = KayoProg.run (__kayo_body_fc_open_body p) (runFuel kayo_fc_open_body_step __k) := by
  unfold __kayo_fn_fc_open_body_fuel
  rw [fc_open_body_raw_succ]
  cases KayoProg.run (__kayo_body_fc_open_body p) (runFuel kayo_fc_open_body_step __k) <;> rfl

theorem fc_open_body_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_open_body_step __k (.call_fc_open_body p) = tagOutcome kayo_fc_open_bodyOut.ret_fc_open_body (__kayo_fn_fc_open_body_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_open_body_raw_succ, fc_open_body_succ]

theorem fc_open_body_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_fc_open_bodyOut)
    (__h : runFuel kayo_fc_open_body_step __k (.call_fc_open_body p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_fc_open_body __v ∧ __kayo_fn_fc_open_body_fuel __k p = .ok __v := by
  rw [fc_open_body_dispatch] at __h
  cases __r : __kayo_fn_fc_open_body_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_open_body_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_open_body (ε := ε) p) (runFuel kayo_fc_open_body_step __k) =
      match __kayo_fn_fc_open_body_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_open_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_open_body_dispatch]
  cases __kayo_fn_fc_open_body_fuel __k p <;> rfl

theorem fc_open_body_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_open_body (ε := Empty) p) (runFuel kayo_fc_open_body_step __k) = __kayo_fn_fc_open_body_fuel __k p := by
  unfold KayoProg.run
  rw [fc_open_body_request_eval]
  cases __kayo_fn_fc_open_body_fuel __k p <;> rfl


theorem fc_reduce_zero (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    __kayo_fn_fc_reduce_fuel 0 props reps parted f = .timeout := rfl

theorem fc_reduce_raw_succ (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    runFuel kayo_fc_reduce_step (__k + 1) (.call_fc_reduce props reps parted f) =
      tagOutcome kayo_fc_reduceOut.ret_fc_reduce (KayoProg.run (__kayo_body_fc_reduce props reps parted f) (runFuel kayo_fc_reduce_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_reduce props reps parted f) (runFuel kayo_fc_reduce_step __k) kayo_fc_reduceOut.ret_fc_reduce

theorem fc_reduce_succ (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    __kayo_fn_fc_reduce_fuel (__k + 1) props reps parted f = KayoProg.run (__kayo_body_fc_reduce props reps parted f) (runFuel kayo_fc_reduce_step __k) := by
  unfold __kayo_fn_fc_reduce_fuel
  rw [fc_reduce_raw_succ]
  cases KayoProg.run (__kayo_body_fc_reduce props reps parted f) (runFuel kayo_fc_reduce_step __k) <;> rfl

theorem fc_reduce_dispatch (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    runFuel kayo_fc_reduce_step __k (.call_fc_reduce props reps parted f) = tagOutcome kayo_fc_reduceOut.ret_fc_reduce (__kayo_fn_fc_reduce_fuel __k props reps parted f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_reduce_raw_succ, fc_reduce_succ]

theorem fc_reduce_return_tag (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) (__out : kayo_fc_reduceOut)
    (__h : runFuel kayo_fc_reduce_step __k (.call_fc_reduce props reps parted f) = .ok __out) :
    ∃ __v : Fm, __out = .ret_fc_reduce __v ∧ __kayo_fn_fc_reduce_fuel __k props reps parted f = .ok __v := by
  rw [fc_reduce_dispatch] at __h
  cases __r : __kayo_fn_fc_reduce_fuel __k props reps parted f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_reduce_request_eval {ε : Type} (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    KayoProg.eval (__kayo_req_fc_reduce (ε := ε) props reps parted f) (runFuel kayo_fc_reduce_step __k) =
      match __kayo_fn_fc_reduce_fuel __k props reps parted f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_reduce KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_reduce_dispatch]
  cases __kayo_fn_fc_reduce_fuel __k props reps parted f <;> rfl

theorem fc_reduce_request_run (__k : Nat) (props : (KayoMap String Bool)) (reps : (KayoMap String String)) (parted : (KayoSet String)) (f : Fm) :
    KayoProg.run (__kayo_req_fc_reduce (ε := Empty) props reps parted f) (runFuel kayo_fc_reduce_step __k) = __kayo_fn_fc_reduce_fuel __k props reps parted f := by
  unfold KayoProg.run
  rw [fc_reduce_request_eval]
  cases __kayo_fn_fc_reduce_fuel __k props reps parted f <;> rfl


theorem fc_width_zero (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    __kayo_fn_fc_width_fuel 0 p us = .timeout := rfl

theorem fc_width_raw_succ (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    runFuel kayo_fc_width_step (__k + 1) (.call_fc_width p us) =
      tagOutcome kayo_fc_widthOut.ret_fc_width (KayoProg.run (__kayo_body_fc_width p us) (runFuel kayo_fc_width_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_width p us) (runFuel kayo_fc_width_step __k) kayo_fc_widthOut.ret_fc_width

theorem fc_width_succ (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    __kayo_fn_fc_width_fuel (__k + 1) p us = KayoProg.run (__kayo_body_fc_width p us) (runFuel kayo_fc_width_step __k) := by
  unfold __kayo_fn_fc_width_fuel
  rw [fc_width_raw_succ]
  cases KayoProg.run (__kayo_body_fc_width p us) (runFuel kayo_fc_width_step __k) <;> rfl

theorem fc_width_dispatch (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    runFuel kayo_fc_width_step __k (.call_fc_width p us) = tagOutcome kayo_fc_widthOut.ret_fc_width (__kayo_fn_fc_width_fuel __k p us) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_width_raw_succ, fc_width_succ]

theorem fc_width_return_tag (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) (__out : kayo_fc_widthOut)
    (__h : runFuel kayo_fc_width_step __k (.call_fc_width p us) = .ok __out) :
    ∃ __v : Int, __out = .ret_fc_width __v ∧ __kayo_fn_fc_width_fuel __k p us = .ok __v := by
  rw [fc_width_dispatch] at __h
  cases __r : __kayo_fn_fc_width_fuel __k p us <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_width_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    KayoProg.eval (__kayo_req_fc_width (ε := ε) p us) (runFuel kayo_fc_width_step __k) =
      match __kayo_fn_fc_width_fuel __k p us with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_width KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_width_dispatch]
  cases __kayo_fn_fc_width_fuel __k p us <;> rfl

theorem fc_width_request_run (__k : Nat) (p : KorePattern) (us : (KayoMap String (List KorePattern))) :
    KayoProg.run (__kayo_req_fc_width (ε := Empty) p us) (runFuel kayo_fc_width_step __k) = __kayo_fn_fc_width_fuel __k p us := by
  unfold KayoProg.run
  rw [fc_width_request_eval]
  cases __kayo_fn_fc_width_fuel __k p us <;> rfl


theorem fc_term_zero (p : KorePattern) :
    __kayo_fn_fc_term_fuel 0 p = .timeout := rfl

theorem fc_term_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_term_step (__k + 1) (.call_fc_term p) =
      tagOutcome kayo_fc_termOut.ret_fc_term (KayoProg.run (__kayo_body_fc_term p) (runFuel kayo_fc_term_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_term p) (runFuel kayo_fc_term_step __k) kayo_fc_termOut.ret_fc_term

theorem fc_term_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_fc_term_fuel (__k + 1) p = KayoProg.run (__kayo_body_fc_term p) (runFuel kayo_fc_term_step __k) := by
  unfold __kayo_fn_fc_term_fuel
  rw [fc_term_raw_succ]
  cases KayoProg.run (__kayo_body_fc_term p) (runFuel kayo_fc_term_step __k) <;> rfl

theorem fc_term_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_term_step __k (.call_fc_term p) = tagOutcome kayo_fc_termOut.ret_fc_term (__kayo_fn_fc_term_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_term_raw_succ, fc_term_succ]

theorem fc_term_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_fc_termOut)
    (__h : runFuel kayo_fc_term_step __k (.call_fc_term p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_fc_term __v ∧ __kayo_fn_fc_term_fuel __k p = .ok __v := by
  rw [fc_term_dispatch] at __h
  cases __r : __kayo_fn_fc_term_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_term_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_term (ε := ε) p) (runFuel kayo_fc_term_step __k) =
      match __kayo_fn_fc_term_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_term KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_term_dispatch]
  cases __kayo_fn_fc_term_fuel __k p <;> rfl

theorem fc_term_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_term (ε := Empty) p) (runFuel kayo_fc_term_step __k) = __kayo_fn_fc_term_fuel __k p := by
  unfold KayoProg.run
  rw [fc_term_request_eval]
  cases __kayo_fn_fc_term_fuel __k p <;> rfl


end KayoSpec
