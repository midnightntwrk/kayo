module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_sub_pat_zero (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel 0 pat shape vars = .timeout := rfl

theorem bind_sub_pat_raw_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pat_step (__k + 1) (.call_bind_sub_pat pat shape vars) =
      tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pat (KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pat_step __k) kayo_bind_sub_patOut.ret_bind_sub_pat

theorem bind_sub_pat_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel (__k + 1) pat shape vars = KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pat_step __k) := by
  unfold __kayo_fn_bind_sub_pat_fuel
  rw [bind_sub_pat_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pat_step __k) <;> rfl

theorem bind_sub_pat_dispatch (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pat pat shape vars) = tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pat (__kayo_fn_bind_sub_pat_fuel __k pat shape vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pat_raw_succ, bind_sub_pat_succ]

theorem bind_sub_pat_return_tag (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patOut)
    (__h : runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pat pat shape vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pat __v ∧ __kayo_fn_bind_sub_pat_fuel __k pat shape vars = .ok __v := by
  rw [bind_sub_pat_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pat (ε := ε) pat shape vars) (runFuel kayo_bind_sub_pat_step __k) =
      match __kayo_fn_bind_sub_pat_fuel __k pat shape vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pat_dispatch]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl

theorem bind_sub_pat_request_run (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pat (ε := Empty) pat shape vars) (runFuel kayo_bind_sub_pat_step __k) = __kayo_fn_bind_sub_pat_fuel __k pat shape vars := by
  unfold KayoProg.run
  rw [bind_sub_pat_request_eval]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl


theorem bind_sub_pats_zero (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel 0 ps shs vars = .timeout := rfl

theorem bind_sub_pats_raw_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pat_step (__k + 1) (.call_bind_sub_pats ps shs vars) =
      tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pats (KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pat_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pat_step __k) kayo_bind_sub_patOut.ret_bind_sub_pats

theorem bind_sub_pats_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel (__k + 1) ps shs vars = KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pat_step __k) := by
  unfold __kayo_fn_bind_sub_pats_fuel
  rw [bind_sub_pats_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pat_step __k) <;> rfl

theorem bind_sub_pats_dispatch (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pats ps shs vars) = tagOutcome kayo_bind_sub_patOut.ret_bind_sub_pats (__kayo_fn_bind_sub_pats_fuel __k ps shs vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pats_raw_succ, bind_sub_pats_succ]

theorem bind_sub_pats_return_tag (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patOut)
    (__h : runFuel kayo_bind_sub_pat_step __k (.call_bind_sub_pats ps shs vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pats __v ∧ __kayo_fn_bind_sub_pats_fuel __k ps shs vars = .ok __v := by
  rw [bind_sub_pats_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pats (ε := ε) ps shs vars) (runFuel kayo_bind_sub_pat_step __k) =
      match __kayo_fn_bind_sub_pats_fuel __k ps shs vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pats_dispatch]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl

theorem bind_sub_pats_request_run (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pats (ε := Empty) ps shs vars) (runFuel kayo_bind_sub_pat_step __k) = __kayo_fn_bind_sub_pats_fuel __k ps shs vars := by
  unfold KayoProg.run
  rw [bind_sub_pats_request_eval]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl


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
