module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem bind_sub_pats_zero (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel 0 ps shs vars = .timeout := rfl

theorem bind_sub_pats_raw_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pats ps shs vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pats

theorem bind_sub_pats_succ (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pats_fuel (__k + 1) ps shs vars = KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pats_fuel
  rw [bind_sub_pats_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pats ps shs vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pats_dispatch (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pats (__kayo_fn_bind_sub_pats_fuel __k ps shs vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pats_raw_succ, bind_sub_pats_succ]

theorem bind_sub_pats_return_tag (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pats ps shs vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pats __v ∧ __kayo_fn_bind_sub_pats_fuel __k ps shs vars = .ok __v := by
  rw [bind_sub_pats_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pats_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pats (ε := ε) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pats_fuel __k ps shs vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pats_dispatch]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl

theorem bind_sub_pats_request_run (__k : Nat) (ps : (List KPat)) (shs : (List SubValShape)) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pats (ε := Empty) ps shs vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pats_fuel __k ps shs vars := by
  unfold KayoProg.run
  rw [bind_sub_pats_request_eval]
  cases __kayo_fn_bind_sub_pats_fuel __k ps shs vars <;> rfl


theorem bind_sub_pat_zero (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel 0 pat shape vars = .timeout := rfl

theorem bind_sub_pat_raw_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step (__k + 1) (.call_bind_sub_pat pat shape vars) =
      tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) kayo_bind_sub_patsOut.ret_bind_sub_pat

theorem bind_sub_pat_succ (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    __kayo_fn_bind_sub_pat_fuel (__k + 1) pat shape vars = KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) := by
  unfold __kayo_fn_bind_sub_pat_fuel
  rw [bind_sub_pat_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sub_pat pat shape vars) (runFuel kayo_bind_sub_pats_step __k) <;> rfl

theorem bind_sub_pat_dispatch (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = tagOutcome kayo_bind_sub_patsOut.ret_bind_sub_pat (__kayo_fn_bind_sub_pat_fuel __k pat shape vars) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sub_pat_raw_succ, bind_sub_pat_succ]

theorem bind_sub_pat_return_tag (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) (__out : kayo_bind_sub_patsOut)
    (__h : runFuel kayo_bind_sub_pats_step __k (.call_bind_sub_pat pat shape vars) = .ok __out) :
    ∃ __v : (KayoMap String SubValShape), __out = .ret_bind_sub_pat __v ∧ __kayo_fn_bind_sub_pat_fuel __k pat shape vars = .ok __v := by
  rw [bind_sub_pat_dispatch] at __h
  cases __r : __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sub_pat_request_eval {ε : Type} (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.eval (__kayo_req_bind_sub_pat (ε := ε) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) =
      match __kayo_fn_bind_sub_pat_fuel __k pat shape vars with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sub_pat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sub_pat_dispatch]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl

theorem bind_sub_pat_request_run (__k : Nat) (pat : KPat) (shape : SubValShape) (vars : (KayoMap String SubValShape)) :
    KayoProg.run (__kayo_req_bind_sub_pat (ε := Empty) pat shape vars) (runFuel kayo_bind_sub_pats_step __k) = __kayo_fn_bind_sub_pat_fuel __k pat shape vars := by
  unfold KayoProg.run
  rw [bind_sub_pat_request_eval]
  cases __kayo_fn_bind_sub_pat_fuel __k pat shape vars <;> rfl


theorem v2_walk_instances_zero (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel 0 todo g seen = .timeout := rfl

theorem v2_walk_instances_raw_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step (__k + 1) (.call_v2_walk_instances todo g seen) =
      tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) kayo_v2_walk_instancesOut.ret_v2_walk_instances

theorem v2_walk_instances_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) := by
  unfold __kayo_fn_v2_walk_instances_fuel
  rw [v2_walk_instances_raw_succ]
  cases KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) <;> rfl

theorem v2_walk_instances_dispatch (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (__kayo_fn_v2_walk_instances_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_walk_instances_raw_succ, v2_walk_instances_succ]

theorem v2_walk_instances_return_tag (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) (__out : kayo_v2_walk_instancesOut)
    (__h : runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_walk_instances __v ∧ __kayo_fn_v2_walk_instances_fuel __k todo g seen = .ok __v := by
  rw [v2_walk_instances_dispatch] at __h
  cases __r : __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_walk_instances_request_eval {ε : Type} (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_walk_instances (ε := ε) todo g seen) (runFuel kayo_v2_walk_instances_step __k) =
      match __kayo_fn_v2_walk_instances_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_walk_instances KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_walk_instances_dispatch]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl

theorem v2_walk_instances_request_run (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_walk_instances (ε := Empty) todo g seen) (runFuel kayo_v2_walk_instances_step __k) = __kayo_fn_v2_walk_instances_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_walk_instances_request_eval]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl


end KayoSpec
