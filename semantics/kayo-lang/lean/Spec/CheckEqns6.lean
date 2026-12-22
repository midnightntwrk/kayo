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


theorem collect_tape_decl_names_zero (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    __kayo_fn_collect_tape_decl_names_fuel 0 ts seen_groups visiting acc = .timeout := rfl

theorem collect_tape_decl_names_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    runFuel kayo_collect_tape_decl_names_step (__k + 1) (.call_collect_tape_decl_names ts seen_groups visiting acc) =
      tagOutcome kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names (KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names

theorem collect_tape_decl_names_succ (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    __kayo_fn_collect_tape_decl_names_fuel (__k + 1) ts seen_groups visiting acc = KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) := by
  unfold __kayo_fn_collect_tape_decl_names_fuel
  rw [collect_tape_decl_names_raw_succ]
  cases KayoProg.run (__kayo_body_collect_tape_decl_names ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) <;> rfl

theorem collect_tape_decl_names_dispatch (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    runFuel kayo_collect_tape_decl_names_step __k (.call_collect_tape_decl_names ts seen_groups visiting acc) = tagOutcome kayo_collect_tape_decl_namesOut.ret_collect_tape_decl_names (__kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_tape_decl_names_raw_succ, collect_tape_decl_names_succ]

theorem collect_tape_decl_names_return_tag (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) (__out : kayo_collect_tape_decl_namesOut)
    (__h : runFuel kayo_collect_tape_decl_names_step __k (.call_collect_tape_decl_names ts seen_groups visiting acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_collect_tape_decl_names __v ∧ __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc = .ok __v := by
  rw [collect_tape_decl_names_dispatch] at __h
  cases __r : __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_tape_decl_names_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    KayoProg.eval (__kayo_req_collect_tape_decl_names (ε := ε) ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) =
      match __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_tape_decl_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_tape_decl_names_dispatch]
  cases __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rfl

theorem collect_tape_decl_names_request_run (__k : Nat) (ts : (List KTapeDecl)) (seen_groups : (KayoMap String (List KTapeDecl))) (visiting : (KayoSet String)) (acc : (List String)) :
    KayoProg.run (__kayo_req_collect_tape_decl_names (ε := Empty) ts seen_groups visiting acc) (runFuel kayo_collect_tape_decl_names_step __k) = __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc := by
  unfold KayoProg.run
  rw [collect_tape_decl_names_request_eval]
  cases __kayo_fn_collect_tape_decl_names_fuel __k ts seen_groups visiting acc <;> rfl


theorem collect_machine_item_tape_names_zero (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel 0 mitems seen_groups acc = .timeout := rfl

theorem collect_machine_item_tape_names_raw_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step (__k + 1) (.call_collect_machine_item_tape_names mitems seen_groups acc) =
      tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names

theorem collect_machine_item_tape_names_succ (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    __kayo_fn_collect_machine_item_tape_names_fuel (__k + 1) mitems seen_groups acc = KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) := by
  unfold __kayo_fn_collect_machine_item_tape_names_fuel
  rw [collect_machine_item_tape_names_raw_succ]
  cases KayoProg.run (__kayo_body_collect_machine_item_tape_names mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) <;> rfl

theorem collect_machine_item_tape_names_dispatch (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = tagOutcome kayo_collect_machine_item_tape_namesOut.ret_collect_machine_item_tape_names (__kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_machine_item_tape_names_raw_succ, collect_machine_item_tape_names_succ]

theorem collect_machine_item_tape_names_return_tag (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) (__out : kayo_collect_machine_item_tape_namesOut)
    (__h : runFuel kayo_collect_machine_item_tape_names_step __k (.call_collect_machine_item_tape_names mitems seen_groups acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_collect_machine_item_tape_names __v ∧ __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc = .ok __v := by
  rw [collect_machine_item_tape_names_dispatch] at __h
  cases __r : __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_machine_item_tape_names_request_eval {ε : Type} (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.eval (__kayo_req_collect_machine_item_tape_names (ε := ε) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) =
      match __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_machine_item_tape_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_machine_item_tape_names_dispatch]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl

theorem collect_machine_item_tape_names_request_run (__k : Nat) (mitems : (List KMachineItem)) (seen_groups : (KayoMap String (List KTapeDecl))) (acc : (List String)) :
    KayoProg.run (__kayo_req_collect_machine_item_tape_names (ε := Empty) mitems seen_groups acc) (runFuel kayo_collect_machine_item_tape_names_step __k) = __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc := by
  unfold KayoProg.run
  rw [collect_machine_item_tape_names_request_eval]
  cases __kayo_fn_collect_machine_item_tape_names_fuel __k mitems seen_groups acc <;> rfl


theorem propagate_refines_tapes_zero (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    __kayo_fn_propagate_refines_tapes_fuel 0 refs mtapes rounds = .timeout := rfl

theorem propagate_refines_tapes_raw_succ (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    runFuel kayo_propagate_refines_tapes_step (__k + 1) (.call_propagate_refines_tapes refs mtapes rounds) =
      tagOutcome kayo_propagate_refines_tapesOut.ret_propagate_refines_tapes (KayoProg.run (__kayo_body_propagate_refines_tapes refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_propagate_refines_tapes refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k) kayo_propagate_refines_tapesOut.ret_propagate_refines_tapes

theorem propagate_refines_tapes_succ (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    __kayo_fn_propagate_refines_tapes_fuel (__k + 1) refs mtapes rounds = KayoProg.run (__kayo_body_propagate_refines_tapes refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k) := by
  unfold __kayo_fn_propagate_refines_tapes_fuel
  rw [propagate_refines_tapes_raw_succ]
  cases KayoProg.run (__kayo_body_propagate_refines_tapes refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k) <;> rfl

theorem propagate_refines_tapes_dispatch (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    runFuel kayo_propagate_refines_tapes_step __k (.call_propagate_refines_tapes refs mtapes rounds) = tagOutcome kayo_propagate_refines_tapesOut.ret_propagate_refines_tapes (__kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [propagate_refines_tapes_raw_succ, propagate_refines_tapes_succ]

theorem propagate_refines_tapes_return_tag (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) (__out : kayo_propagate_refines_tapesOut)
    (__h : runFuel kayo_propagate_refines_tapes_step __k (.call_propagate_refines_tapes refs mtapes rounds) = .ok __out) :
    ∃ __v : (KayoMap String (List String)), __out = .ret_propagate_refines_tapes __v ∧ __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds = .ok __v := by
  rw [propagate_refines_tapes_dispatch] at __h
  cases __r : __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem propagate_refines_tapes_request_eval {ε : Type} (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    KayoProg.eval (__kayo_req_propagate_refines_tapes (ε := ε) refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k) =
      match __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_propagate_refines_tapes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, propagate_refines_tapes_dispatch]
  cases __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds <;> rfl

theorem propagate_refines_tapes_request_run (__k : Nat) (refs : (List (String × String))) (mtapes : (KayoMap String (List String))) (rounds : UInt64) :
    KayoProg.run (__kayo_req_propagate_refines_tapes (ε := Empty) refs mtapes rounds) (runFuel kayo_propagate_refines_tapes_step __k) = __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds := by
  unfold KayoProg.run
  rw [propagate_refines_tapes_request_eval]
  cases __kayo_fn_propagate_refines_tapes_fuel __k refs mtapes rounds <;> rfl


end KayoSpec
