module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem visit_const_zero (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    __kayo_fn_visit_const_fuel 0 key reads path order = .timeout := rfl

theorem visit_const_raw_succ (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    runFuel kayo_visit_const_step (__k + 1) (.call_visit_const key reads path order) =
      tagOutcome kayo_visit_constOut.ret_visit_const (KayoProg.run (__kayo_body_visit_const key reads path order) (runFuel kayo_visit_const_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_visit_const key reads path order) (runFuel kayo_visit_const_step __k) kayo_visit_constOut.ret_visit_const

theorem visit_const_succ (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    __kayo_fn_visit_const_fuel (__k + 1) key reads path order = KayoProg.run (__kayo_body_visit_const key reads path order) (runFuel kayo_visit_const_step __k) := by
  unfold __kayo_fn_visit_const_fuel
  rw [visit_const_raw_succ]
  cases KayoProg.run (__kayo_body_visit_const key reads path order) (runFuel kayo_visit_const_step __k) <;> rfl

theorem visit_const_dispatch (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    runFuel kayo_visit_const_step __k (.call_visit_const key reads path order) = tagOutcome kayo_visit_constOut.ret_visit_const (__kayo_fn_visit_const_fuel __k key reads path order) := by
  cases __k with
  | zero => rfl
  | succ k => rw [visit_const_raw_succ, visit_const_succ]

theorem visit_const_return_tag (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) (__out : kayo_visit_constOut)
    (__h : runFuel kayo_visit_const_step __k (.call_visit_const key reads path order) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_visit_const __v ∧ __kayo_fn_visit_const_fuel __k key reads path order = .ok __v := by
  rw [visit_const_dispatch] at __h
  cases __r : __kayo_fn_visit_const_fuel __k key reads path order <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem visit_const_request_eval {ε : Type} (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    KayoProg.eval (__kayo_req_visit_const (ε := ε) key reads path order) (runFuel kayo_visit_const_step __k) =
      match __kayo_fn_visit_const_fuel __k key reads path order with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_visit_const KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, visit_const_dispatch]
  cases __kayo_fn_visit_const_fuel __k key reads path order <;> rfl

theorem visit_const_request_run (__k : Nat) (key : String) (reads : (KayoMap String (List String))) (path : (KayoSet String)) (order : (List String)) :
    KayoProg.run (__kayo_req_visit_const (ε := Empty) key reads path order) (runFuel kayo_visit_const_step __k) = __kayo_fn_visit_const_fuel __k key reads path order := by
  unfold KayoProg.run
  rw [visit_const_request_eval]
  cases __kayo_fn_visit_const_fuel __k key reads path order <;> rfl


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


theorem pat_binders_zero (p : KPat) :
    __kayo_fn_pat_binders_fuel 0 p = .timeout := rfl

theorem pat_binders_raw_succ (__k : Nat) (p : KPat) :
    runFuel kayo_pat_binders_step (__k + 1) (.call_pat_binders p) =
      tagOutcome kayo_pat_bindersOut.ret_pat_binders (KayoProg.run (__kayo_body_pat_binders p) (runFuel kayo_pat_binders_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_binders p) (runFuel kayo_pat_binders_step __k) kayo_pat_bindersOut.ret_pat_binders

theorem pat_binders_succ (__k : Nat) (p : KPat) :
    __kayo_fn_pat_binders_fuel (__k + 1) p = KayoProg.run (__kayo_body_pat_binders p) (runFuel kayo_pat_binders_step __k) := by
  unfold __kayo_fn_pat_binders_fuel
  rw [pat_binders_raw_succ]
  cases KayoProg.run (__kayo_body_pat_binders p) (runFuel kayo_pat_binders_step __k) <;> rfl

theorem pat_binders_dispatch (__k : Nat) (p : KPat) :
    runFuel kayo_pat_binders_step __k (.call_pat_binders p) = tagOutcome kayo_pat_bindersOut.ret_pat_binders (__kayo_fn_pat_binders_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_binders_raw_succ, pat_binders_succ]

theorem pat_binders_return_tag (__k : Nat) (p : KPat) (__out : kayo_pat_bindersOut)
    (__h : runFuel kayo_pat_binders_step __k (.call_pat_binders p) = .ok __out) :
    ∃ __v : (List String), __out = .ret_pat_binders __v ∧ __kayo_fn_pat_binders_fuel __k p = .ok __v := by
  rw [pat_binders_dispatch] at __h
  cases __r : __kayo_fn_pat_binders_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_binders_request_eval {ε : Type} (__k : Nat) (p : KPat) :
    KayoProg.eval (__kayo_req_pat_binders (ε := ε) p) (runFuel kayo_pat_binders_step __k) =
      match __kayo_fn_pat_binders_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_binders KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_binders_dispatch]
  cases __kayo_fn_pat_binders_fuel __k p <;> rfl

theorem pat_binders_request_run (__k : Nat) (p : KPat) :
    KayoProg.run (__kayo_req_pat_binders (ε := Empty) p) (runFuel kayo_pat_binders_step __k) = __kayo_fn_pat_binders_fuel __k p := by
  unfold KayoProg.run
  rw [pat_binders_request_eval]
  cases __kayo_fn_pat_binders_fuel __k p <;> rfl


theorem pats_binders_zero (ps : (List KPat)) :
    __kayo_fn_pats_binders_fuel 0 ps = .timeout := rfl

theorem pats_binders_raw_succ (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_pat_binders_step (__k + 1) (.call_pats_binders ps) =
      tagOutcome kayo_pat_bindersOut.ret_pats_binders (KayoProg.run (__kayo_body_pats_binders ps) (runFuel kayo_pat_binders_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pats_binders ps) (runFuel kayo_pat_binders_step __k) kayo_pat_bindersOut.ret_pats_binders

theorem pats_binders_succ (__k : Nat) (ps : (List KPat)) :
    __kayo_fn_pats_binders_fuel (__k + 1) ps = KayoProg.run (__kayo_body_pats_binders ps) (runFuel kayo_pat_binders_step __k) := by
  unfold __kayo_fn_pats_binders_fuel
  rw [pats_binders_raw_succ]
  cases KayoProg.run (__kayo_body_pats_binders ps) (runFuel kayo_pat_binders_step __k) <;> rfl

theorem pats_binders_dispatch (__k : Nat) (ps : (List KPat)) :
    runFuel kayo_pat_binders_step __k (.call_pats_binders ps) = tagOutcome kayo_pat_bindersOut.ret_pats_binders (__kayo_fn_pats_binders_fuel __k ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pats_binders_raw_succ, pats_binders_succ]

theorem pats_binders_return_tag (__k : Nat) (ps : (List KPat)) (__out : kayo_pat_bindersOut)
    (__h : runFuel kayo_pat_binders_step __k (.call_pats_binders ps) = .ok __out) :
    ∃ __v : (List String), __out = .ret_pats_binders __v ∧ __kayo_fn_pats_binders_fuel __k ps = .ok __v := by
  rw [pats_binders_dispatch] at __h
  cases __r : __kayo_fn_pats_binders_fuel __k ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pats_binders_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) :
    KayoProg.eval (__kayo_req_pats_binders (ε := ε) ps) (runFuel kayo_pat_binders_step __k) =
      match __kayo_fn_pats_binders_fuel __k ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pats_binders KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pats_binders_dispatch]
  cases __kayo_fn_pats_binders_fuel __k ps <;> rfl

theorem pats_binders_request_run (__k : Nat) (ps : (List KPat)) :
    KayoProg.run (__kayo_req_pats_binders (ε := Empty) ps) (runFuel kayo_pat_binders_step __k) = __kayo_fn_pats_binders_fuel __k ps := by
  unfold KayoProg.run
  rw [pats_binders_request_eval]
  cases __kayo_fn_pats_binders_fuel __k ps <;> rfl


end KayoSpec
