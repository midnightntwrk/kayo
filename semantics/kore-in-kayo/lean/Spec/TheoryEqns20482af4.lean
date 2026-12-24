module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem sentence_pieces_zero (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_sentence_pieces_fuel 0 s prem p = .timeout := rfl

theorem sentence_pieces_raw_succ (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_sentence_pieces_step (__k + 1) (.call_sentence_pieces s prem p) =
      tagOutcome kayo_sentence_piecesOut.ret_sentence_pieces (KayoProg.run (__kayo_body_sentence_pieces s prem p) (runFuel kayo_sentence_pieces_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_sentence_pieces s prem p) (runFuel kayo_sentence_pieces_step __k) kayo_sentence_piecesOut.ret_sentence_pieces

theorem sentence_pieces_succ (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_sentence_pieces_fuel (__k + 1) s prem p = KayoProg.run (__kayo_body_sentence_pieces s prem p) (runFuel kayo_sentence_pieces_step __k) := by
  unfold __kayo_fn_sentence_pieces_fuel
  rw [sentence_pieces_raw_succ]
  cases KayoProg.run (__kayo_body_sentence_pieces s prem p) (runFuel kayo_sentence_pieces_step __k) <;> rfl

theorem sentence_pieces_dispatch (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_sentence_pieces_step __k (.call_sentence_pieces s prem p) = tagOutcome kayo_sentence_piecesOut.ret_sentence_pieces (__kayo_fn_sentence_pieces_fuel __k s prem p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [sentence_pieces_raw_succ, sentence_pieces_succ]

theorem sentence_pieces_return_tag (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) (__out : kayo_sentence_piecesOut)
    (__h : runFuel kayo_sentence_pieces_step __k (.call_sentence_pieces s prem p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_sentence_pieces __v ∧ __kayo_fn_sentence_pieces_fuel __k s prem p = .ok __v := by
  rw [sentence_pieces_dispatch] at __h
  cases __r : __kayo_fn_sentence_pieces_fuel __k s prem p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem sentence_pieces_request_eval {ε : Type} (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_sentence_pieces (ε := ε) s prem p) (runFuel kayo_sentence_pieces_step __k) =
      match __kayo_fn_sentence_pieces_fuel __k s prem p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_sentence_pieces KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, sentence_pieces_dispatch]
  cases __kayo_fn_sentence_pieces_fuel __k s prem p <;> rfl

theorem sentence_pieces_request_run (__k : Nat) (s : KoreSort) (prem : (List KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_sentence_pieces (ε := Empty) s prem p) (runFuel kayo_sentence_pieces_step __k) = __kayo_fn_sentence_pieces_fuel __k s prem p := by
  unfold KayoProg.run
  rw [sentence_pieces_request_eval]
  cases __kayo_fn_sentence_pieces_fuel __k s prem p <;> rfl


theorem rename_param_vars_zero (params : (List String)) (p : KorePattern) :
    __kayo_fn_rename_param_vars_fuel 0 params p = .timeout := rfl

theorem rename_param_vars_raw_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_rename_param_vars_step (__k + 1) (.call_rename_param_vars params p) =
      tagOutcome kayo_rename_param_varsOut.ret_rename_param_vars (KayoProg.run (__kayo_body_rename_param_vars params p) (runFuel kayo_rename_param_vars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rename_param_vars params p) (runFuel kayo_rename_param_vars_step __k) kayo_rename_param_varsOut.ret_rename_param_vars

theorem rename_param_vars_succ (__k : Nat) (params : (List String)) (p : KorePattern) :
    __kayo_fn_rename_param_vars_fuel (__k + 1) params p = KayoProg.run (__kayo_body_rename_param_vars params p) (runFuel kayo_rename_param_vars_step __k) := by
  unfold __kayo_fn_rename_param_vars_fuel
  rw [rename_param_vars_raw_succ]
  cases KayoProg.run (__kayo_body_rename_param_vars params p) (runFuel kayo_rename_param_vars_step __k) <;> rfl

theorem rename_param_vars_dispatch (__k : Nat) (params : (List String)) (p : KorePattern) :
    runFuel kayo_rename_param_vars_step __k (.call_rename_param_vars params p) = tagOutcome kayo_rename_param_varsOut.ret_rename_param_vars (__kayo_fn_rename_param_vars_fuel __k params p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rename_param_vars_raw_succ, rename_param_vars_succ]

theorem rename_param_vars_return_tag (__k : Nat) (params : (List String)) (p : KorePattern) (__out : kayo_rename_param_varsOut)
    (__h : runFuel kayo_rename_param_vars_step __k (.call_rename_param_vars params p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_rename_param_vars __v ∧ __kayo_fn_rename_param_vars_fuel __k params p = .ok __v := by
  rw [rename_param_vars_dispatch] at __h
  cases __r : __kayo_fn_rename_param_vars_fuel __k params p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rename_param_vars_request_eval {ε : Type} (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rename_param_vars (ε := ε) params p) (runFuel kayo_rename_param_vars_step __k) =
      match __kayo_fn_rename_param_vars_fuel __k params p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rename_param_vars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rename_param_vars_dispatch]
  cases __kayo_fn_rename_param_vars_fuel __k params p <;> rfl

theorem rename_param_vars_request_run (__k : Nat) (params : (List String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_rename_param_vars (ε := Empty) params p) (runFuel kayo_rename_param_vars_step __k) = __kayo_fn_rename_param_vars_fuel __k params p := by
  unfold KayoProg.run
  rw [rename_param_vars_request_eval]
  cases __kayo_fn_rename_param_vars_fuel __k params p <;> rfl


theorem bind_sort_zero (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    __kayo_fn_bind_sort_fuel 0 m p t = .timeout := rfl

theorem bind_sort_raw_succ (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    runFuel kayo_bind_sort_step (__k + 1) (.call_bind_sort m p t) =
      tagOutcome kayo_bind_sortOut.ret_bind_sort (KayoProg.run (__kayo_body_bind_sort m p t) (runFuel kayo_bind_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sort m p t) (runFuel kayo_bind_sort_step __k) kayo_bind_sortOut.ret_bind_sort

theorem bind_sort_succ (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    __kayo_fn_bind_sort_fuel (__k + 1) m p t = KayoProg.run (__kayo_body_bind_sort m p t) (runFuel kayo_bind_sort_step __k) := by
  unfold __kayo_fn_bind_sort_fuel
  rw [bind_sort_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sort m p t) (runFuel kayo_bind_sort_step __k) <;> rfl

theorem bind_sort_dispatch (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    runFuel kayo_bind_sort_step __k (.call_bind_sort m p t) = tagOutcome kayo_bind_sortOut.ret_bind_sort (__kayo_fn_bind_sort_fuel __k m p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sort_raw_succ, bind_sort_succ]

theorem bind_sort_return_tag (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) (__out : kayo_bind_sortOut)
    (__h : runFuel kayo_bind_sort_step __k (.call_bind_sort m p t) = .ok __out) :
    ∃ __v : (Option (KayoMap String KoreSort)), __out = .ret_bind_sort __v ∧ __kayo_fn_bind_sort_fuel __k m p t = .ok __v := by
  rw [bind_sort_dispatch] at __h
  cases __r : __kayo_fn_bind_sort_fuel __k m p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sort_request_eval {ε : Type} (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    KayoProg.eval (__kayo_req_bind_sort (ε := ε) m p t) (runFuel kayo_bind_sort_step __k) =
      match __kayo_fn_bind_sort_fuel __k m p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sort KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sort_dispatch]
  cases __kayo_fn_bind_sort_fuel __k m p t <;> rfl

theorem bind_sort_request_run (__k : Nat) (m : (KayoMap String KoreSort)) (p : KoreSort) (t : KoreSort) :
    KayoProg.run (__kayo_req_bind_sort (ε := Empty) m p t) (runFuel kayo_bind_sort_step __k) = __kayo_fn_bind_sort_fuel __k m p t := by
  unfold KayoProg.run
  rw [bind_sort_request_eval]
  cases __kayo_fn_bind_sort_fuel __k m p t <;> rfl


theorem bind_sorts_zero (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    __kayo_fn_bind_sorts_fuel 0 m ps ts = .timeout := rfl

theorem bind_sorts_raw_succ (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    runFuel kayo_bind_sort_step (__k + 1) (.call_bind_sorts m ps ts) =
      tagOutcome kayo_bind_sortOut.ret_bind_sorts (KayoProg.run (__kayo_body_bind_sorts m ps ts) (runFuel kayo_bind_sort_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_bind_sorts m ps ts) (runFuel kayo_bind_sort_step __k) kayo_bind_sortOut.ret_bind_sorts

theorem bind_sorts_succ (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    __kayo_fn_bind_sorts_fuel (__k + 1) m ps ts = KayoProg.run (__kayo_body_bind_sorts m ps ts) (runFuel kayo_bind_sort_step __k) := by
  unfold __kayo_fn_bind_sorts_fuel
  rw [bind_sorts_raw_succ]
  cases KayoProg.run (__kayo_body_bind_sorts m ps ts) (runFuel kayo_bind_sort_step __k) <;> rfl

theorem bind_sorts_dispatch (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    runFuel kayo_bind_sort_step __k (.call_bind_sorts m ps ts) = tagOutcome kayo_bind_sortOut.ret_bind_sorts (__kayo_fn_bind_sorts_fuel __k m ps ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [bind_sorts_raw_succ, bind_sorts_succ]

theorem bind_sorts_return_tag (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) (__out : kayo_bind_sortOut)
    (__h : runFuel kayo_bind_sort_step __k (.call_bind_sorts m ps ts) = .ok __out) :
    ∃ __v : (Option (KayoMap String KoreSort)), __out = .ret_bind_sorts __v ∧ __kayo_fn_bind_sorts_fuel __k m ps ts = .ok __v := by
  rw [bind_sorts_dispatch] at __h
  cases __r : __kayo_fn_bind_sorts_fuel __k m ps ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem bind_sorts_request_eval {ε : Type} (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    KayoProg.eval (__kayo_req_bind_sorts (ε := ε) m ps ts) (runFuel kayo_bind_sort_step __k) =
      match __kayo_fn_bind_sorts_fuel __k m ps ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_bind_sorts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, bind_sorts_dispatch]
  cases __kayo_fn_bind_sorts_fuel __k m ps ts <;> rfl

theorem bind_sorts_request_run (__k : Nat) (m : (KayoMap String KoreSort)) (ps : (List KoreSort)) (ts : (List KoreSort)) :
    KayoProg.run (__kayo_req_bind_sorts (ε := Empty) m ps ts) (runFuel kayo_bind_sort_step __k) = __kayo_fn_bind_sorts_fuel __k m ps ts := by
  unfold KayoProg.run
  rw [bind_sorts_request_eval]
  cases __kayo_fn_bind_sorts_fuel __k m ps ts <;> rfl


end KayoSpec
