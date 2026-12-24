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


theorem mentions_zero (names : (KayoMap String AliasDef)) (p : KorePattern) :
    __kayo_fn_mentions_fuel 0 names p = .timeout := rfl

theorem mentions_raw_succ (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) :
    runFuel kayo_mentions_step (__k + 1) (.call_mentions names p) =
      tagOutcome kayo_mentionsOut.ret_mentions (KayoProg.run (__kayo_body_mentions names p) (runFuel kayo_mentions_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mentions names p) (runFuel kayo_mentions_step __k) kayo_mentionsOut.ret_mentions

theorem mentions_succ (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) :
    __kayo_fn_mentions_fuel (__k + 1) names p = KayoProg.run (__kayo_body_mentions names p) (runFuel kayo_mentions_step __k) := by
  unfold __kayo_fn_mentions_fuel
  rw [mentions_raw_succ]
  cases KayoProg.run (__kayo_body_mentions names p) (runFuel kayo_mentions_step __k) <;> rfl

theorem mentions_dispatch (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) :
    runFuel kayo_mentions_step __k (.call_mentions names p) = tagOutcome kayo_mentionsOut.ret_mentions (__kayo_fn_mentions_fuel __k names p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mentions_raw_succ, mentions_succ]

theorem mentions_return_tag (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) (__out : kayo_mentionsOut)
    (__h : runFuel kayo_mentions_step __k (.call_mentions names p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_mentions __v ∧ __kayo_fn_mentions_fuel __k names p = .ok __v := by
  rw [mentions_dispatch] at __h
  cases __r : __kayo_fn_mentions_fuel __k names p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mentions_request_eval {ε : Type} (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_mentions (ε := ε) names p) (runFuel kayo_mentions_step __k) =
      match __kayo_fn_mentions_fuel __k names p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mentions KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mentions_dispatch]
  cases __kayo_fn_mentions_fuel __k names p <;> rfl

theorem mentions_request_run (__k : Nat) (names : (KayoMap String AliasDef)) (p : KorePattern) :
    KayoProg.run (__kayo_req_mentions (ε := Empty) names p) (runFuel kayo_mentions_step __k) = __kayo_fn_mentions_fuel __k names p := by
  unfold KayoProg.run
  rw [mentions_request_eval]
  cases __kayo_fn_mentions_fuel __k names p <;> rfl


end KayoSpec
