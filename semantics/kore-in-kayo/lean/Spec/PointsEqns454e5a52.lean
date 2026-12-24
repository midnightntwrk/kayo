module
public import Spec.Points

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem holds_literal_zero (ss : (List KoreSentence)) (p : KorePattern) :
    __kayo_fn_holds_literal_fuel 0 ss p = .timeout := rfl

theorem holds_literal_raw_succ (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    runFuel kayo_holds_literal_step (__k + 1) (.call_holds_literal ss p) =
      tagOutcome kayo_holds_literalOut.ret_holds_literal (KayoProg.run (__kayo_body_holds_literal ss p) (runFuel kayo_holds_literal_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_holds_literal ss p) (runFuel kayo_holds_literal_step __k) kayo_holds_literalOut.ret_holds_literal

theorem holds_literal_succ (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    __kayo_fn_holds_literal_fuel (__k + 1) ss p = KayoProg.run (__kayo_body_holds_literal ss p) (runFuel kayo_holds_literal_step __k) := by
  unfold __kayo_fn_holds_literal_fuel
  rw [holds_literal_raw_succ]
  cases KayoProg.run (__kayo_body_holds_literal ss p) (runFuel kayo_holds_literal_step __k) <;> rfl

theorem holds_literal_dispatch (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    runFuel kayo_holds_literal_step __k (.call_holds_literal ss p) = tagOutcome kayo_holds_literalOut.ret_holds_literal (__kayo_fn_holds_literal_fuel __k ss p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [holds_literal_raw_succ, holds_literal_succ]

theorem holds_literal_return_tag (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) (__out : kayo_holds_literalOut)
    (__h : runFuel kayo_holds_literal_step __k (.call_holds_literal ss p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_holds_literal __v ∧ __kayo_fn_holds_literal_fuel __k ss p = .ok __v := by
  rw [holds_literal_dispatch] at __h
  cases __r : __kayo_fn_holds_literal_fuel __k ss p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem holds_literal_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_holds_literal (ε := ε) ss p) (runFuel kayo_holds_literal_step __k) =
      match __kayo_fn_holds_literal_fuel __k ss p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_holds_literal KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, holds_literal_dispatch]
  cases __kayo_fn_holds_literal_fuel __k ss p <;> rfl

theorem holds_literal_request_run (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    KayoProg.run (__kayo_req_holds_literal (ε := Empty) ss p) (runFuel kayo_holds_literal_step __k) = __kayo_fn_holds_literal_fuel __k ss p := by
  unfold KayoProg.run
  rw [holds_literal_request_eval]
  cases __kayo_fn_holds_literal_fuel __k ss p <;> rfl


theorem token_literals_zero (ss : (List KoreSentence)) (p : KorePattern) :
    __kayo_fn_token_literals_fuel 0 ss p = .timeout := rfl

theorem token_literals_raw_succ (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    runFuel kayo_token_literals_step (__k + 1) (.call_token_literals ss p) =
      tagOutcome kayo_token_literalsOut.ret_token_literals (KayoProg.run (__kayo_body_token_literals ss p) (runFuel kayo_token_literals_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_token_literals ss p) (runFuel kayo_token_literals_step __k) kayo_token_literalsOut.ret_token_literals

theorem token_literals_succ (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    __kayo_fn_token_literals_fuel (__k + 1) ss p = KayoProg.run (__kayo_body_token_literals ss p) (runFuel kayo_token_literals_step __k) := by
  unfold __kayo_fn_token_literals_fuel
  rw [token_literals_raw_succ]
  cases KayoProg.run (__kayo_body_token_literals ss p) (runFuel kayo_token_literals_step __k) <;> rfl

theorem token_literals_dispatch (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    runFuel kayo_token_literals_step __k (.call_token_literals ss p) = tagOutcome kayo_token_literalsOut.ret_token_literals (__kayo_fn_token_literals_fuel __k ss p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [token_literals_raw_succ, token_literals_succ]

theorem token_literals_return_tag (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) (__out : kayo_token_literalsOut)
    (__h : runFuel kayo_token_literals_step __k (.call_token_literals ss p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_token_literals __v ∧ __kayo_fn_token_literals_fuel __k ss p = .ok __v := by
  rw [token_literals_dispatch] at __h
  cases __r : __kayo_fn_token_literals_fuel __k ss p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem token_literals_request_eval {ε : Type} (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_token_literals (ε := ε) ss p) (runFuel kayo_token_literals_step __k) =
      match __kayo_fn_token_literals_fuel __k ss p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_token_literals KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, token_literals_dispatch]
  cases __kayo_fn_token_literals_fuel __k ss p <;> rfl

theorem token_literals_request_run (__k : Nat) (ss : (List KoreSentence)) (p : KorePattern) :
    KayoProg.run (__kayo_req_token_literals (ε := Empty) ss p) (runFuel kayo_token_literals_step __k) = __kayo_fn_token_literals_fuel __k ss p := by
  unfold KayoProg.run
  rw [token_literals_request_eval]
  cases __kayo_fn_token_literals_fuel __k ss p <;> rfl


theorem equation_head_zero (p : KorePattern) :
    __kayo_fn_equation_head_fuel 0 p = .timeout := rfl

theorem equation_head_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_equation_head_step (__k + 1) (.call_equation_head p) =
      tagOutcome kayo_equation_headOut.ret_equation_head (KayoProg.run (__kayo_body_equation_head p) (runFuel kayo_equation_head_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_equation_head p) (runFuel kayo_equation_head_step __k) kayo_equation_headOut.ret_equation_head

theorem equation_head_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_equation_head_fuel (__k + 1) p = KayoProg.run (__kayo_body_equation_head p) (runFuel kayo_equation_head_step __k) := by
  unfold __kayo_fn_equation_head_fuel
  rw [equation_head_raw_succ]
  cases KayoProg.run (__kayo_body_equation_head p) (runFuel kayo_equation_head_step __k) <;> rfl

theorem equation_head_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_equation_head_step __k (.call_equation_head p) = tagOutcome kayo_equation_headOut.ret_equation_head (__kayo_fn_equation_head_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [equation_head_raw_succ, equation_head_succ]

theorem equation_head_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_equation_headOut)
    (__h : runFuel kayo_equation_head_step __k (.call_equation_head p) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_equation_head __v ∧ __kayo_fn_equation_head_fuel __k p = .ok __v := by
  rw [equation_head_dispatch] at __h
  cases __r : __kayo_fn_equation_head_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem equation_head_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_equation_head (ε := ε) p) (runFuel kayo_equation_head_step __k) =
      match __kayo_fn_equation_head_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_equation_head KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, equation_head_dispatch]
  cases __kayo_fn_equation_head_fuel __k p <;> rfl

theorem equation_head_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_equation_head (ε := Empty) p) (runFuel kayo_equation_head_step __k) = __kayo_fn_equation_head_fuel __k p := by
  unfold KayoProg.run
  rw [equation_head_request_eval]
  cases __kayo_fn_equation_head_fuel __k p <;> rfl


theorem joins_variable_zero (f : String) (p : KorePattern) :
    __kayo_fn_joins_variable_fuel 0 f p = .timeout := rfl

theorem joins_variable_raw_succ (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_joins_variable_step (__k + 1) (.call_joins_variable f p) =
      tagOutcome kayo_joins_variableOut.ret_joins_variable (KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) kayo_joins_variableOut.ret_joins_variable

theorem joins_variable_succ (__k : Nat) (f : String) (p : KorePattern) :
    __kayo_fn_joins_variable_fuel (__k + 1) f p = KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) := by
  unfold __kayo_fn_joins_variable_fuel
  rw [joins_variable_raw_succ]
  cases KayoProg.run (__kayo_body_joins_variable f p) (runFuel kayo_joins_variable_step __k) <;> rfl

theorem joins_variable_dispatch (__k : Nat) (f : String) (p : KorePattern) :
    runFuel kayo_joins_variable_step __k (.call_joins_variable f p) = tagOutcome kayo_joins_variableOut.ret_joins_variable (__kayo_fn_joins_variable_fuel __k f p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [joins_variable_raw_succ, joins_variable_succ]

theorem joins_variable_return_tag (__k : Nat) (f : String) (p : KorePattern) (__out : kayo_joins_variableOut)
    (__h : runFuel kayo_joins_variable_step __k (.call_joins_variable f p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_joins_variable __v ∧ __kayo_fn_joins_variable_fuel __k f p = .ok __v := by
  rw [joins_variable_dispatch] at __h
  cases __r : __kayo_fn_joins_variable_fuel __k f p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem joins_variable_request_eval {ε : Type} (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.eval (__kayo_req_joins_variable (ε := ε) f p) (runFuel kayo_joins_variable_step __k) =
      match __kayo_fn_joins_variable_fuel __k f p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_joins_variable KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, joins_variable_dispatch]
  cases __kayo_fn_joins_variable_fuel __k f p <;> rfl

theorem joins_variable_request_run (__k : Nat) (f : String) (p : KorePattern) :
    KayoProg.run (__kayo_req_joins_variable (ε := Empty) f p) (runFuel kayo_joins_variable_step __k) = __kayo_fn_joins_variable_fuel __k f p := by
  unfold KayoProg.run
  rw [joins_variable_request_eval]
  cases __kayo_fn_joins_variable_fuel __k f p <;> rfl


theorem casts_collection_zero (sorts : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_casts_collection_fuel 0 sorts p = .timeout := rfl

theorem casts_collection_raw_succ (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_casts_collection_step (__k + 1) (.call_casts_collection sorts p) =
      tagOutcome kayo_casts_collectionOut.ret_casts_collection (KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) kayo_casts_collectionOut.ret_casts_collection

theorem casts_collection_succ (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    __kayo_fn_casts_collection_fuel (__k + 1) sorts p = KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) := by
  unfold __kayo_fn_casts_collection_fuel
  rw [casts_collection_raw_succ]
  cases KayoProg.run (__kayo_body_casts_collection sorts p) (runFuel kayo_casts_collection_step __k) <;> rfl

theorem casts_collection_dispatch (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    runFuel kayo_casts_collection_step __k (.call_casts_collection sorts p) = tagOutcome kayo_casts_collectionOut.ret_casts_collection (__kayo_fn_casts_collection_fuel __k sorts p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [casts_collection_raw_succ, casts_collection_succ]

theorem casts_collection_return_tag (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) (__out : kayo_casts_collectionOut)
    (__h : runFuel kayo_casts_collection_step __k (.call_casts_collection sorts p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_casts_collection __v ∧ __kayo_fn_casts_collection_fuel __k sorts p = .ok __v := by
  rw [casts_collection_dispatch] at __h
  cases __r : __kayo_fn_casts_collection_fuel __k sorts p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem casts_collection_request_eval {ε : Type} (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_casts_collection (ε := ε) sorts p) (runFuel kayo_casts_collection_step __k) =
      match __kayo_fn_casts_collection_fuel __k sorts p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_casts_collection KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, casts_collection_dispatch]
  cases __kayo_fn_casts_collection_fuel __k sorts p <;> rfl

theorem casts_collection_request_run (__k : Nat) (sorts : (List KoreSort)) (p : KorePattern) :
    KayoProg.run (__kayo_req_casts_collection (ε := Empty) sorts p) (runFuel kayo_casts_collection_step __k) = __kayo_fn_casts_collection_fuel __k sorts p := by
  unfold KayoProg.run
  rw [casts_collection_request_eval]
  cases __kayo_fn_casts_collection_fuel __k sorts p <;> rfl


end KayoSpec
