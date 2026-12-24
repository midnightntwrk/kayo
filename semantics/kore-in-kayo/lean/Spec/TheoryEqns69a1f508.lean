module
public import Spec.Theory

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem coll_law_zero (fam : String) (u : String) (k : String) (e : Eqn) :
    __kayo_fn_coll_law_fuel 0 fam u k e = .timeout := rfl

theorem coll_law_raw_succ (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) :
    runFuel kayo_coll_law_step (__k + 1) (.call_coll_law fam u k e) =
      tagOutcome kayo_coll_lawOut.ret_coll_law (KayoProg.run (__kayo_body_coll_law fam u k e) (runFuel kayo_coll_law_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_law fam u k e) (runFuel kayo_coll_law_step __k) kayo_coll_lawOut.ret_coll_law

theorem coll_law_succ (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) :
    __kayo_fn_coll_law_fuel (__k + 1) fam u k e = KayoProg.run (__kayo_body_coll_law fam u k e) (runFuel kayo_coll_law_step __k) := by
  unfold __kayo_fn_coll_law_fuel
  rw [coll_law_raw_succ]
  cases KayoProg.run (__kayo_body_coll_law fam u k e) (runFuel kayo_coll_law_step __k) <;> rfl

theorem coll_law_dispatch (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) :
    runFuel kayo_coll_law_step __k (.call_coll_law fam u k e) = tagOutcome kayo_coll_lawOut.ret_coll_law (__kayo_fn_coll_law_fuel __k fam u k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_law_raw_succ, coll_law_succ]

theorem coll_law_return_tag (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) (__out : kayo_coll_lawOut)
    (__h : runFuel kayo_coll_law_step __k (.call_coll_law fam u k e) = .ok __out) :
    ∃ __v : Bool, __out = .ret_coll_law __v ∧ __kayo_fn_coll_law_fuel __k fam u k e = .ok __v := by
  rw [coll_law_dispatch] at __h
  cases __r : __kayo_fn_coll_law_fuel __k fam u k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_law_request_eval {ε : Type} (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) :
    KayoProg.eval (__kayo_req_coll_law (ε := ε) fam u k e) (runFuel kayo_coll_law_step __k) =
      match __kayo_fn_coll_law_fuel __k fam u k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_law KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_law_dispatch]
  cases __kayo_fn_coll_law_fuel __k fam u k e <;> rfl

theorem coll_law_request_run (__k : Nat) (fam : String) (u : String) (k : String) (e : Eqn) :
    KayoProg.run (__kayo_req_coll_law (ε := Empty) fam u k e) (runFuel kayo_coll_law_step __k) = __kayo_fn_coll_law_fuel __k fam u k e := by
  unfold KayoProg.run
  rw [coll_law_request_eval]
  cases __kayo_fn_coll_law_fuel __k fam u k e <;> rfl


theorem known_fact_zero (funcs : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_known_fact_fuel 0 funcs p = .timeout := rfl

theorem known_fact_raw_succ (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_known_fact_step (__k + 1) (.call_known_fact funcs p) =
      tagOutcome kayo_known_factOut.ret_known_fact (KayoProg.run (__kayo_body_known_fact funcs p) (runFuel kayo_known_fact_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_known_fact funcs p) (runFuel kayo_known_fact_step __k) kayo_known_factOut.ret_known_fact

theorem known_fact_succ (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    __kayo_fn_known_fact_fuel (__k + 1) funcs p = KayoProg.run (__kayo_body_known_fact funcs p) (runFuel kayo_known_fact_step __k) := by
  unfold __kayo_fn_known_fact_fuel
  rw [known_fact_raw_succ]
  cases KayoProg.run (__kayo_body_known_fact funcs p) (runFuel kayo_known_fact_step __k) <;> rfl

theorem known_fact_dispatch (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    runFuel kayo_known_fact_step __k (.call_known_fact funcs p) = tagOutcome kayo_known_factOut.ret_known_fact (__kayo_fn_known_fact_fuel __k funcs p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [known_fact_raw_succ, known_fact_succ]

theorem known_fact_return_tag (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) (__out : kayo_known_factOut)
    (__h : runFuel kayo_known_fact_step __k (.call_known_fact funcs p) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_known_fact __v ∧ __kayo_fn_known_fact_fuel __k funcs p = .ok __v := by
  rw [known_fact_dispatch] at __h
  cases __r : __kayo_fn_known_fact_fuel __k funcs p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem known_fact_request_eval {ε : Type} (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_known_fact (ε := ε) funcs p) (runFuel kayo_known_fact_step __k) =
      match __kayo_fn_known_fact_fuel __k funcs p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_known_fact KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, known_fact_dispatch]
  cases __kayo_fn_known_fact_fuel __k funcs p <;> rfl

theorem known_fact_request_run (__k : Nat) (funcs : (KayoSet String)) (p : KorePattern) :
    KayoProg.run (__kayo_req_known_fact (ε := Empty) funcs p) (runFuel kayo_known_fact_step __k) = __kayo_fn_known_fact_fuel __k funcs p := by
  unfold KayoProg.run
  rw [known_fact_request_eval]
  cases __kayo_fn_known_fact_fuel __k funcs p <;> rfl


theorem var_names_zero (p : KorePattern) (acc : (List String)) :
    __kayo_fn_var_names_fuel 0 p acc = .timeout := rfl

theorem var_names_raw_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_var_names_step (__k + 1) (.call_var_names p acc) =
      tagOutcome kayo_var_namesOut.ret_var_names (KayoProg.run (__kayo_body_var_names p acc) (runFuel kayo_var_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_var_names p acc) (runFuel kayo_var_names_step __k) kayo_var_namesOut.ret_var_names

theorem var_names_succ (__k : Nat) (p : KorePattern) (acc : (List String)) :
    __kayo_fn_var_names_fuel (__k + 1) p acc = KayoProg.run (__kayo_body_var_names p acc) (runFuel kayo_var_names_step __k) := by
  unfold __kayo_fn_var_names_fuel
  rw [var_names_raw_succ]
  cases KayoProg.run (__kayo_body_var_names p acc) (runFuel kayo_var_names_step __k) <;> rfl

theorem var_names_dispatch (__k : Nat) (p : KorePattern) (acc : (List String)) :
    runFuel kayo_var_names_step __k (.call_var_names p acc) = tagOutcome kayo_var_namesOut.ret_var_names (__kayo_fn_var_names_fuel __k p acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [var_names_raw_succ, var_names_succ]

theorem var_names_return_tag (__k : Nat) (p : KorePattern) (acc : (List String)) (__out : kayo_var_namesOut)
    (__h : runFuel kayo_var_names_step __k (.call_var_names p acc) = .ok __out) :
    ∃ __v : (List String), __out = .ret_var_names __v ∧ __kayo_fn_var_names_fuel __k p acc = .ok __v := by
  rw [var_names_dispatch] at __h
  cases __r : __kayo_fn_var_names_fuel __k p acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem var_names_request_eval {ε : Type} (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.eval (__kayo_req_var_names (ε := ε) p acc) (runFuel kayo_var_names_step __k) =
      match __kayo_fn_var_names_fuel __k p acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_var_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, var_names_dispatch]
  cases __kayo_fn_var_names_fuel __k p acc <;> rfl

theorem var_names_request_run (__k : Nat) (p : KorePattern) (acc : (List String)) :
    KayoProg.run (__kayo_req_var_names (ε := Empty) p acc) (runFuel kayo_var_names_step __k) = __kayo_fn_var_names_fuel __k p acc := by
  unfold KayoProg.run
  rw [var_names_request_eval]
  cases __kayo_fn_var_names_fuel __k p acc <;> rfl


end KayoSpec
