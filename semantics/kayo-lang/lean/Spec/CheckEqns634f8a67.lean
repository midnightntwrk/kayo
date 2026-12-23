module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_reach_zero (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel 0 todo g seen = .timeout := rfl

theorem v2_reach_raw_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step (__k + 1) (.call_v2_reach todo g seen) =
      tagOutcome kayo_v2_reachOut.ret_v2_reach (KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) kayo_v2_reachOut.ret_v2_reach

theorem v2_reach_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) := by
  unfold __kayo_fn_v2_reach_fuel
  rw [v2_reach_raw_succ]
  cases KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) <;> rfl

theorem v2_reach_dispatch (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = tagOutcome kayo_v2_reachOut.ret_v2_reach (__kayo_fn_v2_reach_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_reach_raw_succ, v2_reach_succ]

theorem v2_reach_return_tag (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) (__out : kayo_v2_reachOut)
    (__h : runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_reach __v ∧ __kayo_fn_v2_reach_fuel __k todo g seen = .ok __v := by
  rw [v2_reach_dispatch] at __h
  cases __r : __kayo_fn_v2_reach_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_reach_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_reach (ε := ε) todo g seen) (runFuel kayo_v2_reach_step __k) =
      match __kayo_fn_v2_reach_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_reach_dispatch]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl

theorem v2_reach_request_run (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List String) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_reach (ε := Empty) todo g seen) (runFuel kayo_v2_reach_step __k) = __kayo_fn_v2_reach_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_reach_request_eval]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl


theorem collect_grammar_ctors_zero (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel 0 ds acc = .timeout := rfl

theorem collect_grammar_ctors_raw_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step (__k + 1) (.call_collect_grammar_ctors ds acc) =
      tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors

theorem collect_grammar_ctors_succ (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    __kayo_fn_collect_grammar_ctors_fuel (__k + 1) ds acc = KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) := by
  unfold __kayo_fn_collect_grammar_ctors_fuel
  rw [collect_grammar_ctors_raw_succ]
  cases KayoProg.run (__kayo_body_collect_grammar_ctors ds acc) (runFuel kayo_collect_grammar_ctors_step __k) <;> rfl

theorem collect_grammar_ctors_dispatch (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = tagOutcome kayo_collect_grammar_ctorsOut.ret_collect_grammar_ctors (__kayo_fn_collect_grammar_ctors_fuel __k ds acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [collect_grammar_ctors_raw_succ, collect_grammar_ctors_succ]

theorem collect_grammar_ctors_return_tag (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) (__out : kayo_collect_grammar_ctorsOut)
    (__h : runFuel kayo_collect_grammar_ctors_step __k (.call_collect_grammar_ctors ds acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_collect_grammar_ctors __v ∧ __kayo_fn_collect_grammar_ctors_fuel __k ds acc = .ok __v := by
  rw [collect_grammar_ctors_dispatch] at __h
  cases __r : __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem collect_grammar_ctors_request_eval {ε : Type} (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_collect_grammar_ctors (ε := ε) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) =
      match __kayo_fn_collect_grammar_ctors_fuel __k ds acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_collect_grammar_ctors KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, collect_grammar_ctors_dispatch]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl

theorem collect_grammar_ctors_request_run (__k : Nat) (ds : (List KGrammarItemDecl)) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_collect_grammar_ctors (ε := Empty) ds acc) (runFuel kayo_collect_grammar_ctors_step __k) = __kayo_fn_collect_grammar_ctors_fuel __k ds acc := by
  unfold KayoProg.run
  rw [collect_grammar_ctors_request_eval]
  cases __kayo_fn_collect_grammar_ctors_fuel __k ds acc <;> rfl


theorem fields_resource_kind_zero (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel 0 fs env seen = .timeout := rfl

theorem fields_resource_kind_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step (__k + 1) (.call_fields_resource_kind fs env seen) =
      tagOutcome kayo_fields_resource_kindOut.ret_fields_resource_kind (KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_fields_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_fields_resource_kind_step __k) kayo_fields_resource_kindOut.ret_fields_resource_kind

theorem fields_resource_kind_succ (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_fields_resource_kind_fuel (__k + 1) fs env seen = KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_fields_resource_kind_step __k) := by
  unfold __kayo_fn_fields_resource_kind_fuel
  rw [fields_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_fields_resource_kind fs env seen) (runFuel kayo_fields_resource_kind_step __k) <;> rfl

theorem fields_resource_kind_dispatch (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step __k (.call_fields_resource_kind fs env seen) = tagOutcome kayo_fields_resource_kindOut.ret_fields_resource_kind (__kayo_fn_fields_resource_kind_fuel __k fs env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fields_resource_kind_raw_succ, fields_resource_kind_succ]

theorem fields_resource_kind_return_tag (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_fields_resource_kindOut)
    (__h : runFuel kayo_fields_resource_kind_step __k (.call_fields_resource_kind fs env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_fields_resource_kind __v ∧ __kayo_fn_fields_resource_kind_fuel __k fs env seen = .ok __v := by
  rw [fields_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fields_resource_kind_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_fields_resource_kind (ε := ε) fs env seen) (runFuel kayo_fields_resource_kind_step __k) =
      match __kayo_fn_fields_resource_kind_fuel __k fs env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fields_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fields_resource_kind_dispatch]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl

theorem fields_resource_kind_request_run (__k : Nat) (fs : (List KFieldDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_fields_resource_kind (ε := Empty) fs env seen) (runFuel kayo_fields_resource_kind_step __k) = __kayo_fn_fields_resource_kind_fuel __k fs env seen := by
  unfold KayoProg.run
  rw [fields_resource_kind_request_eval]
  cases __kayo_fn_fields_resource_kind_fuel __k fs env seen <;> rfl


theorem type_resource_kind_inner_zero (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel 0 ty env seen = .timeout := rfl

theorem type_resource_kind_inner_raw_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step (__k + 1) (.call_type_resource_kind_inner ty env seen) =
      tagOutcome kayo_fields_resource_kindOut.ret_type_resource_kind_inner (KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_fields_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_fields_resource_kind_step __k) kayo_fields_resource_kindOut.ret_type_resource_kind_inner

theorem type_resource_kind_inner_succ (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_type_resource_kind_inner_fuel (__k + 1) ty env seen = KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_fields_resource_kind_step __k) := by
  unfold __kayo_fn_type_resource_kind_inner_fuel
  rw [type_resource_kind_inner_raw_succ]
  cases KayoProg.run (__kayo_body_type_resource_kind_inner ty env seen) (runFuel kayo_fields_resource_kind_step __k) <;> rfl

theorem type_resource_kind_inner_dispatch (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = tagOutcome kayo_fields_resource_kindOut.ret_type_resource_kind_inner (__kayo_fn_type_resource_kind_inner_fuel __k ty env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_resource_kind_inner_raw_succ, type_resource_kind_inner_succ]

theorem type_resource_kind_inner_return_tag (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_fields_resource_kindOut)
    (__h : runFuel kayo_fields_resource_kind_step __k (.call_type_resource_kind_inner ty env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_type_resource_kind_inner __v ∧ __kayo_fn_type_resource_kind_inner_fuel __k ty env seen = .ok __v := by
  rw [type_resource_kind_inner_dispatch] at __h
  cases __r : __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_resource_kind_inner_request_eval {ε : Type} (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_type_resource_kind_inner (ε := ε) ty env seen) (runFuel kayo_fields_resource_kind_step __k) =
      match __kayo_fn_type_resource_kind_inner_fuel __k ty env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_resource_kind_inner KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_resource_kind_inner_dispatch]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl

theorem type_resource_kind_inner_request_run (__k : Nat) (ty : KType) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_type_resource_kind_inner (ε := Empty) ty env seen) (runFuel kayo_fields_resource_kind_step __k) = __kayo_fn_type_resource_kind_inner_fuel __k ty env seen := by
  unfold KayoProg.run
  rw [type_resource_kind_inner_request_eval]
  cases __kayo_fn_type_resource_kind_inner_fuel __k ty env seen <;> rfl


theorem types_resource_kind_zero (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel 0 ts env seen = .timeout := rfl

theorem types_resource_kind_raw_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step (__k + 1) (.call_types_resource_kind ts env seen) =
      tagOutcome kayo_fields_resource_kindOut.ret_types_resource_kind (KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_fields_resource_kind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_fields_resource_kind_step __k) kayo_fields_resource_kindOut.ret_types_resource_kind

theorem types_resource_kind_succ (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_types_resource_kind_fuel (__k + 1) ts env seen = KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_fields_resource_kind_step __k) := by
  unfold __kayo_fn_types_resource_kind_fuel
  rw [types_resource_kind_raw_succ]
  cases KayoProg.run (__kayo_body_types_resource_kind ts env seen) (runFuel kayo_fields_resource_kind_step __k) <;> rfl

theorem types_resource_kind_dispatch (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_fields_resource_kind_step __k (.call_types_resource_kind ts env seen) = tagOutcome kayo_fields_resource_kindOut.ret_types_resource_kind (__kayo_fn_types_resource_kind_fuel __k ts env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_resource_kind_raw_succ, types_resource_kind_succ]

theorem types_resource_kind_return_tag (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_fields_resource_kindOut)
    (__h : runFuel kayo_fields_resource_kind_step __k (.call_types_resource_kind ts env seen) = .ok __out) :
    ∃ __v : String, __out = .ret_types_resource_kind __v ∧ __kayo_fn_types_resource_kind_fuel __k ts env seen = .ok __v := by
  rw [types_resource_kind_dispatch] at __h
  cases __r : __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_resource_kind_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_types_resource_kind (ε := ε) ts env seen) (runFuel kayo_fields_resource_kind_step __k) =
      match __kayo_fn_types_resource_kind_fuel __k ts env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_resource_kind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_resource_kind_dispatch]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl

theorem types_resource_kind_request_run (__k : Nat) (ts : (List KType)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_types_resource_kind (ε := Empty) ts env seen) (runFuel kayo_fields_resource_kind_step __k) = __kayo_fn_types_resource_kind_fuel __k ts env seen := by
  unfold KayoProg.run
  rw [types_resource_kind_request_eval]
  cases __kayo_fn_types_resource_kind_fuel __k ts env seen <;> rfl


end KayoSpec
