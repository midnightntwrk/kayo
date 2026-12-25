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

theorem v2_reach_zero (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel 0 todo g seen = .timeout := rfl

theorem v2_reach_raw_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step (__k + 1) (.call_v2_reach todo g seen) =
      tagOutcome kayo_v2_reachOut.ret_v2_reach (KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) kayo_v2_reachOut.ret_v2_reach

theorem v2_reach_succ (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    __kayo_fn_v2_reach_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) := by
  unfold __kayo_fn_v2_reach_fuel
  rw [v2_reach_raw_succ]
  cases KayoProg.run (__kayo_body_v2_reach todo g seen) (runFuel kayo_v2_reach_step __k) <;> rfl

theorem v2_reach_dispatch (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = tagOutcome kayo_v2_reachOut.ret_v2_reach (__kayo_fn_v2_reach_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_reach_raw_succ, v2_reach_succ]

theorem v2_reach_return_tag (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) (__out : kayo_v2_reachOut)
    (__h : runFuel kayo_v2_reach_step __k (.call_v2_reach todo g seen) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_reach __v ∧ __kayo_fn_v2_reach_fuel __k todo g seen = .ok __v := by
  rw [v2_reach_dispatch] at __h
  cases __r : __kayo_fn_v2_reach_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_reach_request_eval {ε : Type} (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_reach (ε := ε) todo g seen) (runFuel kayo_v2_reach_step __k) =
      match __kayo_fn_v2_reach_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_reach_dispatch]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl

theorem v2_reach_request_run (__k : Nat) (todo : (List String)) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_reach (ε := Empty) todo g seen) (runFuel kayo_v2_reach_step __k) = __kayo_fn_v2_reach_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_reach_request_eval]
  cases __kayo_fn_v2_reach_fuel __k todo g seen <;> rfl


theorem resolve_variants_zero (vs : (List KVariantDecl)) (cs : NatScope) :
    __kayo_fn_resolve_variants_fuel 0 vs cs = .timeout := rfl

theorem resolve_variants_raw_succ (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    runFuel kayo_resolve_variants_step (__k + 1) (.call_resolve_variants vs cs) =
      tagOutcome kayo_resolve_variantsOut.ret_resolve_variants (KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) kayo_resolve_variantsOut.ret_resolve_variants

theorem resolve_variants_succ (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    __kayo_fn_resolve_variants_fuel (__k + 1) vs cs = KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) := by
  unfold __kayo_fn_resolve_variants_fuel
  rw [resolve_variants_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_variants vs cs) (runFuel kayo_resolve_variants_step __k) <;> rfl

theorem resolve_variants_dispatch (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    runFuel kayo_resolve_variants_step __k (.call_resolve_variants vs cs) = tagOutcome kayo_resolve_variantsOut.ret_resolve_variants (__kayo_fn_resolve_variants_fuel __k vs cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_variants_raw_succ, resolve_variants_succ]

theorem resolve_variants_return_tag (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) (__out : kayo_resolve_variantsOut)
    (__h : runFuel kayo_resolve_variants_step __k (.call_resolve_variants vs cs) = .ok __out) :
    ∃ __v : (Except String (List KVariantDecl)), __out = .ret_resolve_variants __v ∧ __kayo_fn_resolve_variants_fuel __k vs cs = .ok __v := by
  rw [resolve_variants_dispatch] at __h
  cases __r : __kayo_fn_resolve_variants_fuel __k vs cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_variants_request_eval {ε : Type} (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_variants (ε := ε) vs cs) (runFuel kayo_resolve_variants_step __k) =
      match __kayo_fn_resolve_variants_fuel __k vs cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_variants KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_variants_dispatch]
  cases __kayo_fn_resolve_variants_fuel __k vs cs <;> rfl

theorem resolve_variants_request_run (__k : Nat) (vs : (List KVariantDecl)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_variants (ε := Empty) vs cs) (runFuel kayo_resolve_variants_step __k) = __kayo_fn_resolve_variants_fuel __k vs cs := by
  unfold KayoProg.run
  rw [resolve_variants_request_eval]
  cases __kayo_fn_resolve_variants_fuel __k vs cs <;> rfl


theorem v2_exec_names_zero (item : KTopItem) :
    __kayo_fn_v2_exec_names_fuel 0 item = .timeout := rfl

theorem v2_exec_names_raw_succ (__k : Nat) (item : KTopItem) :
    runFuel kayo_v2_exec_names_step (__k + 1) (.call_v2_exec_names item) =
      tagOutcome kayo_v2_exec_namesOut.ret_v2_exec_names (KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) kayo_v2_exec_namesOut.ret_v2_exec_names

theorem v2_exec_names_succ (__k : Nat) (item : KTopItem) :
    __kayo_fn_v2_exec_names_fuel (__k + 1) item = KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) := by
  unfold __kayo_fn_v2_exec_names_fuel
  rw [v2_exec_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_exec_names item) (runFuel kayo_v2_exec_names_step __k) <;> rfl

theorem v2_exec_names_dispatch (__k : Nat) (item : KTopItem) :
    runFuel kayo_v2_exec_names_step __k (.call_v2_exec_names item) = tagOutcome kayo_v2_exec_namesOut.ret_v2_exec_names (__kayo_fn_v2_exec_names_fuel __k item) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_exec_names_raw_succ, v2_exec_names_succ]

theorem v2_exec_names_return_tag (__k : Nat) (item : KTopItem) (__out : kayo_v2_exec_namesOut)
    (__h : runFuel kayo_v2_exec_names_step __k (.call_v2_exec_names item) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_exec_names __v ∧ __kayo_fn_v2_exec_names_fuel __k item = .ok __v := by
  rw [v2_exec_names_dispatch] at __h
  cases __r : __kayo_fn_v2_exec_names_fuel __k item <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_exec_names_request_eval {ε : Type} (__k : Nat) (item : KTopItem) :
    KayoProg.eval (__kayo_req_v2_exec_names (ε := ε) item) (runFuel kayo_v2_exec_names_step __k) =
      match __kayo_fn_v2_exec_names_fuel __k item with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_exec_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_exec_names_dispatch]
  cases __kayo_fn_v2_exec_names_fuel __k item <;> rfl

theorem v2_exec_names_request_run (__k : Nat) (item : KTopItem) :
    KayoProg.run (__kayo_req_v2_exec_names (ε := Empty) item) (runFuel kayo_v2_exec_names_step __k) = __kayo_fn_v2_exec_names_fuel __k item := by
  unfold KayoProg.run
  rw [v2_exec_names_request_eval]
  cases __kayo_fn_v2_exec_names_fuel __k item <;> rfl


theorem v2_relational_zero (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    __kayo_fn_v2_relational_fuel 0 laws rels = .timeout := rfl

theorem v2_relational_raw_succ (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    runFuel kayo_v2_relational_step (__k + 1) (.call_v2_relational laws rels) =
      tagOutcome kayo_v2_relationalOut.ret_v2_relational (KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) kayo_v2_relationalOut.ret_v2_relational

theorem v2_relational_succ (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    __kayo_fn_v2_relational_fuel (__k + 1) laws rels = KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) := by
  unfold __kayo_fn_v2_relational_fuel
  rw [v2_relational_raw_succ]
  cases KayoProg.run (__kayo_body_v2_relational laws rels) (runFuel kayo_v2_relational_step __k) <;> rfl

theorem v2_relational_dispatch (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    runFuel kayo_v2_relational_step __k (.call_v2_relational laws rels) = tagOutcome kayo_v2_relationalOut.ret_v2_relational (__kayo_fn_v2_relational_fuel __k laws rels) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_relational_raw_succ, v2_relational_succ]

theorem v2_relational_return_tag (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) (__out : kayo_v2_relationalOut)
    (__h : runFuel kayo_v2_relational_step __k (.call_v2_relational laws rels) = .ok __out) :
    ∃ __v : (List (String × Bool)), __out = .ret_v2_relational __v ∧ __kayo_fn_v2_relational_fuel __k laws rels = .ok __v := by
  rw [v2_relational_dispatch] at __h
  cases __r : __kayo_fn_v2_relational_fuel __k laws rels <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_relational_request_eval {ε : Type} (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    KayoProg.eval (__kayo_req_v2_relational (ε := ε) laws rels) (runFuel kayo_v2_relational_step __k) =
      match __kayo_fn_v2_relational_fuel __k laws rels with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_relational KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_relational_dispatch]
  cases __kayo_fn_v2_relational_fuel __k laws rels <;> rfl

theorem v2_relational_request_run (__k : Nat) (laws : (List (String × (KayoSet String)))) (rels : (List (String × Bool))) :
    KayoProg.run (__kayo_req_v2_relational (ε := Empty) laws rels) (runFuel kayo_v2_relational_step __k) = __kayo_fn_v2_relational_fuel __k laws rels := by
  unfold KayoProg.run
  rw [v2_relational_request_eval]
  cases __kayo_fn_v2_relational_fuel __k laws rels <;> rfl


theorem check_tapes_spreads_structural_zero (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    __kayo_fn_check_tapes_spreads_structural_fuel 0 ts env seen_tapes seen_names visiting = .timeout := rfl

theorem check_tapes_spreads_structural_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    runFuel kayo_check_tapes_spreads_structural_step (__k + 1) (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) =
      tagOutcome kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural (KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural

theorem check_tapes_spreads_structural_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    __kayo_fn_check_tapes_spreads_structural_fuel (__k + 1) ts env seen_tapes seen_names visiting = KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) := by
  unfold __kayo_fn_check_tapes_spreads_structural_fuel
  rw [check_tapes_spreads_structural_raw_succ]
  cases KayoProg.run (__kayo_body_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) <;> rfl

theorem check_tapes_spreads_structural_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    runFuel kayo_check_tapes_spreads_structural_step __k (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) = tagOutcome kayo_check_tapes_spreads_structuralOut.ret_check_tapes_spreads_structural (__kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_tapes_spreads_structural_raw_succ, check_tapes_spreads_structural_succ]

theorem check_tapes_spreads_structural_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) (__out : kayo_check_tapes_spreads_structuralOut)
    (__h : runFuel kayo_check_tapes_spreads_structural_step __k (.call_check_tapes_spreads_structural ts env seen_tapes seen_names visiting) = .ok __out) :
    ∃ __v : (Except String (KayoSet String)), __out = .ret_check_tapes_spreads_structural __v ∧ __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting = .ok __v := by
  rw [check_tapes_spreads_structural_dispatch] at __h
  cases __r : __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_tapes_spreads_structural_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_tapes_spreads_structural (ε := ε) ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) =
      match __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_tapes_spreads_structural KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_tapes_spreads_structural_dispatch]
  cases __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rfl

theorem check_tapes_spreads_structural_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen_tapes : (KayoSet String)) (seen_names : (KayoSet String)) (visiting : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_tapes_spreads_structural (ε := Empty) ts env seen_tapes seen_names visiting) (runFuel kayo_check_tapes_spreads_structural_step __k) = __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting := by
  unfold KayoProg.run
  rw [check_tapes_spreads_structural_request_eval]
  cases __kayo_fn_check_tapes_spreads_structural_fuel __k ts env seen_tapes seen_names visiting <;> rfl


end KayoSpec
