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

theorem v2_walk_instances_zero (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel 0 todo g seen = .timeout := rfl

theorem v2_walk_instances_raw_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step (__k + 1) (.call_v2_walk_instances todo g seen) =
      tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) kayo_v2_walk_instancesOut.ret_v2_walk_instances

theorem v2_walk_instances_succ (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    __kayo_fn_v2_walk_instances_fuel (__k + 1) todo g seen = KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) := by
  unfold __kayo_fn_v2_walk_instances_fuel
  rw [v2_walk_instances_raw_succ]
  cases KayoProg.run (__kayo_body_v2_walk_instances todo g seen) (runFuel kayo_v2_walk_instances_step __k) <;> rfl

theorem v2_walk_instances_dispatch (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = tagOutcome kayo_v2_walk_instancesOut.ret_v2_walk_instances (__kayo_fn_v2_walk_instances_fuel __k todo g seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_walk_instances_raw_succ, v2_walk_instances_succ]

theorem v2_walk_instances_return_tag (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) (__out : kayo_v2_walk_instancesOut)
    (__h : runFuel kayo_v2_walk_instances_step __k (.call_v2_walk_instances todo g seen) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_v2_walk_instances __v ∧ __kayo_fn_v2_walk_instances_fuel __k todo g seen = .ok __v := by
  rw [v2_walk_instances_dispatch] at __h
  cases __r : __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_walk_instances_request_eval {ε : Type} (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.eval (__kayo_req_v2_walk_instances (ε := ε) todo g seen) (runFuel kayo_v2_walk_instances_step __k) =
      match __kayo_fn_v2_walk_instances_fuel __k todo g seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_walk_instances KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_walk_instances_dispatch]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl

theorem v2_walk_instances_request_run (__k : Nat) (todo : (List (String × (List KType)))) (g : (KayoMap String (Bool × ((List KGenericParam) × (List (String × (List KType))))))) (seen : (List (String × (List KType)))) :
    KayoProg.run (__kayo_req_v2_walk_instances (ε := Empty) todo g seen) (runFuel kayo_v2_walk_instances_step __k) = __kayo_fn_v2_walk_instances_fuel __k todo g seen := by
  unfold KayoProg.run
  rw [v2_walk_instances_request_eval]
  cases __kayo_fn_v2_walk_instances_fuel __k todo g seen <;> rfl


theorem resolve_item_types_zero (it : KTopItem) (cs : NatScope) :
    __kayo_fn_resolve_item_types_fuel 0 it cs = .timeout := rfl

theorem resolve_item_types_raw_succ (__k : Nat) (it : KTopItem) (cs : NatScope) :
    runFuel kayo_resolve_item_types_step (__k + 1) (.call_resolve_item_types it cs) =
      tagOutcome kayo_resolve_item_typesOut.ret_resolve_item_types (KayoProg.run (__kayo_body_resolve_item_types it cs) (runFuel kayo_resolve_item_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_item_types it cs) (runFuel kayo_resolve_item_types_step __k) kayo_resolve_item_typesOut.ret_resolve_item_types

theorem resolve_item_types_succ (__k : Nat) (it : KTopItem) (cs : NatScope) :
    __kayo_fn_resolve_item_types_fuel (__k + 1) it cs = KayoProg.run (__kayo_body_resolve_item_types it cs) (runFuel kayo_resolve_item_types_step __k) := by
  unfold __kayo_fn_resolve_item_types_fuel
  rw [resolve_item_types_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_item_types it cs) (runFuel kayo_resolve_item_types_step __k) <;> rfl

theorem resolve_item_types_dispatch (__k : Nat) (it : KTopItem) (cs : NatScope) :
    runFuel kayo_resolve_item_types_step __k (.call_resolve_item_types it cs) = tagOutcome kayo_resolve_item_typesOut.ret_resolve_item_types (__kayo_fn_resolve_item_types_fuel __k it cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_item_types_raw_succ, resolve_item_types_succ]

theorem resolve_item_types_return_tag (__k : Nat) (it : KTopItem) (cs : NatScope) (__out : kayo_resolve_item_typesOut)
    (__h : runFuel kayo_resolve_item_types_step __k (.call_resolve_item_types it cs) = .ok __out) :
    ∃ __v : (Except String KTopItem), __out = .ret_resolve_item_types __v ∧ __kayo_fn_resolve_item_types_fuel __k it cs = .ok __v := by
  rw [resolve_item_types_dispatch] at __h
  cases __r : __kayo_fn_resolve_item_types_fuel __k it cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_item_types_request_eval {ε : Type} (__k : Nat) (it : KTopItem) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_item_types (ε := ε) it cs) (runFuel kayo_resolve_item_types_step __k) =
      match __kayo_fn_resolve_item_types_fuel __k it cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_item_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_item_types_dispatch]
  cases __kayo_fn_resolve_item_types_fuel __k it cs <;> rfl

theorem resolve_item_types_request_run (__k : Nat) (it : KTopItem) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_item_types (ε := Empty) it cs) (runFuel kayo_resolve_item_types_step __k) = __kayo_fn_resolve_item_types_fuel __k it cs := by
  unfold KayoProg.run
  rw [resolve_item_types_request_eval]
  cases __kayo_fn_resolve_item_types_fuel __k it cs <;> rfl


theorem check_field_patterns_zero (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel 0 fs seen env = .timeout := rfl

theorem check_field_patterns_raw_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_field_patterns fs seen env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_field_patterns (KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_field_patterns

theorem check_field_patterns_succ (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    __kayo_fn_check_field_patterns_fuel (__k + 1) fs seen env = KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_field_patterns_fuel
  rw [check_field_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_field_patterns fs seen env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_field_patterns_dispatch (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_field_patterns fs seen env) = tagOutcome kayo_check_field_patternsOut.ret_check_field_patterns (__kayo_fn_check_field_patterns_fuel __k fs seen env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_field_patterns_raw_succ, check_field_patterns_succ]

theorem check_field_patterns_return_tag (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_field_patterns fs seen env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_field_patterns __v ∧ __kayo_fn_check_field_patterns_fuel __k fs seen env = .ok __v := by
  rw [check_field_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_field_patterns_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_field_patterns (ε := ε) fs seen env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_field_patterns_fuel __k fs seen env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_field_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_field_patterns_dispatch]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl

theorem check_field_patterns_request_run (__k : Nat) (fs : (List KFieldPat)) (seen : (KayoSet String)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_field_patterns (ε := Empty) fs seen env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_field_patterns_fuel __k fs seen env := by
  unfold KayoProg.run
  rw [check_field_patterns_request_eval]
  cases __kayo_fn_check_field_patterns_fuel __k fs seen env <;> rfl


theorem check_pattern_zero (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel 0 p env = .timeout := rfl

theorem check_pattern_raw_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_pattern p env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_pattern (KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_pattern

theorem check_pattern_succ (__k : Nat) (p : KPat) (env : CheckEnv) :
    __kayo_fn_check_pattern_fuel (__k + 1) p env = KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_pattern_fuel
  rw [check_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_check_pattern p env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_pattern_dispatch (__k : Nat) (p : KPat) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_pattern p env) = tagOutcome kayo_check_field_patternsOut.ret_check_pattern (__kayo_fn_check_pattern_fuel __k p env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_pattern_raw_succ, check_pattern_succ]

theorem check_pattern_return_tag (__k : Nat) (p : KPat) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_pattern p env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_pattern __v ∧ __kayo_fn_check_pattern_fuel __k p env = .ok __v := by
  rw [check_pattern_dispatch] at __h
  cases __r : __kayo_fn_check_pattern_fuel __k p env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_pattern (ε := ε) p env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_pattern_fuel __k p env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_pattern_dispatch]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl

theorem check_pattern_request_run (__k : Nat) (p : KPat) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_pattern (ε := Empty) p env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_pattern_fuel __k p env := by
  unfold KayoProg.run
  rw [check_pattern_request_eval]
  cases __kayo_fn_check_pattern_fuel __k p env <;> rfl


theorem check_patterns_zero (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel 0 ps env = .timeout := rfl

theorem check_patterns_raw_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step (__k + 1) (.call_check_patterns ps env) =
      tagOutcome kayo_check_field_patternsOut.ret_check_patterns (KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) kayo_check_field_patternsOut.ret_check_patterns

theorem check_patterns_succ (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    __kayo_fn_check_patterns_fuel (__k + 1) ps env = KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) := by
  unfold __kayo_fn_check_patterns_fuel
  rw [check_patterns_raw_succ]
  cases KayoProg.run (__kayo_body_check_patterns ps env) (runFuel kayo_check_field_patterns_step __k) <;> rfl

theorem check_patterns_dispatch (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    runFuel kayo_check_field_patterns_step __k (.call_check_patterns ps env) = tagOutcome kayo_check_field_patternsOut.ret_check_patterns (__kayo_fn_check_patterns_fuel __k ps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_patterns_raw_succ, check_patterns_succ]

theorem check_patterns_return_tag (__k : Nat) (ps : (List KPat)) (env : CheckEnv) (__out : kayo_check_field_patternsOut)
    (__h : runFuel kayo_check_field_patterns_step __k (.call_check_patterns ps env) = .ok __out) :
    ∃ __v : (Except String (List String)), __out = .ret_check_patterns __v ∧ __kayo_fn_check_patterns_fuel __k ps env = .ok __v := by
  rw [check_patterns_dispatch] at __h
  cases __r : __kayo_fn_check_patterns_fuel __k ps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_patterns_request_eval {ε : Type} (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_patterns (ε := ε) ps env) (runFuel kayo_check_field_patterns_step __k) =
      match __kayo_fn_check_patterns_fuel __k ps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_patterns KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_patterns_dispatch]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl

theorem check_patterns_request_run (__k : Nat) (ps : (List KPat)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_patterns (ε := Empty) ps env) (runFuel kayo_check_field_patterns_step __k) = __kayo_fn_check_patterns_fuel __k ps env := by
  unfold KayoProg.run
  rw [check_patterns_request_eval]
  cases __kayo_fn_check_patterns_fuel __k ps env <;> rfl


end KayoSpec
