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

theorem check_hier_fixpoint_zero (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    __kayo_fn_check_hier_fixpoint_fuel 0 rls tps env cur fuel = .timeout := rfl

theorem check_hier_fixpoint_raw_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    runFuel kayo_check_hier_fixpoint_step (__k + 1) (.call_check_hier_fixpoint rls tps env cur fuel) =
      tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_hier_fixpoint rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k) kayo_check_hier_fixpointOut.ret_check_hier_fixpoint

theorem check_hier_fixpoint_succ (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    __kayo_fn_check_hier_fixpoint_fuel (__k + 1) rls tps env cur fuel = KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k) := by
  unfold __kayo_fn_check_hier_fixpoint_fuel
  rw [check_hier_fixpoint_raw_succ]
  cases KayoProg.run (__kayo_body_check_hier_fixpoint rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k) <;> rfl

theorem check_hier_fixpoint_dispatch (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env cur fuel) = tagOutcome kayo_check_hier_fixpointOut.ret_check_hier_fixpoint (__kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_hier_fixpoint_raw_succ, check_hier_fixpoint_succ]

theorem check_hier_fixpoint_return_tag (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) (__out : kayo_check_hier_fixpointOut)
    (__h : runFuel kayo_check_hier_fixpoint_step __k (.call_check_hier_fixpoint rls tps env cur fuel) = .ok __out) :
    ∃ __v : (Except String (KayoMap String (KayoMap String (List String)))), __out = .ret_check_hier_fixpoint __v ∧ __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel = .ok __v := by
  rw [check_hier_fixpoint_dispatch] at __h
  cases __r : __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_hier_fixpoint_request_eval {ε : Type} (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    KayoProg.eval (__kayo_req_check_hier_fixpoint (ε := ε) rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k) =
      match __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_hier_fixpoint KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_hier_fixpoint_dispatch]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel <;> rfl

theorem check_hier_fixpoint_request_run (__k : Nat) (rls : (List KRuleDecl)) (tps : (KayoMap String (Bool × KType))) (env : CheckEnv) (cur : (KayoMap String (KayoMap String (List String)))) (fuel : Int) :
    KayoProg.run (__kayo_req_check_hier_fixpoint (ε := Empty) rls tps env cur fuel) (runFuel kayo_check_hier_fixpoint_step __k) = __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel := by
  unfold KayoProg.run
  rw [check_hier_fixpoint_request_eval]
  cases __kayo_fn_check_hier_fixpoint_fuel __k rls tps env cur fuel <;> rfl


theorem solve_types_zero (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_solve_types_fuel 0 formals actuals inferred bounds = .timeout := rfl

theorem solve_types_raw_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_solve_types_step (__k + 1) (.call_solve_types formals actuals inferred bounds) =
      tagOutcome kayo_solve_typesOut.ret_solve_types (KayoProg.run (__kayo_body_solve_types formals actuals inferred bounds) (runFuel kayo_solve_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_solve_types formals actuals inferred bounds) (runFuel kayo_solve_types_step __k) kayo_solve_typesOut.ret_solve_types

theorem solve_types_succ (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    __kayo_fn_solve_types_fuel (__k + 1) formals actuals inferred bounds = KayoProg.run (__kayo_body_solve_types formals actuals inferred bounds) (runFuel kayo_solve_types_step __k) := by
  unfold __kayo_fn_solve_types_fuel
  rw [solve_types_raw_succ]
  cases KayoProg.run (__kayo_body_solve_types formals actuals inferred bounds) (runFuel kayo_solve_types_step __k) <;> rfl

theorem solve_types_dispatch (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    runFuel kayo_solve_types_step __k (.call_solve_types formals actuals inferred bounds) = tagOutcome kayo_solve_typesOut.ret_solve_types (__kayo_fn_solve_types_fuel __k formals actuals inferred bounds) := by
  cases __k with
  | zero => rfl
  | succ k => rw [solve_types_raw_succ, solve_types_succ]

theorem solve_types_return_tag (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) (__out : kayo_solve_typesOut)
    (__h : runFuel kayo_solve_types_step __k (.call_solve_types formals actuals inferred bounds) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_solve_types __v ∧ __kayo_fn_solve_types_fuel __k formals actuals inferred bounds = .ok __v := by
  rw [solve_types_dispatch] at __h
  cases __r : __kayo_fn_solve_types_fuel __k formals actuals inferred bounds <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem solve_types_request_eval {ε : Type} (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_solve_types (ε := ε) formals actuals inferred bounds) (runFuel kayo_solve_types_step __k) =
      match __kayo_fn_solve_types_fuel __k formals actuals inferred bounds with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_solve_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, solve_types_dispatch]
  cases __kayo_fn_solve_types_fuel __k formals actuals inferred bounds <;> rfl

theorem solve_types_request_run (__k : Nat) (formals : (List KType)) (actuals : (List KType)) (inferred : (KayoMap String KType)) (bounds : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_solve_types (ε := Empty) formals actuals inferred bounds) (runFuel kayo_solve_types_step __k) = __kayo_fn_solve_types_fuel __k formals actuals inferred bounds := by
  unfold KayoProg.run
  rw [solve_types_request_eval]
  cases __kayo_fn_solve_types_fuel __k formals actuals inferred bounds <;> rfl


end KayoSpec
