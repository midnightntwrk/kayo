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

theorem try_ok_laws_zero (ls : (List KLawDecl)) :
    __kayo_fn_try_ok_laws_fuel 0 ls = .timeout := rfl

theorem try_ok_laws_raw_succ (__k : Nat) (ls : (List KLawDecl)) :
    runFuel kayo_try_ok_laws_step (__k + 1) (.call_try_ok_laws ls) =
      tagOutcome kayo_try_ok_lawsOut.ret_try_ok_laws (KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) kayo_try_ok_lawsOut.ret_try_ok_laws

theorem try_ok_laws_succ (__k : Nat) (ls : (List KLawDecl)) :
    __kayo_fn_try_ok_laws_fuel (__k + 1) ls = KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) := by
  unfold __kayo_fn_try_ok_laws_fuel
  rw [try_ok_laws_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_laws ls) (runFuel kayo_try_ok_laws_step __k) <;> rfl

theorem try_ok_laws_dispatch (__k : Nat) (ls : (List KLawDecl)) :
    runFuel kayo_try_ok_laws_step __k (.call_try_ok_laws ls) = tagOutcome kayo_try_ok_lawsOut.ret_try_ok_laws (__kayo_fn_try_ok_laws_fuel __k ls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_laws_raw_succ, try_ok_laws_succ]

theorem try_ok_laws_return_tag (__k : Nat) (ls : (List KLawDecl)) (__out : kayo_try_ok_lawsOut)
    (__h : runFuel kayo_try_ok_laws_step __k (.call_try_ok_laws ls) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_laws __v ∧ __kayo_fn_try_ok_laws_fuel __k ls = .ok __v := by
  rw [try_ok_laws_dispatch] at __h
  cases __r : __kayo_fn_try_ok_laws_fuel __k ls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_laws_request_eval {ε : Type} (__k : Nat) (ls : (List KLawDecl)) :
    KayoProg.eval (__kayo_req_try_ok_laws (ε := ε) ls) (runFuel kayo_try_ok_laws_step __k) =
      match __kayo_fn_try_ok_laws_fuel __k ls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_laws KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_laws_dispatch]
  cases __kayo_fn_try_ok_laws_fuel __k ls <;> rfl

theorem try_ok_laws_request_run (__k : Nat) (ls : (List KLawDecl)) :
    KayoProg.run (__kayo_req_try_ok_laws (ε := Empty) ls) (runFuel kayo_try_ok_laws_step __k) = __kayo_fn_try_ok_laws_fuel __k ls := by
  unfold KayoProg.run
  rw [try_ok_laws_request_eval]
  cases __kayo_fn_try_ok_laws_fuel __k ls <;> rfl


theorem builtin_drops_linear_zero (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_builtin_drops_linear_fuel 0 n op args locals env = .timeout := rfl

theorem builtin_drops_linear_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_builtin_drops_linear_step (__k + 1) (.call_builtin_drops_linear n op args locals env) =
      tagOutcome kayo_builtin_drops_linearOut.ret_builtin_drops_linear (KayoProg.run (__kayo_body_builtin_drops_linear n op args locals env) (runFuel kayo_builtin_drops_linear_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_builtin_drops_linear n op args locals env) (runFuel kayo_builtin_drops_linear_step __k) kayo_builtin_drops_linearOut.ret_builtin_drops_linear

theorem builtin_drops_linear_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_builtin_drops_linear_fuel (__k + 1) n op args locals env = KayoProg.run (__kayo_body_builtin_drops_linear n op args locals env) (runFuel kayo_builtin_drops_linear_step __k) := by
  unfold __kayo_fn_builtin_drops_linear_fuel
  rw [builtin_drops_linear_raw_succ]
  cases KayoProg.run (__kayo_body_builtin_drops_linear n op args locals env) (runFuel kayo_builtin_drops_linear_step __k) <;> rfl

theorem builtin_drops_linear_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_builtin_drops_linear_step __k (.call_builtin_drops_linear n op args locals env) = tagOutcome kayo_builtin_drops_linearOut.ret_builtin_drops_linear (__kayo_fn_builtin_drops_linear_fuel __k n op args locals env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [builtin_drops_linear_raw_succ, builtin_drops_linear_succ]

theorem builtin_drops_linear_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_builtin_drops_linearOut)
    (__h : runFuel kayo_builtin_drops_linear_step __k (.call_builtin_drops_linear n op args locals env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_builtin_drops_linear __v ∧ __kayo_fn_builtin_drops_linear_fuel __k n op args locals env = .ok __v := by
  rw [builtin_drops_linear_dispatch] at __h
  cases __r : __kayo_fn_builtin_drops_linear_fuel __k n op args locals env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem builtin_drops_linear_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_builtin_drops_linear (ε := ε) n op args locals env) (runFuel kayo_builtin_drops_linear_step __k) =
      match __kayo_fn_builtin_drops_linear_fuel __k n op args locals env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_builtin_drops_linear KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, builtin_drops_linear_dispatch]
  cases __kayo_fn_builtin_drops_linear_fuel __k n op args locals env <;> rfl

theorem builtin_drops_linear_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (locals : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_builtin_drops_linear (ε := Empty) n op args locals env) (runFuel kayo_builtin_drops_linear_step __k) = __kayo_fn_builtin_drops_linear_fuel __k n op args locals env := by
  unfold KayoProg.run
  rw [builtin_drops_linear_request_eval]
  cases __kayo_fn_builtin_drops_linear_fuel __k n op args locals env <;> rfl


theorem desugar_state_expr_pipes_zero (se : KStateExpr) (cs : NatScope) :
    __kayo_fn_desugar_state_expr_pipes_fuel 0 se cs = .timeout := rfl

theorem desugar_state_expr_pipes_raw_succ (__k : Nat) (se : KStateExpr) (cs : NatScope) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_expr_pipes se cs) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (KayoProg.run (__kayo_body_desugar_state_expr_pipes se cs) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_expr_pipes se cs) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes

theorem desugar_state_expr_pipes_succ (__k : Nat) (se : KStateExpr) (cs : NatScope) :
    __kayo_fn_desugar_state_expr_pipes_fuel (__k + 1) se cs = KayoProg.run (__kayo_body_desugar_state_expr_pipes se cs) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_expr_pipes_fuel
  rw [desugar_state_expr_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_expr_pipes se cs) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_expr_pipes_dispatch (__k : Nat) (se : KStateExpr) (cs : NatScope) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se cs) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_expr_pipes (__kayo_fn_desugar_state_expr_pipes_fuel __k se cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_expr_pipes_raw_succ, desugar_state_expr_pipes_succ]

theorem desugar_state_expr_pipes_return_tag (__k : Nat) (se : KStateExpr) (cs : NatScope) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_expr_pipes se cs) = .ok __out) :
    ∃ __v : (Except String KStateExpr), __out = .ret_desugar_state_expr_pipes __v ∧ __kayo_fn_desugar_state_expr_pipes_fuel __k se cs = .ok __v := by
  rw [desugar_state_expr_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_expr_pipes_fuel __k se cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_expr_pipes_request_eval {ε : Type} (__k : Nat) (se : KStateExpr) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_state_expr_pipes (ε := ε) se cs) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_expr_pipes_fuel __k se cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_expr_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_expr_pipes_dispatch]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se cs <;> rfl

theorem desugar_state_expr_pipes_request_run (__k : Nat) (se : KStateExpr) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_state_expr_pipes (ε := Empty) se cs) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_expr_pipes_fuel __k se cs := by
  unfold KayoProg.run
  rw [desugar_state_expr_pipes_request_eval]
  cases __kayo_fn_desugar_state_expr_pipes_fuel __k se cs <;> rfl


theorem desugar_state_match_arms_pipes_zero (arms : (List KStateMatchArm)) (cs : NatScope) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel 0 arms cs = .timeout := rfl

theorem desugar_state_match_arms_pipes_raw_succ (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) :
    runFuel kayo_desugar_state_expr_pipes_step (__k + 1) (.call_desugar_state_match_arms_pipes arms cs) =
      tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_state_match_arms_pipes arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k) kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes

theorem desugar_state_match_arms_pipes_succ (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) :
    __kayo_fn_desugar_state_match_arms_pipes_fuel (__k + 1) arms cs = KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k) := by
  unfold __kayo_fn_desugar_state_match_arms_pipes_fuel
  rw [desugar_state_match_arms_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_state_match_arms_pipes arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k) <;> rfl

theorem desugar_state_match_arms_pipes_dispatch (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) :
    runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms cs) = tagOutcome kayo_desugar_state_expr_pipesOut.ret_desugar_state_match_arms_pipes (__kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_state_match_arms_pipes_raw_succ, desugar_state_match_arms_pipes_succ]

theorem desugar_state_match_arms_pipes_return_tag (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) (__out : kayo_desugar_state_expr_pipesOut)
    (__h : runFuel kayo_desugar_state_expr_pipes_step __k (.call_desugar_state_match_arms_pipes arms cs) = .ok __out) :
    ∃ __v : (Except String (List KStateMatchArm)), __out = .ret_desugar_state_match_arms_pipes __v ∧ __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs = .ok __v := by
  rw [desugar_state_match_arms_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_state_match_arms_pipes_request_eval {ε : Type} (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_desugar_state_match_arms_pipes (ε := ε) arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k) =
      match __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_state_match_arms_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_state_match_arms_pipes_dispatch]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs <;> rfl

theorem desugar_state_match_arms_pipes_request_run (__k : Nat) (arms : (List KStateMatchArm)) (cs : NatScope) :
    KayoProg.run (__kayo_req_desugar_state_match_arms_pipes (ε := Empty) arms cs) (runFuel kayo_desugar_state_expr_pipes_step __k) = __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs := by
  unfold KayoProg.run
  rw [desugar_state_match_arms_pipes_request_eval]
  cases __kayo_fn_desugar_state_match_arms_pipes_fuel __k arms cs <;> rfl


end KayoSpec
