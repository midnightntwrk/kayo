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

theorem check_grammar_guard_stmts_zero (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_grammar_guard_stmts_fuel 0 stmts env untyped shadowed = .timeout := rfl

theorem check_grammar_guard_stmts_raw_succ (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_grammar_guard_stmts_step (__k + 1) (.call_check_grammar_guard_stmts stmts env untyped shadowed) =
      tagOutcome kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts (KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts

theorem check_grammar_guard_stmts_succ (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    __kayo_fn_check_grammar_guard_stmts_fuel (__k + 1) stmts env untyped shadowed = KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) := by
  unfold __kayo_fn_check_grammar_guard_stmts_fuel
  rw [check_grammar_guard_stmts_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_guard_stmts stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) <;> rfl

theorem check_grammar_guard_stmts_dispatch (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    runFuel kayo_check_grammar_guard_stmts_step __k (.call_check_grammar_guard_stmts stmts env untyped shadowed) = tagOutcome kayo_check_grammar_guard_stmtsOut.ret_check_grammar_guard_stmts (__kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_guard_stmts_raw_succ, check_grammar_guard_stmts_succ]

theorem check_grammar_guard_stmts_return_tag (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) (__out : kayo_check_grammar_guard_stmtsOut)
    (__h : runFuel kayo_check_grammar_guard_stmts_step __k (.call_check_grammar_guard_stmts stmts env untyped shadowed) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_guard_stmts __v ∧ __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed = .ok __v := by
  rw [check_grammar_guard_stmts_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_guard_stmts_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.eval (__kayo_req_check_grammar_guard_stmts (ε := ε) stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) =
      match __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_guard_stmts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_guard_stmts_dispatch]
  cases __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rfl

theorem check_grammar_guard_stmts_request_run (__k : Nat) (stmts : (List KStmt)) (env : CheckEnv) (untyped : (KayoSet String)) (shadowed : (KayoSet String)) :
    KayoProg.run (__kayo_req_check_grammar_guard_stmts (ε := Empty) stmts env untyped shadowed) (runFuel kayo_check_grammar_guard_stmts_step __k) = __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed := by
  unfold KayoProg.run
  rw [check_grammar_guard_stmts_request_eval]
  cases __kayo_fn_check_grammar_guard_stmts_fuel __k stmts env untyped shadowed <;> rfl


end KayoSpec
