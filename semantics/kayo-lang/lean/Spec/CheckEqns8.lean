module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem infer_record_zero (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel 0 n ds fs env ls cur_tapes = .timeout := rfl

theorem infer_record_raw_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_record n ds fs env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_record (KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_record

theorem infer_record_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel (__k + 1) n ds fs env ls cur_tapes = KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_record_fuel
  rw [infer_record_raw_succ]
  cases KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_record_dispatch (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_record (__kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_record_raw_succ, infer_record_succ]

theorem infer_record_return_tag (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_record n ds fs env ls cur_tapes) = .ok __out) :
    ∃ __v : KType, __out = .ret_infer_record __v ∧ __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes = .ok __v := by
  rw [infer_record_dispatch] at __h
  cases __r : __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_record_request_eval {ε : Type} (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_record (ε := ε) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_record KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_record_dispatch]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl

theorem infer_record_request_run (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_record (ε := Empty) n ds fs env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_record_request_eval]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl


theorem infer_call_zero (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel 0 n op args env ls cur_tapes = .timeout := rfl

theorem infer_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_call n op args env ls cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_call (KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_call

theorem infer_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel (__k + 1) n op args env ls cur_tapes = KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_call_fuel
  rw [infer_call_raw_succ]
  cases KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_call (__kayo_fn_infer_call_fuel __k n op args env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_call_raw_succ, infer_call_succ]

theorem infer_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_call n op args env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_call __v ∧ __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes = .ok __v := by
  rw [infer_call_dispatch] at __h
  cases __r : __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_call (ε := ε) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_call_dispatch]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl

theorem infer_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_call (ε := Empty) n op args env ls cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_call_request_eval]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl


theorem infer_simple_expr_type_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel 0 e env var_tys cur_tapes = .timeout := rfl

theorem infer_simple_expr_type_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step (__k + 1) (.call_infer_simple_expr_type e env var_tys cur_tapes) =
      tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) kayo_infer_recordOut.ret_infer_simple_expr_type

theorem infer_simple_expr_type_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel (__k + 1) e env var_tys cur_tapes = KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) := by
  unfold __kayo_fn_infer_simple_expr_type_fuel
  rw [infer_simple_expr_type_raw_succ]
  cases KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) <;> rfl

theorem infer_simple_expr_type_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = tagOutcome kayo_infer_recordOut.ret_infer_simple_expr_type (__kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_simple_expr_type_raw_succ, infer_simple_expr_type_succ]

theorem infer_simple_expr_type_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_recordOut)
    (__h : runFuel kayo_infer_record_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_simple_expr_type __v ∧ __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes = .ok __v := by
  rw [infer_simple_expr_type_dispatch] at __h
  cases __r : __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_simple_expr_type_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_simple_expr_type (ε := ε) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) =
      match __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_simple_expr_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_simple_expr_type_dispatch]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl

theorem infer_simple_expr_type_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_simple_expr_type (ε := Empty) e env var_tys cur_tapes) (runFuel kayo_infer_record_step __k) = __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes := by
  unfold KayoProg.run
  rw [infer_simple_expr_type_request_eval]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl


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


theorem calls_reach_zero (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel 0 graph todo target seen = .timeout := rfl

theorem calls_reach_raw_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step (__k + 1) (.call_calls_reach graph todo target seen) =
      tagOutcome kayo_calls_reachOut.ret_calls_reach (KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) kayo_calls_reachOut.ret_calls_reach

theorem calls_reach_succ (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    __kayo_fn_calls_reach_fuel (__k + 1) graph todo target seen = KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) := by
  unfold __kayo_fn_calls_reach_fuel
  rw [calls_reach_raw_succ]
  cases KayoProg.run (__kayo_body_calls_reach graph todo target seen) (runFuel kayo_calls_reach_step __k) <;> rfl

theorem calls_reach_dispatch (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = tagOutcome kayo_calls_reachOut.ret_calls_reach (__kayo_fn_calls_reach_fuel __k graph todo target seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [calls_reach_raw_succ, calls_reach_succ]

theorem calls_reach_return_tag (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) (__out : kayo_calls_reachOut)
    (__h : runFuel kayo_calls_reach_step __k (.call_calls_reach graph todo target seen) = .ok __out) :
    ∃ __v : Bool, __out = .ret_calls_reach __v ∧ __kayo_fn_calls_reach_fuel __k graph todo target seen = .ok __v := by
  rw [calls_reach_dispatch] at __h
  cases __r : __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem calls_reach_request_eval {ε : Type} (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.eval (__kayo_req_calls_reach (ε := ε) graph todo target seen) (runFuel kayo_calls_reach_step __k) =
      match __kayo_fn_calls_reach_fuel __k graph todo target seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_calls_reach KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, calls_reach_dispatch]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl

theorem calls_reach_request_run (__k : Nat) (graph : (KayoMap String (List String))) (todo : (List String)) (target : String) (seen : (List String)) :
    KayoProg.run (__kayo_req_calls_reach (ε := Empty) graph todo target seen) (runFuel kayo_calls_reach_step __k) = __kayo_fn_calls_reach_fuel __k graph todo target seen := by
  unfold KayoProg.run
  rw [calls_reach_request_eval]
  cases __kayo_fn_calls_reach_fuel __k graph todo target seen <;> rfl


end KayoSpec
