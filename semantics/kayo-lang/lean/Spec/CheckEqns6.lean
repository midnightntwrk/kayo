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


theorem conflicting_type_zero (t : KType) :
    __kayo_fn_conflicting_type_fuel 0 t = .timeout := rfl

theorem conflicting_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step (__k + 1) (.call_conflicting_type t) =
      tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) kayo_conflicting_typeOut.ret_conflicting_type

theorem conflicting_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_conflicting_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) := by
  unfold __kayo_fn_conflicting_type_fuel
  rw [conflicting_type_raw_succ]
  cases KayoProg.run (__kayo_body_conflicting_type t) (runFuel kayo_conflicting_type_step __k) <;> rfl

theorem conflicting_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = tagOutcome kayo_conflicting_typeOut.ret_conflicting_type (__kayo_fn_conflicting_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [conflicting_type_raw_succ, conflicting_type_succ]

theorem conflicting_type_return_tag (__k : Nat) (t : KType) (__out : kayo_conflicting_typeOut)
    (__h : runFuel kayo_conflicting_type_step __k (.call_conflicting_type t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_conflicting_type __v ∧ __kayo_fn_conflicting_type_fuel __k t = .ok __v := by
  rw [conflicting_type_dispatch] at __h
  cases __r : __kayo_fn_conflicting_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem conflicting_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_conflicting_type (ε := ε) t) (runFuel kayo_conflicting_type_step __k) =
      match __kayo_fn_conflicting_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_conflicting_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, conflicting_type_dispatch]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl

theorem conflicting_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_conflicting_type (ε := Empty) t) (runFuel kayo_conflicting_type_step __k) = __kayo_fn_conflicting_type_fuel __k t := by
  unfold KayoProg.run
  rw [conflicting_type_request_eval]
  cases __kayo_fn_conflicting_type_fuel __k t <;> rfl


theorem effective_emits_zero (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel 0 m env fuel = .timeout := rfl

theorem effective_emits_raw_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step (__k + 1) (.call_effective_emits m env fuel) =
      tagOutcome kayo_effective_emitsOut.ret_effective_emits (KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) kayo_effective_emitsOut.ret_effective_emits

theorem effective_emits_succ (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    __kayo_fn_effective_emits_fuel (__k + 1) m env fuel = KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) := by
  unfold __kayo_fn_effective_emits_fuel
  rw [effective_emits_raw_succ]
  cases KayoProg.run (__kayo_body_effective_emits m env fuel) (runFuel kayo_effective_emits_step __k) <;> rfl

theorem effective_emits_dispatch (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = tagOutcome kayo_effective_emitsOut.ret_effective_emits (__kayo_fn_effective_emits_fuel __k m env fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [effective_emits_raw_succ, effective_emits_succ]

theorem effective_emits_return_tag (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) (__out : kayo_effective_emitsOut)
    (__h : runFuel kayo_effective_emits_step __k (.call_effective_emits m env fuel) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_effective_emits __v ∧ __kayo_fn_effective_emits_fuel __k m env fuel = .ok __v := by
  rw [effective_emits_dispatch] at __h
  cases __r : __kayo_fn_effective_emits_fuel __k m env fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem effective_emits_request_eval {ε : Type} (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_effective_emits (ε := ε) m env fuel) (runFuel kayo_effective_emits_step __k) =
      match __kayo_fn_effective_emits_fuel __k m env fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_effective_emits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, effective_emits_dispatch]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl

theorem effective_emits_request_run (__k : Nat) (m : String) (env : CheckEnv) (fuel : UInt64) :
    KayoProg.run (__kayo_req_effective_emits (ε := Empty) m env fuel) (runFuel kayo_effective_emits_step __k) = __kayo_fn_effective_emits_fuel __k m env fuel := by
  unfold KayoProg.run
  rw [effective_emits_request_eval]
  cases __kayo_fn_effective_emits_fuel __k m env fuel <;> rfl


end KayoSpec
