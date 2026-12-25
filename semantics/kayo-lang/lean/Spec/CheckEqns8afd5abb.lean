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

theorem infer_call_zero (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel 0 n op args env ls cur_tapes = .timeout := rfl

theorem infer_call_raw_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_infer_call n op args env ls cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_infer_call (KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_infer_call

theorem infer_call_succ (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_call_fuel (__k + 1) n op args env ls cur_tapes = KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_infer_call_fuel
  rw [infer_call_raw_succ]
  cases KayoProg.run (__kayo_body_infer_call n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem infer_call_dispatch (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_infer_call n op args env ls cur_tapes) = tagOutcome kayo_infer_callOut.ret_infer_call (__kayo_fn_infer_call_fuel __k n op args env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_call_raw_succ, infer_call_succ]

theorem infer_call_return_tag (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_infer_call n op args env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_call __v ∧ __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes = .ok __v := by
  rw [infer_call_dispatch] at __h
  cases __r : __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_call_request_eval {ε : Type} (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_call (ε := ε) n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_call KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_call_dispatch]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl

theorem infer_call_request_run (__k : Nat) (n : String) (op : String) (args : (List KExpr)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_call (ε := Empty) n op args env ls cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_call_request_eval]
  cases __kayo_fn_infer_call_fuel __k n op args env ls cur_tapes <;> rfl


theorem infer_inst_zero (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_inst_fuel 0 ts target env ls cur_tapes = .timeout := rfl

theorem infer_inst_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_infer_inst ts target env ls cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_infer_inst (KayoProg.run (__kayo_body_infer_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_infer_inst

theorem infer_inst_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_inst_fuel (__k + 1) ts target env ls cur_tapes = KayoProg.run (__kayo_body_infer_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_infer_inst_fuel
  rw [infer_inst_raw_succ]
  cases KayoProg.run (__kayo_body_infer_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem infer_inst_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_infer_inst ts target env ls cur_tapes) = tagOutcome kayo_infer_callOut.ret_infer_inst (__kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_inst_raw_succ, infer_inst_succ]

theorem infer_inst_return_tag (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_infer_inst ts target env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_inst __v ∧ __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes = .ok __v := by
  rw [infer_inst_dispatch] at __h
  cases __r : __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_inst_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_inst (ε := ε) ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_inst KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_inst_dispatch]
  cases __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes <;> rfl

theorem infer_inst_request_run (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_inst (ε := Empty) ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_inst_request_eval]
  cases __kayo_fn_infer_inst_fuel __k ts target env ls cur_tapes <;> rfl


theorem infer_record_zero (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel 0 n ds fs env ls cur_tapes = .timeout := rfl

theorem infer_record_raw_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_infer_record n ds fs env ls cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_infer_record (KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_infer_record

theorem infer_record_succ (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_record_fuel (__k + 1) n ds fs env ls cur_tapes = KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_infer_record_fuel
  rw [infer_record_raw_succ]
  cases KayoProg.run (__kayo_body_infer_record n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem infer_record_dispatch (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_infer_record n ds fs env ls cur_tapes) = tagOutcome kayo_infer_callOut.ret_infer_record (__kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_record_raw_succ, infer_record_succ]

theorem infer_record_return_tag (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_infer_record n ds fs env ls cur_tapes) = .ok __out) :
    ∃ __v : KType, __out = .ret_infer_record __v ∧ __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes = .ok __v := by
  rw [infer_record_dispatch] at __h
  cases __r : __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_record_request_eval {ε : Type} (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_record (ε := ε) n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_record KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_record_dispatch]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl

theorem infer_record_request_run (__k : Nat) (n : String) (ds : (List KFieldDecl)) (fs : (List KFieldInit)) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_record (ε := Empty) n ds fs env ls cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_record_request_eval]
  cases __kayo_fn_infer_record_fuel __k n ds fs env ls cur_tapes <;> rfl


theorem infer_simple_expr_type_zero (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel 0 e env var_tys cur_tapes = .timeout := rfl

theorem infer_simple_expr_type_raw_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_infer_simple_expr_type e env var_tys cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_infer_simple_expr_type (KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_infer_simple_expr_type

theorem infer_simple_expr_type_succ (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_simple_expr_type_fuel (__k + 1) e env var_tys cur_tapes = KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_infer_simple_expr_type_fuel
  rw [infer_simple_expr_type_raw_succ]
  cases KayoProg.run (__kayo_body_infer_simple_expr_type e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem infer_simple_expr_type_dispatch (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = tagOutcome kayo_infer_callOut.ret_infer_simple_expr_type (__kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_simple_expr_type_raw_succ, infer_simple_expr_type_succ]

theorem infer_simple_expr_type_return_tag (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_infer_simple_expr_type e env var_tys cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_simple_expr_type __v ∧ __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes = .ok __v := by
  rw [infer_simple_expr_type_dispatch] at __h
  cases __r : __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_simple_expr_type_request_eval {ε : Type} (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_simple_expr_type (ε := ε) e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_simple_expr_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_simple_expr_type_dispatch]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl

theorem infer_simple_expr_type_request_run (__k : Nat) (e : KExpr) (env : CheckEnv) (var_tys : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_simple_expr_type (ε := Empty) e env var_tys cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes := by
  unfold KayoProg.run
  rw [infer_simple_expr_type_request_eval]
  cases __kayo_fn_infer_simple_expr_type_fuel __k e env var_tys cur_tapes <;> rfl


theorem infer_written_inst_zero (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_written_inst_fuel 0 ts target env ls cur_tapes = .timeout := rfl

theorem infer_written_inst_raw_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_infer_written_inst ts target env ls cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_infer_written_inst (KayoProg.run (__kayo_body_infer_written_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_infer_written_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_infer_written_inst

theorem infer_written_inst_succ (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_infer_written_inst_fuel (__k + 1) ts target env ls cur_tapes = KayoProg.run (__kayo_body_infer_written_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_infer_written_inst_fuel
  rw [infer_written_inst_raw_succ]
  cases KayoProg.run (__kayo_body_infer_written_inst ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem infer_written_inst_dispatch (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_infer_written_inst ts target env ls cur_tapes) = tagOutcome kayo_infer_callOut.ret_infer_written_inst (__kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [infer_written_inst_raw_succ, infer_written_inst_succ]

theorem infer_written_inst_return_tag (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_infer_written_inst ts target env ls cur_tapes) = .ok __out) :
    ∃ __v : (Option KType), __out = .ret_infer_written_inst __v ∧ __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes = .ok __v := by
  rw [infer_written_inst_dispatch] at __h
  cases __r : __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem infer_written_inst_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_infer_written_inst (ε := ε) ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_infer_written_inst KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, infer_written_inst_dispatch]
  cases __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes <;> rfl

theorem infer_written_inst_request_run (__k : Nat) (ts : (List KType)) (target : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_infer_written_inst (ε := Empty) ts target env ls cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes := by
  unfold KayoProg.run
  rw [infer_written_inst_request_eval]
  cases __kayo_fn_infer_written_inst_fuel __k ts target env ls cur_tapes <;> rfl


theorem inst_base_zero (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_inst_base_fuel 0 whole base env ls cur_tapes = .timeout := rfl

theorem inst_base_raw_succ (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step (__k + 1) (.call_inst_base whole base env ls cur_tapes) =
      tagOutcome kayo_infer_callOut.ret_inst_base (KayoProg.run (__kayo_body_inst_base whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_inst_base whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k) kayo_infer_callOut.ret_inst_base

theorem inst_base_succ (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    __kayo_fn_inst_base_fuel (__k + 1) whole base env ls cur_tapes = KayoProg.run (__kayo_body_inst_base whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k) := by
  unfold __kayo_fn_inst_base_fuel
  rw [inst_base_raw_succ]
  cases KayoProg.run (__kayo_body_inst_base whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k) <;> rfl

theorem inst_base_dispatch (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    runFuel kayo_infer_call_step __k (.call_inst_base whole base env ls cur_tapes) = tagOutcome kayo_infer_callOut.ret_inst_base (__kayo_fn_inst_base_fuel __k whole base env ls cur_tapes) := by
  cases __k with
  | zero => rfl
  | succ k => rw [inst_base_raw_succ, inst_base_succ]

theorem inst_base_return_tag (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) (__out : kayo_infer_callOut)
    (__h : runFuel kayo_infer_call_step __k (.call_inst_base whole base env ls cur_tapes) = .ok __out) :
    ∃ __v : KType, __out = .ret_inst_base __v ∧ __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes = .ok __v := by
  rw [inst_base_dispatch] at __h
  cases __r : __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem inst_base_request_eval {ε : Type} (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.eval (__kayo_req_inst_base (ε := ε) whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k) =
      match __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_inst_base KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, inst_base_dispatch]
  cases __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes <;> rfl

theorem inst_base_request_run (__k : Nat) (whole : KType) (base : KExpr) (env : CheckEnv) (ls : (KayoMap String KType)) (cur_tapes : (KayoMap String (Bool × KType))) :
    KayoProg.run (__kayo_req_inst_base (ε := Empty) whole base env ls cur_tapes) (runFuel kayo_infer_call_step __k) = __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes := by
  unfold KayoProg.run
  rw [inst_base_request_eval]
  cases __kayo_fn_inst_base_fuel __k whole base env ls cur_tapes <;> rfl


end KayoSpec
