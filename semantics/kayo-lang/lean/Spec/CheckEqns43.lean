module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_stmts_pipes_zero (stmts : (List KStmt)) :
    __kayo_fn_desugar_stmts_pipes_fuel 0 stmts = .timeout := rfl

theorem desugar_stmts_pipes_raw_succ (__k : Nat) (stmts : (List KStmt)) :
    runFuel kayo_desugar_stmts_pipes_step (__k + 1) (.call_desugar_stmts_pipes stmts) =
      tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes

theorem desugar_stmts_pipes_succ (__k : Nat) (stmts : (List KStmt)) :
    __kayo_fn_desugar_stmts_pipes_fuel (__k + 1) stmts = KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) := by
  unfold __kayo_fn_desugar_stmts_pipes_fuel
  rw [desugar_stmts_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_stmts_pipes stmts) (runFuel kayo_desugar_stmts_pipes_step __k) <;> rfl

theorem desugar_stmts_pipes_dispatch (__k : Nat) (stmts : (List KStmt)) :
    runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts) = tagOutcome kayo_desugar_stmts_pipesOut.ret_desugar_stmts_pipes (__kayo_fn_desugar_stmts_pipes_fuel __k stmts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_stmts_pipes_raw_succ, desugar_stmts_pipes_succ]

theorem desugar_stmts_pipes_return_tag (__k : Nat) (stmts : (List KStmt)) (__out : kayo_desugar_stmts_pipesOut)
    (__h : runFuel kayo_desugar_stmts_pipes_step __k (.call_desugar_stmts_pipes stmts) = .ok __out) :
    ∃ __v : (Except String (List KStmt)), __out = .ret_desugar_stmts_pipes __v ∧ __kayo_fn_desugar_stmts_pipes_fuel __k stmts = .ok __v := by
  rw [desugar_stmts_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_stmts_pipes_request_eval {ε : Type} (__k : Nat) (stmts : (List KStmt)) :
    KayoProg.eval (__kayo_req_desugar_stmts_pipes (ε := ε) stmts) (runFuel kayo_desugar_stmts_pipes_step __k) =
      match __kayo_fn_desugar_stmts_pipes_fuel __k stmts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_stmts_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_stmts_pipes_dispatch]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rfl

theorem desugar_stmts_pipes_request_run (__k : Nat) (stmts : (List KStmt)) :
    KayoProg.run (__kayo_req_desugar_stmts_pipes (ε := Empty) stmts) (runFuel kayo_desugar_stmts_pipes_step __k) = __kayo_fn_desugar_stmts_pipes_fuel __k stmts := by
  unfold KayoProg.run
  rw [desugar_stmts_pipes_request_eval]
  cases __kayo_fn_desugar_stmts_pipes_fuel __k stmts <;> rfl


theorem substitute_types_zero (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel 0 ts subst = .timeout := rfl

theorem substitute_types_raw_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_types ts subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_types (KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_types

theorem substitute_types_succ (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_types_fuel (__k + 1) ts subst = KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_types_fuel
  rw [substitute_types_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_types ts subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_types_dispatch (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_types (__kayo_fn_substitute_types_fuel __k ts subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_types_raw_succ, substitute_types_succ]

theorem substitute_types_return_tag (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_types ts subst) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_substitute_types __v ∧ __kayo_fn_substitute_types_fuel __k ts subst = .ok __v := by
  rw [substitute_types_dispatch] at __h
  cases __r : __kayo_fn_substitute_types_fuel __k ts subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_types_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_types (ε := ε) ts subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_types_fuel __k ts subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_types_dispatch]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl

theorem substitute_types_request_run (__k : Nat) (ts : KTypeList) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_types (ε := Empty) ts subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_types_fuel __k ts subst := by
  unfold KayoProg.run
  rw [substitute_types_request_eval]
  cases __kayo_fn_substitute_types_fuel __k ts subst <;> rfl


theorem substitute_type_zero (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel 0 t subst = .timeout := rfl

theorem substitute_type_raw_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step (__k + 1) (.call_substitute_type t subst) =
      tagOutcome kayo_substitute_typesOut.ret_substitute_type (KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) kayo_substitute_typesOut.ret_substitute_type

theorem substitute_type_succ (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    __kayo_fn_substitute_type_fuel (__k + 1) t subst = KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) := by
  unfold __kayo_fn_substitute_type_fuel
  rw [substitute_type_raw_succ]
  cases KayoProg.run (__kayo_body_substitute_type t subst) (runFuel kayo_substitute_types_step __k) <;> rfl

theorem substitute_type_dispatch (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = tagOutcome kayo_substitute_typesOut.ret_substitute_type (__kayo_fn_substitute_type_fuel __k t subst) := by
  cases __k with
  | zero => rfl
  | succ k => rw [substitute_type_raw_succ, substitute_type_succ]

theorem substitute_type_return_tag (__k : Nat) (t : KType) (subst : (KayoMap String KType)) (__out : kayo_substitute_typesOut)
    (__h : runFuel kayo_substitute_types_step __k (.call_substitute_type t subst) = .ok __out) :
    ∃ __v : KType, __out = .ret_substitute_type __v ∧ __kayo_fn_substitute_type_fuel __k t subst = .ok __v := by
  rw [substitute_type_dispatch] at __h
  cases __r : __kayo_fn_substitute_type_fuel __k t subst <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem substitute_type_request_eval {ε : Type} (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_substitute_type (ε := ε) t subst) (runFuel kayo_substitute_types_step __k) =
      match __kayo_fn_substitute_type_fuel __k t subst with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_substitute_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, substitute_type_dispatch]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl

theorem substitute_type_request_run (__k : Nat) (t : KType) (subst : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_substitute_type (ε := Empty) t subst) (runFuel kayo_substitute_types_step __k) = __kayo_fn_substitute_type_fuel __k t subst := by
  unfold KayoProg.run
  rw [substitute_type_request_eval]
  cases __kayo_fn_substitute_type_fuel __k t subst <;> rfl


end KayoSpec
