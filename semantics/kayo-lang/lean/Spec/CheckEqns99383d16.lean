module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem v2_bind_zero (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel 0 names args acc = .timeout := rfl

theorem v2_bind_raw_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step (__k + 1) (.call_v2_bind names args acc) =
      tagOutcome kayo_v2_bindOut.ret_v2_bind (KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) kayo_v2_bindOut.ret_v2_bind

theorem v2_bind_succ (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    __kayo_fn_v2_bind_fuel (__k + 1) names args acc = KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) := by
  unfold __kayo_fn_v2_bind_fuel
  rw [v2_bind_raw_succ]
  cases KayoProg.run (__kayo_body_v2_bind names args acc) (runFuel kayo_v2_bind_step __k) <;> rfl

theorem v2_bind_dispatch (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = tagOutcome kayo_v2_bindOut.ret_v2_bind (__kayo_fn_v2_bind_fuel __k names args acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_bind_raw_succ, v2_bind_succ]

theorem v2_bind_return_tag (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) (__out : kayo_v2_bindOut)
    (__h : runFuel kayo_v2_bind_step __k (.call_v2_bind names args acc) = .ok __out) :
    ∃ __v : (KayoMap String KType), __out = .ret_v2_bind __v ∧ __kayo_fn_v2_bind_fuel __k names args acc = .ok __v := by
  rw [v2_bind_dispatch] at __h
  cases __r : __kayo_fn_v2_bind_fuel __k names args acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_bind_request_eval {ε : Type} (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.eval (__kayo_req_v2_bind (ε := ε) names args acc) (runFuel kayo_v2_bind_step __k) =
      match __kayo_fn_v2_bind_fuel __k names args acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_bind KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_bind_dispatch]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl

theorem v2_bind_request_run (__k : Nat) (names : (List String)) (args : (List KType)) (acc : (KayoMap String KType)) :
    KayoProg.run (__kayo_req_v2_bind (ε := Empty) names args acc) (runFuel kayo_v2_bind_step __k) = __kayo_fn_v2_bind_fuel __k names args acc := by
  unfold KayoProg.run
  rw [v2_bind_request_eval]
  cases __kayo_fn_v2_bind_fuel __k names args acc <;> rfl


theorem outer_name_zero (x : String) (y : String) :
    __kayo_fn_outer_name_fuel 0 x y = .timeout := rfl

theorem outer_name_raw_succ (__k : Nat) (x : String) (y : String) :
    runFuel kayo_outer_name_step (__k + 1) (.call_outer_name x y) =
      tagOutcome kayo_outer_nameOut.ret_outer_name (KayoProg.run (__kayo_body_outer_name x y) (runFuel kayo_outer_name_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_outer_name x y) (runFuel kayo_outer_name_step __k) kayo_outer_nameOut.ret_outer_name

theorem outer_name_succ (__k : Nat) (x : String) (y : String) :
    __kayo_fn_outer_name_fuel (__k + 1) x y = KayoProg.run (__kayo_body_outer_name x y) (runFuel kayo_outer_name_step __k) := by
  unfold __kayo_fn_outer_name_fuel
  rw [outer_name_raw_succ]
  cases KayoProg.run (__kayo_body_outer_name x y) (runFuel kayo_outer_name_step __k) <;> rfl

theorem outer_name_dispatch (__k : Nat) (x : String) (y : String) :
    runFuel kayo_outer_name_step __k (.call_outer_name x y) = tagOutcome kayo_outer_nameOut.ret_outer_name (__kayo_fn_outer_name_fuel __k x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [outer_name_raw_succ, outer_name_succ]

theorem outer_name_return_tag (__k : Nat) (x : String) (y : String) (__out : kayo_outer_nameOut)
    (__h : runFuel kayo_outer_name_step __k (.call_outer_name x y) = .ok __out) :
    ∃ __v : Bool, __out = .ret_outer_name __v ∧ __kayo_fn_outer_name_fuel __k x y = .ok __v := by
  rw [outer_name_dispatch] at __h
  cases __r : __kayo_fn_outer_name_fuel __k x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem outer_name_request_eval {ε : Type} (__k : Nat) (x : String) (y : String) :
    KayoProg.eval (__kayo_req_outer_name (ε := ε) x y) (runFuel kayo_outer_name_step __k) =
      match __kayo_fn_outer_name_fuel __k x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_outer_name KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, outer_name_dispatch]
  cases __kayo_fn_outer_name_fuel __k x y <;> rfl

theorem outer_name_request_run (__k : Nat) (x : String) (y : String) :
    KayoProg.run (__kayo_req_outer_name (ε := Empty) x y) (runFuel kayo_outer_name_step __k) = __kayo_fn_outer_name_fuel __k x y := by
  unfold KayoProg.run
  rw [outer_name_request_eval]
  cases __kayo_fn_outer_name_fuel __k x y <;> rfl


theorem type_lists_compatible_zero (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel 0 xs ys env = .timeout := rfl

theorem type_lists_compatible_raw_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_type_lists_compatible xs ys env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_type_lists_compatible

theorem type_lists_compatible_succ (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    __kayo_fn_type_lists_compatible_fuel (__k + 1) xs ys env = KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_type_lists_compatible_fuel
  rw [type_lists_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_type_lists_compatible xs ys env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem type_lists_compatible_dispatch (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = tagOutcome kayo_type_lists_compatibleOut.ret_type_lists_compatible (__kayo_fn_type_lists_compatible_fuel __k xs ys env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_lists_compatible_raw_succ, type_lists_compatible_succ]

theorem type_lists_compatible_return_tag (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_type_lists_compatible xs ys env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_type_lists_compatible __v ∧ __kayo_fn_type_lists_compatible_fuel __k xs ys env = .ok __v := by
  rw [type_lists_compatible_dispatch] at __h
  cases __r : __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_lists_compatible_request_eval {ε : Type} (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_type_lists_compatible (ε := ε) xs ys env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_type_lists_compatible_fuel __k xs ys env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_lists_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_lists_compatible_dispatch]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl

theorem type_lists_compatible_request_run (__k : Nat) (xs : (List KType)) (ys : (List KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_type_lists_compatible (ε := Empty) xs ys env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_type_lists_compatible_fuel __k xs ys env := by
  unfold KayoProg.run
  rw [type_lists_compatible_request_eval]
  cases __kayo_fn_type_lists_compatible_fuel __k xs ys env <;> rfl


theorem types_compatible_zero (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel 0 expected actual env = .timeout := rfl

theorem types_compatible_raw_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step (__k + 1) (.call_types_compatible expected actual env) =
      tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) kayo_type_lists_compatibleOut.ret_types_compatible

theorem types_compatible_succ (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    __kayo_fn_types_compatible_fuel (__k + 1) expected actual env = KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) := by
  unfold __kayo_fn_types_compatible_fuel
  rw [types_compatible_raw_succ]
  cases KayoProg.run (__kayo_body_types_compatible expected actual env) (runFuel kayo_type_lists_compatible_step __k) <;> rfl

theorem types_compatible_dispatch (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = tagOutcome kayo_type_lists_compatibleOut.ret_types_compatible (__kayo_fn_types_compatible_fuel __k expected actual env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_compatible_raw_succ, types_compatible_succ]

theorem types_compatible_return_tag (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) (__out : kayo_type_lists_compatibleOut)
    (__h : runFuel kayo_type_lists_compatible_step __k (.call_types_compatible expected actual env) = .ok __out) :
    ∃ __v : Bool, __out = .ret_types_compatible __v ∧ __kayo_fn_types_compatible_fuel __k expected actual env = .ok __v := by
  rw [types_compatible_dispatch] at __h
  cases __r : __kayo_fn_types_compatible_fuel __k expected actual env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_compatible_request_eval {ε : Type} (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_types_compatible (ε := ε) expected actual env) (runFuel kayo_type_lists_compatible_step __k) =
      match __kayo_fn_types_compatible_fuel __k expected actual env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_compatible KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_compatible_dispatch]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl

theorem types_compatible_request_run (__k : Nat) (expected : KType) (actual : KType) (env : CheckEnv) :
    KayoProg.run (__kayo_req_types_compatible (ε := Empty) expected actual env) (runFuel kayo_type_lists_compatible_step __k) = __kayo_fn_types_compatible_fuel __k expected actual env := by
  unfold KayoProg.run
  rw [types_compatible_request_eval]
  cases __kayo_fn_types_compatible_fuel __k expected actual env <;> rfl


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


end KayoSpec
