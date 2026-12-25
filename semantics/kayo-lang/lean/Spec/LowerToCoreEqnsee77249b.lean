module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.IrSpec
open KayoSpec.RegexSpec

theorem render_arm_zero (arm : Arm) :
    __kayo_fn_render_arm_fuel 0 arm = .timeout := rfl

theorem render_arm_raw_succ (__k : Nat) (arm : Arm) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_arm arm) =
      tagOutcome kayo_render_armOut.ret_render_arm (KayoProg.run (__kayo_body_render_arm arm) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_arm arm) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_arm

theorem render_arm_succ (__k : Nat) (arm : Arm) :
    __kayo_fn_render_arm_fuel (__k + 1) arm = KayoProg.run (__kayo_body_render_arm arm) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_arm_fuel
  rw [render_arm_raw_succ]
  cases KayoProg.run (__kayo_body_render_arm arm) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_arm_dispatch (__k : Nat) (arm : Arm) :
    runFuel kayo_render_arm_step __k (.call_render_arm arm) = tagOutcome kayo_render_armOut.ret_render_arm (__kayo_fn_render_arm_fuel __k arm) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_arm_raw_succ, render_arm_succ]

theorem render_arm_return_tag (__k : Nat) (arm : Arm) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_arm arm) = .ok __out) :
    ∃ __v : String, __out = .ret_render_arm __v ∧ __kayo_fn_render_arm_fuel __k arm = .ok __v := by
  rw [render_arm_dispatch] at __h
  cases __r : __kayo_fn_render_arm_fuel __k arm <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_arm_request_eval {ε : Type} (__k : Nat) (arm : Arm) :
    KayoProg.eval (__kayo_req_render_arm (ε := ε) arm) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_arm_fuel __k arm with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_arm KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_arm_dispatch]
  cases __kayo_fn_render_arm_fuel __k arm <;> rfl

theorem render_arm_request_run (__k : Nat) (arm : Arm) :
    KayoProg.run (__kayo_req_render_arm (ε := Empty) arm) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_arm_fuel __k arm := by
  unfold KayoProg.run
  rw [render_arm_request_eval]
  cases __kayo_fn_render_arm_fuel __k arm <;> rfl


theorem render_expr_zero (e : CoreExpr) :
    __kayo_fn_render_expr_fuel 0 e = .timeout := rfl

theorem render_expr_raw_succ (__k : Nat) (e : CoreExpr) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_expr e) =
      tagOutcome kayo_render_armOut.ret_render_expr (KayoProg.run (__kayo_body_render_expr e) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_expr e) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_expr

theorem render_expr_succ (__k : Nat) (e : CoreExpr) :
    __kayo_fn_render_expr_fuel (__k + 1) e = KayoProg.run (__kayo_body_render_expr e) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_expr_fuel
  rw [render_expr_raw_succ]
  cases KayoProg.run (__kayo_body_render_expr e) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_expr_dispatch (__k : Nat) (e : CoreExpr) :
    runFuel kayo_render_arm_step __k (.call_render_expr e) = tagOutcome kayo_render_armOut.ret_render_expr (__kayo_fn_render_expr_fuel __k e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_expr_raw_succ, render_expr_succ]

theorem render_expr_return_tag (__k : Nat) (e : CoreExpr) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_expr e) = .ok __out) :
    ∃ __v : String, __out = .ret_render_expr __v ∧ __kayo_fn_render_expr_fuel __k e = .ok __v := by
  rw [render_expr_dispatch] at __h
  cases __r : __kayo_fn_render_expr_fuel __k e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_expr_request_eval {ε : Type} (__k : Nat) (e : CoreExpr) :
    KayoProg.eval (__kayo_req_render_expr (ε := ε) e) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_expr_fuel __k e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_expr_dispatch]
  cases __kayo_fn_render_expr_fuel __k e <;> rfl

theorem render_expr_request_run (__k : Nat) (e : CoreExpr) :
    KayoProg.run (__kayo_req_render_expr (ε := Empty) e) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_expr_fuel __k e := by
  unfold KayoProg.run
  rw [render_expr_request_eval]
  cases __kayo_fn_render_expr_fuel __k e <;> rfl


theorem render_exprs_zero (xs : (List CoreExpr)) :
    __kayo_fn_render_exprs_fuel 0 xs = .timeout := rfl

theorem render_exprs_raw_succ (__k : Nat) (xs : (List CoreExpr)) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_exprs xs) =
      tagOutcome kayo_render_armOut.ret_render_exprs (KayoProg.run (__kayo_body_render_exprs xs) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_exprs xs) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_exprs

theorem render_exprs_succ (__k : Nat) (xs : (List CoreExpr)) :
    __kayo_fn_render_exprs_fuel (__k + 1) xs = KayoProg.run (__kayo_body_render_exprs xs) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_exprs_fuel
  rw [render_exprs_raw_succ]
  cases KayoProg.run (__kayo_body_render_exprs xs) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_exprs_dispatch (__k : Nat) (xs : (List CoreExpr)) :
    runFuel kayo_render_arm_step __k (.call_render_exprs xs) = tagOutcome kayo_render_armOut.ret_render_exprs (__kayo_fn_render_exprs_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_exprs_raw_succ, render_exprs_succ]

theorem render_exprs_return_tag (__k : Nat) (xs : (List CoreExpr)) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_exprs xs) = .ok __out) :
    ∃ __v : String, __out = .ret_render_exprs __v ∧ __kayo_fn_render_exprs_fuel __k xs = .ok __v := by
  rw [render_exprs_dispatch] at __h
  cases __r : __kayo_fn_render_exprs_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_exprs_request_eval {ε : Type} (__k : Nat) (xs : (List CoreExpr)) :
    KayoProg.eval (__kayo_req_render_exprs (ε := ε) xs) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_exprs_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_exprs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_exprs_dispatch]
  cases __kayo_fn_render_exprs_fuel __k xs <;> rfl

theorem render_exprs_request_run (__k : Nat) (xs : (List CoreExpr)) :
    KayoProg.run (__kayo_req_render_exprs (ε := Empty) xs) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_exprs_fuel __k xs := by
  unfold KayoProg.run
  rw [render_exprs_request_eval]
  cases __kayo_fn_render_exprs_fuel __k xs <;> rfl


theorem render_field_expr_zero (f : FieldExpr) :
    __kayo_fn_render_field_expr_fuel 0 f = .timeout := rfl

theorem render_field_expr_raw_succ (__k : Nat) (f : FieldExpr) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_field_expr f) =
      tagOutcome kayo_render_armOut.ret_render_field_expr (KayoProg.run (__kayo_body_render_field_expr f) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_field_expr f) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_field_expr

theorem render_field_expr_succ (__k : Nat) (f : FieldExpr) :
    __kayo_fn_render_field_expr_fuel (__k + 1) f = KayoProg.run (__kayo_body_render_field_expr f) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_field_expr_fuel
  rw [render_field_expr_raw_succ]
  cases KayoProg.run (__kayo_body_render_field_expr f) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_field_expr_dispatch (__k : Nat) (f : FieldExpr) :
    runFuel kayo_render_arm_step __k (.call_render_field_expr f) = tagOutcome kayo_render_armOut.ret_render_field_expr (__kayo_fn_render_field_expr_fuel __k f) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_field_expr_raw_succ, render_field_expr_succ]

theorem render_field_expr_return_tag (__k : Nat) (f : FieldExpr) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_field_expr f) = .ok __out) :
    ∃ __v : String, __out = .ret_render_field_expr __v ∧ __kayo_fn_render_field_expr_fuel __k f = .ok __v := by
  rw [render_field_expr_dispatch] at __h
  cases __r : __kayo_fn_render_field_expr_fuel __k f <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_field_expr_request_eval {ε : Type} (__k : Nat) (f : FieldExpr) :
    KayoProg.eval (__kayo_req_render_field_expr (ε := ε) f) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_field_expr_fuel __k f with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_field_expr KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_field_expr_dispatch]
  cases __kayo_fn_render_field_expr_fuel __k f <;> rfl

theorem render_field_expr_request_run (__k : Nat) (f : FieldExpr) :
    KayoProg.run (__kayo_req_render_field_expr (ε := Empty) f) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_field_expr_fuel __k f := by
  unfold KayoProg.run
  rw [render_field_expr_request_eval]
  cases __kayo_fn_render_field_expr_fuel __k f <;> rfl


theorem render_maybe_zero (x : MaybeExpr) :
    __kayo_fn_render_maybe_fuel 0 x = .timeout := rfl

theorem render_maybe_raw_succ (__k : Nat) (x : MaybeExpr) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_maybe x) =
      tagOutcome kayo_render_armOut.ret_render_maybe (KayoProg.run (__kayo_body_render_maybe x) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_maybe x) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_maybe

theorem render_maybe_succ (__k : Nat) (x : MaybeExpr) :
    __kayo_fn_render_maybe_fuel (__k + 1) x = KayoProg.run (__kayo_body_render_maybe x) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_maybe_fuel
  rw [render_maybe_raw_succ]
  cases KayoProg.run (__kayo_body_render_maybe x) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_maybe_dispatch (__k : Nat) (x : MaybeExpr) :
    runFuel kayo_render_arm_step __k (.call_render_maybe x) = tagOutcome kayo_render_armOut.ret_render_maybe (__kayo_fn_render_maybe_fuel __k x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_maybe_raw_succ, render_maybe_succ]

theorem render_maybe_return_tag (__k : Nat) (x : MaybeExpr) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_maybe x) = .ok __out) :
    ∃ __v : String, __out = .ret_render_maybe __v ∧ __kayo_fn_render_maybe_fuel __k x = .ok __v := by
  rw [render_maybe_dispatch] at __h
  cases __r : __kayo_fn_render_maybe_fuel __k x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_maybe_request_eval {ε : Type} (__k : Nat) (x : MaybeExpr) :
    KayoProg.eval (__kayo_req_render_maybe (ε := ε) x) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_maybe_fuel __k x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_maybe KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_maybe_dispatch]
  cases __kayo_fn_render_maybe_fuel __k x <;> rfl

theorem render_maybe_request_run (__k : Nat) (x : MaybeExpr) :
    KayoProg.run (__kayo_req_render_maybe (ε := Empty) x) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_maybe_fuel __k x := by
  unfold KayoProg.run
  rw [render_maybe_request_eval]
  cases __kayo_fn_render_maybe_fuel __k x <;> rfl


theorem render_node_zero (node : Node) :
    __kayo_fn_render_node_fuel 0 node = .timeout := rfl

theorem render_node_raw_succ (__k : Nat) (node : Node) :
    runFuel kayo_render_arm_step (__k + 1) (.call_render_node node) =
      tagOutcome kayo_render_armOut.ret_render_node (KayoProg.run (__kayo_body_render_node node) (runFuel kayo_render_arm_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_render_node node) (runFuel kayo_render_arm_step __k) kayo_render_armOut.ret_render_node

theorem render_node_succ (__k : Nat) (node : Node) :
    __kayo_fn_render_node_fuel (__k + 1) node = KayoProg.run (__kayo_body_render_node node) (runFuel kayo_render_arm_step __k) := by
  unfold __kayo_fn_render_node_fuel
  rw [render_node_raw_succ]
  cases KayoProg.run (__kayo_body_render_node node) (runFuel kayo_render_arm_step __k) <;> rfl

theorem render_node_dispatch (__k : Nat) (node : Node) :
    runFuel kayo_render_arm_step __k (.call_render_node node) = tagOutcome kayo_render_armOut.ret_render_node (__kayo_fn_render_node_fuel __k node) := by
  cases __k with
  | zero => rfl
  | succ k => rw [render_node_raw_succ, render_node_succ]

theorem render_node_return_tag (__k : Nat) (node : Node) (__out : kayo_render_armOut)
    (__h : runFuel kayo_render_arm_step __k (.call_render_node node) = .ok __out) :
    ∃ __v : String, __out = .ret_render_node __v ∧ __kayo_fn_render_node_fuel __k node = .ok __v := by
  rw [render_node_dispatch] at __h
  cases __r : __kayo_fn_render_node_fuel __k node <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem render_node_request_eval {ε : Type} (__k : Nat) (node : Node) :
    KayoProg.eval (__kayo_req_render_node (ε := ε) node) (runFuel kayo_render_arm_step __k) =
      match __kayo_fn_render_node_fuel __k node with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_render_node KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, render_node_dispatch]
  cases __kayo_fn_render_node_fuel __k node <;> rfl

theorem render_node_request_run (__k : Nat) (node : Node) :
    KayoProg.run (__kayo_req_render_node (ε := Empty) node) (runFuel kayo_render_arm_step __k) = __kayo_fn_render_node_fuel __k node := by
  unfold KayoProg.run
  rw [render_node_request_eval]
  cases __kayo_fn_render_node_fuel __k node <;> rfl


end KayoSpec
