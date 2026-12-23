module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem try_ok_top_items_zero (items : (List KTopItem)) :
    __kayo_fn_try_ok_top_items_fuel 0 items = .timeout := rfl

theorem try_ok_top_items_raw_succ (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_try_ok_top_items_step (__k + 1) (.call_try_ok_top_items items) =
      tagOutcome kayo_try_ok_top_itemsOut.ret_try_ok_top_items (KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) kayo_try_ok_top_itemsOut.ret_try_ok_top_items

theorem try_ok_top_items_succ (__k : Nat) (items : (List KTopItem)) :
    __kayo_fn_try_ok_top_items_fuel (__k + 1) items = KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) := by
  unfold __kayo_fn_try_ok_top_items_fuel
  rw [try_ok_top_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_top_items items) (runFuel kayo_try_ok_top_items_step __k) <;> rfl

theorem try_ok_top_items_dispatch (__k : Nat) (items : (List KTopItem)) :
    runFuel kayo_try_ok_top_items_step __k (.call_try_ok_top_items items) = tagOutcome kayo_try_ok_top_itemsOut.ret_try_ok_top_items (__kayo_fn_try_ok_top_items_fuel __k items) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_top_items_raw_succ, try_ok_top_items_succ]

theorem try_ok_top_items_return_tag (__k : Nat) (items : (List KTopItem)) (__out : kayo_try_ok_top_itemsOut)
    (__h : runFuel kayo_try_ok_top_items_step __k (.call_try_ok_top_items items) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_top_items __v ∧ __kayo_fn_try_ok_top_items_fuel __k items = .ok __v := by
  rw [try_ok_top_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_top_items_fuel __k items <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_top_items_request_eval {ε : Type} (__k : Nat) (items : (List KTopItem)) :
    KayoProg.eval (__kayo_req_try_ok_top_items (ε := ε) items) (runFuel kayo_try_ok_top_items_step __k) =
      match __kayo_fn_try_ok_top_items_fuel __k items with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_top_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_top_items_dispatch]
  cases __kayo_fn_try_ok_top_items_fuel __k items <;> rfl

theorem try_ok_top_items_request_run (__k : Nat) (items : (List KTopItem)) :
    KayoProg.run (__kayo_req_try_ok_top_items (ε := Empty) items) (runFuel kayo_try_ok_top_items_step __k) = __kayo_fn_try_ok_top_items_fuel __k items := by
  unfold KayoProg.run
  rw [try_ok_top_items_request_eval]
  cases __kayo_fn_try_ok_top_items_fuel __k items <;> rfl


theorem replace_any_with_conflict_zero (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel 0 t = .timeout := rfl

theorem replace_any_with_conflict_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step (__k + 1) (.call_replace_any_with_conflict t) =
      tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict

theorem replace_any_with_conflict_succ (__k : Nat) (t : KType) :
    __kayo_fn_replace_any_with_conflict_fuel (__k + 1) t = KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) := by
  unfold __kayo_fn_replace_any_with_conflict_fuel
  rw [replace_any_with_conflict_raw_succ]
  cases KayoProg.run (__kayo_body_replace_any_with_conflict t) (runFuel kayo_replace_any_with_conflict_step __k) <;> rfl

theorem replace_any_with_conflict_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = tagOutcome kayo_replace_any_with_conflictOut.ret_replace_any_with_conflict (__kayo_fn_replace_any_with_conflict_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [replace_any_with_conflict_raw_succ, replace_any_with_conflict_succ]

theorem replace_any_with_conflict_return_tag (__k : Nat) (t : KType) (__out : kayo_replace_any_with_conflictOut)
    (__h : runFuel kayo_replace_any_with_conflict_step __k (.call_replace_any_with_conflict t) = .ok __out) :
    ∃ __v : KType, __out = .ret_replace_any_with_conflict __v ∧ __kayo_fn_replace_any_with_conflict_fuel __k t = .ok __v := by
  rw [replace_any_with_conflict_dispatch] at __h
  cases __r : __kayo_fn_replace_any_with_conflict_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem replace_any_with_conflict_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_replace_any_with_conflict (ε := ε) t) (runFuel kayo_replace_any_with_conflict_step __k) =
      match __kayo_fn_replace_any_with_conflict_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_replace_any_with_conflict KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, replace_any_with_conflict_dispatch]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl

theorem replace_any_with_conflict_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_replace_any_with_conflict (ε := Empty) t) (runFuel kayo_replace_any_with_conflict_step __k) = __kayo_fn_replace_any_with_conflict_fuel __k t := by
  unfold KayoProg.run
  rw [replace_any_with_conflict_request_eval]
  cases __kayo_fn_replace_any_with_conflict_fuel __k t <;> rfl


end KayoSpec
