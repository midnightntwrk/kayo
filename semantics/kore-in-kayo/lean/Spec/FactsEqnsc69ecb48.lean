module
public import Spec.Facts

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fc_parts_zero (p : KorePattern) :
    __kayo_fn_fc_parts_fuel 0 p = .timeout := rfl

theorem fc_parts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_parts_step (__k + 1) (.call_fc_parts p) =
      tagOutcome kayo_fc_partsOut.ret_fc_parts (KayoProg.run (__kayo_body_fc_parts p) (runFuel kayo_fc_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_parts p) (runFuel kayo_fc_parts_step __k) kayo_fc_partsOut.ret_fc_parts

theorem fc_parts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_fc_parts_fuel (__k + 1) p = KayoProg.run (__kayo_body_fc_parts p) (runFuel kayo_fc_parts_step __k) := by
  unfold __kayo_fn_fc_parts_fuel
  rw [fc_parts_raw_succ]
  cases KayoProg.run (__kayo_body_fc_parts p) (runFuel kayo_fc_parts_step __k) <;> rfl

theorem fc_parts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_fc_parts_step __k (.call_fc_parts p) = tagOutcome kayo_fc_partsOut.ret_fc_parts (__kayo_fn_fc_parts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_parts_raw_succ, fc_parts_succ]

theorem fc_parts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_fc_partsOut)
    (__h : runFuel kayo_fc_parts_step __k (.call_fc_parts p) = .ok __out) :
    ∃ __v : (Option (KorePattern × (List (KorePattern × KorePattern)))), __out = .ret_fc_parts __v ∧ __kayo_fn_fc_parts_fuel __k p = .ok __v := by
  rw [fc_parts_dispatch] at __h
  cases __r : __kayo_fn_fc_parts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_parts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_fc_parts (ε := ε) p) (runFuel kayo_fc_parts_step __k) =
      match __kayo_fn_fc_parts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_parts_dispatch]
  cases __kayo_fn_fc_parts_fuel __k p <;> rfl

theorem fc_parts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_fc_parts (ε := Empty) p) (runFuel kayo_fc_parts_step __k) = __kayo_fn_fc_parts_fuel __k p := by
  unfold KayoProg.run
  rw [fc_parts_request_eval]
  cases __kayo_fn_fc_parts_fuel __k p <;> rfl


theorem fc_node_zero (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    __kayo_fn_fc_node_fuel 0 th p m = .timeout := rfl

theorem fc_node_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    runFuel kayo_fc_node_step (__k + 1) (.call_fc_node th p m) =
      tagOutcome kayo_fc_nodeOut.ret_fc_node (KayoProg.run (__kayo_body_fc_node th p m) (runFuel kayo_fc_node_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fc_node th p m) (runFuel kayo_fc_node_step __k) kayo_fc_nodeOut.ret_fc_node

theorem fc_node_succ (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    __kayo_fn_fc_node_fuel (__k + 1) th p m = KayoProg.run (__kayo_body_fc_node th p m) (runFuel kayo_fc_node_step __k) := by
  unfold __kayo_fn_fc_node_fuel
  rw [fc_node_raw_succ]
  cases KayoProg.run (__kayo_body_fc_node th p m) (runFuel kayo_fc_node_step __k) <;> rfl

theorem fc_node_dispatch (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    runFuel kayo_fc_node_step __k (.call_fc_node th p m) = tagOutcome kayo_fc_nodeOut.ret_fc_node (__kayo_fn_fc_node_fuel __k th p m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fc_node_raw_succ, fc_node_succ]

theorem fc_node_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) (__out : kayo_fc_nodeOut)
    (__h : runFuel kayo_fc_node_step __k (.call_fc_node th p m) = .ok __out) :
    ∃ __v : (KayoMap String Node), __out = .ret_fc_node __v ∧ __kayo_fn_fc_node_fuel __k th p m = .ok __v := by
  rw [fc_node_dispatch] at __h
  cases __r : __kayo_fn_fc_node_fuel __k th p m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fc_node_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    KayoProg.eval (__kayo_req_fc_node (ε := ε) th p m) (runFuel kayo_fc_node_step __k) =
      match __kayo_fn_fc_node_fuel __k th p m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fc_node KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fc_node_dispatch]
  cases __kayo_fn_fc_node_fuel __k th p m <;> rfl

theorem fc_node_request_run (__k : Nat) (th : Theory) (p : KorePattern) (m : (KayoMap String Node)) :
    KayoProg.run (__kayo_req_fc_node (ε := Empty) th p m) (runFuel kayo_fc_node_step __k) = __kayo_fn_fc_node_fuel __k th p m := by
  unfold KayoProg.run
  rw [fc_node_request_eval]
  cases __kayo_fn_fc_node_fuel __k th p m <;> rfl


end KayoSpec
