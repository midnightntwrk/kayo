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

theorem resolve_args_zero (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    __kayo_fn_resolve_args_fuel 0 ts ps cs = .timeout := rfl

theorem resolve_args_raw_succ (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    runFuel kayo_resolve_args_step (__k + 1) (.call_resolve_args ts ps cs) =
      tagOutcome kayo_resolve_argsOut.ret_resolve_args (KayoProg.run (__kayo_body_resolve_args ts ps cs) (runFuel kayo_resolve_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_args ts ps cs) (runFuel kayo_resolve_args_step __k) kayo_resolve_argsOut.ret_resolve_args

theorem resolve_args_succ (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    __kayo_fn_resolve_args_fuel (__k + 1) ts ps cs = KayoProg.run (__kayo_body_resolve_args ts ps cs) (runFuel kayo_resolve_args_step __k) := by
  unfold __kayo_fn_resolve_args_fuel
  rw [resolve_args_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_args ts ps cs) (runFuel kayo_resolve_args_step __k) <;> rfl

theorem resolve_args_dispatch (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    runFuel kayo_resolve_args_step __k (.call_resolve_args ts ps cs) = tagOutcome kayo_resolve_argsOut.ret_resolve_args (__kayo_fn_resolve_args_fuel __k ts ps cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_args_raw_succ, resolve_args_succ]

theorem resolve_args_return_tag (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) (__out : kayo_resolve_argsOut)
    (__h : runFuel kayo_resolve_args_step __k (.call_resolve_args ts ps cs) = .ok __out) :
    ∃ __v : (Except String (List KType)), __out = .ret_resolve_args __v ∧ __kayo_fn_resolve_args_fuel __k ts ps cs = .ok __v := by
  rw [resolve_args_dispatch] at __h
  cases __r : __kayo_fn_resolve_args_fuel __k ts ps cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_args_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_args (ε := ε) ts ps cs) (runFuel kayo_resolve_args_step __k) =
      match __kayo_fn_resolve_args_fuel __k ts ps cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_args_dispatch]
  cases __kayo_fn_resolve_args_fuel __k ts ps cs <;> rfl

theorem resolve_args_request_run (__k : Nat) (ts : (List KType)) (ps : (List KGenericParam)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_args (ε := Empty) ts ps cs) (runFuel kayo_resolve_args_step __k) = __kayo_fn_resolve_args_fuel __k ts ps cs := by
  unfold KayoProg.run
  rw [resolve_args_request_eval]
  cases __kayo_fn_resolve_args_fuel __k ts ps cs <;> rfl


theorem resolve_nat_zero (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_nat_fuel 0 t cs = .timeout := rfl

theorem resolve_nat_raw_succ (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_args_step (__k + 1) (.call_resolve_nat t cs) =
      tagOutcome kayo_resolve_argsOut.ret_resolve_nat (KayoProg.run (__kayo_body_resolve_nat t cs) (runFuel kayo_resolve_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_nat t cs) (runFuel kayo_resolve_args_step __k) kayo_resolve_argsOut.ret_resolve_nat

theorem resolve_nat_succ (__k : Nat) (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_nat_fuel (__k + 1) t cs = KayoProg.run (__kayo_body_resolve_nat t cs) (runFuel kayo_resolve_args_step __k) := by
  unfold __kayo_fn_resolve_nat_fuel
  rw [resolve_nat_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_nat t cs) (runFuel kayo_resolve_args_step __k) <;> rfl

theorem resolve_nat_dispatch (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_args_step __k (.call_resolve_nat t cs) = tagOutcome kayo_resolve_argsOut.ret_resolve_nat (__kayo_fn_resolve_nat_fuel __k t cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_nat_raw_succ, resolve_nat_succ]

theorem resolve_nat_return_tag (__k : Nat) (t : KType) (cs : NatScope) (__out : kayo_resolve_argsOut)
    (__h : runFuel kayo_resolve_args_step __k (.call_resolve_nat t cs) = .ok __out) :
    ∃ __v : (Except String KType), __out = .ret_resolve_nat __v ∧ __kayo_fn_resolve_nat_fuel __k t cs = .ok __v := by
  rw [resolve_nat_dispatch] at __h
  cases __r : __kayo_fn_resolve_nat_fuel __k t cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_nat_request_eval {ε : Type} (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_nat (ε := ε) t cs) (runFuel kayo_resolve_args_step __k) =
      match __kayo_fn_resolve_nat_fuel __k t cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_nat KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_nat_dispatch]
  cases __kayo_fn_resolve_nat_fuel __k t cs <;> rfl

theorem resolve_nat_request_run (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_nat (ε := Empty) t cs) (runFuel kayo_resolve_args_step __k) = __kayo_fn_resolve_nat_fuel __k t cs := by
  unfold KayoProg.run
  rw [resolve_nat_request_eval]
  cases __kayo_fn_resolve_nat_fuel __k t cs <;> rfl


theorem resolve_state_set_zero (m : KType) (ss : (List String)) (cs : NatScope) :
    __kayo_fn_resolve_state_set_fuel 0 m ss cs = .timeout := rfl

theorem resolve_state_set_raw_succ (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) :
    runFuel kayo_resolve_args_step (__k + 1) (.call_resolve_state_set m ss cs) =
      tagOutcome kayo_resolve_argsOut.ret_resolve_state_set (KayoProg.run (__kayo_body_resolve_state_set m ss cs) (runFuel kayo_resolve_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_state_set m ss cs) (runFuel kayo_resolve_args_step __k) kayo_resolve_argsOut.ret_resolve_state_set

theorem resolve_state_set_succ (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) :
    __kayo_fn_resolve_state_set_fuel (__k + 1) m ss cs = KayoProg.run (__kayo_body_resolve_state_set m ss cs) (runFuel kayo_resolve_args_step __k) := by
  unfold __kayo_fn_resolve_state_set_fuel
  rw [resolve_state_set_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_state_set m ss cs) (runFuel kayo_resolve_args_step __k) <;> rfl

theorem resolve_state_set_dispatch (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) :
    runFuel kayo_resolve_args_step __k (.call_resolve_state_set m ss cs) = tagOutcome kayo_resolve_argsOut.ret_resolve_state_set (__kayo_fn_resolve_state_set_fuel __k m ss cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_state_set_raw_succ, resolve_state_set_succ]

theorem resolve_state_set_return_tag (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) (__out : kayo_resolve_argsOut)
    (__h : runFuel kayo_resolve_args_step __k (.call_resolve_state_set m ss cs) = .ok __out) :
    ∃ __v : (Except String KType), __out = .ret_resolve_state_set __v ∧ __kayo_fn_resolve_state_set_fuel __k m ss cs = .ok __v := by
  rw [resolve_state_set_dispatch] at __h
  cases __r : __kayo_fn_resolve_state_set_fuel __k m ss cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_state_set_request_eval {ε : Type} (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_state_set (ε := ε) m ss cs) (runFuel kayo_resolve_args_step __k) =
      match __kayo_fn_resolve_state_set_fuel __k m ss cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_state_set KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_state_set_dispatch]
  cases __kayo_fn_resolve_state_set_fuel __k m ss cs <;> rfl

theorem resolve_state_set_request_run (__k : Nat) (m : KType) (ss : (List String)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_state_set (ε := Empty) m ss cs) (runFuel kayo_resolve_args_step __k) = __kayo_fn_resolve_state_set_fuel __k m ss cs := by
  unfold KayoProg.run
  rw [resolve_state_set_request_eval]
  cases __kayo_fn_resolve_state_set_fuel __k m ss cs <;> rfl


theorem resolve_type_zero (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_type_fuel 0 t cs = .timeout := rfl

theorem resolve_type_raw_succ (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_args_step (__k + 1) (.call_resolve_type t cs) =
      tagOutcome kayo_resolve_argsOut.ret_resolve_type (KayoProg.run (__kayo_body_resolve_type t cs) (runFuel kayo_resolve_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_type t cs) (runFuel kayo_resolve_args_step __k) kayo_resolve_argsOut.ret_resolve_type

theorem resolve_type_succ (__k : Nat) (t : KType) (cs : NatScope) :
    __kayo_fn_resolve_type_fuel (__k + 1) t cs = KayoProg.run (__kayo_body_resolve_type t cs) (runFuel kayo_resolve_args_step __k) := by
  unfold __kayo_fn_resolve_type_fuel
  rw [resolve_type_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_type t cs) (runFuel kayo_resolve_args_step __k) <;> rfl

theorem resolve_type_dispatch (__k : Nat) (t : KType) (cs : NatScope) :
    runFuel kayo_resolve_args_step __k (.call_resolve_type t cs) = tagOutcome kayo_resolve_argsOut.ret_resolve_type (__kayo_fn_resolve_type_fuel __k t cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_type_raw_succ, resolve_type_succ]

theorem resolve_type_return_tag (__k : Nat) (t : KType) (cs : NatScope) (__out : kayo_resolve_argsOut)
    (__h : runFuel kayo_resolve_args_step __k (.call_resolve_type t cs) = .ok __out) :
    ∃ __v : (Except String KType), __out = .ret_resolve_type __v ∧ __kayo_fn_resolve_type_fuel __k t cs = .ok __v := by
  rw [resolve_type_dispatch] at __h
  cases __r : __kayo_fn_resolve_type_fuel __k t cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_type_request_eval {ε : Type} (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_type (ε := ε) t cs) (runFuel kayo_resolve_args_step __k) =
      match __kayo_fn_resolve_type_fuel __k t cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_type_dispatch]
  cases __kayo_fn_resolve_type_fuel __k t cs <;> rfl

theorem resolve_type_request_run (__k : Nat) (t : KType) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_type (ε := Empty) t cs) (runFuel kayo_resolve_args_step __k) = __kayo_fn_resolve_type_fuel __k t cs := by
  unfold KayoProg.run
  rw [resolve_type_request_eval]
  cases __kayo_fn_resolve_type_fuel __k t cs <;> rfl


theorem resolve_type_args_zero (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    __kayo_fn_resolve_type_args_fuel 0 ts ps cs = .timeout := rfl

theorem resolve_type_args_raw_succ (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    runFuel kayo_resolve_args_step (__k + 1) (.call_resolve_type_args ts ps cs) =
      tagOutcome kayo_resolve_argsOut.ret_resolve_type_args (KayoProg.run (__kayo_body_resolve_type_args ts ps cs) (runFuel kayo_resolve_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_resolve_type_args ts ps cs) (runFuel kayo_resolve_args_step __k) kayo_resolve_argsOut.ret_resolve_type_args

theorem resolve_type_args_succ (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    __kayo_fn_resolve_type_args_fuel (__k + 1) ts ps cs = KayoProg.run (__kayo_body_resolve_type_args ts ps cs) (runFuel kayo_resolve_args_step __k) := by
  unfold __kayo_fn_resolve_type_args_fuel
  rw [resolve_type_args_raw_succ]
  cases KayoProg.run (__kayo_body_resolve_type_args ts ps cs) (runFuel kayo_resolve_args_step __k) <;> rfl

theorem resolve_type_args_dispatch (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    runFuel kayo_resolve_args_step __k (.call_resolve_type_args ts ps cs) = tagOutcome kayo_resolve_argsOut.ret_resolve_type_args (__kayo_fn_resolve_type_args_fuel __k ts ps cs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [resolve_type_args_raw_succ, resolve_type_args_succ]

theorem resolve_type_args_return_tag (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) (__out : kayo_resolve_argsOut)
    (__h : runFuel kayo_resolve_args_step __k (.call_resolve_type_args ts ps cs) = .ok __out) :
    ∃ __v : (Except String KTypeList), __out = .ret_resolve_type_args __v ∧ __kayo_fn_resolve_type_args_fuel __k ts ps cs = .ok __v := by
  rw [resolve_type_args_dispatch] at __h
  cases __r : __kayo_fn_resolve_type_args_fuel __k ts ps cs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem resolve_type_args_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    KayoProg.eval (__kayo_req_resolve_type_args (ε := ε) ts ps cs) (runFuel kayo_resolve_args_step __k) =
      match __kayo_fn_resolve_type_args_fuel __k ts ps cs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_resolve_type_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, resolve_type_args_dispatch]
  cases __kayo_fn_resolve_type_args_fuel __k ts ps cs <;> rfl

theorem resolve_type_args_request_run (__k : Nat) (ts : KTypeList) (ps : (List KGenericParam)) (cs : NatScope) :
    KayoProg.run (__kayo_req_resolve_type_args (ε := Empty) ts ps cs) (runFuel kayo_resolve_args_step __k) = __kayo_fn_resolve_type_args_fuel __k ts ps cs := by
  unfold KayoProg.run
  rw [resolve_type_args_request_eval]
  cases __kayo_fn_resolve_type_args_fuel __k ts ps cs <;> rfl


end KayoSpec
