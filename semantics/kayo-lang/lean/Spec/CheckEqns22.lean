module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem try_ok_fn_zero (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    __kayo_fn_try_ok_fn_fuel 0 attrs req body = .timeout := rfl

theorem try_ok_fn_raw_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    runFuel kayo_try_ok_fn_step (__k + 1) (.call_try_ok_fn attrs req body) =
      tagOutcome kayo_try_ok_fnOut.ret_try_ok_fn (KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) kayo_try_ok_fnOut.ret_try_ok_fn

theorem try_ok_fn_succ (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    __kayo_fn_try_ok_fn_fuel (__k + 1) attrs req body = KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) := by
  unfold __kayo_fn_try_ok_fn_fuel
  rw [try_ok_fn_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_fn attrs req body) (runFuel kayo_try_ok_fn_step __k) <;> rfl

theorem try_ok_fn_dispatch (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    runFuel kayo_try_ok_fn_step __k (.call_try_ok_fn attrs req body) = tagOutcome kayo_try_ok_fnOut.ret_try_ok_fn (__kayo_fn_try_ok_fn_fuel __k attrs req body) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_fn_raw_succ, try_ok_fn_succ]

theorem try_ok_fn_return_tag (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) (__out : kayo_try_ok_fnOut)
    (__h : runFuel kayo_try_ok_fn_step __k (.call_try_ok_fn attrs req body) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_fn __v ∧ __kayo_fn_try_ok_fn_fuel __k attrs req body = .ok __v := by
  rw [try_ok_fn_dispatch] at __h
  cases __r : __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_fn_request_eval {ε : Type} (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    KayoProg.eval (__kayo_req_try_ok_fn (ε := ε) attrs req body) (runFuel kayo_try_ok_fn_step __k) =
      match __kayo_fn_try_ok_fn_fuel __k attrs req body with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_fn KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_fn_dispatch]
  cases __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rfl

theorem try_ok_fn_request_run (__k : Nat) (attrs : (List KAttr)) (req : (Option KExpr)) (body : KBlock) :
    KayoProg.run (__kayo_req_try_ok_fn (ε := Empty) attrs req body) (runFuel kayo_try_ok_fn_step __k) = __kayo_fn_try_ok_fn_fuel __k attrs req body := by
  unfold KayoProg.run
  rw [try_ok_fn_request_eval]
  cases __kayo_fn_try_ok_fn_fuel __k attrs req body <;> rfl


theorem try_ok_law_zero (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel 0 l = .timeout := rfl

theorem try_ok_law_raw_succ (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step (__k + 1) (.call_try_ok_law l) =
      tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) kayo_try_ok_lawOut.ret_try_ok_law

theorem try_ok_law_succ (__k : Nat) (l : KLawDecl) :
    __kayo_fn_try_ok_law_fuel (__k + 1) l = KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) := by
  unfold __kayo_fn_try_ok_law_fuel
  rw [try_ok_law_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_law l) (runFuel kayo_try_ok_law_step __k) <;> rfl

theorem try_ok_law_dispatch (__k : Nat) (l : KLawDecl) :
    runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = tagOutcome kayo_try_ok_lawOut.ret_try_ok_law (__kayo_fn_try_ok_law_fuel __k l) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_law_raw_succ, try_ok_law_succ]

theorem try_ok_law_return_tag (__k : Nat) (l : KLawDecl) (__out : kayo_try_ok_lawOut)
    (__h : runFuel kayo_try_ok_law_step __k (.call_try_ok_law l) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_law __v ∧ __kayo_fn_try_ok_law_fuel __k l = .ok __v := by
  rw [try_ok_law_dispatch] at __h
  cases __r : __kayo_fn_try_ok_law_fuel __k l <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_law_request_eval {ε : Type} (__k : Nat) (l : KLawDecl) :
    KayoProg.eval (__kayo_req_try_ok_law (ε := ε) l) (runFuel kayo_try_ok_law_step __k) =
      match __kayo_fn_try_ok_law_fuel __k l with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_law KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_law_dispatch]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl

theorem try_ok_law_request_run (__k : Nat) (l : KLawDecl) :
    KayoProg.run (__kayo_req_try_ok_law (ε := Empty) l) (runFuel kayo_try_ok_law_step __k) = __kayo_fn_try_ok_law_fuel __k l := by
  unfold KayoProg.run
  rw [try_ok_law_request_eval]
  cases __kayo_fn_try_ok_law_fuel __k l <;> rfl


theorem try_ok_hook_items_zero (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel 0 hs = .timeout := rfl

theorem try_ok_hook_items_raw_succ (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step (__k + 1) (.call_try_ok_hook_items hs) =
      tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items

theorem try_ok_hook_items_succ (__k : Nat) (hs : (List KHookItem)) :
    __kayo_fn_try_ok_hook_items_fuel (__k + 1) hs = KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) := by
  unfold __kayo_fn_try_ok_hook_items_fuel
  rw [try_ok_hook_items_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_hook_items hs) (runFuel kayo_try_ok_hook_items_step __k) <;> rfl

theorem try_ok_hook_items_dispatch (__k : Nat) (hs : (List KHookItem)) :
    runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = tagOutcome kayo_try_ok_hook_itemsOut.ret_try_ok_hook_items (__kayo_fn_try_ok_hook_items_fuel __k hs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_hook_items_raw_succ, try_ok_hook_items_succ]

theorem try_ok_hook_items_return_tag (__k : Nat) (hs : (List KHookItem)) (__out : kayo_try_ok_hook_itemsOut)
    (__h : runFuel kayo_try_ok_hook_items_step __k (.call_try_ok_hook_items hs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_hook_items __v ∧ __kayo_fn_try_ok_hook_items_fuel __k hs = .ok __v := by
  rw [try_ok_hook_items_dispatch] at __h
  cases __r : __kayo_fn_try_ok_hook_items_fuel __k hs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_hook_items_request_eval {ε : Type} (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.eval (__kayo_req_try_ok_hook_items (ε := ε) hs) (runFuel kayo_try_ok_hook_items_step __k) =
      match __kayo_fn_try_ok_hook_items_fuel __k hs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_hook_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_hook_items_dispatch]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl

theorem try_ok_hook_items_request_run (__k : Nat) (hs : (List KHookItem)) :
    KayoProg.run (__kayo_req_try_ok_hook_items (ε := Empty) hs) (runFuel kayo_try_ok_hook_items_step __k) = __kayo_fn_try_ok_hook_items_fuel __k hs := by
  unfold KayoProg.run
  rw [try_ok_hook_items_request_eval]
  cases __kayo_fn_try_ok_hook_items_fuel __k hs <;> rfl


theorem try_ok_opt_block_zero (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel 0 b t = .timeout := rfl

theorem try_ok_opt_block_raw_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step (__k + 1) (.call_try_ok_opt_block b t) =
      tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) kayo_try_ok_opt_blockOut.ret_try_ok_opt_block

theorem try_ok_opt_block_succ (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    __kayo_fn_try_ok_opt_block_fuel (__k + 1) b t = KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) := by
  unfold __kayo_fn_try_ok_opt_block_fuel
  rw [try_ok_opt_block_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_opt_block b t) (runFuel kayo_try_ok_opt_block_step __k) <;> rfl

theorem try_ok_opt_block_dispatch (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = tagOutcome kayo_try_ok_opt_blockOut.ret_try_ok_opt_block (__kayo_fn_try_ok_opt_block_fuel __k b t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_opt_block_raw_succ, try_ok_opt_block_succ]

theorem try_ok_opt_block_return_tag (__k : Nat) (b : (Option KBlock)) (t : Bool) (__out : kayo_try_ok_opt_blockOut)
    (__h : runFuel kayo_try_ok_opt_block_step __k (.call_try_ok_opt_block b t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_opt_block __v ∧ __kayo_fn_try_ok_opt_block_fuel __k b t = .ok __v := by
  rw [try_ok_opt_block_dispatch] at __h
  cases __r : __kayo_fn_try_ok_opt_block_fuel __k b t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_opt_block_request_eval {ε : Type} (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_opt_block (ε := ε) b t) (runFuel kayo_try_ok_opt_block_step __k) =
      match __kayo_fn_try_ok_opt_block_fuel __k b t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_opt_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_opt_block_dispatch]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl

theorem try_ok_opt_block_request_run (__k : Nat) (b : (Option KBlock)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_opt_block (ε := Empty) b t) (runFuel kayo_try_ok_opt_block_step __k) = __kayo_fn_try_ok_opt_block_fuel __k b t := by
  unfold KayoProg.run
  rw [try_ok_opt_block_request_eval]
  cases __kayo_fn_try_ok_opt_block_fuel __k b t <;> rfl


theorem try_ok_field_inits_zero (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel 0 fs t = .timeout := rfl

theorem try_ok_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step (__k + 1) (.call_try_ok_field_inits fs t) =
      tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) kayo_try_ok_field_initsOut.ret_try_ok_field_inits

theorem try_ok_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    __kayo_fn_try_ok_field_inits_fuel (__k + 1) fs t = KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) := by
  unfold __kayo_fn_try_ok_field_inits_fuel
  rw [try_ok_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_try_ok_field_inits fs t) (runFuel kayo_try_ok_field_inits_step __k) <;> rfl

theorem try_ok_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = tagOutcome kayo_try_ok_field_initsOut.ret_try_ok_field_inits (__kayo_fn_try_ok_field_inits_fuel __k fs t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [try_ok_field_inits_raw_succ, try_ok_field_inits_succ]

theorem try_ok_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (t : Bool) (__out : kayo_try_ok_field_initsOut)
    (__h : runFuel kayo_try_ok_field_inits_step __k (.call_try_ok_field_inits fs t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_try_ok_field_inits __v ∧ __kayo_fn_try_ok_field_inits_fuel __k fs t = .ok __v := by
  rw [try_ok_field_inits_dispatch] at __h
  cases __r : __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem try_ok_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.eval (__kayo_req_try_ok_field_inits (ε := ε) fs t) (runFuel kayo_try_ok_field_inits_step __k) =
      match __kayo_fn_try_ok_field_inits_fuel __k fs t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_try_ok_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, try_ok_field_inits_dispatch]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl

theorem try_ok_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (t : Bool) :
    KayoProg.run (__kayo_req_try_ok_field_inits (ε := Empty) fs t) (runFuel kayo_try_ok_field_inits_step __k) = __kayo_fn_try_ok_field_inits_fuel __k fs t := by
  unfold KayoProg.run
  rw [try_ok_field_inits_request_eval]
  cases __kayo_fn_try_ok_field_inits_fuel __k fs t <;> rfl


end KayoSpec
