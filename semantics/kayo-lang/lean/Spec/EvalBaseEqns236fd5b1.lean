module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem parse_dec_str_loop_zero (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel 0 s idx len radix acc saw_digit = .timeout := rfl

theorem parse_dec_str_loop_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step (__k + 1) (.call_parse_dec_str_loop s idx len radix acc saw_digit) =
      tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop

theorem parse_dec_str_loop_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    __kayo_fn_parse_dec_str_loop_fuel (__k + 1) s idx len radix acc saw_digit = KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) := by
  unfold __kayo_fn_parse_dec_str_loop_fuel
  rw [parse_dec_str_loop_raw_succ]
  cases KayoProg.run (__kayo_body_parse_dec_str_loop s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) <;> rfl

theorem parse_dec_str_loop_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = tagOutcome kayo_parse_dec_str_loopOut.ret_parse_dec_str_loop (__kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit) := by
  cases __k with
  | zero => rfl
  | succ k => rw [parse_dec_str_loop_raw_succ, parse_dec_str_loop_succ]

theorem parse_dec_str_loop_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) (__out : kayo_parse_dec_str_loopOut)
    (__h : runFuel kayo_parse_dec_str_loop_step __k (.call_parse_dec_str_loop s idx len radix acc saw_digit) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_parse_dec_str_loop __v ∧ __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit = .ok __v := by
  rw [parse_dec_str_loop_dispatch] at __h
  cases __r : __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem parse_dec_str_loop_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.eval (__kayo_req_parse_dec_str_loop (ε := ε) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) =
      match __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_parse_dec_str_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, parse_dec_str_loop_dispatch]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl

theorem parse_dec_str_loop_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (radix : Int) (acc : Int) (saw_digit : Bool) :
    KayoProg.run (__kayo_req_parse_dec_str_loop (ε := Empty) s idx len radix acc saw_digit) (runFuel kayo_parse_dec_str_loop_step __k) = __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit := by
  unfold KayoProg.run
  rw [parse_dec_str_loop_request_eval]
  cases __kayo_fn_parse_dec_str_loop_fuel __k s idx len radix acc saw_digit <;> rfl


theorem lr0_closure_loop_zero (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel 0 queue seen items rules fuel = .timeout := rfl

theorem lr0_closure_loop_raw_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step (__k + 1) (.call_lr0_closure_loop queue seen items rules fuel) =
      tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) kayo_lr0_closure_loopOut.ret_lr0_closure_loop

theorem lr0_closure_loop_succ (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    __kayo_fn_lr0_closure_loop_fuel (__k + 1) queue seen items rules fuel = KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) := by
  unfold __kayo_fn_lr0_closure_loop_fuel
  rw [lr0_closure_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr0_closure_loop queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) <;> rfl

theorem lr0_closure_loop_dispatch (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = tagOutcome kayo_lr0_closure_loopOut.ret_lr0_closure_loop (__kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr0_closure_loop_raw_succ, lr0_closure_loop_succ]

theorem lr0_closure_loop_return_tag (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) (__out : kayo_lr0_closure_loopOut)
    (__h : runFuel kayo_lr0_closure_loop_step __k (.call_lr0_closure_loop queue seen items rules fuel) = .ok __out) :
    ∃ __v : (Except String ((KayoSet (UInt64 × UInt64)) × (List (UInt64 × UInt64)))), __out = .ret_lr0_closure_loop __v ∧ __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel = .ok __v := by
  rw [lr0_closure_loop_dispatch] at __h
  cases __r : __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr0_closure_loop_request_eval {ε : Type} (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr0_closure_loop (ε := ε) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) =
      match __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr0_closure_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr0_closure_loop_dispatch]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl

theorem lr0_closure_loop_request_run (__k : Nat) (queue : (List (UInt64 × UInt64))) (seen : (KayoSet (UInt64 × UInt64))) (items : (List (UInt64 × UInt64))) (rules : (List CfgRule)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr0_closure_loop (ε := Empty) queue seen items rules fuel) (runFuel kayo_lr0_closure_loop_step __k) = __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel := by
  unfold KayoProg.run
  rw [lr0_closure_loop_request_eval]
  cases __kayo_fn_lr0_closure_loop_fuel __k queue seen items rules fuel <;> rfl


theorem mangle_applied_zero (head : String) (args : (List KType)) :
    __kayo_fn_mangle_applied_fuel 0 head args = .timeout := rfl

theorem mangle_applied_raw_succ (__k : Nat) (head : String) (args : (List KType)) :
    runFuel kayo_mangle_applied_step (__k + 1) (.call_mangle_applied head args) =
      tagOutcome kayo_mangle_appliedOut.ret_mangle_applied (KayoProg.run (__kayo_body_mangle_applied head args) (runFuel kayo_mangle_applied_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mangle_applied head args) (runFuel kayo_mangle_applied_step __k) kayo_mangle_appliedOut.ret_mangle_applied

theorem mangle_applied_succ (__k : Nat) (head : String) (args : (List KType)) :
    __kayo_fn_mangle_applied_fuel (__k + 1) head args = KayoProg.run (__kayo_body_mangle_applied head args) (runFuel kayo_mangle_applied_step __k) := by
  unfold __kayo_fn_mangle_applied_fuel
  rw [mangle_applied_raw_succ]
  cases KayoProg.run (__kayo_body_mangle_applied head args) (runFuel kayo_mangle_applied_step __k) <;> rfl

theorem mangle_applied_dispatch (__k : Nat) (head : String) (args : (List KType)) :
    runFuel kayo_mangle_applied_step __k (.call_mangle_applied head args) = tagOutcome kayo_mangle_appliedOut.ret_mangle_applied (__kayo_fn_mangle_applied_fuel __k head args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mangle_applied_raw_succ, mangle_applied_succ]

theorem mangle_applied_return_tag (__k : Nat) (head : String) (args : (List KType)) (__out : kayo_mangle_appliedOut)
    (__h : runFuel kayo_mangle_applied_step __k (.call_mangle_applied head args) = .ok __out) :
    ∃ __v : String, __out = .ret_mangle_applied __v ∧ __kayo_fn_mangle_applied_fuel __k head args = .ok __v := by
  rw [mangle_applied_dispatch] at __h
  cases __r : __kayo_fn_mangle_applied_fuel __k head args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mangle_applied_request_eval {ε : Type} (__k : Nat) (head : String) (args : (List KType)) :
    KayoProg.eval (__kayo_req_mangle_applied (ε := ε) head args) (runFuel kayo_mangle_applied_step __k) =
      match __kayo_fn_mangle_applied_fuel __k head args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mangle_applied KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mangle_applied_dispatch]
  cases __kayo_fn_mangle_applied_fuel __k head args <;> rfl

theorem mangle_applied_request_run (__k : Nat) (head : String) (args : (List KType)) :
    KayoProg.run (__kayo_req_mangle_applied (ε := Empty) head args) (runFuel kayo_mangle_applied_step __k) = __kayo_fn_mangle_applied_fuel __k head args := by
  unfold KayoProg.run
  rw [mangle_applied_request_eval]
  cases __kayo_fn_mangle_applied_fuel __k head args <;> rfl


theorem mangle_type_zero (t : KType) :
    __kayo_fn_mangle_type_fuel 0 t = .timeout := rfl

theorem mangle_type_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_mangle_applied_step (__k + 1) (.call_mangle_type t) =
      tagOutcome kayo_mangle_appliedOut.ret_mangle_type (KayoProg.run (__kayo_body_mangle_type t) (runFuel kayo_mangle_applied_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_mangle_type t) (runFuel kayo_mangle_applied_step __k) kayo_mangle_appliedOut.ret_mangle_type

theorem mangle_type_succ (__k : Nat) (t : KType) :
    __kayo_fn_mangle_type_fuel (__k + 1) t = KayoProg.run (__kayo_body_mangle_type t) (runFuel kayo_mangle_applied_step __k) := by
  unfold __kayo_fn_mangle_type_fuel
  rw [mangle_type_raw_succ]
  cases KayoProg.run (__kayo_body_mangle_type t) (runFuel kayo_mangle_applied_step __k) <;> rfl

theorem mangle_type_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_mangle_applied_step __k (.call_mangle_type t) = tagOutcome kayo_mangle_appliedOut.ret_mangle_type (__kayo_fn_mangle_type_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [mangle_type_raw_succ, mangle_type_succ]

theorem mangle_type_return_tag (__k : Nat) (t : KType) (__out : kayo_mangle_appliedOut)
    (__h : runFuel kayo_mangle_applied_step __k (.call_mangle_type t) = .ok __out) :
    ∃ __v : String, __out = .ret_mangle_type __v ∧ __kayo_fn_mangle_type_fuel __k t = .ok __v := by
  rw [mangle_type_dispatch] at __h
  cases __r : __kayo_fn_mangle_type_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem mangle_type_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_mangle_type (ε := ε) t) (runFuel kayo_mangle_applied_step __k) =
      match __kayo_fn_mangle_type_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_mangle_type KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, mangle_type_dispatch]
  cases __kayo_fn_mangle_type_fuel __k t <;> rfl

theorem mangle_type_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_mangle_type (ε := Empty) t) (runFuel kayo_mangle_applied_step __k) = __kayo_fn_mangle_type_fuel __k t := by
  unfold KayoProg.run
  rw [mangle_type_request_eval]
  cases __kayo_fn_mangle_type_fuel __k t <;> rfl


theorem lr1_parse_loop_zero (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel 0 tbl g toks pos st_stack val_stack fuel = .timeout := rfl

theorem lr1_parse_loop_raw_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step (__k + 1) (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) =
      tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) kayo_lr1_parse_loopOut.ret_lr1_parse_loop

theorem lr1_parse_loop_succ (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    __kayo_fn_lr1_parse_loop_fuel (__k + 1) tbl g toks pos st_stack val_stack fuel = KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) := by
  unfold __kayo_fn_lr1_parse_loop_fuel
  rw [lr1_parse_loop_raw_succ]
  cases KayoProg.run (__kayo_body_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) <;> rfl

theorem lr1_parse_loop_dispatch (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = tagOutcome kayo_lr1_parse_loopOut.ret_lr1_parse_loop (__kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lr1_parse_loop_raw_succ, lr1_parse_loop_succ]

theorem lr1_parse_loop_return_tag (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) (__out : kayo_lr1_parse_loopOut)
    (__h : runFuel kayo_lr1_parse_loop_step __k (.call_lr1_parse_loop tbl g toks pos st_stack val_stack fuel) = .ok __out) :
    ∃ __v : (Option KVal), __out = .ret_lr1_parse_loop __v ∧ __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel = .ok __v := by
  rw [lr1_parse_loop_dispatch] at __h
  cases __r : __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lr1_parse_loop_request_eval {ε : Type} (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.eval (__kayo_req_lr1_parse_loop (ε := ε) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) =
      match __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lr1_parse_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lr1_parse_loop_dispatch]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl

theorem lr1_parse_loop_request_run (__k : Nat) (tbl : LrTable) (g : ObjGrammar) (toks : (List String)) (pos : UInt64) (st_stack : (List UInt64)) (val_stack : (List KVal)) (fuel : UInt64) :
    KayoProg.run (__kayo_req_lr1_parse_loop (ε := Empty) tbl g toks pos st_stack val_stack fuel) (runFuel kayo_lr1_parse_loop_step __k) = __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel := by
  unfold KayoProg.run
  rw [lr1_parse_loop_request_eval]
  cases __kayo_fn_lr1_parse_loop_fuel __k tbl g toks pos st_stack val_stack fuel <;> rfl


end KayoSpec
