module
public import Spec.BuiltinsColl

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem list_parts_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_list_parts_fuel 0 th p = .timeout := rfl

theorem list_parts_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_list_parts_step (__k + 1) (.call_list_parts th p) =
      tagOutcome kayo_list_partsOut.ret_list_parts (KayoProg.run (__kayo_body_list_parts th p) (runFuel kayo_list_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_list_parts th p) (runFuel kayo_list_parts_step __k) kayo_list_partsOut.ret_list_parts

theorem list_parts_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_list_parts_fuel (__k + 1) th p = KayoProg.run (__kayo_body_list_parts th p) (runFuel kayo_list_parts_step __k) := by
  unfold __kayo_fn_list_parts_fuel
  rw [list_parts_raw_succ]
  cases KayoProg.run (__kayo_body_list_parts th p) (runFuel kayo_list_parts_step __k) <;> rfl

theorem list_parts_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_list_parts_step __k (.call_list_parts th p) = tagOutcome kayo_list_partsOut.ret_list_parts (__kayo_fn_list_parts_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [list_parts_raw_succ, list_parts_succ]

theorem list_parts_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_list_partsOut)
    (__h : runFuel kayo_list_parts_step __k (.call_list_parts th p) = .ok __out) :
    ∃ __v : (Option (List KorePattern)), __out = .ret_list_parts __v ∧ __kayo_fn_list_parts_fuel __k th p = .ok __v := by
  rw [list_parts_dispatch] at __h
  cases __r : __kayo_fn_list_parts_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem list_parts_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_list_parts (ε := ε) th p) (runFuel kayo_list_parts_step __k) =
      match __kayo_fn_list_parts_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_list_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, list_parts_dispatch]
  cases __kayo_fn_list_parts_fuel __k th p <;> rfl

theorem list_parts_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_list_parts (ε := Empty) th p) (runFuel kayo_list_parts_step __k) = __kayo_fn_list_parts_fuel __k th p := by
  unfold KayoProg.run
  rw [list_parts_request_eval]
  cases __kayo_fn_list_parts_fuel __k th p <;> rfl


theorem coll_answer_zero (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_answer_fuel 0 th key f args = .timeout := rfl

theorem coll_answer_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_coll_answer_step (__k + 1) (.call_coll_answer th key f args) =
      tagOutcome kayo_coll_answerOut.ret_coll_answer (KayoProg.run (__kayo_body_coll_answer th key f args) (runFuel kayo_coll_answer_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_answer th key f args) (runFuel kayo_coll_answer_step __k) kayo_coll_answerOut.ret_coll_answer

theorem coll_answer_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_answer_fuel (__k + 1) th key f args = KayoProg.run (__kayo_body_coll_answer th key f args) (runFuel kayo_coll_answer_step __k) := by
  unfold __kayo_fn_coll_answer_fuel
  rw [coll_answer_raw_succ]
  cases KayoProg.run (__kayo_body_coll_answer th key f args) (runFuel kayo_coll_answer_step __k) <;> rfl

theorem coll_answer_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_coll_answer_step __k (.call_coll_answer th key f args) = tagOutcome kayo_coll_answerOut.ret_coll_answer (__kayo_fn_coll_answer_fuel __k th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_answer_raw_succ, coll_answer_succ]

theorem coll_answer_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_coll_answerOut)
    (__h : runFuel kayo_coll_answer_step __k (.call_coll_answer th key f args) = .ok __out) :
    ∃ __v : CollOut, __out = .ret_coll_answer __v ∧ __kayo_fn_coll_answer_fuel __k th key f args = .ok __v := by
  rw [coll_answer_dispatch] at __h
  cases __r : __kayo_fn_coll_answer_fuel __k th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_answer_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_coll_answer (ε := ε) th key f args) (runFuel kayo_coll_answer_step __k) =
      match __kayo_fn_coll_answer_fuel __k th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_answer KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_answer_dispatch]
  cases __kayo_fn_coll_answer_fuel __k th key f args <;> rfl

theorem coll_answer_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_coll_answer (ε := Empty) th key f args) (runFuel kayo_coll_answer_step __k) = __kayo_fn_coll_answer_fuel __k th key f args := by
  unfold KayoProg.run
  rw [coll_answer_request_eval]
  cases __kayo_fn_coll_answer_fuel __k th key f args <;> rfl


theorem arg_items_zero (th : Theory) (s : KoreSort) (p : KorePattern) :
    __kayo_fn_arg_items_fuel 0 th s p = .timeout := rfl

theorem arg_items_raw_succ (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_arg_items_step (__k + 1) (.call_arg_items th s p) =
      tagOutcome kayo_arg_itemsOut.ret_arg_items (KayoProg.run (__kayo_body_arg_items th s p) (runFuel kayo_arg_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_arg_items th s p) (runFuel kayo_arg_items_step __k) kayo_arg_itemsOut.ret_arg_items

theorem arg_items_succ (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) :
    __kayo_fn_arg_items_fuel (__k + 1) th s p = KayoProg.run (__kayo_body_arg_items th s p) (runFuel kayo_arg_items_step __k) := by
  unfold __kayo_fn_arg_items_fuel
  rw [arg_items_raw_succ]
  cases KayoProg.run (__kayo_body_arg_items th s p) (runFuel kayo_arg_items_step __k) <;> rfl

theorem arg_items_dispatch (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) :
    runFuel kayo_arg_items_step __k (.call_arg_items th s p) = tagOutcome kayo_arg_itemsOut.ret_arg_items (__kayo_fn_arg_items_fuel __k th s p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [arg_items_raw_succ, arg_items_succ]

theorem arg_items_return_tag (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) (__out : kayo_arg_itemsOut)
    (__h : runFuel kayo_arg_items_step __k (.call_arg_items th s p) = .ok __out) :
    ∃ __v : (Option (Coll × (List KorePattern))), __out = .ret_arg_items __v ∧ __kayo_fn_arg_items_fuel __k th s p = .ok __v := by
  rw [arg_items_dispatch] at __h
  cases __r : __kayo_fn_arg_items_fuel __k th s p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem arg_items_request_eval {ε : Type} (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) :
    KayoProg.eval (__kayo_req_arg_items (ε := ε) th s p) (runFuel kayo_arg_items_step __k) =
      match __kayo_fn_arg_items_fuel __k th s p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_arg_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, arg_items_dispatch]
  cases __kayo_fn_arg_items_fuel __k th s p <;> rfl

theorem arg_items_request_run (__k : Nat) (th : Theory) (s : KoreSort) (p : KorePattern) :
    KayoProg.run (__kayo_req_arg_items (ε := Empty) th s p) (runFuel kayo_arg_items_step __k) = __kayo_fn_arg_items_fuel __k th s p := by
  unfold KayoProg.run
  rw [arg_items_request_eval]
  cases __kayo_fn_arg_items_fuel __k th s p <;> rfl


theorem coll_ops_zero (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    __kayo_fn_coll_ops_fuel 0 th key app sorts r args = .timeout := rfl

theorem coll_ops_raw_succ (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    runFuel kayo_arg_items_step (__k + 1) (.call_coll_ops th key app sorts r args) =
      tagOutcome kayo_arg_itemsOut.ret_coll_ops (KayoProg.run (__kayo_body_coll_ops th key app sorts r args) (runFuel kayo_arg_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_ops th key app sorts r args) (runFuel kayo_arg_items_step __k) kayo_arg_itemsOut.ret_coll_ops

theorem coll_ops_succ (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    __kayo_fn_coll_ops_fuel (__k + 1) th key app sorts r args = KayoProg.run (__kayo_body_coll_ops th key app sorts r args) (runFuel kayo_arg_items_step __k) := by
  unfold __kayo_fn_coll_ops_fuel
  rw [coll_ops_raw_succ]
  cases KayoProg.run (__kayo_body_coll_ops th key app sorts r args) (runFuel kayo_arg_items_step __k) <;> rfl

theorem coll_ops_dispatch (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    runFuel kayo_arg_items_step __k (.call_coll_ops th key app sorts r args) = tagOutcome kayo_arg_itemsOut.ret_coll_ops (__kayo_fn_coll_ops_fuel __k th key app sorts r args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_ops_raw_succ, coll_ops_succ]

theorem coll_ops_return_tag (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) (__out : kayo_arg_itemsOut)
    (__h : runFuel kayo_arg_items_step __k (.call_coll_ops th key app sorts r args) = .ok __out) :
    ∃ __v : CollOut, __out = .ret_coll_ops __v ∧ __kayo_fn_coll_ops_fuel __k th key app sorts r args = .ok __v := by
  rw [coll_ops_dispatch] at __h
  cases __r : __kayo_fn_coll_ops_fuel __k th key app sorts r args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_ops_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_coll_ops (ε := ε) th key app sorts r args) (runFuel kayo_arg_items_step __k) =
      match __kayo_fn_coll_ops_fuel __k th key app sorts r args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_ops KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_ops_dispatch]
  cases __kayo_fn_coll_ops_fuel __k th key app sorts r args <;> rfl

theorem coll_ops_request_run (__k : Nat) (th : Theory) (key : String) (app : KorePattern) (sorts : (List KoreSort)) (r : KoreSort) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_coll_ops (ε := Empty) th key app sorts r args) (runFuel kayo_arg_items_step __k) = __kayo_fn_coll_ops_fuel __k th key app sorts r args := by
  unfold KayoProg.run
  rw [coll_ops_request_eval]
  cases __kayo_fn_coll_ops_fuel __k th key app sorts r args <;> rfl


theorem coll_raw_zero (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_raw_fuel 0 th key f args = .timeout := rfl

theorem coll_raw_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_arg_items_step (__k + 1) (.call_coll_raw th key f args) =
      tagOutcome kayo_arg_itemsOut.ret_coll_raw (KayoProg.run (__kayo_body_coll_raw th key f args) (runFuel kayo_arg_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coll_raw th key f args) (runFuel kayo_arg_items_step __k) kayo_arg_itemsOut.ret_coll_raw

theorem coll_raw_succ (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    __kayo_fn_coll_raw_fuel (__k + 1) th key f args = KayoProg.run (__kayo_body_coll_raw th key f args) (runFuel kayo_arg_items_step __k) := by
  unfold __kayo_fn_coll_raw_fuel
  rw [coll_raw_raw_succ]
  cases KayoProg.run (__kayo_body_coll_raw th key f args) (runFuel kayo_arg_items_step __k) <;> rfl

theorem coll_raw_dispatch (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    runFuel kayo_arg_items_step __k (.call_coll_raw th key f args) = tagOutcome kayo_arg_itemsOut.ret_coll_raw (__kayo_fn_coll_raw_fuel __k th key f args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coll_raw_raw_succ, coll_raw_succ]

theorem coll_raw_return_tag (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) (__out : kayo_arg_itemsOut)
    (__h : runFuel kayo_arg_items_step __k (.call_coll_raw th key f args) = .ok __out) :
    ∃ __v : CollOut, __out = .ret_coll_raw __v ∧ __kayo_fn_coll_raw_fuel __k th key f args = .ok __v := by
  rw [coll_raw_dispatch] at __h
  cases __r : __kayo_fn_coll_raw_fuel __k th key f args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coll_raw_request_eval {ε : Type} (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.eval (__kayo_req_coll_raw (ε := ε) th key f args) (runFuel kayo_arg_items_step __k) =
      match __kayo_fn_coll_raw_fuel __k th key f args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coll_raw KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coll_raw_dispatch]
  cases __kayo_fn_coll_raw_fuel __k th key f args <;> rfl

theorem coll_raw_request_run (__k : Nat) (th : Theory) (key : String) (f : String) (args : (List KorePattern)) :
    KayoProg.run (__kayo_req_coll_raw (ε := Empty) th key f args) (runFuel kayo_arg_items_step __k) = __kayo_fn_coll_raw_fuel __k th key f args := by
  unfold KayoProg.run
  rw [coll_raw_request_eval]
  cases __kayo_fn_coll_raw_fuel __k th key f args <;> rfl


end KayoSpec
