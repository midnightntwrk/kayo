module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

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


theorem re_balanced_seq_zero (xs : (List Re)) :
    __kayo_fn_re_balanced_seq_fuel 0 xs = .timeout := rfl

theorem re_balanced_seq_raw_succ (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_seq_step (__k + 1) (.call_re_balanced_seq xs) =
      tagOutcome kayo_re_balanced_seqOut.ret_re_balanced_seq (KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) kayo_re_balanced_seqOut.ret_re_balanced_seq

theorem re_balanced_seq_succ (__k : Nat) (xs : (List Re)) :
    __kayo_fn_re_balanced_seq_fuel (__k + 1) xs = KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) := by
  unfold __kayo_fn_re_balanced_seq_fuel
  rw [re_balanced_seq_raw_succ]
  cases KayoProg.run (__kayo_body_re_balanced_seq xs) (runFuel kayo_re_balanced_seq_step __k) <;> rfl

theorem re_balanced_seq_dispatch (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_seq_step __k (.call_re_balanced_seq xs) = tagOutcome kayo_re_balanced_seqOut.ret_re_balanced_seq (__kayo_fn_re_balanced_seq_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_balanced_seq_raw_succ, re_balanced_seq_succ]

theorem re_balanced_seq_return_tag (__k : Nat) (xs : (List Re)) (__out : kayo_re_balanced_seqOut)
    (__h : runFuel kayo_re_balanced_seq_step __k (.call_re_balanced_seq xs) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_balanced_seq __v ∧ __kayo_fn_re_balanced_seq_fuel __k xs = .ok __v := by
  rw [re_balanced_seq_dispatch] at __h
  cases __r : __kayo_fn_re_balanced_seq_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_balanced_seq_request_eval {ε : Type} (__k : Nat) (xs : (List Re)) :
    KayoProg.eval (__kayo_req_re_balanced_seq (ε := ε) xs) (runFuel kayo_re_balanced_seq_step __k) =
      match __kayo_fn_re_balanced_seq_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_balanced_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_balanced_seq_dispatch]
  cases __kayo_fn_re_balanced_seq_fuel __k xs <;> rfl

theorem re_balanced_seq_request_run (__k : Nat) (xs : (List Re)) :
    KayoProg.run (__kayo_req_re_balanced_seq (ε := Empty) xs) (runFuel kayo_re_balanced_seq_step __k) = __kayo_fn_re_balanced_seq_fuel __k xs := by
  unfold KayoProg.run
  rw [re_balanced_seq_request_eval]
  cases __kayo_fn_re_balanced_seq_fuel __k xs <;> rfl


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


theorem check_all_ident_chars_zero (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel 0 s idx len = .timeout := rfl

theorem check_all_ident_chars_raw_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step (__k + 1) (.call_check_all_ident_chars s idx len) =
      tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) kayo_check_all_ident_charsOut.ret_check_all_ident_chars

theorem check_all_ident_chars_succ (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    __kayo_fn_check_all_ident_chars_fuel (__k + 1) s idx len = KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) := by
  unfold __kayo_fn_check_all_ident_chars_fuel
  rw [check_all_ident_chars_raw_succ]
  cases KayoProg.run (__kayo_body_check_all_ident_chars s idx len) (runFuel kayo_check_all_ident_chars_step __k) <;> rfl

theorem check_all_ident_chars_dispatch (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = tagOutcome kayo_check_all_ident_charsOut.ret_check_all_ident_chars (__kayo_fn_check_all_ident_chars_fuel __k s idx len) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_all_ident_chars_raw_succ, check_all_ident_chars_succ]

theorem check_all_ident_chars_return_tag (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) (__out : kayo_check_all_ident_charsOut)
    (__h : runFuel kayo_check_all_ident_chars_step __k (.call_check_all_ident_chars s idx len) = .ok __out) :
    ∃ __v : Bool, __out = .ret_check_all_ident_chars __v ∧ __kayo_fn_check_all_ident_chars_fuel __k s idx len = .ok __v := by
  rw [check_all_ident_chars_dispatch] at __h
  cases __r : __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_all_ident_chars_request_eval {ε : Type} (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.eval (__kayo_req_check_all_ident_chars (ε := ε) s idx len) (runFuel kayo_check_all_ident_chars_step __k) =
      match __kayo_fn_check_all_ident_chars_fuel __k s idx len with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_all_ident_chars KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_all_ident_chars_dispatch]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl

theorem check_all_ident_chars_request_run (__k : Nat) (s : String) (idx : UInt64) (len : UInt64) :
    KayoProg.run (__kayo_req_check_all_ident_chars (ε := Empty) s idx len) (runFuel kayo_check_all_ident_chars_step __k) = __kayo_fn_check_all_ident_chars_fuel __k s idx len := by
  unfold KayoProg.run
  rw [check_all_ident_chars_request_eval]
  cases __kayo_fn_check_all_ident_chars_fuel __k s idx len <;> rfl


theorem re_balanced_alt_zero (xs : (List Re)) :
    __kayo_fn_re_balanced_alt_fuel 0 xs = .timeout := rfl

theorem re_balanced_alt_raw_succ (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_alt_step (__k + 1) (.call_re_balanced_alt xs) =
      tagOutcome kayo_re_balanced_altOut.ret_re_balanced_alt (KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) kayo_re_balanced_altOut.ret_re_balanced_alt

theorem re_balanced_alt_succ (__k : Nat) (xs : (List Re)) :
    __kayo_fn_re_balanced_alt_fuel (__k + 1) xs = KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) := by
  unfold __kayo_fn_re_balanced_alt_fuel
  rw [re_balanced_alt_raw_succ]
  cases KayoProg.run (__kayo_body_re_balanced_alt xs) (runFuel kayo_re_balanced_alt_step __k) <;> rfl

theorem re_balanced_alt_dispatch (__k : Nat) (xs : (List Re)) :
    runFuel kayo_re_balanced_alt_step __k (.call_re_balanced_alt xs) = tagOutcome kayo_re_balanced_altOut.ret_re_balanced_alt (__kayo_fn_re_balanced_alt_fuel __k xs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_balanced_alt_raw_succ, re_balanced_alt_succ]

theorem re_balanced_alt_return_tag (__k : Nat) (xs : (List Re)) (__out : kayo_re_balanced_altOut)
    (__h : runFuel kayo_re_balanced_alt_step __k (.call_re_balanced_alt xs) = .ok __out) :
    ∃ __v : Re, __out = .ret_re_balanced_alt __v ∧ __kayo_fn_re_balanced_alt_fuel __k xs = .ok __v := by
  rw [re_balanced_alt_dispatch] at __h
  cases __r : __kayo_fn_re_balanced_alt_fuel __k xs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_balanced_alt_request_eval {ε : Type} (__k : Nat) (xs : (List Re)) :
    KayoProg.eval (__kayo_req_re_balanced_alt (ε := ε) xs) (runFuel kayo_re_balanced_alt_step __k) =
      match __kayo_fn_re_balanced_alt_fuel __k xs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_balanced_alt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_balanced_alt_dispatch]
  cases __kayo_fn_re_balanced_alt_fuel __k xs <;> rfl

theorem re_balanced_alt_request_run (__k : Nat) (xs : (List Re)) :
    KayoProg.run (__kayo_req_re_balanced_alt (ε := Empty) xs) (runFuel kayo_re_balanced_alt_step __k) = __kayo_fn_re_balanced_alt_fuel __k xs := by
  unfold KayoProg.run
  rw [re_balanced_alt_request_eval]
  cases __kayo_fn_re_balanced_alt_fuel __k xs <;> rfl


end KayoSpec
