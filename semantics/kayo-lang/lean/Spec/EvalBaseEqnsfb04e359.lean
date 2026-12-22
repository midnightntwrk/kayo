module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem extract_obj_grammar_block_zero (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel 0 cur_nt ds toks raw_rls pmap = .timeout := rfl

theorem extract_obj_grammar_block_raw_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step (__k + 1) (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) =
      tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block

theorem extract_obj_grammar_block_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel (__k + 1) cur_nt ds toks raw_rls pmap = KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) := by
  unfold __kayo_fn_extract_obj_grammar_block_fuel
  rw [extract_obj_grammar_block_raw_succ]
  cases KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) <;> rfl

theorem extract_obj_grammar_block_dispatch (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) = tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (__kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap) := by
  cases __k with
  | zero => rfl
  | succ k => rw [extract_obj_grammar_block_raw_succ, extract_obj_grammar_block_succ]

theorem extract_obj_grammar_block_return_tag (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) (__out : kayo_extract_obj_grammar_blockOut)
    (__h : runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls pmap) = .ok __out) :
    ∃ __v : ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × (KayoMap String (Int × String)))), __out = .ret_extract_obj_grammar_block __v ∧ __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap = .ok __v := by
  rw [extract_obj_grammar_block_dispatch] at __h
  cases __r : __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem extract_obj_grammar_block_request_eval {ε : Type} (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.eval (__kayo_req_extract_obj_grammar_block (ε := ε) cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) =
      match __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_extract_obj_grammar_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, extract_obj_grammar_block_dispatch]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rfl

theorem extract_obj_grammar_block_request_run (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.run (__kayo_req_extract_obj_grammar_block (ε := Empty) cur_nt ds toks raw_rls pmap) (runFuel kayo_extract_obj_grammar_block_step __k) = __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap := by
  unfold KayoProg.run
  rw [extract_obj_grammar_block_request_eval]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls pmap <;> rfl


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


end KayoSpec
