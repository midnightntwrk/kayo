module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem fw_bit_len_zero (a : Int) :
    __kayo_fn_fw_bit_len_fuel 0 a = .timeout := rfl

theorem fw_bit_len_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step (__k + 1) (.call_fw_bit_len a) =
      tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) kayo_fw_bit_lenOut.ret_fw_bit_len

theorem fw_bit_len_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_bit_len_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) := by
  unfold __kayo_fn_fw_bit_len_fuel
  rw [fw_bit_len_raw_succ]
  cases KayoProg.run (__kayo_body_fw_bit_len a) (runFuel kayo_fw_bit_len_step __k) <;> rfl

theorem fw_bit_len_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = tagOutcome kayo_fw_bit_lenOut.ret_fw_bit_len (__kayo_fn_fw_bit_len_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_bit_len_raw_succ, fw_bit_len_succ]

theorem fw_bit_len_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_bit_lenOut)
    (__h : runFuel kayo_fw_bit_len_step __k (.call_fw_bit_len a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_bit_len __v ∧ __kayo_fn_fw_bit_len_fuel __k a = .ok __v := by
  rw [fw_bit_len_dispatch] at __h
  cases __r : __kayo_fn_fw_bit_len_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_bit_len_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_bit_len (ε := ε) a) (runFuel kayo_fw_bit_len_step __k) =
      match __kayo_fn_fw_bit_len_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_bit_len KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_bit_len_dispatch]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl

theorem fw_bit_len_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_bit_len (ε := Empty) a) (runFuel kayo_fw_bit_len_step __k) = __kayo_fn_fw_bit_len_fuel __k a := by
  unfold KayoProg.run
  rw [fw_bit_len_request_eval]
  cases __kayo_fn_fw_bit_len_fuel __k a <;> rfl


theorem fw_ctz_loop_zero (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel 0 a = .timeout := rfl

theorem fw_ctz_loop_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step (__k + 1) (.call_fw_ctz_loop a) =
      tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) kayo_fw_ctz_loopOut.ret_fw_ctz_loop

theorem fw_ctz_loop_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_ctz_loop_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) := by
  unfold __kayo_fn_fw_ctz_loop_fuel
  rw [fw_ctz_loop_raw_succ]
  cases KayoProg.run (__kayo_body_fw_ctz_loop a) (runFuel kayo_fw_ctz_loop_step __k) <;> rfl

theorem fw_ctz_loop_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = tagOutcome kayo_fw_ctz_loopOut.ret_fw_ctz_loop (__kayo_fn_fw_ctz_loop_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_ctz_loop_raw_succ, fw_ctz_loop_succ]

theorem fw_ctz_loop_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_ctz_loopOut)
    (__h : runFuel kayo_fw_ctz_loop_step __k (.call_fw_ctz_loop a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_ctz_loop __v ∧ __kayo_fn_fw_ctz_loop_fuel __k a = .ok __v := by
  rw [fw_ctz_loop_dispatch] at __h
  cases __r : __kayo_fn_fw_ctz_loop_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_ctz_loop_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_ctz_loop (ε := ε) a) (runFuel kayo_fw_ctz_loop_step __k) =
      match __kayo_fn_fw_ctz_loop_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_ctz_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_ctz_loop_dispatch]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl

theorem fw_ctz_loop_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_ctz_loop (ε := Empty) a) (runFuel kayo_fw_ctz_loop_step __k) = __kayo_fn_fw_ctz_loop_fuel __k a := by
  unfold KayoProg.run
  rw [fw_ctz_loop_request_eval]
  cases __kayo_fn_fw_ctz_loop_fuel __k a <;> rfl


theorem fw_popcnt_zero (a : Int) :
    __kayo_fn_fw_popcnt_fuel 0 a = .timeout := rfl

theorem fw_popcnt_raw_succ (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step (__k + 1) (.call_fw_popcnt a) =
      tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) kayo_fw_popcntOut.ret_fw_popcnt

theorem fw_popcnt_succ (__k : Nat) (a : Int) :
    __kayo_fn_fw_popcnt_fuel (__k + 1) a = KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) := by
  unfold __kayo_fn_fw_popcnt_fuel
  rw [fw_popcnt_raw_succ]
  cases KayoProg.run (__kayo_body_fw_popcnt a) (runFuel kayo_fw_popcnt_step __k) <;> rfl

theorem fw_popcnt_dispatch (__k : Nat) (a : Int) :
    runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = tagOutcome kayo_fw_popcntOut.ret_fw_popcnt (__kayo_fn_fw_popcnt_fuel __k a) := by
  cases __k with
  | zero => rfl
  | succ k => rw [fw_popcnt_raw_succ, fw_popcnt_succ]

theorem fw_popcnt_return_tag (__k : Nat) (a : Int) (__out : kayo_fw_popcntOut)
    (__h : runFuel kayo_fw_popcnt_step __k (.call_fw_popcnt a) = .ok __out) :
    ∃ __v : Int, __out = .ret_fw_popcnt __v ∧ __kayo_fn_fw_popcnt_fuel __k a = .ok __v := by
  rw [fw_popcnt_dispatch] at __h
  cases __r : __kayo_fn_fw_popcnt_fuel __k a <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem fw_popcnt_request_eval {ε : Type} (__k : Nat) (a : Int) :
    KayoProg.eval (__kayo_req_fw_popcnt (ε := ε) a) (runFuel kayo_fw_popcnt_step __k) =
      match __kayo_fn_fw_popcnt_fuel __k a with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_fw_popcnt KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, fw_popcnt_dispatch]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl

theorem fw_popcnt_request_run (__k : Nat) (a : Int) :
    KayoProg.run (__kayo_req_fw_popcnt (ε := Empty) a) (runFuel kayo_fw_popcnt_step __k) = __kayo_fn_fw_popcnt_fuel __k a := by
  unfold KayoProg.run
  rw [fw_popcnt_request_eval]
  cases __kayo_fn_fw_popcnt_fuel __k a <;> rfl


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


end KayoSpec
