module
public import Spec.EvalBase

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem compute_nullable_and_first_zero (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel 0 rules rounds nullable firsts = .timeout := rfl

theorem compute_nullable_and_first_raw_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step (__k + 1) (.call_compute_nullable_and_first rules rounds nullable firsts) =
      tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first

theorem compute_nullable_and_first_succ (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    __kayo_fn_compute_nullable_and_first_fuel (__k + 1) rules rounds nullable firsts = KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) := by
  unfold __kayo_fn_compute_nullable_and_first_fuel
  rw [compute_nullable_and_first_raw_succ]
  cases KayoProg.run (__kayo_body_compute_nullable_and_first rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) <;> rfl

theorem compute_nullable_and_first_dispatch (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = tagOutcome kayo_compute_nullable_and_firstOut.ret_compute_nullable_and_first (__kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [compute_nullable_and_first_raw_succ, compute_nullable_and_first_succ]

theorem compute_nullable_and_first_return_tag (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) (__out : kayo_compute_nullable_and_firstOut)
    (__h : runFuel kayo_compute_nullable_and_first_step __k (.call_compute_nullable_and_first rules rounds nullable firsts) = .ok __out) :
    ∃ __v : ((KayoSet String) × (KayoMap String (List String))), __out = .ret_compute_nullable_and_first __v ∧ __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts = .ok __v := by
  rw [compute_nullable_and_first_dispatch] at __h
  cases __r : __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem compute_nullable_and_first_request_eval {ε : Type} (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.eval (__kayo_req_compute_nullable_and_first (ε := ε) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) =
      match __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_compute_nullable_and_first KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, compute_nullable_and_first_dispatch]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl

theorem compute_nullable_and_first_request_run (__k : Nat) (rules : (List CfgRule)) (rounds : UInt64) (nullable : (KayoSet String)) (firsts : (KayoMap String (List String))) :
    KayoProg.run (__kayo_req_compute_nullable_and_first (ε := Empty) rules rounds nullable firsts) (runFuel kayo_compute_nullable_and_first_step __k) = __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts := by
  unfold KayoProg.run
  rw [compute_nullable_and_first_request_eval]
  cases __kayo_fn_compute_nullable_and_first_fuel __k rules rounds nullable firsts <;> rfl


theorem re_parse_flags_loop_zero (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    __kayo_fn_re_parse_flags_loop_fuel 0 pat idx len neg saw_any saw_after_neg ci dot_nl = .timeout := rfl

theorem re_parse_flags_loop_raw_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    runFuel kayo_re_parse_flags_loop_step (__k + 1) (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) =
      tagOutcome kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop (KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop

theorem re_parse_flags_loop_succ (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    __kayo_fn_re_parse_flags_loop_fuel (__k + 1) pat idx len neg saw_any saw_after_neg ci dot_nl = KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) := by
  unfold __kayo_fn_re_parse_flags_loop_fuel
  rw [re_parse_flags_loop_raw_succ]
  cases KayoProg.run (__kayo_body_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) <;> rfl

theorem re_parse_flags_loop_dispatch (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    runFuel kayo_re_parse_flags_loop_step __k (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) = tagOutcome kayo_re_parse_flags_loopOut.ret_re_parse_flags_loop (__kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl) := by
  cases __k with
  | zero => rfl
  | succ k => rw [re_parse_flags_loop_raw_succ, re_parse_flags_loop_succ]

theorem re_parse_flags_loop_return_tag (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) (__out : kayo_re_parse_flags_loopOut)
    (__h : runFuel kayo_re_parse_flags_loop_step __k (.call_re_parse_flags_loop pat idx len neg saw_any saw_after_neg ci dot_nl) = .ok __out) :
    ∃ __v : (Option ReGroupHeader), __out = .ret_re_parse_flags_loop __v ∧ __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl = .ok __v := by
  rw [re_parse_flags_loop_dispatch] at __h
  cases __r : __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem re_parse_flags_loop_request_eval {ε : Type} (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    KayoProg.eval (__kayo_req_re_parse_flags_loop (ε := ε) pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) =
      match __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_re_parse_flags_loop KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, re_parse_flags_loop_dispatch]
  cases __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rfl

theorem re_parse_flags_loop_request_run (__k : Nat) (pat : String) (idx : UInt64) (len : UInt64) (neg : Bool) (saw_any : Bool) (saw_after_neg : Bool) (ci : Bool) (dot_nl : Bool) :
    KayoProg.run (__kayo_req_re_parse_flags_loop (ε := Empty) pat idx len neg saw_any saw_after_neg ci dot_nl) (runFuel kayo_re_parse_flags_loop_step __k) = __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl := by
  unfold KayoProg.run
  rw [re_parse_flags_loop_request_eval]
  cases __kayo_fn_re_parse_flags_loop_fuel __k pat idx len neg saw_any saw_after_neg ci dot_nl <;> rfl


theorem extract_obj_grammar_block_zero (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel 0 cur_nt ds toks raw_rls nt_params pmap = .timeout := rfl

theorem extract_obj_grammar_block_raw_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step (__k + 1) (.call_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) =
      tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k) kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block

theorem extract_obj_grammar_block_succ (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    __kayo_fn_extract_obj_grammar_block_fuel (__k + 1) cur_nt ds toks raw_rls nt_params pmap = KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k) := by
  unfold __kayo_fn_extract_obj_grammar_block_fuel
  rw [extract_obj_grammar_block_raw_succ]
  cases KayoProg.run (__kayo_body_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k) <;> rfl

theorem extract_obj_grammar_block_dispatch (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) = tagOutcome kayo_extract_obj_grammar_blockOut.ret_extract_obj_grammar_block (__kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap) := by
  cases __k with
  | zero => rfl
  | succ k => rw [extract_obj_grammar_block_raw_succ, extract_obj_grammar_block_succ]

theorem extract_obj_grammar_block_return_tag (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) (__out : kayo_extract_obj_grammar_blockOut)
    (__h : runFuel kayo_extract_obj_grammar_block_step __k (.call_extract_obj_grammar_block cur_nt ds toks raw_rls nt_params pmap) = .ok __out) :
    ∃ __v : ((List ObjTokSpec) × ((List (String × ((List KGrammarSym) × KGrammarRhs))) × ((KayoMap String (List KParam)) × (KayoMap String (Int × String))))), __out = .ret_extract_obj_grammar_block __v ∧ __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap = .ok __v := by
  rw [extract_obj_grammar_block_dispatch] at __h
  cases __r : __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem extract_obj_grammar_block_request_eval {ε : Type} (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.eval (__kayo_req_extract_obj_grammar_block (ε := ε) cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k) =
      match __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_extract_obj_grammar_block KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, extract_obj_grammar_block_dispatch]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap <;> rfl

theorem extract_obj_grammar_block_request_run (__k : Nat) (cur_nt : String) (ds : (List KGrammarItemDecl)) (toks : (List ObjTokSpec)) (raw_rls : (List (String × ((List KGrammarSym) × KGrammarRhs)))) (nt_params : (KayoMap String (List KParam))) (pmap : (KayoMap String (Int × String))) :
    KayoProg.run (__kayo_req_extract_obj_grammar_block (ε := Empty) cur_nt ds toks raw_rls nt_params pmap) (runFuel kayo_extract_obj_grammar_block_step __k) = __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap := by
  unfold KayoProg.run
  rw [extract_obj_grammar_block_request_eval]
  cases __kayo_fn_extract_obj_grammar_block_fuel __k cur_nt ds toks raw_rls nt_params pmap <;> rfl


end KayoSpec
