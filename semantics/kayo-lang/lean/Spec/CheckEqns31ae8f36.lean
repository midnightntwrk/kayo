module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem desugar_grammar_rhs_pipes_zero (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel 0 rhs = .timeout := rfl

theorem desugar_grammar_rhs_pipes_raw_succ (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step (__k + 1) (.call_desugar_grammar_rhs_pipes rhs) =
      tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes

theorem desugar_grammar_rhs_pipes_succ (__k : Nat) (rhs : KGrammarRhs) :
    __kayo_fn_desugar_grammar_rhs_pipes_fuel (__k + 1) rhs = KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) := by
  unfold __kayo_fn_desugar_grammar_rhs_pipes_fuel
  rw [desugar_grammar_rhs_pipes_raw_succ]
  cases KayoProg.run (__kayo_body_desugar_grammar_rhs_pipes rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) <;> rfl

theorem desugar_grammar_rhs_pipes_dispatch (__k : Nat) (rhs : KGrammarRhs) :
    runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = tagOutcome kayo_desugar_grammar_rhs_pipesOut.ret_desugar_grammar_rhs_pipes (__kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [desugar_grammar_rhs_pipes_raw_succ, desugar_grammar_rhs_pipes_succ]

theorem desugar_grammar_rhs_pipes_return_tag (__k : Nat) (rhs : KGrammarRhs) (__out : kayo_desugar_grammar_rhs_pipesOut)
    (__h : runFuel kayo_desugar_grammar_rhs_pipes_step __k (.call_desugar_grammar_rhs_pipes rhs) = .ok __out) :
    ∃ __v : (Except String KGrammarRhs), __out = .ret_desugar_grammar_rhs_pipes __v ∧ __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs = .ok __v := by
  rw [desugar_grammar_rhs_pipes_dispatch] at __h
  cases __r : __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem desugar_grammar_rhs_pipes_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.eval (__kayo_req_desugar_grammar_rhs_pipes (ε := ε) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) =
      match __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_desugar_grammar_rhs_pipes KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, desugar_grammar_rhs_pipes_dispatch]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl

theorem desugar_grammar_rhs_pipes_request_run (__k : Nat) (rhs : KGrammarRhs) :
    KayoProg.run (__kayo_req_desugar_grammar_rhs_pipes (ε := Empty) rhs) (runFuel kayo_desugar_grammar_rhs_pipes_step __k) = __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs := by
  unfold KayoProg.run
  rw [desugar_grammar_rhs_pipes_request_eval]
  cases __kayo_fn_desugar_grammar_rhs_pipes_fuel __k rhs <;> rfl


theorem without_uses_zero (b : KBlock) (x : KBlock) :
    __kayo_fn_without_uses_fuel 0 b x = .timeout := rfl

theorem without_uses_raw_succ (__k : Nat) (b : KBlock) (x : KBlock) :
    runFuel kayo_without_uses_step (__k + 1) (.call_without_uses b x) =
      tagOutcome kayo_without_usesOut.ret_without_uses (KayoProg.run (__kayo_body_without_uses b x) (runFuel kayo_without_uses_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_without_uses b x) (runFuel kayo_without_uses_step __k) kayo_without_usesOut.ret_without_uses

theorem without_uses_succ (__k : Nat) (b : KBlock) (x : KBlock) :
    __kayo_fn_without_uses_fuel (__k + 1) b x = KayoProg.run (__kayo_body_without_uses b x) (runFuel kayo_without_uses_step __k) := by
  unfold __kayo_fn_without_uses_fuel
  rw [without_uses_raw_succ]
  cases KayoProg.run (__kayo_body_without_uses b x) (runFuel kayo_without_uses_step __k) <;> rfl

theorem without_uses_dispatch (__k : Nat) (b : KBlock) (x : KBlock) :
    runFuel kayo_without_uses_step __k (.call_without_uses b x) = tagOutcome kayo_without_usesOut.ret_without_uses (__kayo_fn_without_uses_fuel __k b x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [without_uses_raw_succ, without_uses_succ]

theorem without_uses_return_tag (__k : Nat) (b : KBlock) (x : KBlock) (__out : kayo_without_usesOut)
    (__h : runFuel kayo_without_uses_step __k (.call_without_uses b x) = .ok __out) :
    ∃ __v : KBlock, __out = .ret_without_uses __v ∧ __kayo_fn_without_uses_fuel __k b x = .ok __v := by
  rw [without_uses_dispatch] at __h
  cases __r : __kayo_fn_without_uses_fuel __k b x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem without_uses_request_eval {ε : Type} (__k : Nat) (b : KBlock) (x : KBlock) :
    KayoProg.eval (__kayo_req_without_uses (ε := ε) b x) (runFuel kayo_without_uses_step __k) =
      match __kayo_fn_without_uses_fuel __k b x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_without_uses KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, without_uses_dispatch]
  cases __kayo_fn_without_uses_fuel __k b x <;> rfl

theorem without_uses_request_run (__k : Nat) (b : KBlock) (x : KBlock) :
    KayoProg.run (__kayo_req_without_uses (ε := Empty) b x) (runFuel kayo_without_uses_step __k) = __kayo_fn_without_uses_fuel __k b x := by
  unfold KayoProg.run
  rw [without_uses_request_eval]
  cases __kayo_fn_without_uses_fuel __k b x <;> rfl


theorem v2_nat_terms_zero (t : KType) :
    __kayo_fn_v2_nat_terms_fuel 0 t = .timeout := rfl

theorem v2_nat_terms_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_terms_step (__k + 1) (.call_v2_nat_terms t) =
      tagOutcome kayo_v2_nat_termsOut.ret_v2_nat_terms (KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) kayo_v2_nat_termsOut.ret_v2_nat_terms

theorem v2_nat_terms_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_terms_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) := by
  unfold __kayo_fn_v2_nat_terms_fuel
  rw [v2_nat_terms_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_terms t) (runFuel kayo_v2_nat_terms_step __k) <;> rfl

theorem v2_nat_terms_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_terms_step __k (.call_v2_nat_terms t) = tagOutcome kayo_v2_nat_termsOut.ret_v2_nat_terms (__kayo_fn_v2_nat_terms_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_terms_raw_succ, v2_nat_terms_succ]

theorem v2_nat_terms_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_termsOut)
    (__h : runFuel kayo_v2_nat_terms_step __k (.call_v2_nat_terms t) = .ok __out) :
    ∃ __v : (Option (KayoMap String Int)), __out = .ret_v2_nat_terms __v ∧ __kayo_fn_v2_nat_terms_fuel __k t = .ok __v := by
  rw [v2_nat_terms_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_terms_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_terms_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_terms (ε := ε) t) (runFuel kayo_v2_nat_terms_step __k) =
      match __kayo_fn_v2_nat_terms_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_terms KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_terms_dispatch]
  cases __kayo_fn_v2_nat_terms_fuel __k t <;> rfl

theorem v2_nat_terms_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_terms (ε := Empty) t) (runFuel kayo_v2_nat_terms_step __k) = __kayo_fn_v2_nat_terms_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_terms_request_eval]
  cases __kayo_fn_v2_nat_terms_fuel __k t <;> rfl


theorem type_holds_zero (t : KType) (pred : String) :
    __kayo_fn_type_holds_fuel 0 t pred = .timeout := rfl

theorem type_holds_raw_succ (__k : Nat) (t : KType) (pred : String) :
    runFuel kayo_type_holds_step (__k + 1) (.call_type_holds t pred) =
      tagOutcome kayo_type_holdsOut.ret_type_holds (KayoProg.run (__kayo_body_type_holds t pred) (runFuel kayo_type_holds_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_holds t pred) (runFuel kayo_type_holds_step __k) kayo_type_holdsOut.ret_type_holds

theorem type_holds_succ (__k : Nat) (t : KType) (pred : String) :
    __kayo_fn_type_holds_fuel (__k + 1) t pred = KayoProg.run (__kayo_body_type_holds t pred) (runFuel kayo_type_holds_step __k) := by
  unfold __kayo_fn_type_holds_fuel
  rw [type_holds_raw_succ]
  cases KayoProg.run (__kayo_body_type_holds t pred) (runFuel kayo_type_holds_step __k) <;> rfl

theorem type_holds_dispatch (__k : Nat) (t : KType) (pred : String) :
    runFuel kayo_type_holds_step __k (.call_type_holds t pred) = tagOutcome kayo_type_holdsOut.ret_type_holds (__kayo_fn_type_holds_fuel __k t pred) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_holds_raw_succ, type_holds_succ]

theorem type_holds_return_tag (__k : Nat) (t : KType) (pred : String) (__out : kayo_type_holdsOut)
    (__h : runFuel kayo_type_holds_step __k (.call_type_holds t pred) = .ok __out) :
    ∃ __v : Bool, __out = .ret_type_holds __v ∧ __kayo_fn_type_holds_fuel __k t pred = .ok __v := by
  rw [type_holds_dispatch] at __h
  cases __r : __kayo_fn_type_holds_fuel __k t pred <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_holds_request_eval {ε : Type} (__k : Nat) (t : KType) (pred : String) :
    KayoProg.eval (__kayo_req_type_holds (ε := ε) t pred) (runFuel kayo_type_holds_step __k) =
      match __kayo_fn_type_holds_fuel __k t pred with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_holds KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_holds_dispatch]
  cases __kayo_fn_type_holds_fuel __k t pred <;> rfl

theorem type_holds_request_run (__k : Nat) (t : KType) (pred : String) :
    KayoProg.run (__kayo_req_type_holds (ε := Empty) t pred) (runFuel kayo_type_holds_step __k) = __kayo_fn_type_holds_fuel __k t pred := by
  unfold KayoProg.run
  rw [type_holds_request_eval]
  cases __kayo_fn_type_holds_fuel __k t pred <;> rfl


theorem v2_nat_fits_zero (t : KType) :
    __kayo_fn_v2_nat_fits_fuel 0 t = .timeout := rfl

theorem v2_nat_fits_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_fits_step (__k + 1) (.call_v2_nat_fits t) =
      tagOutcome kayo_v2_nat_fitsOut.ret_v2_nat_fits (KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) kayo_v2_nat_fitsOut.ret_v2_nat_fits

theorem v2_nat_fits_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_nat_fits_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) := by
  unfold __kayo_fn_v2_nat_fits_fuel
  rw [v2_nat_fits_raw_succ]
  cases KayoProg.run (__kayo_body_v2_nat_fits t) (runFuel kayo_v2_nat_fits_step __k) <;> rfl

theorem v2_nat_fits_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_nat_fits_step __k (.call_v2_nat_fits t) = tagOutcome kayo_v2_nat_fitsOut.ret_v2_nat_fits (__kayo_fn_v2_nat_fits_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_nat_fits_raw_succ, v2_nat_fits_succ]

theorem v2_nat_fits_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_nat_fitsOut)
    (__h : runFuel kayo_v2_nat_fits_step __k (.call_v2_nat_fits t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_nat_fits __v ∧ __kayo_fn_v2_nat_fits_fuel __k t = .ok __v := by
  rw [v2_nat_fits_dispatch] at __h
  cases __r : __kayo_fn_v2_nat_fits_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_nat_fits_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_nat_fits (ε := ε) t) (runFuel kayo_v2_nat_fits_step __k) =
      match __kayo_fn_v2_nat_fits_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_nat_fits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_nat_fits_dispatch]
  cases __kayo_fn_v2_nat_fits_fuel __k t <;> rfl

theorem v2_nat_fits_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_nat_fits (ε := Empty) t) (runFuel kayo_v2_nat_fits_step __k) = __kayo_fn_v2_nat_fits_fuel __k t := by
  unfold KayoProg.run
  rw [v2_nat_fits_request_eval]
  cases __kayo_fn_v2_nat_fits_fuel __k t <;> rfl


end KayoSpec
