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

theorem v2_rule_names_zero (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel 0 r acc = .timeout := rfl

theorem v2_rule_names_raw_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step (__k + 1) (.call_v2_rule_names r acc) =
      tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) kayo_v2_rule_namesOut.ret_v2_rule_names

theorem v2_rule_names_succ (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    __kayo_fn_v2_rule_names_fuel (__k + 1) r acc = KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) := by
  unfold __kayo_fn_v2_rule_names_fuel
  rw [v2_rule_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_rule_names r acc) (runFuel kayo_v2_rule_names_step __k) <;> rfl

theorem v2_rule_names_dispatch (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = tagOutcome kayo_v2_rule_namesOut.ret_v2_rule_names (__kayo_fn_v2_rule_names_fuel __k r acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_rule_names_raw_succ, v2_rule_names_succ]

theorem v2_rule_names_return_tag (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) (__out : kayo_v2_rule_namesOut)
    (__h : runFuel kayo_v2_rule_names_step __k (.call_v2_rule_names r acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_rule_names __v ∧ __kayo_fn_v2_rule_names_fuel __k r acc = .ok __v := by
  rw [v2_rule_names_dispatch] at __h
  cases __r : __kayo_fn_v2_rule_names_fuel __k r acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_rule_names_request_eval {ε : Type} (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_rule_names (ε := ε) r acc) (runFuel kayo_v2_rule_names_step __k) =
      match __kayo_fn_v2_rule_names_fuel __k r acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_rule_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_rule_names_dispatch]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl

theorem v2_rule_names_request_run (__k : Nat) (r : KRuleDecl) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_rule_names (ε := Empty) r acc) (runFuel kayo_v2_rule_names_step __k) = __kayo_fn_v2_rule_names_fuel __k r acc := by
  unfold KayoProg.run
  rw [v2_rule_names_request_eval]
  cases __kayo_fn_v2_rule_names_fuel __k r acc <;> rfl


theorem tape_types_zero (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_tape_types_fuel 0 ts env seen = .timeout := rfl

theorem tape_types_raw_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_tape_types_step (__k + 1) (.call_tape_types ts env seen) =
      tagOutcome kayo_tape_typesOut.ret_tape_types (KayoProg.run (__kayo_body_tape_types ts env seen) (runFuel kayo_tape_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_tape_types ts env seen) (runFuel kayo_tape_types_step __k) kayo_tape_typesOut.ret_tape_types

theorem tape_types_succ (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    __kayo_fn_tape_types_fuel (__k + 1) ts env seen = KayoProg.run (__kayo_body_tape_types ts env seen) (runFuel kayo_tape_types_step __k) := by
  unfold __kayo_fn_tape_types_fuel
  rw [tape_types_raw_succ]
  cases KayoProg.run (__kayo_body_tape_types ts env seen) (runFuel kayo_tape_types_step __k) <;> rfl

theorem tape_types_dispatch (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    runFuel kayo_tape_types_step __k (.call_tape_types ts env seen) = tagOutcome kayo_tape_typesOut.ret_tape_types (__kayo_fn_tape_types_fuel __k ts env seen) := by
  cases __k with
  | zero => rfl
  | succ k => rw [tape_types_raw_succ, tape_types_succ]

theorem tape_types_return_tag (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) (__out : kayo_tape_typesOut)
    (__h : runFuel kayo_tape_types_step __k (.call_tape_types ts env seen) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_tape_types __v ∧ __kayo_fn_tape_types_fuel __k ts env seen = .ok __v := by
  rw [tape_types_dispatch] at __h
  cases __r : __kayo_fn_tape_types_fuel __k ts env seen <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem tape_types_request_eval {ε : Type} (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.eval (__kayo_req_tape_types (ε := ε) ts env seen) (runFuel kayo_tape_types_step __k) =
      match __kayo_fn_tape_types_fuel __k ts env seen with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_tape_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, tape_types_dispatch]
  cases __kayo_fn_tape_types_fuel __k ts env seen <;> rfl

theorem tape_types_request_run (__k : Nat) (ts : (List KTapeDecl)) (env : CheckEnv) (seen : (KayoSet String)) :
    KayoProg.run (__kayo_req_tape_types (ε := Empty) ts env seen) (runFuel kayo_tape_types_step __k) = __kayo_fn_tape_types_fuel __k ts env seen := by
  unfold KayoProg.run
  rw [tape_types_request_eval]
  cases __kayo_fn_tape_types_fuel __k ts env seen <;> rfl


theorem v2_args_match_zero (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_args_match_fuel 0 ps args consts = .timeout := rfl

theorem v2_args_match_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_args_match_step (__k + 1) (.call_v2_args_match ps args consts) =
      tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) kayo_v2_args_matchOut.ret_v2_args_match

theorem v2_args_match_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    __kayo_fn_v2_args_match_fuel (__k + 1) ps args consts = KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) := by
  unfold __kayo_fn_v2_args_match_fuel
  rw [v2_args_match_raw_succ]
  cases KayoProg.run (__kayo_body_v2_args_match ps args consts) (runFuel kayo_v2_args_match_step __k) <;> rfl

theorem v2_args_match_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = tagOutcome kayo_v2_args_matchOut.ret_v2_args_match (__kayo_fn_v2_args_match_fuel __k ps args consts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_args_match_raw_succ, v2_args_match_succ]

theorem v2_args_match_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) (__out : kayo_v2_args_matchOut)
    (__h : runFuel kayo_v2_args_match_step __k (.call_v2_args_match ps args consts) = .ok __out) :
    ∃ __v : Bool, __out = .ret_v2_args_match __v ∧ __kayo_fn_v2_args_match_fuel __k ps args consts = .ok __v := by
  rw [v2_args_match_dispatch] at __h
  cases __r : __kayo_fn_v2_args_match_fuel __k ps args consts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_args_match_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_v2_args_match (ε := ε) ps args consts) (runFuel kayo_v2_args_match_step __k) =
      match __kayo_fn_v2_args_match_fuel __k ps args consts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_args_match KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_args_match_dispatch]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl

theorem v2_args_match_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (consts : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_v2_args_match (ε := Empty) ps args consts) (runFuel kayo_v2_args_match_step __k) = __kayo_fn_v2_args_match_fuel __k ps args consts := by
  unfold KayoProg.run
  rw [v2_args_match_request_eval]
  cases __kayo_fn_v2_args_match_fuel __k ps args consts <;> rfl


end KayoSpec
