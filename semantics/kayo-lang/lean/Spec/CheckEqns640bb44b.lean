module
public import Spec.Check

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem check_grammar_rhs_types_zero (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_rhs_types_fuel 0 rhs caps env = .timeout := rfl

theorem check_grammar_rhs_types_raw_succ (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_rhs_types_step (__k + 1) (.call_check_grammar_rhs_types rhs caps env) =
      tagOutcome kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types (KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types

theorem check_grammar_rhs_types_succ (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    __kayo_fn_check_grammar_rhs_types_fuel (__k + 1) rhs caps env = KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) := by
  unfold __kayo_fn_check_grammar_rhs_types_fuel
  rw [check_grammar_rhs_types_raw_succ]
  cases KayoProg.run (__kayo_body_check_grammar_rhs_types rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) <;> rfl

theorem check_grammar_rhs_types_dispatch (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    runFuel kayo_check_grammar_rhs_types_step __k (.call_check_grammar_rhs_types rhs caps env) = tagOutcome kayo_check_grammar_rhs_typesOut.ret_check_grammar_rhs_types (__kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env) := by
  cases __k with
  | zero => rfl
  | succ k => rw [check_grammar_rhs_types_raw_succ, check_grammar_rhs_types_succ]

theorem check_grammar_rhs_types_return_tag (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) (__out : kayo_check_grammar_rhs_typesOut)
    (__h : runFuel kayo_check_grammar_rhs_types_step __k (.call_check_grammar_rhs_types rhs caps env) = .ok __out) :
    ∃ __v : (Except String Unit), __out = .ret_check_grammar_rhs_types __v ∧ __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env = .ok __v := by
  rw [check_grammar_rhs_types_dispatch] at __h
  cases __r : __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem check_grammar_rhs_types_request_eval {ε : Type} (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.eval (__kayo_req_check_grammar_rhs_types (ε := ε) rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) =
      match __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_check_grammar_rhs_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, check_grammar_rhs_types_dispatch]
  cases __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rfl

theorem check_grammar_rhs_types_request_run (__k : Nat) (rhs : KGrammarRhs) (caps : (KayoMap String KType)) (env : CheckEnv) :
    KayoProg.run (__kayo_req_check_grammar_rhs_types (ε := Empty) rhs caps env) (runFuel kayo_check_grammar_rhs_types_step __k) = __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env := by
  unfold KayoProg.run
  rw [check_grammar_rhs_types_request_eval]
  cases __kayo_fn_check_grammar_rhs_types_fuel __k rhs caps env <;> rfl


theorem v2_eval_nat_list_zero (ts : KTypeList) :
    __kayo_fn_v2_eval_nat_list_fuel 0 ts = .timeout := rfl

theorem v2_eval_nat_list_raw_succ (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_eval_nat_list_step (__k + 1) (.call_v2_eval_nat_list ts) =
      tagOutcome kayo_v2_eval_nat_listOut.ret_v2_eval_nat_list (KayoProg.run (__kayo_body_v2_eval_nat_list ts) (runFuel kayo_v2_eval_nat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_eval_nat_list ts) (runFuel kayo_v2_eval_nat_list_step __k) kayo_v2_eval_nat_listOut.ret_v2_eval_nat_list

theorem v2_eval_nat_list_succ (__k : Nat) (ts : KTypeList) :
    __kayo_fn_v2_eval_nat_list_fuel (__k + 1) ts = KayoProg.run (__kayo_body_v2_eval_nat_list ts) (runFuel kayo_v2_eval_nat_list_step __k) := by
  unfold __kayo_fn_v2_eval_nat_list_fuel
  rw [v2_eval_nat_list_raw_succ]
  cases KayoProg.run (__kayo_body_v2_eval_nat_list ts) (runFuel kayo_v2_eval_nat_list_step __k) <;> rfl

theorem v2_eval_nat_list_dispatch (__k : Nat) (ts : KTypeList) :
    runFuel kayo_v2_eval_nat_list_step __k (.call_v2_eval_nat_list ts) = tagOutcome kayo_v2_eval_nat_listOut.ret_v2_eval_nat_list (__kayo_fn_v2_eval_nat_list_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_eval_nat_list_raw_succ, v2_eval_nat_list_succ]

theorem v2_eval_nat_list_return_tag (__k : Nat) (ts : KTypeList) (__out : kayo_v2_eval_nat_listOut)
    (__h : runFuel kayo_v2_eval_nat_list_step __k (.call_v2_eval_nat_list ts) = .ok __out) :
    ∃ __v : KTypeList, __out = .ret_v2_eval_nat_list __v ∧ __kayo_fn_v2_eval_nat_list_fuel __k ts = .ok __v := by
  rw [v2_eval_nat_list_dispatch] at __h
  cases __r : __kayo_fn_v2_eval_nat_list_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_eval_nat_list_request_eval {ε : Type} (__k : Nat) (ts : KTypeList) :
    KayoProg.eval (__kayo_req_v2_eval_nat_list (ε := ε) ts) (runFuel kayo_v2_eval_nat_list_step __k) =
      match __kayo_fn_v2_eval_nat_list_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_eval_nat_list KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_eval_nat_list_dispatch]
  cases __kayo_fn_v2_eval_nat_list_fuel __k ts <;> rfl

theorem v2_eval_nat_list_request_run (__k : Nat) (ts : KTypeList) :
    KayoProg.run (__kayo_req_v2_eval_nat_list (ε := Empty) ts) (runFuel kayo_v2_eval_nat_list_step __k) = __kayo_fn_v2_eval_nat_list_fuel __k ts := by
  unfold KayoProg.run
  rw [v2_eval_nat_list_request_eval]
  cases __kayo_fn_v2_eval_nat_list_fuel __k ts <;> rfl


theorem v2_eval_nats_zero (t : KType) :
    __kayo_fn_v2_eval_nats_fuel 0 t = .timeout := rfl

theorem v2_eval_nats_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_v2_eval_nat_list_step (__k + 1) (.call_v2_eval_nats t) =
      tagOutcome kayo_v2_eval_nat_listOut.ret_v2_eval_nats (KayoProg.run (__kayo_body_v2_eval_nats t) (runFuel kayo_v2_eval_nat_list_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_eval_nats t) (runFuel kayo_v2_eval_nat_list_step __k) kayo_v2_eval_nat_listOut.ret_v2_eval_nats

theorem v2_eval_nats_succ (__k : Nat) (t : KType) :
    __kayo_fn_v2_eval_nats_fuel (__k + 1) t = KayoProg.run (__kayo_body_v2_eval_nats t) (runFuel kayo_v2_eval_nat_list_step __k) := by
  unfold __kayo_fn_v2_eval_nats_fuel
  rw [v2_eval_nats_raw_succ]
  cases KayoProg.run (__kayo_body_v2_eval_nats t) (runFuel kayo_v2_eval_nat_list_step __k) <;> rfl

theorem v2_eval_nats_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_v2_eval_nat_list_step __k (.call_v2_eval_nats t) = tagOutcome kayo_v2_eval_nat_listOut.ret_v2_eval_nats (__kayo_fn_v2_eval_nats_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_eval_nats_raw_succ, v2_eval_nats_succ]

theorem v2_eval_nats_return_tag (__k : Nat) (t : KType) (__out : kayo_v2_eval_nat_listOut)
    (__h : runFuel kayo_v2_eval_nat_list_step __k (.call_v2_eval_nats t) = .ok __out) :
    ∃ __v : KType, __out = .ret_v2_eval_nats __v ∧ __kayo_fn_v2_eval_nats_fuel __k t = .ok __v := by
  rw [v2_eval_nats_dispatch] at __h
  cases __r : __kayo_fn_v2_eval_nats_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_eval_nats_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_v2_eval_nats (ε := ε) t) (runFuel kayo_v2_eval_nat_list_step __k) =
      match __kayo_fn_v2_eval_nats_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_eval_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_eval_nats_dispatch]
  cases __kayo_fn_v2_eval_nats_fuel __k t <;> rfl

theorem v2_eval_nats_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_v2_eval_nats (ε := Empty) t) (runFuel kayo_v2_eval_nat_list_step __k) = __kayo_fn_v2_eval_nats_fuel __k t := by
  unfold KayoProg.run
  rw [v2_eval_nats_request_eval]
  cases __kayo_fn_v2_eval_nats_fuel __k t <;> rfl


theorem find_variant_tuple_types_zero (vs : (List KVariantDecl)) (vn : String) :
    __kayo_fn_find_variant_tuple_types_fuel 0 vs vn = .timeout := rfl

theorem find_variant_tuple_types_raw_succ (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    runFuel kayo_find_variant_tuple_types_step (__k + 1) (.call_find_variant_tuple_types vs vn) =
      tagOutcome kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types (KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types

theorem find_variant_tuple_types_succ (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    __kayo_fn_find_variant_tuple_types_fuel (__k + 1) vs vn = KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) := by
  unfold __kayo_fn_find_variant_tuple_types_fuel
  rw [find_variant_tuple_types_raw_succ]
  cases KayoProg.run (__kayo_body_find_variant_tuple_types vs vn) (runFuel kayo_find_variant_tuple_types_step __k) <;> rfl

theorem find_variant_tuple_types_dispatch (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    runFuel kayo_find_variant_tuple_types_step __k (.call_find_variant_tuple_types vs vn) = tagOutcome kayo_find_variant_tuple_typesOut.ret_find_variant_tuple_types (__kayo_fn_find_variant_tuple_types_fuel __k vs vn) := by
  cases __k with
  | zero => rfl
  | succ k => rw [find_variant_tuple_types_raw_succ, find_variant_tuple_types_succ]

theorem find_variant_tuple_types_return_tag (__k : Nat) (vs : (List KVariantDecl)) (vn : String) (__out : kayo_find_variant_tuple_typesOut)
    (__h : runFuel kayo_find_variant_tuple_types_step __k (.call_find_variant_tuple_types vs vn) = .ok __out) :
    ∃ __v : (Option (List KType)), __out = .ret_find_variant_tuple_types __v ∧ __kayo_fn_find_variant_tuple_types_fuel __k vs vn = .ok __v := by
  rw [find_variant_tuple_types_dispatch] at __h
  cases __r : __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem find_variant_tuple_types_request_eval {ε : Type} (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    KayoProg.eval (__kayo_req_find_variant_tuple_types (ε := ε) vs vn) (runFuel kayo_find_variant_tuple_types_step __k) =
      match __kayo_fn_find_variant_tuple_types_fuel __k vs vn with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_find_variant_tuple_types KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, find_variant_tuple_types_dispatch]
  cases __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rfl

theorem find_variant_tuple_types_request_run (__k : Nat) (vs : (List KVariantDecl)) (vn : String) :
    KayoProg.run (__kayo_req_find_variant_tuple_types (ε := Empty) vs vn) (runFuel kayo_find_variant_tuple_types_step __k) = __kayo_fn_find_variant_tuple_types_fuel __k vs vn := by
  unfold KayoProg.run
  rw [find_variant_tuple_types_request_eval]
  cases __kayo_fn_find_variant_tuple_types_fuel __k vs vn <;> rfl


theorem v2_type_names_zero (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel 0 t acc = .timeout := rfl

theorem v2_type_names_raw_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step (__k + 1) (.call_v2_type_names t acc) =
      tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) kayo_v2_type_namesOut.ret_v2_type_names

theorem v2_type_names_succ (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    __kayo_fn_v2_type_names_fuel (__k + 1) t acc = KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) := by
  unfold __kayo_fn_v2_type_names_fuel
  rw [v2_type_names_raw_succ]
  cases KayoProg.run (__kayo_body_v2_type_names t acc) (runFuel kayo_v2_type_names_step __k) <;> rfl

theorem v2_type_names_dispatch (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = tagOutcome kayo_v2_type_namesOut.ret_v2_type_names (__kayo_fn_v2_type_names_fuel __k t acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [v2_type_names_raw_succ, v2_type_names_succ]

theorem v2_type_names_return_tag (__k : Nat) (t : KType) (acc : (KayoSet String)) (__out : kayo_v2_type_namesOut)
    (__h : runFuel kayo_v2_type_names_step __k (.call_v2_type_names t acc) = .ok __out) :
    ∃ __v : (KayoSet String), __out = .ret_v2_type_names __v ∧ __kayo_fn_v2_type_names_fuel __k t acc = .ok __v := by
  rw [v2_type_names_dispatch] at __h
  cases __r : __kayo_fn_v2_type_names_fuel __k t acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem v2_type_names_request_eval {ε : Type} (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.eval (__kayo_req_v2_type_names (ε := ε) t acc) (runFuel kayo_v2_type_names_step __k) =
      match __kayo_fn_v2_type_names_fuel __k t acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_v2_type_names KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, v2_type_names_dispatch]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl

theorem v2_type_names_request_run (__k : Nat) (t : KType) (acc : (KayoSet String)) :
    KayoProg.run (__kayo_req_v2_type_names (ε := Empty) t acc) (runFuel kayo_v2_type_names_step __k) = __kayo_fn_v2_type_names_fuel __k t acc := by
  unfold KayoProg.run
  rw [v2_type_names_request_eval]
  cases __kayo_fn_v2_type_names_fuel __k t acc <;> rfl


end KayoSpec
