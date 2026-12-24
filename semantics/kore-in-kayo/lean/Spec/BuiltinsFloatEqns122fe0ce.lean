module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem codes_text_zero (cs : (List Int)) (acc : String) :
    __kayo_fn_codes_text_fuel 0 cs acc = .timeout := rfl

theorem codes_text_raw_succ (__k : Nat) (cs : (List Int)) (acc : String) :
    runFuel kayo_codes_text_step (__k + 1) (.call_codes_text cs acc) =
      tagOutcome kayo_codes_textOut.ret_codes_text (KayoProg.run (__kayo_body_codes_text cs acc) (runFuel kayo_codes_text_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_codes_text cs acc) (runFuel kayo_codes_text_step __k) kayo_codes_textOut.ret_codes_text

theorem codes_text_succ (__k : Nat) (cs : (List Int)) (acc : String) :
    __kayo_fn_codes_text_fuel (__k + 1) cs acc = KayoProg.run (__kayo_body_codes_text cs acc) (runFuel kayo_codes_text_step __k) := by
  unfold __kayo_fn_codes_text_fuel
  rw [codes_text_raw_succ]
  cases KayoProg.run (__kayo_body_codes_text cs acc) (runFuel kayo_codes_text_step __k) <;> rfl

theorem codes_text_dispatch (__k : Nat) (cs : (List Int)) (acc : String) :
    runFuel kayo_codes_text_step __k (.call_codes_text cs acc) = tagOutcome kayo_codes_textOut.ret_codes_text (__kayo_fn_codes_text_fuel __k cs acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [codes_text_raw_succ, codes_text_succ]

theorem codes_text_return_tag (__k : Nat) (cs : (List Int)) (acc : String) (__out : kayo_codes_textOut)
    (__h : runFuel kayo_codes_text_step __k (.call_codes_text cs acc) = .ok __out) :
    ∃ __v : (Option String), __out = .ret_codes_text __v ∧ __kayo_fn_codes_text_fuel __k cs acc = .ok __v := by
  rw [codes_text_dispatch] at __h
  cases __r : __kayo_fn_codes_text_fuel __k cs acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem codes_text_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (acc : String) :
    KayoProg.eval (__kayo_req_codes_text (ε := ε) cs acc) (runFuel kayo_codes_text_step __k) =
      match __kayo_fn_codes_text_fuel __k cs acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_codes_text KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, codes_text_dispatch]
  cases __kayo_fn_codes_text_fuel __k cs acc <;> rfl

theorem codes_text_request_run (__k : Nat) (cs : (List Int)) (acc : String) :
    KayoProg.run (__kayo_req_codes_text (ε := Empty) cs acc) (runFuel kayo_codes_text_step __k) = __kayo_fn_codes_text_fuel __k cs acc := by
  unfold KayoProg.run
  rw [codes_text_request_eval]
  cases __kayo_fn_codes_text_fuel __k cs acc <;> rfl


theorem odd_part_zero (m : Int) (k : Int) :
    __kayo_fn_odd_part_fuel 0 m k = .timeout := rfl

theorem odd_part_raw_succ (__k : Nat) (m : Int) (k : Int) :
    runFuel kayo_odd_part_step (__k + 1) (.call_odd_part m k) =
      tagOutcome kayo_odd_partOut.ret_odd_part (KayoProg.run (__kayo_body_odd_part m k) (runFuel kayo_odd_part_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_odd_part m k) (runFuel kayo_odd_part_step __k) kayo_odd_partOut.ret_odd_part

theorem odd_part_succ (__k : Nat) (m : Int) (k : Int) :
    __kayo_fn_odd_part_fuel (__k + 1) m k = KayoProg.run (__kayo_body_odd_part m k) (runFuel kayo_odd_part_step __k) := by
  unfold __kayo_fn_odd_part_fuel
  rw [odd_part_raw_succ]
  cases KayoProg.run (__kayo_body_odd_part m k) (runFuel kayo_odd_part_step __k) <;> rfl

theorem odd_part_dispatch (__k : Nat) (m : Int) (k : Int) :
    runFuel kayo_odd_part_step __k (.call_odd_part m k) = tagOutcome kayo_odd_partOut.ret_odd_part (__kayo_fn_odd_part_fuel __k m k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [odd_part_raw_succ, odd_part_succ]

theorem odd_part_return_tag (__k : Nat) (m : Int) (k : Int) (__out : kayo_odd_partOut)
    (__h : runFuel kayo_odd_part_step __k (.call_odd_part m k) = .ok __out) :
    ∃ __v : (Int × Int), __out = .ret_odd_part __v ∧ __kayo_fn_odd_part_fuel __k m k = .ok __v := by
  rw [odd_part_dispatch] at __h
  cases __r : __kayo_fn_odd_part_fuel __k m k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem odd_part_request_eval {ε : Type} (__k : Nat) (m : Int) (k : Int) :
    KayoProg.eval (__kayo_req_odd_part (ε := ε) m k) (runFuel kayo_odd_part_step __k) =
      match __kayo_fn_odd_part_fuel __k m k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_odd_part KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, odd_part_dispatch]
  cases __kayo_fn_odd_part_fuel __k m k <;> rfl

theorem odd_part_request_run (__k : Nat) (m : Int) (k : Int) :
    KayoProg.run (__kayo_req_odd_part (ε := Empty) m k) (runFuel kayo_odd_part_step __k) = __kayo_fn_odd_part_fuel __k m k := by
  unfold KayoProg.run
  rw [odd_part_request_eval]
  cases __kayo_fn_odd_part_fuel __k m k <;> rfl


theorem char_index_zero (c : Int) (i : UInt64) :
    __kayo_fn_char_index_fuel 0 c i = .timeout := rfl

theorem char_index_raw_succ (__k : Nat) (c : Int) (i : UInt64) :
    runFuel kayo_char_index_step (__k + 1) (.call_char_index c i) =
      tagOutcome kayo_char_indexOut.ret_char_index (KayoProg.run (__kayo_body_char_index c i) (runFuel kayo_char_index_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_char_index c i) (runFuel kayo_char_index_step __k) kayo_char_indexOut.ret_char_index

theorem char_index_succ (__k : Nat) (c : Int) (i : UInt64) :
    __kayo_fn_char_index_fuel (__k + 1) c i = KayoProg.run (__kayo_body_char_index c i) (runFuel kayo_char_index_step __k) := by
  unfold __kayo_fn_char_index_fuel
  rw [char_index_raw_succ]
  cases KayoProg.run (__kayo_body_char_index c i) (runFuel kayo_char_index_step __k) <;> rfl

theorem char_index_dispatch (__k : Nat) (c : Int) (i : UInt64) :
    runFuel kayo_char_index_step __k (.call_char_index c i) = tagOutcome kayo_char_indexOut.ret_char_index (__kayo_fn_char_index_fuel __k c i) := by
  cases __k with
  | zero => rfl
  | succ k => rw [char_index_raw_succ, char_index_succ]

theorem char_index_return_tag (__k : Nat) (c : Int) (i : UInt64) (__out : kayo_char_indexOut)
    (__h : runFuel kayo_char_index_step __k (.call_char_index c i) = .ok __out) :
    ∃ __v : (Option UInt64), __out = .ret_char_index __v ∧ __kayo_fn_char_index_fuel __k c i = .ok __v := by
  rw [char_index_dispatch] at __h
  cases __r : __kayo_fn_char_index_fuel __k c i <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem char_index_request_eval {ε : Type} (__k : Nat) (c : Int) (i : UInt64) :
    KayoProg.eval (__kayo_req_char_index (ε := ε) c i) (runFuel kayo_char_index_step __k) =
      match __kayo_fn_char_index_fuel __k c i with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_char_index KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, char_index_dispatch]
  cases __kayo_fn_char_index_fuel __k c i <;> rfl

theorem char_index_request_run (__k : Nat) (c : Int) (i : UInt64) :
    KayoProg.run (__kayo_req_char_index (ε := Empty) c i) (runFuel kayo_char_index_step __k) = __kayo_fn_char_index_fuel __k c i := by
  unfold KayoProg.run
  rw [char_index_request_eval]
  cases __kayo_fn_char_index_fuel __k c i <;> rfl


theorem respell_float_args_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_respell_float_args_fuel 0 th p = .timeout := rfl

theorem respell_float_args_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_respell_float_args_step (__k + 1) (.call_respell_float_args th p) =
      tagOutcome kayo_respell_float_argsOut.ret_respell_float_args (KayoProg.run (__kayo_body_respell_float_args th p) (runFuel kayo_respell_float_args_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_respell_float_args th p) (runFuel kayo_respell_float_args_step __k) kayo_respell_float_argsOut.ret_respell_float_args

theorem respell_float_args_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_respell_float_args_fuel (__k + 1) th p = KayoProg.run (__kayo_body_respell_float_args th p) (runFuel kayo_respell_float_args_step __k) := by
  unfold __kayo_fn_respell_float_args_fuel
  rw [respell_float_args_raw_succ]
  cases KayoProg.run (__kayo_body_respell_float_args th p) (runFuel kayo_respell_float_args_step __k) <;> rfl

theorem respell_float_args_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_respell_float_args_step __k (.call_respell_float_args th p) = tagOutcome kayo_respell_float_argsOut.ret_respell_float_args (__kayo_fn_respell_float_args_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [respell_float_args_raw_succ, respell_float_args_succ]

theorem respell_float_args_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_respell_float_argsOut)
    (__h : runFuel kayo_respell_float_args_step __k (.call_respell_float_args th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_respell_float_args __v ∧ __kayo_fn_respell_float_args_fuel __k th p = .ok __v := by
  rw [respell_float_args_dispatch] at __h
  cases __r : __kayo_fn_respell_float_args_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem respell_float_args_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_respell_float_args (ε := ε) th p) (runFuel kayo_respell_float_args_step __k) =
      match __kayo_fn_respell_float_args_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_respell_float_args KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, respell_float_args_dispatch]
  cases __kayo_fn_respell_float_args_fuel __k th p <;> rfl

theorem respell_float_args_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_respell_float_args (ε := Empty) th p) (runFuel kayo_respell_float_args_step __k) = __kayo_fn_respell_float_args_fuel __k th p := by
  unfold KayoProg.run
  rw [respell_float_args_request_eval]
  cases __kayo_fn_respell_float_args_fuel __k th p <;> rfl


theorem atan_inv_sum_zero (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_atan_inv_sum_fuel 0 q fuel k p s = .timeout := rfl

theorem atan_inv_sum_raw_succ (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_atan_inv_sum_step (__k + 1) (.call_atan_inv_sum q fuel k p s) =
      tagOutcome kayo_atan_inv_sumOut.ret_atan_inv_sum (KayoProg.run (__kayo_body_atan_inv_sum q fuel k p s) (runFuel kayo_atan_inv_sum_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_atan_inv_sum q fuel k p s) (runFuel kayo_atan_inv_sum_step __k) kayo_atan_inv_sumOut.ret_atan_inv_sum

theorem atan_inv_sum_succ (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    __kayo_fn_atan_inv_sum_fuel (__k + 1) q fuel k p s = KayoProg.run (__kayo_body_atan_inv_sum q fuel k p s) (runFuel kayo_atan_inv_sum_step __k) := by
  unfold __kayo_fn_atan_inv_sum_fuel
  rw [atan_inv_sum_raw_succ]
  cases KayoProg.run (__kayo_body_atan_inv_sum q fuel k p s) (runFuel kayo_atan_inv_sum_step __k) <;> rfl

theorem atan_inv_sum_dispatch (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    runFuel kayo_atan_inv_sum_step __k (.call_atan_inv_sum q fuel k p s) = tagOutcome kayo_atan_inv_sumOut.ret_atan_inv_sum (__kayo_fn_atan_inv_sum_fuel __k q fuel k p s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [atan_inv_sum_raw_succ, atan_inv_sum_succ]

theorem atan_inv_sum_return_tag (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) (__out : kayo_atan_inv_sumOut)
    (__h : runFuel kayo_atan_inv_sum_step __k (.call_atan_inv_sum q fuel k p s) = .ok __out) :
    ∃ __v : (Int × (Int × Int)), __out = .ret_atan_inv_sum __v ∧ __kayo_fn_atan_inv_sum_fuel __k q fuel k p s = .ok __v := by
  rw [atan_inv_sum_dispatch] at __h
  cases __r : __kayo_fn_atan_inv_sum_fuel __k q fuel k p s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem atan_inv_sum_request_eval {ε : Type} (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.eval (__kayo_req_atan_inv_sum (ε := ε) q fuel k p s) (runFuel kayo_atan_inv_sum_step __k) =
      match __kayo_fn_atan_inv_sum_fuel __k q fuel k p s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_atan_inv_sum KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, atan_inv_sum_dispatch]
  cases __kayo_fn_atan_inv_sum_fuel __k q fuel k p s <;> rfl

theorem atan_inv_sum_request_run (__k : Nat) (q : Int) (fuel : Int) (k : Int) (p : Int) (s : Int) :
    KayoProg.run (__kayo_req_atan_inv_sum (ε := Empty) q fuel k p s) (runFuel kayo_atan_inv_sum_step __k) = __kayo_fn_atan_inv_sum_fuel __k q fuel k p s := by
  unfold KayoProg.run
  rw [atan_inv_sum_request_eval]
  cases __kayo_fn_atan_inv_sum_fuel __k q fuel k p s <;> rfl


end KayoSpec
