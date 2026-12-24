module
public import Spec.BuiltinsJson

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem member_class_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_member_class_fuel 0 th p = .timeout := rfl

theorem member_class_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_member_class_step (__k + 1) (.call_member_class th p) =
      tagOutcome kayo_member_classOut.ret_member_class (KayoProg.run (__kayo_body_member_class th p) (runFuel kayo_member_class_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_member_class th p) (runFuel kayo_member_class_step __k) kayo_member_classOut.ret_member_class

theorem member_class_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_member_class_fuel (__k + 1) th p = KayoProg.run (__kayo_body_member_class th p) (runFuel kayo_member_class_step __k) := by
  unfold __kayo_fn_member_class_fuel
  rw [member_class_raw_succ]
  cases KayoProg.run (__kayo_body_member_class th p) (runFuel kayo_member_class_step __k) <;> rfl

theorem member_class_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_member_class_step __k (.call_member_class th p) = tagOutcome kayo_member_classOut.ret_member_class (__kayo_fn_member_class_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [member_class_raw_succ, member_class_succ]

theorem member_class_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_member_classOut)
    (__h : runFuel kayo_member_class_step __k (.call_member_class th p) = .ok __out) :
    ∃ __v : Int, __out = .ret_member_class __v ∧ __kayo_fn_member_class_fuel __k th p = .ok __v := by
  rw [member_class_dispatch] at __h
  cases __r : __kayo_fn_member_class_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem member_class_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_member_class (ε := ε) th p) (runFuel kayo_member_class_step __k) =
      match __kayo_fn_member_class_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_member_class KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, member_class_dispatch]
  cases __kayo_fn_member_class_fuel __k th p <;> rfl

theorem member_class_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_member_class (ε := Empty) th p) (runFuel kayo_member_class_step __k) = __kayo_fn_member_class_fuel __k th p := by
  unfold KayoProg.run
  rw [member_class_request_eval]
  cases __kayo_fn_member_class_fuel __k th p <;> rfl


theorem items_class_zero (th : Theory) (object : Bool) (p : KorePattern) :
    __kayo_fn_items_class_fuel 0 th object p = .timeout := rfl

theorem items_class_raw_succ (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) :
    runFuel kayo_member_class_step (__k + 1) (.call_items_class th object p) =
      tagOutcome kayo_member_classOut.ret_items_class (KayoProg.run (__kayo_body_items_class th object p) (runFuel kayo_member_class_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_items_class th object p) (runFuel kayo_member_class_step __k) kayo_member_classOut.ret_items_class

theorem items_class_succ (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) :
    __kayo_fn_items_class_fuel (__k + 1) th object p = KayoProg.run (__kayo_body_items_class th object p) (runFuel kayo_member_class_step __k) := by
  unfold __kayo_fn_items_class_fuel
  rw [items_class_raw_succ]
  cases KayoProg.run (__kayo_body_items_class th object p) (runFuel kayo_member_class_step __k) <;> rfl

theorem items_class_dispatch (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) :
    runFuel kayo_member_class_step __k (.call_items_class th object p) = tagOutcome kayo_member_classOut.ret_items_class (__kayo_fn_items_class_fuel __k th object p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [items_class_raw_succ, items_class_succ]

theorem items_class_return_tag (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) (__out : kayo_member_classOut)
    (__h : runFuel kayo_member_class_step __k (.call_items_class th object p) = .ok __out) :
    ∃ __v : Int, __out = .ret_items_class __v ∧ __kayo_fn_items_class_fuel __k th object p = .ok __v := by
  rw [items_class_dispatch] at __h
  cases __r : __kayo_fn_items_class_fuel __k th object p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem items_class_request_eval {ε : Type} (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) :
    KayoProg.eval (__kayo_req_items_class (ε := ε) th object p) (runFuel kayo_member_class_step __k) =
      match __kayo_fn_items_class_fuel __k th object p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_items_class KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, items_class_dispatch]
  cases __kayo_fn_items_class_fuel __k th object p <;> rfl

theorem items_class_request_run (__k : Nat) (th : Theory) (object : Bool) (p : KorePattern) :
    KayoProg.run (__kayo_req_items_class (ε := Empty) th object p) (runFuel kayo_member_class_step __k) = __kayo_fn_items_class_fuel __k th object p := by
  unfold KayoProg.run
  rw [items_class_request_eval]
  cases __kayo_fn_items_class_fuel __k th object p <;> rfl


theorem value_class_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_value_class_fuel 0 th p = .timeout := rfl

theorem value_class_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_member_class_step (__k + 1) (.call_value_class th p) =
      tagOutcome kayo_member_classOut.ret_value_class (KayoProg.run (__kayo_body_value_class th p) (runFuel kayo_member_class_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_value_class th p) (runFuel kayo_member_class_step __k) kayo_member_classOut.ret_value_class

theorem value_class_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_value_class_fuel (__k + 1) th p = KayoProg.run (__kayo_body_value_class th p) (runFuel kayo_member_class_step __k) := by
  unfold __kayo_fn_value_class_fuel
  rw [value_class_raw_succ]
  cases KayoProg.run (__kayo_body_value_class th p) (runFuel kayo_member_class_step __k) <;> rfl

theorem value_class_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_member_class_step __k (.call_value_class th p) = tagOutcome kayo_member_classOut.ret_value_class (__kayo_fn_value_class_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [value_class_raw_succ, value_class_succ]

theorem value_class_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_member_classOut)
    (__h : runFuel kayo_member_class_step __k (.call_value_class th p) = .ok __out) :
    ∃ __v : Int, __out = .ret_value_class __v ∧ __kayo_fn_value_class_fuel __k th p = .ok __v := by
  rw [value_class_dispatch] at __h
  cases __r : __kayo_fn_value_class_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem value_class_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_value_class (ε := ε) th p) (runFuel kayo_member_class_step __k) =
      match __kayo_fn_value_class_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_value_class KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, value_class_dispatch]
  cases __kayo_fn_value_class_fuel __k th p <;> rfl

theorem value_class_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_value_class (ε := Empty) th p) (runFuel kayo_member_class_step __k) = __kayo_fn_value_class_fuel __k th p := by
  unfold KayoProg.run
  rw [value_class_request_eval]
  cases __kayo_fn_value_class_fuel __k th p <;> rfl


theorem single_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_single_fuel 0 th p = .timeout := rfl

theorem single_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_single_step (__k + 1) (.call_single th p) =
      tagOutcome kayo_singleOut.ret_single (KayoProg.run (__kayo_body_single th p) (runFuel kayo_single_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_single th p) (runFuel kayo_single_step __k) kayo_singleOut.ret_single

theorem single_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_single_fuel (__k + 1) th p = KayoProg.run (__kayo_body_single th p) (runFuel kayo_single_step __k) := by
  unfold __kayo_fn_single_fuel
  rw [single_raw_succ]
  cases KayoProg.run (__kayo_body_single th p) (runFuel kayo_single_step __k) <;> rfl

theorem single_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_single_step __k (.call_single th p) = tagOutcome kayo_singleOut.ret_single (__kayo_fn_single_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [single_raw_succ, single_succ]

theorem single_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_singleOut)
    (__h : runFuel kayo_single_step __k (.call_single th p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_single __v ∧ __kayo_fn_single_fuel __k th p = .ok __v := by
  rw [single_dispatch] at __h
  cases __r : __kayo_fn_single_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem single_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_single (ε := ε) th p) (runFuel kayo_single_step __k) =
      match __kayo_fn_single_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_single KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, single_dispatch]
  cases __kayo_fn_single_fuel __k th p <;> rfl

theorem single_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_single (ε := Empty) th p) (runFuel kayo_single_step __k) = __kayo_fn_single_fuel __k th p := by
  unfold KayoProg.run
  rw [single_request_eval]
  cases __kayo_fn_single_fuel __k th p <;> rfl


theorem word_at_zero (cs : (List Int)) (i : Int) (name : (List Int)) :
    __kayo_fn_word_at_fuel 0 cs i name = .timeout := rfl

theorem word_at_raw_succ (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) :
    runFuel kayo_word_at_step (__k + 1) (.call_word_at cs i name) =
      tagOutcome kayo_word_atOut.ret_word_at (KayoProg.run (__kayo_body_word_at cs i name) (runFuel kayo_word_at_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_word_at cs i name) (runFuel kayo_word_at_step __k) kayo_word_atOut.ret_word_at

theorem word_at_succ (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) :
    __kayo_fn_word_at_fuel (__k + 1) cs i name = KayoProg.run (__kayo_body_word_at cs i name) (runFuel kayo_word_at_step __k) := by
  unfold __kayo_fn_word_at_fuel
  rw [word_at_raw_succ]
  cases KayoProg.run (__kayo_body_word_at cs i name) (runFuel kayo_word_at_step __k) <;> rfl

theorem word_at_dispatch (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) :
    runFuel kayo_word_at_step __k (.call_word_at cs i name) = tagOutcome kayo_word_atOut.ret_word_at (__kayo_fn_word_at_fuel __k cs i name) := by
  cases __k with
  | zero => rfl
  | succ k => rw [word_at_raw_succ, word_at_succ]

theorem word_at_return_tag (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) (__out : kayo_word_atOut)
    (__h : runFuel kayo_word_at_step __k (.call_word_at cs i name) = .ok __out) :
    ∃ __v : (Option Int), __out = .ret_word_at __v ∧ __kayo_fn_word_at_fuel __k cs i name = .ok __v := by
  rw [word_at_dispatch] at __h
  cases __r : __kayo_fn_word_at_fuel __k cs i name <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem word_at_request_eval {ε : Type} (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) :
    KayoProg.eval (__kayo_req_word_at (ε := ε) cs i name) (runFuel kayo_word_at_step __k) =
      match __kayo_fn_word_at_fuel __k cs i name with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_word_at KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, word_at_dispatch]
  cases __kayo_fn_word_at_fuel __k cs i name <;> rfl

theorem word_at_request_run (__k : Nat) (cs : (List Int)) (i : Int) (name : (List Int)) :
    KayoProg.run (__kayo_req_word_at (ε := Empty) cs i name) (runFuel kayo_word_at_step __k) = __kayo_fn_word_at_fuel __k cs i name := by
  unfold KayoProg.run
  rw [word_at_request_eval]
  cases __kayo_fn_word_at_fuel __k cs i name <;> rfl


end KayoSpec
