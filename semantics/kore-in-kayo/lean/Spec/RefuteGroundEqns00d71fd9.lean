module
public import Spec.RefuteGround

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem gk_self_member_zero (p : KorePattern) :
    __kayo_fn_gk_self_member_fuel 0 p = .timeout := rfl

theorem gk_self_member_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_self_member_step (__k + 1) (.call_gk_self_member p) =
      tagOutcome kayo_gk_self_memberOut.ret_gk_self_member (KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) kayo_gk_self_memberOut.ret_gk_self_member

theorem gk_self_member_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_gk_self_member_fuel (__k + 1) p = KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) := by
  unfold __kayo_fn_gk_self_member_fuel
  rw [gk_self_member_raw_succ]
  cases KayoProg.run (__kayo_body_gk_self_member p) (runFuel kayo_gk_self_member_step __k) <;> rfl

theorem gk_self_member_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_gk_self_member_step __k (.call_gk_self_member p) = tagOutcome kayo_gk_self_memberOut.ret_gk_self_member (__kayo_fn_gk_self_member_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_self_member_raw_succ, gk_self_member_succ]

theorem gk_self_member_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_gk_self_memberOut)
    (__h : runFuel kayo_gk_self_member_step __k (.call_gk_self_member p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_self_member __v ∧ __kayo_fn_gk_self_member_fuel __k p = .ok __v := by
  rw [gk_self_member_dispatch] at __h
  cases __r : __kayo_fn_gk_self_member_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_self_member_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_self_member (ε := ε) p) (runFuel kayo_gk_self_member_step __k) =
      match __kayo_fn_gk_self_member_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_self_member KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_self_member_dispatch]
  cases __kayo_fn_gk_self_member_fuel __k p <;> rfl

theorem gk_self_member_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_self_member (ε := Empty) p) (runFuel kayo_gk_self_member_step __k) = __kayo_fn_gk_self_member_fuel __k p := by
  unfold KayoProg.run
  rw [gk_self_member_request_eval]
  cases __kayo_fn_gk_self_member_fuel __k p <;> rfl


theorem gk_enliven_zero (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_enliven_fuel 0 cx st p = .timeout := rfl

theorem gk_enliven_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_enliven_step (__k + 1) (.call_gk_enliven cx st p) =
      tagOutcome kayo_gk_enlivenOut.ret_gk_enliven (KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) kayo_gk_enlivenOut.ret_gk_enliven

theorem gk_enliven_succ (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    __kayo_fn_gk_enliven_fuel (__k + 1) cx st p = KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) := by
  unfold __kayo_fn_gk_enliven_fuel
  rw [gk_enliven_raw_succ]
  cases KayoProg.run (__kayo_body_gk_enliven cx st p) (runFuel kayo_gk_enliven_step __k) <;> rfl

theorem gk_enliven_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    runFuel kayo_gk_enliven_step __k (.call_gk_enliven cx st p) = tagOutcome kayo_gk_enlivenOut.ret_gk_enliven (__kayo_fn_gk_enliven_fuel __k cx st p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_enliven_raw_succ, gk_enliven_succ]

theorem gk_enliven_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) (__out : kayo_gk_enlivenOut)
    (__h : runFuel kayo_gk_enliven_step __k (.call_gk_enliven cx st p) = .ok __out) :
    ∃ __v : GkSt, __out = .ret_gk_enliven __v ∧ __kayo_fn_gk_enliven_fuel __k cx st p = .ok __v := by
  rw [gk_enliven_dispatch] at __h
  cases __r : __kayo_fn_gk_enliven_fuel __k cx st p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_enliven_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.eval (__kayo_req_gk_enliven (ε := ε) cx st p) (runFuel kayo_gk_enliven_step __k) =
      match __kayo_fn_gk_enliven_fuel __k cx st p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_enliven KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_enliven_dispatch]
  cases __kayo_fn_gk_enliven_fuel __k cx st p <;> rfl

theorem gk_enliven_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (p : KorePattern) :
    KayoProg.run (__kayo_req_gk_enliven (ε := Empty) cx st p) (runFuel kayo_gk_enliven_step __k) = __kayo_fn_gk_enliven_fuel __k cx st p := by
  unfold KayoProg.run
  rw [gk_enliven_request_eval]
  cases __kayo_fn_gk_enliven_fuel __k cx st p <;> rfl


theorem gk_args_sep_zero (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_gk_args_sep_fuel 0 cx st depth ps qs = .timeout := rfl

theorem gk_args_sep_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_gk_args_sep_step (__k + 1) (.call_gk_args_sep cx st depth ps qs) =
      tagOutcome kayo_gk_args_sepOut.ret_gk_args_sep (KayoProg.run (__kayo_body_gk_args_sep cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_args_sep cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k) kayo_gk_args_sepOut.ret_gk_args_sep

theorem gk_args_sep_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_gk_args_sep_fuel (__k + 1) cx st depth ps qs = KayoProg.run (__kayo_body_gk_args_sep cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k) := by
  unfold __kayo_fn_gk_args_sep_fuel
  rw [gk_args_sep_raw_succ]
  cases KayoProg.run (__kayo_body_gk_args_sep cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k) <;> rfl

theorem gk_args_sep_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_gk_args_sep_step __k (.call_gk_args_sep cx st depth ps qs) = tagOutcome kayo_gk_args_sepOut.ret_gk_args_sep (__kayo_fn_gk_args_sep_fuel __k cx st depth ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_args_sep_raw_succ, gk_args_sep_succ]

theorem gk_args_sep_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_gk_args_sepOut)
    (__h : runFuel kayo_gk_args_sep_step __k (.call_gk_args_sep cx st depth ps qs) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_args_sep __v ∧ __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs = .ok __v := by
  rw [gk_args_sep_dispatch] at __h
  cases __r : __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_args_sep_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_gk_args_sep (ε := ε) cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k) =
      match __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_args_sep KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_args_sep_dispatch]
  cases __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs <;> rfl

theorem gk_args_sep_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_gk_args_sep (ε := Empty) cx st depth ps qs) (runFuel kayo_gk_args_sep_step __k) = __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs := by
  unfold KayoProg.run
  rw [gk_args_sep_request_eval]
  cases __kayo_fn_gk_args_sep_fuel __k cx st depth ps qs <;> rfl


theorem gk_sep_zero (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_gk_sep_fuel 0 cx st depth a b = .timeout := rfl

theorem gk_sep_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_gk_args_sep_step (__k + 1) (.call_gk_sep cx st depth a b) =
      tagOutcome kayo_gk_args_sepOut.ret_gk_sep (KayoProg.run (__kayo_body_gk_sep cx st depth a b) (runFuel kayo_gk_args_sep_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_sep cx st depth a b) (runFuel kayo_gk_args_sep_step __k) kayo_gk_args_sepOut.ret_gk_sep

theorem gk_sep_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    __kayo_fn_gk_sep_fuel (__k + 1) cx st depth a b = KayoProg.run (__kayo_body_gk_sep cx st depth a b) (runFuel kayo_gk_args_sep_step __k) := by
  unfold __kayo_fn_gk_sep_fuel
  rw [gk_sep_raw_succ]
  cases KayoProg.run (__kayo_body_gk_sep cx st depth a b) (runFuel kayo_gk_args_sep_step __k) <;> rfl

theorem gk_sep_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    runFuel kayo_gk_args_sep_step __k (.call_gk_sep cx st depth a b) = tagOutcome kayo_gk_args_sepOut.ret_gk_sep (__kayo_fn_gk_sep_fuel __k cx st depth a b) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_sep_raw_succ, gk_sep_succ]

theorem gk_sep_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) (__out : kayo_gk_args_sepOut)
    (__h : runFuel kayo_gk_args_sep_step __k (.call_gk_sep cx st depth a b) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_sep __v ∧ __kayo_fn_gk_sep_fuel __k cx st depth a b = .ok __v := by
  rw [gk_sep_dispatch] at __h
  cases __r : __kayo_fn_gk_sep_fuel __k cx st depth a b <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_sep_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    KayoProg.eval (__kayo_req_gk_sep (ε := ε) cx st depth a b) (runFuel kayo_gk_args_sep_step __k) =
      match __kayo_fn_gk_sep_fuel __k cx st depth a b with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_sep KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_sep_dispatch]
  cases __kayo_fn_gk_sep_fuel __k cx st depth a b <;> rfl

theorem gk_sep_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (a : KorePattern) (b : KorePattern) :
    KayoProg.run (__kayo_req_gk_sep (ε := Empty) cx st depth a b) (runFuel kayo_gk_args_sep_step __k) = __kayo_fn_gk_sep_fuel __k cx st depth a b := by
  unfold KayoProg.run
  rw [gk_sep_request_eval]
  cases __kayo_fn_gk_sep_fuel __k cx st depth a b <;> rfl


theorem gk_sep_by_zero (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_gk_sep_by_fuel 0 cx st depth x y = .timeout := rfl

theorem gk_sep_by_raw_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_gk_args_sep_step (__k + 1) (.call_gk_sep_by cx st depth x y) =
      tagOutcome kayo_gk_args_sepOut.ret_gk_sep_by (KayoProg.run (__kayo_body_gk_sep_by cx st depth x y) (runFuel kayo_gk_args_sep_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_gk_sep_by cx st depth x y) (runFuel kayo_gk_args_sep_step __k) kayo_gk_args_sepOut.ret_gk_sep_by

theorem gk_sep_by_succ (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    __kayo_fn_gk_sep_by_fuel (__k + 1) cx st depth x y = KayoProg.run (__kayo_body_gk_sep_by cx st depth x y) (runFuel kayo_gk_args_sep_step __k) := by
  unfold __kayo_fn_gk_sep_by_fuel
  rw [gk_sep_by_raw_succ]
  cases KayoProg.run (__kayo_body_gk_sep_by cx st depth x y) (runFuel kayo_gk_args_sep_step __k) <;> rfl

theorem gk_sep_by_dispatch (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    runFuel kayo_gk_args_sep_step __k (.call_gk_sep_by cx st depth x y) = tagOutcome kayo_gk_args_sepOut.ret_gk_sep_by (__kayo_fn_gk_sep_by_fuel __k cx st depth x y) := by
  cases __k with
  | zero => rfl
  | succ k => rw [gk_sep_by_raw_succ, gk_sep_by_succ]

theorem gk_sep_by_return_tag (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) (__out : kayo_gk_args_sepOut)
    (__h : runFuel kayo_gk_args_sep_step __k (.call_gk_sep_by cx st depth x y) = .ok __out) :
    ∃ __v : Bool, __out = .ret_gk_sep_by __v ∧ __kayo_fn_gk_sep_by_fuel __k cx st depth x y = .ok __v := by
  rw [gk_sep_by_dispatch] at __h
  cases __r : __kayo_fn_gk_sep_by_fuel __k cx st depth x y <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem gk_sep_by_request_eval {ε : Type} (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    KayoProg.eval (__kayo_req_gk_sep_by (ε := ε) cx st depth x y) (runFuel kayo_gk_args_sep_step __k) =
      match __kayo_fn_gk_sep_by_fuel __k cx st depth x y with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_gk_sep_by KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, gk_sep_by_dispatch]
  cases __kayo_fn_gk_sep_by_fuel __k cx st depth x y <;> rfl

theorem gk_sep_by_request_run (__k : Nat) (cx : GkCx) (st : GkSt) (depth : Int) (x : KorePattern) (y : KorePattern) :
    KayoProg.run (__kayo_req_gk_sep_by (ε := Empty) cx st depth x y) (runFuel kayo_gk_args_sep_step __k) = __kayo_fn_gk_sep_by_fuel __k cx st depth x y := by
  unfold KayoProg.run
  rw [gk_sep_by_request_eval]
  cases __kayo_fn_gk_sep_by_fuel __k cx st depth x y <;> rfl


end KayoSpec
