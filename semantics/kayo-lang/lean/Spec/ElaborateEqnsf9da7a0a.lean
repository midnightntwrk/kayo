module
public import Spec.Elaborate

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem type_text_zero (t : KType) :
    __kayo_fn_type_text_fuel 0 t = .timeout := rfl

theorem type_text_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_type_text_step (__k + 1) (.call_type_text t) =
      tagOutcome kayo_type_textOut.ret_type_text (KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) kayo_type_textOut.ret_type_text

theorem type_text_succ (__k : Nat) (t : KType) :
    __kayo_fn_type_text_fuel (__k + 1) t = KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) := by
  unfold __kayo_fn_type_text_fuel
  rw [type_text_raw_succ]
  cases KayoProg.run (__kayo_body_type_text t) (runFuel kayo_type_text_step __k) <;> rfl

theorem type_text_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_type_text_step __k (.call_type_text t) = tagOutcome kayo_type_textOut.ret_type_text (__kayo_fn_type_text_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [type_text_raw_succ, type_text_succ]

theorem type_text_return_tag (__k : Nat) (t : KType) (__out : kayo_type_textOut)
    (__h : runFuel kayo_type_text_step __k (.call_type_text t) = .ok __out) :
    ∃ __v : String, __out = .ret_type_text __v ∧ __kayo_fn_type_text_fuel __k t = .ok __v := by
  rw [type_text_dispatch] at __h
  cases __r : __kayo_fn_type_text_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem type_text_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_type_text (ε := ε) t) (runFuel kayo_type_text_step __k) =
      match __kayo_fn_type_text_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_type_text KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, type_text_dispatch]
  cases __kayo_fn_type_text_fuel __k t <;> rfl

theorem type_text_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_type_text (ε := Empty) t) (runFuel kayo_type_text_step __k) = __kayo_fn_type_text_fuel __k t := by
  unfold KayoProg.run
  rw [type_text_request_eval]
  cases __kayo_fn_type_text_fuel __k t <;> rfl


theorem types_text_zero (ts : (List KType)) :
    __kayo_fn_types_text_fuel 0 ts = .timeout := rfl

theorem types_text_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_type_text_step (__k + 1) (.call_types_text ts) =
      tagOutcome kayo_type_textOut.ret_types_text (KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) kayo_type_textOut.ret_types_text

theorem types_text_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_types_text_fuel (__k + 1) ts = KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) := by
  unfold __kayo_fn_types_text_fuel
  rw [types_text_raw_succ]
  cases KayoProg.run (__kayo_body_types_text ts) (runFuel kayo_type_text_step __k) <;> rfl

theorem types_text_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_type_text_step __k (.call_types_text ts) = tagOutcome kayo_type_textOut.ret_types_text (__kayo_fn_types_text_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [types_text_raw_succ, types_text_succ]

theorem types_text_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_type_textOut)
    (__h : runFuel kayo_type_text_step __k (.call_types_text ts) = .ok __out) :
    ∃ __v : String, __out = .ret_types_text __v ∧ __kayo_fn_types_text_fuel __k ts = .ok __v := by
  rw [types_text_dispatch] at __h
  cases __r : __kayo_fn_types_text_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem types_text_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_types_text (ε := ε) ts) (runFuel kayo_type_text_step __k) =
      match __kayo_fn_types_text_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_types_text KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, types_text_dispatch]
  cases __kayo_fn_types_text_fuel __k ts <;> rfl

theorem types_text_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_types_text (ε := Empty) ts) (runFuel kayo_type_text_step __k) = __kayo_fn_types_text_fuel __k ts := by
  unfold KayoProg.run
  rw [types_text_request_eval]
  cases __kayo_fn_types_text_fuel __k ts <;> rfl


theorem settle_body_zero (b : KRuleBody) (s : Elab) :
    __kayo_fn_settle_body_fuel 0 b s = .timeout := rfl

theorem settle_body_raw_succ (__k : Nat) (b : KRuleBody) (s : Elab) :
    runFuel kayo_settle_body_step (__k + 1) (.call_settle_body b s) =
      tagOutcome kayo_settle_bodyOut.ret_settle_body (KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) kayo_settle_bodyOut.ret_settle_body

theorem settle_body_succ (__k : Nat) (b : KRuleBody) (s : Elab) :
    __kayo_fn_settle_body_fuel (__k + 1) b s = KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) := by
  unfold __kayo_fn_settle_body_fuel
  rw [settle_body_raw_succ]
  cases KayoProg.run (__kayo_body_settle_body b s) (runFuel kayo_settle_body_step __k) <;> rfl

theorem settle_body_dispatch (__k : Nat) (b : KRuleBody) (s : Elab) :
    runFuel kayo_settle_body_step __k (.call_settle_body b s) = tagOutcome kayo_settle_bodyOut.ret_settle_body (__kayo_fn_settle_body_fuel __k b s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settle_body_raw_succ, settle_body_succ]

theorem settle_body_return_tag (__k : Nat) (b : KRuleBody) (s : Elab) (__out : kayo_settle_bodyOut)
    (__h : runFuel kayo_settle_body_step __k (.call_settle_body b s) = .ok __out) :
    ∃ __v : KRuleBody, __out = .ret_settle_body __v ∧ __kayo_fn_settle_body_fuel __k b s = .ok __v := by
  rw [settle_body_dispatch] at __h
  cases __r : __kayo_fn_settle_body_fuel __k b s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settle_body_request_eval {ε : Type} (__k : Nat) (b : KRuleBody) (s : Elab) :
    KayoProg.eval (__kayo_req_settle_body (ε := ε) b s) (runFuel kayo_settle_body_step __k) =
      match __kayo_fn_settle_body_fuel __k b s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settle_body KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settle_body_dispatch]
  cases __kayo_fn_settle_body_fuel __k b s <;> rfl

theorem settle_body_request_run (__k : Nat) (b : KRuleBody) (s : Elab) :
    KayoProg.run (__kayo_req_settle_body (ε := Empty) b s) (runFuel kayo_settle_body_step __k) = __kayo_fn_settle_body_fuel __k b s := by
  unfold KayoProg.run
  rw [settle_body_request_eval]
  cases __kayo_fn_settle_body_fuel __k b s <;> rfl


theorem has_open_zero (t : KType) :
    __kayo_fn_has_open_fuel 0 t = .timeout := rfl

theorem has_open_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_has_open_step (__k + 1) (.call_has_open t) =
      tagOutcome kayo_has_openOut.ret_has_open (KayoProg.run (__kayo_body_has_open t) (runFuel kayo_has_open_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_has_open t) (runFuel kayo_has_open_step __k) kayo_has_openOut.ret_has_open

theorem has_open_succ (__k : Nat) (t : KType) :
    __kayo_fn_has_open_fuel (__k + 1) t = KayoProg.run (__kayo_body_has_open t) (runFuel kayo_has_open_step __k) := by
  unfold __kayo_fn_has_open_fuel
  rw [has_open_raw_succ]
  cases KayoProg.run (__kayo_body_has_open t) (runFuel kayo_has_open_step __k) <;> rfl

theorem has_open_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_has_open_step __k (.call_has_open t) = tagOutcome kayo_has_openOut.ret_has_open (__kayo_fn_has_open_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [has_open_raw_succ, has_open_succ]

theorem has_open_return_tag (__k : Nat) (t : KType) (__out : kayo_has_openOut)
    (__h : runFuel kayo_has_open_step __k (.call_has_open t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_has_open __v ∧ __kayo_fn_has_open_fuel __k t = .ok __v := by
  rw [has_open_dispatch] at __h
  cases __r : __kayo_fn_has_open_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem has_open_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_has_open (ε := ε) t) (runFuel kayo_has_open_step __k) =
      match __kayo_fn_has_open_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_has_open KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, has_open_dispatch]
  cases __kayo_fn_has_open_fuel __k t <;> rfl

theorem has_open_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_has_open (ε := Empty) t) (runFuel kayo_has_open_step __k) = __kayo_fn_has_open_fuel __k t := by
  unfold KayoProg.run
  rw [has_open_request_eval]
  cases __kayo_fn_has_open_fuel __k t <;> rfl


end KayoSpec
