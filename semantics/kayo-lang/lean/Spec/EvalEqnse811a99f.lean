module
public import Spec.Eval

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec
open KayoSpec.RegexSpec

theorem coerce_payload_zero (args : (List KVal)) (tys : (List KType)) :
    __kayo_fn_coerce_payload_fuel 0 args tys = .timeout := rfl

theorem coerce_payload_raw_succ (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    runFuel kayo_coerce_payload_step (__k + 1) (.call_coerce_payload args tys) =
      tagOutcome kayo_coerce_payloadOut.ret_coerce_payload (KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) kayo_coerce_payloadOut.ret_coerce_payload

theorem coerce_payload_succ (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    __kayo_fn_coerce_payload_fuel (__k + 1) args tys = KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) := by
  unfold __kayo_fn_coerce_payload_fuel
  rw [coerce_payload_raw_succ]
  cases KayoProg.run (__kayo_body_coerce_payload args tys) (runFuel kayo_coerce_payload_step __k) <;> rfl

theorem coerce_payload_dispatch (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    runFuel kayo_coerce_payload_step __k (.call_coerce_payload args tys) = tagOutcome kayo_coerce_payloadOut.ret_coerce_payload (__kayo_fn_coerce_payload_fuel __k args tys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [coerce_payload_raw_succ, coerce_payload_succ]

theorem coerce_payload_return_tag (__k : Nat) (args : (List KVal)) (tys : (List KType)) (__out : kayo_coerce_payloadOut)
    (__h : runFuel kayo_coerce_payload_step __k (.call_coerce_payload args tys) = .ok __out) :
    ∃ __v : (List KVal), __out = .ret_coerce_payload __v ∧ __kayo_fn_coerce_payload_fuel __k args tys = .ok __v := by
  rw [coerce_payload_dispatch] at __h
  cases __r : __kayo_fn_coerce_payload_fuel __k args tys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem coerce_payload_request_eval {ε : Type} (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    KayoProg.eval (__kayo_req_coerce_payload (ε := ε) args tys) (runFuel kayo_coerce_payload_step __k) =
      match __kayo_fn_coerce_payload_fuel __k args tys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_coerce_payload KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, coerce_payload_dispatch]
  cases __kayo_fn_coerce_payload_fuel __k args tys <;> rfl

theorem coerce_payload_request_run (__k : Nat) (args : (List KVal)) (tys : (List KType)) :
    KayoProg.run (__kayo_req_coerce_payload (ε := Empty) args tys) (runFuel kayo_coerce_payload_step __k) = __kayo_fn_coerce_payload_fuel __k args tys := by
  unfold KayoProg.run
  rw [coerce_payload_request_eval]
  cases __kayo_fn_coerce_payload_fuel __k args tys <;> rfl


theorem eval_field_inits_zero (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_fuel 0 fs w env acc = .timeout := rfl

theorem eval_field_inits_raw_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_eval_field_inits_step (__k + 1) (.call_eval_field_inits fs w env acc) =
      tagOutcome kayo_eval_field_initsOut.ret_eval_field_inits (KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_eval_field_inits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_eval_field_inits_step __k) kayo_eval_field_initsOut.ret_eval_field_inits

theorem eval_field_inits_succ (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    __kayo_fn_eval_field_inits_fuel (__k + 1) fs w env acc = KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_eval_field_inits_step __k) := by
  unfold __kayo_fn_eval_field_inits_fuel
  rw [eval_field_inits_raw_succ]
  cases KayoProg.run (__kayo_body_eval_field_inits fs w env acc) (runFuel kayo_eval_field_inits_step __k) <;> rfl

theorem eval_field_inits_dispatch (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    runFuel kayo_eval_field_inits_step __k (.call_eval_field_inits fs w env acc) = tagOutcome kayo_eval_field_initsOut.ret_eval_field_inits (__kayo_fn_eval_field_inits_fuel __k fs w env acc) := by
  cases __k with
  | zero => rfl
  | succ k => rw [eval_field_inits_raw_succ, eval_field_inits_succ]

theorem eval_field_inits_return_tag (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) (__out : kayo_eval_field_initsOut)
    (__h : runFuel kayo_eval_field_inits_step __k (.call_eval_field_inits fs w env acc) = .ok __out) :
    ∃ __v : (Except EvalFlow (KayoMap String KVal)), __out = .ret_eval_field_inits __v ∧ __kayo_fn_eval_field_inits_fuel __k fs w env acc = .ok __v := by
  rw [eval_field_inits_dispatch] at __h
  cases __r : __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem eval_field_inits_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_eval_field_inits (ε := ε) fs w env acc) (runFuel kayo_eval_field_inits_step __k) =
      match __kayo_fn_eval_field_inits_fuel __k fs w env acc with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_eval_field_inits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, eval_field_inits_dispatch]
  cases __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rfl

theorem eval_field_inits_request_run (__k : Nat) (fs : (List KFieldInit)) (w : EvalWorld) (env : (KayoMap String KVal)) (acc : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_eval_field_inits (ε := Empty) fs w env acc) (runFuel kayo_eval_field_inits_step __k) = __kayo_fn_eval_field_inits_fuel __k fs w env acc := by
  unfold KayoProg.run
  rw [eval_field_inits_request_eval]
  cases __kayo_fn_eval_field_inits_fuel __k fs w env acc <;> rfl


theorem key_fields_zero (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    __kayo_fn_key_fields_fuel 0 xs ys = .timeout := rfl

theorem key_fields_raw_succ (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    runFuel kayo_key_fields_step (__k + 1) (.call_key_fields xs ys) =
      tagOutcome kayo_key_fieldsOut.ret_key_fields (KayoProg.run (__kayo_body_key_fields xs ys) (runFuel kayo_key_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_fields xs ys) (runFuel kayo_key_fields_step __k) kayo_key_fieldsOut.ret_key_fields

theorem key_fields_succ (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    __kayo_fn_key_fields_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_key_fields xs ys) (runFuel kayo_key_fields_step __k) := by
  unfold __kayo_fn_key_fields_fuel
  rw [key_fields_raw_succ]
  cases KayoProg.run (__kayo_body_key_fields xs ys) (runFuel kayo_key_fields_step __k) <;> rfl

theorem key_fields_dispatch (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    runFuel kayo_key_fields_step __k (.call_key_fields xs ys) = tagOutcome kayo_key_fieldsOut.ret_key_fields (__kayo_fn_key_fields_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_fields_raw_succ, key_fields_succ]

theorem key_fields_return_tag (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) (__out : kayo_key_fieldsOut)
    (__h : runFuel kayo_key_fields_step __k (.call_key_fields xs ys) = .ok __out) :
    ∃ __v : (KayoMap String KVal), __out = .ret_key_fields __v ∧ __kayo_fn_key_fields_fuel __k xs ys = .ok __v := by
  rw [key_fields_dispatch] at __h
  cases __r : __kayo_fn_key_fields_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_fields_request_eval {ε : Type} (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    KayoProg.eval (__kayo_req_key_fields (ε := ε) xs ys) (runFuel kayo_key_fields_step __k) =
      match __kayo_fn_key_fields_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_fields KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_fields_dispatch]
  cases __kayo_fn_key_fields_fuel __k xs ys <;> rfl

theorem key_fields_request_run (__k : Nat) (xs : (KayoMap String KVal)) (ys : (KayoMap String KVal)) :
    KayoProg.run (__kayo_req_key_fields (ε := Empty) xs ys) (runFuel kayo_key_fields_step __k) = __kayo_fn_key_fields_fuel __k xs ys := by
  unfold KayoProg.run
  rw [key_fields_request_eval]
  cases __kayo_fn_key_fields_fuel __k xs ys <;> rfl


theorem key_like_zero (k : KVal) (sample : KVal) :
    __kayo_fn_key_like_fuel 0 k sample = .timeout := rfl

theorem key_like_raw_succ (__k : Nat) (k : KVal) (sample : KVal) :
    runFuel kayo_key_fields_step (__k + 1) (.call_key_like k sample) =
      tagOutcome kayo_key_fieldsOut.ret_key_like (KayoProg.run (__kayo_body_key_like k sample) (runFuel kayo_key_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_like k sample) (runFuel kayo_key_fields_step __k) kayo_key_fieldsOut.ret_key_like

theorem key_like_succ (__k : Nat) (k : KVal) (sample : KVal) :
    __kayo_fn_key_like_fuel (__k + 1) k sample = KayoProg.run (__kayo_body_key_like k sample) (runFuel kayo_key_fields_step __k) := by
  unfold __kayo_fn_key_like_fuel
  rw [key_like_raw_succ]
  cases KayoProg.run (__kayo_body_key_like k sample) (runFuel kayo_key_fields_step __k) <;> rfl

theorem key_like_dispatch (__k : Nat) (k : KVal) (sample : KVal) :
    runFuel kayo_key_fields_step __k (.call_key_like k sample) = tagOutcome kayo_key_fieldsOut.ret_key_like (__kayo_fn_key_like_fuel __k k sample) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_like_raw_succ, key_like_succ]

theorem key_like_return_tag (__k : Nat) (k : KVal) (sample : KVal) (__out : kayo_key_fieldsOut)
    (__h : runFuel kayo_key_fields_step __k (.call_key_like k sample) = .ok __out) :
    ∃ __v : KVal, __out = .ret_key_like __v ∧ __kayo_fn_key_like_fuel __k k sample = .ok __v := by
  rw [key_like_dispatch] at __h
  cases __r : __kayo_fn_key_like_fuel __k k sample <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_like_request_eval {ε : Type} (__k : Nat) (k : KVal) (sample : KVal) :
    KayoProg.eval (__kayo_req_key_like (ε := ε) k sample) (runFuel kayo_key_fields_step __k) =
      match __kayo_fn_key_like_fuel __k k sample with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_like KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_like_dispatch]
  cases __kayo_fn_key_like_fuel __k k sample <;> rfl

theorem key_like_request_run (__k : Nat) (k : KVal) (sample : KVal) :
    KayoProg.run (__kayo_req_key_like (ε := Empty) k sample) (runFuel kayo_key_fields_step __k) = __kayo_fn_key_like_fuel __k k sample := by
  unfold KayoProg.run
  rw [key_like_request_eval]
  cases __kayo_fn_key_like_fuel __k k sample <;> rfl


theorem key_parts_zero (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_key_parts_fuel 0 xs ys = .timeout := rfl

theorem key_parts_raw_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_key_fields_step (__k + 1) (.call_key_parts xs ys) =
      tagOutcome kayo_key_fieldsOut.ret_key_parts (KayoProg.run (__kayo_body_key_parts xs ys) (runFuel kayo_key_fields_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_key_parts xs ys) (runFuel kayo_key_fields_step __k) kayo_key_fieldsOut.ret_key_parts

theorem key_parts_succ (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    __kayo_fn_key_parts_fuel (__k + 1) xs ys = KayoProg.run (__kayo_body_key_parts xs ys) (runFuel kayo_key_fields_step __k) := by
  unfold __kayo_fn_key_parts_fuel
  rw [key_parts_raw_succ]
  cases KayoProg.run (__kayo_body_key_parts xs ys) (runFuel kayo_key_fields_step __k) <;> rfl

theorem key_parts_dispatch (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    runFuel kayo_key_fields_step __k (.call_key_parts xs ys) = tagOutcome kayo_key_fieldsOut.ret_key_parts (__kayo_fn_key_parts_fuel __k xs ys) := by
  cases __k with
  | zero => rfl
  | succ k => rw [key_parts_raw_succ, key_parts_succ]

theorem key_parts_return_tag (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) (__out : kayo_key_fieldsOut)
    (__h : runFuel kayo_key_fields_step __k (.call_key_parts xs ys) = .ok __out) :
    ∃ __v : (List KVal), __out = .ret_key_parts __v ∧ __kayo_fn_key_parts_fuel __k xs ys = .ok __v := by
  rw [key_parts_dispatch] at __h
  cases __r : __kayo_fn_key_parts_fuel __k xs ys <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem key_parts_request_eval {ε : Type} (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.eval (__kayo_req_key_parts (ε := ε) xs ys) (runFuel kayo_key_fields_step __k) =
      match __kayo_fn_key_parts_fuel __k xs ys with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_key_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, key_parts_dispatch]
  cases __kayo_fn_key_parts_fuel __k xs ys <;> rfl

theorem key_parts_request_run (__k : Nat) (xs : (List KVal)) (ys : (List KVal)) :
    KayoProg.run (__kayo_req_key_parts (ε := Empty) xs ys) (runFuel kayo_key_fields_step __k) = __kayo_fn_key_parts_fuel __k xs ys := by
  unfold KayoProg.run
  rw [key_parts_request_eval]
  cases __kayo_fn_key_parts_fuel __k xs ys <;> rfl


end KayoSpec
