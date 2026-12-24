module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem variant_sig_zero (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    __kayo_fn_variant_sig_fuel 0 vd nats = .timeout := rfl

theorem variant_sig_raw_succ (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    runFuel kayo_variant_sig_step (__k + 1) (.call_variant_sig vd nats) =
      tagOutcome kayo_variant_sigOut.ret_variant_sig (KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) kayo_variant_sigOut.ret_variant_sig

theorem variant_sig_succ (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    __kayo_fn_variant_sig_fuel (__k + 1) vd nats = KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) := by
  unfold __kayo_fn_variant_sig_fuel
  rw [variant_sig_raw_succ]
  cases KayoProg.run (__kayo_body_variant_sig vd nats) (runFuel kayo_variant_sig_step __k) <;> rfl

theorem variant_sig_dispatch (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    runFuel kayo_variant_sig_step __k (.call_variant_sig vd nats) = tagOutcome kayo_variant_sigOut.ret_variant_sig (__kayo_fn_variant_sig_fuel __k vd nats) := by
  cases __k with
  | zero => rfl
  | succ k => rw [variant_sig_raw_succ, variant_sig_succ]

theorem variant_sig_return_tag (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) (__out : kayo_variant_sigOut)
    (__h : runFuel kayo_variant_sig_step __k (.call_variant_sig vd nats) = .ok __out) :
    ∃ __v : Variant, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd nats = .ok __v := by
  rw [variant_sig_dispatch] at __h
  cases __r : __kayo_fn_variant_sig_fuel __k vd nats <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem variant_sig_request_eval {ε : Type} (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_variant_sig (ε := ε) vd nats) (runFuel kayo_variant_sig_step __k) =
      match __kayo_fn_variant_sig_fuel __k vd nats with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_variant_sig KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, variant_sig_dispatch]
  cases __kayo_fn_variant_sig_fuel __k vd nats <;> rfl

theorem variant_sig_request_run (__k : Nat) (vd : KVariantDecl) (nats : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_variant_sig (ε := Empty) vd nats) (runFuel kayo_variant_sig_step __k) = __kayo_fn_variant_sig_fuel __k vd nats := by
  unfold KayoProg.run
  rw [variant_sig_request_eval]
  cases __kayo_fn_variant_sig_fuel __k vd nats <;> rfl


theorem lower_pattern_zero (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel 0 p ty ctx = .timeout := rfl

theorem lower_pattern_raw_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step (__k + 1) (.call_lower_pattern p ty ctx) =
      tagOutcome kayo_lower_patternOut.ret_lower_pattern (KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) kayo_lower_patternOut.ret_lower_pattern

theorem lower_pattern_succ (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    __kayo_fn_lower_pattern_fuel (__k + 1) p ty ctx = KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) := by
  unfold __kayo_fn_lower_pattern_fuel
  rw [lower_pattern_raw_succ]
  cases KayoProg.run (__kayo_body_lower_pattern p ty ctx) (runFuel kayo_lower_pattern_step __k) <;> rfl

theorem lower_pattern_dispatch (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = tagOutcome kayo_lower_patternOut.ret_lower_pattern (__kayo_fn_lower_pattern_fuel __k p ty ctx) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lower_pattern_raw_succ, lower_pattern_succ]

theorem lower_pattern_return_tag (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) (__out : kayo_lower_patternOut)
    (__h : runFuel kayo_lower_pattern_step __k (.call_lower_pattern p ty ctx) = .ok __out) :
    ∃ __v : (Except String (CorePat × LowerCtx)), __out = .ret_lower_pattern __v ∧ __kayo_fn_lower_pattern_fuel __k p ty ctx = .ok __v := by
  rw [lower_pattern_dispatch] at __h
  cases __r : __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lower_pattern_request_eval {ε : Type} (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.eval (__kayo_req_lower_pattern (ε := ε) p ty ctx) (runFuel kayo_lower_pattern_step __k) =
      match __kayo_fn_lower_pattern_fuel __k p ty ctx with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lower_pattern KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lower_pattern_dispatch]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl

theorem lower_pattern_request_run (__k : Nat) (p : KPat) (ty : (Option KType)) (ctx : LowerCtx) :
    KayoProg.run (__kayo_req_lower_pattern (ε := Empty) p ty ctx) (runFuel kayo_lower_pattern_step __k) = __kayo_fn_lower_pattern_fuel __k p ty ctx := by
  unfold KayoProg.run
  rw [lower_pattern_request_eval]
  cases __kayo_fn_lower_pattern_fuel __k p ty ctx <;> rfl


theorem least_nats_zero (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_fuel 0 ps args = .timeout := rfl

theorem least_nats_raw_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_step (__k + 1) (.call_least_nats ps args) =
      tagOutcome kayo_least_natsOut.ret_least_nats (KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) kayo_least_natsOut.ret_least_nats

theorem least_nats_succ (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    __kayo_fn_least_nats_fuel (__k + 1) ps args = KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) := by
  unfold __kayo_fn_least_nats_fuel
  rw [least_nats_raw_succ]
  cases KayoProg.run (__kayo_body_least_nats ps args) (runFuel kayo_least_nats_step __k) <;> rfl

theorem least_nats_dispatch (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    runFuel kayo_least_nats_step __k (.call_least_nats ps args) = tagOutcome kayo_least_natsOut.ret_least_nats (__kayo_fn_least_nats_fuel __k ps args) := by
  cases __k with
  | zero => rfl
  | succ k => rw [least_nats_raw_succ, least_nats_succ]

theorem least_nats_return_tag (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) (__out : kayo_least_natsOut)
    (__h : runFuel kayo_least_nats_step __k (.call_least_nats ps args) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_least_nats __v ∧ __kayo_fn_least_nats_fuel __k ps args = .ok __v := by
  rw [least_nats_dispatch] at __h
  cases __r : __kayo_fn_least_nats_fuel __k ps args <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem least_nats_request_eval {ε : Type} (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.eval (__kayo_req_least_nats (ε := ε) ps args) (runFuel kayo_least_nats_step __k) =
      match __kayo_fn_least_nats_fuel __k ps args with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_least_nats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, least_nats_dispatch]
  cases __kayo_fn_least_nats_fuel __k ps args <;> rfl

theorem least_nats_request_run (__k : Nat) (ps : (List KGenericParam)) (args : (List KType)) :
    KayoProg.run (__kayo_req_least_nats (ε := Empty) ps args) (runFuel kayo_least_nats_step __k) = __kayo_fn_least_nats_fuel __k ps args := by
  unfold KayoProg.run
  rw [least_nats_request_eval]
  cases __kayo_fn_least_nats_fuel __k ps args <;> rfl


theorem settled_zero (ts : (List KType)) :
    __kayo_fn_settled_fuel 0 ts = .timeout := rfl

theorem settled_raw_succ (__k : Nat) (ts : (List KType)) :
    runFuel kayo_settled_step (__k + 1) (.call_settled ts) =
      tagOutcome kayo_settledOut.ret_settled (KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_settled ts) (runFuel kayo_settled_step __k) kayo_settledOut.ret_settled

theorem settled_succ (__k : Nat) (ts : (List KType)) :
    __kayo_fn_settled_fuel (__k + 1) ts = KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k) := by
  unfold __kayo_fn_settled_fuel
  rw [settled_raw_succ]
  cases KayoProg.run (__kayo_body_settled ts) (runFuel kayo_settled_step __k) <;> rfl

theorem settled_dispatch (__k : Nat) (ts : (List KType)) :
    runFuel kayo_settled_step __k (.call_settled ts) = tagOutcome kayo_settledOut.ret_settled (__kayo_fn_settled_fuel __k ts) := by
  cases __k with
  | zero => rfl
  | succ k => rw [settled_raw_succ, settled_succ]

theorem settled_return_tag (__k : Nat) (ts : (List KType)) (__out : kayo_settledOut)
    (__h : runFuel kayo_settled_step __k (.call_settled ts) = .ok __out) :
    ∃ __v : (List KType), __out = .ret_settled __v ∧ __kayo_fn_settled_fuel __k ts = .ok __v := by
  rw [settled_dispatch] at __h
  cases __r : __kayo_fn_settled_fuel __k ts <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem settled_request_eval {ε : Type} (__k : Nat) (ts : (List KType)) :
    KayoProg.eval (__kayo_req_settled (ε := ε) ts) (runFuel kayo_settled_step __k) =
      match __kayo_fn_settled_fuel __k ts with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_settled KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, settled_dispatch]
  cases __kayo_fn_settled_fuel __k ts <;> rfl

theorem settled_request_run (__k : Nat) (ts : (List KType)) :
    KayoProg.run (__kayo_req_settled (ε := Empty) ts) (runFuel kayo_settled_step __k) = __kayo_fn_settled_fuel __k ts := by
  unfold KayoProg.run
  rw [settled_request_eval]
  cases __kayo_fn_settled_fuel __k ts <;> rfl


end KayoSpec
