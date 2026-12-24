module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem ones_zero (k : Int) (s : String) :
    __kayo_fn_ones_fuel 0 k s = .timeout := rfl

theorem ones_raw_succ (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step (__k + 1) (.call_ones k s) =
      tagOutcome kayo_onesOut.ret_ones (KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_ones k s) (runFuel kayo_ones_step __k) kayo_onesOut.ret_ones

theorem ones_succ (__k : Nat) (k : Int) (s : String) :
    __kayo_fn_ones_fuel (__k + 1) k s = KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) := by
  unfold __kayo_fn_ones_fuel
  rw [ones_raw_succ]
  cases KayoProg.run (__kayo_body_ones k s) (runFuel kayo_ones_step __k) <;> rfl

theorem ones_dispatch (__k : Nat) (k : Int) (s : String) :
    runFuel kayo_ones_step __k (.call_ones k s) = tagOutcome kayo_onesOut.ret_ones (__kayo_fn_ones_fuel __k k s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [ones_raw_succ, ones_succ]

theorem ones_return_tag (__k : Nat) (k : Int) (s : String) (__out : kayo_onesOut)
    (__h : runFuel kayo_ones_step __k (.call_ones k s) = .ok __out) :
    ∃ __v : String, __out = .ret_ones __v ∧ __kayo_fn_ones_fuel __k k s = .ok __v := by
  rw [ones_dispatch] at __h
  cases __r : __kayo_fn_ones_fuel __k k s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem ones_request_eval {ε : Type} (__k : Nat) (k : Int) (s : String) :
    KayoProg.eval (__kayo_req_ones (ε := ε) k s) (runFuel kayo_ones_step __k) =
      match __kayo_fn_ones_fuel __k k s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_ones KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, ones_dispatch]
  cases __kayo_fn_ones_fuel __k k s <;> rfl

theorem ones_request_run (__k : Nat) (k : Int) (s : String) :
    KayoProg.run (__kayo_req_ones (ε := Empty) k s) (runFuel kayo_ones_step __k) = __kayo_fn_ones_fuel __k k s := by
  unfold KayoProg.run
  rw [ones_request_eval]
  cases __kayo_fn_ones_fuel __k k s <;> rfl


theorem determined_zero (t : KType) :
    __kayo_fn_determined_fuel 0 t = .timeout := rfl

theorem determined_raw_succ (__k : Nat) (t : KType) :
    runFuel kayo_determined_step (__k + 1) (.call_determined t) =
      tagOutcome kayo_determinedOut.ret_determined (KayoProg.run (__kayo_body_determined t) (runFuel kayo_determined_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_determined t) (runFuel kayo_determined_step __k) kayo_determinedOut.ret_determined

theorem determined_succ (__k : Nat) (t : KType) :
    __kayo_fn_determined_fuel (__k + 1) t = KayoProg.run (__kayo_body_determined t) (runFuel kayo_determined_step __k) := by
  unfold __kayo_fn_determined_fuel
  rw [determined_raw_succ]
  cases KayoProg.run (__kayo_body_determined t) (runFuel kayo_determined_step __k) <;> rfl

theorem determined_dispatch (__k : Nat) (t : KType) :
    runFuel kayo_determined_step __k (.call_determined t) = tagOutcome kayo_determinedOut.ret_determined (__kayo_fn_determined_fuel __k t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [determined_raw_succ, determined_succ]

theorem determined_return_tag (__k : Nat) (t : KType) (__out : kayo_determinedOut)
    (__h : runFuel kayo_determined_step __k (.call_determined t) = .ok __out) :
    ∃ __v : Bool, __out = .ret_determined __v ∧ __kayo_fn_determined_fuel __k t = .ok __v := by
  rw [determined_dispatch] at __h
  cases __r : __kayo_fn_determined_fuel __k t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem determined_request_eval {ε : Type} (__k : Nat) (t : KType) :
    KayoProg.eval (__kayo_req_determined (ε := ε) t) (runFuel kayo_determined_step __k) =
      match __kayo_fn_determined_fuel __k t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_determined KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, determined_dispatch]
  cases __kayo_fn_determined_fuel __k t <;> rfl

theorem determined_request_run (__k : Nat) (t : KType) :
    KayoProg.run (__kayo_req_determined (ε := Empty) t) (runFuel kayo_determined_step __k) = __kayo_fn_determined_fuel __k t := by
  unfold KayoProg.run
  rw [determined_request_eval]
  cases __kayo_fn_determined_fuel __k t <;> rfl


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
    ∃ __v : String, __out = .ret_variant_sig __v ∧ __kayo_fn_variant_sig_fuel __k vd nats = .ok __v := by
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


end KayoSpec
