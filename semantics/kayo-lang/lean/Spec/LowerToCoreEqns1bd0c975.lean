module
public import Spec.LowerToCore

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem field_decl_sigs_zero (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    __kayo_fn_field_decl_sigs_fuel 0 fs nats = .timeout := rfl

theorem field_decl_sigs_raw_succ (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    runFuel kayo_field_decl_sigs_step (__k + 1) (.call_field_decl_sigs fs nats) =
      tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) kayo_field_decl_sigsOut.ret_field_decl_sigs

theorem field_decl_sigs_succ (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    __kayo_fn_field_decl_sigs_fuel (__k + 1) fs nats = KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) := by
  unfold __kayo_fn_field_decl_sigs_fuel
  rw [field_decl_sigs_raw_succ]
  cases KayoProg.run (__kayo_body_field_decl_sigs fs nats) (runFuel kayo_field_decl_sigs_step __k) <;> rfl

theorem field_decl_sigs_dispatch (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs nats) = tagOutcome kayo_field_decl_sigsOut.ret_field_decl_sigs (__kayo_fn_field_decl_sigs_fuel __k fs nats) := by
  cases __k with
  | zero => rfl
  | succ k => rw [field_decl_sigs_raw_succ, field_decl_sigs_succ]

theorem field_decl_sigs_return_tag (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) (__out : kayo_field_decl_sigsOut)
    (__h : runFuel kayo_field_decl_sigs_step __k (.call_field_decl_sigs fs nats) = .ok __out) :
    ∃ __v : (List FieldTy), __out = .ret_field_decl_sigs __v ∧ __kayo_fn_field_decl_sigs_fuel __k fs nats = .ok __v := by
  rw [field_decl_sigs_dispatch] at __h
  cases __r : __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem field_decl_sigs_request_eval {ε : Type} (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    KayoProg.eval (__kayo_req_field_decl_sigs (ε := ε) fs nats) (runFuel kayo_field_decl_sigs_step __k) =
      match __kayo_fn_field_decl_sigs_fuel __k fs nats with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_field_decl_sigs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, field_decl_sigs_dispatch]
  cases __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rfl

theorem field_decl_sigs_request_run (__k : Nat) (fs : (List KFieldDecl)) (nats : (KayoMap String Int)) :
    KayoProg.run (__kayo_req_field_decl_sigs (ε := Empty) fs nats) (runFuel kayo_field_decl_sigs_step __k) = __kayo_fn_field_decl_sigs_fuel __k fs nats := by
  unfold KayoProg.run
  rw [field_decl_sigs_request_eval]
  cases __kayo_fn_field_decl_sigs_fuel __k fs nats <;> rfl


theorem hm_bind_bits_zero (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_bits_fuel 0 bf locals bound st = .timeout := rfl

theorem hm_bind_bits_raw_succ (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_bits_step (__k + 1) (.call_hm_bind_bits bf locals bound st) =
      tagOutcome kayo_hm_bind_bitsOut.ret_hm_bind_bits (KayoProg.run (__kayo_body_hm_bind_bits bf locals bound st) (runFuel kayo_hm_bind_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_hm_bind_bits bf locals bound st) (runFuel kayo_hm_bind_bits_step __k) kayo_hm_bind_bitsOut.ret_hm_bind_bits

theorem hm_bind_bits_succ (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    __kayo_fn_hm_bind_bits_fuel (__k + 1) bf locals bound st = KayoProg.run (__kayo_body_hm_bind_bits bf locals bound st) (runFuel kayo_hm_bind_bits_step __k) := by
  unfold __kayo_fn_hm_bind_bits_fuel
  rw [hm_bind_bits_raw_succ]
  cases KayoProg.run (__kayo_body_hm_bind_bits bf locals bound st) (runFuel kayo_hm_bind_bits_step __k) <;> rfl

theorem hm_bind_bits_dispatch (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    runFuel kayo_hm_bind_bits_step __k (.call_hm_bind_bits bf locals bound st) = tagOutcome kayo_hm_bind_bitsOut.ret_hm_bind_bits (__kayo_fn_hm_bind_bits_fuel __k bf locals bound st) := by
  cases __k with
  | zero => rfl
  | succ k => rw [hm_bind_bits_raw_succ, hm_bind_bits_succ]

theorem hm_bind_bits_return_tag (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) (__out : kayo_hm_bind_bitsOut)
    (__h : runFuel kayo_hm_bind_bits_step __k (.call_hm_bind_bits bf locals bound st) = .ok __out) :
    ∃ __v : ((KayoMap String KType) × ((KayoMap String KType) × HmState)), __out = .ret_hm_bind_bits __v ∧ __kayo_fn_hm_bind_bits_fuel __k bf locals bound st = .ok __v := by
  rw [hm_bind_bits_dispatch] at __h
  cases __r : __kayo_fn_hm_bind_bits_fuel __k bf locals bound st <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem hm_bind_bits_request_eval {ε : Type} (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.eval (__kayo_req_hm_bind_bits (ε := ε) bf locals bound st) (runFuel kayo_hm_bind_bits_step __k) =
      match __kayo_fn_hm_bind_bits_fuel __k bf locals bound st with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_hm_bind_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, hm_bind_bits_dispatch]
  cases __kayo_fn_hm_bind_bits_fuel __k bf locals bound st <;> rfl

theorem hm_bind_bits_request_run (__k : Nat) (bf : (List KBitField)) (locals : (KayoMap String KType)) (bound : (KayoMap String KType)) (st : HmState) :
    KayoProg.run (__kayo_req_hm_bind_bits (ε := Empty) bf locals bound st) (runFuel kayo_hm_bind_bits_step __k) = __kayo_fn_hm_bind_bits_fuel __k bf locals bound st := by
  unfold KayoProg.run
  rw [hm_bind_bits_request_eval]
  cases __kayo_fn_hm_bind_bits_fuel __k bf locals bound st <;> rfl


end KayoSpec
