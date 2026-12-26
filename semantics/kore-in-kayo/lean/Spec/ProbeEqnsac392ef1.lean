module
public import Spec.Probe

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem met_m5probe_zero (a : Ask) (held : (List String)) (e : KoreEnd) :
    __kayo_fn_met_m5probe_fuel 0 a held e = .timeout := rfl

theorem met_m5probe_raw_succ (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    runFuel kayo_met_m5probe_step (__k + 1) (.call_met_m5probe a held e) =
      tagOutcome kayo_met_m5probeOut.ret_met_m5probe (KayoProg.run (__kayo_body_met_m5probe a held e) (runFuel kayo_met_m5probe_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_met_m5probe a held e) (runFuel kayo_met_m5probe_step __k) kayo_met_m5probeOut.ret_met_m5probe

theorem met_m5probe_succ (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    __kayo_fn_met_m5probe_fuel (__k + 1) a held e = KayoProg.run (__kayo_body_met_m5probe a held e) (runFuel kayo_met_m5probe_step __k) := by
  unfold __kayo_fn_met_m5probe_fuel
  rw [met_m5probe_raw_succ]
  cases KayoProg.run (__kayo_body_met_m5probe a held e) (runFuel kayo_met_m5probe_step __k) <;> rfl

theorem met_m5probe_dispatch (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    runFuel kayo_met_m5probe_step __k (.call_met_m5probe a held e) = tagOutcome kayo_met_m5probeOut.ret_met_m5probe (__kayo_fn_met_m5probe_fuel __k a held e) := by
  cases __k with
  | zero => rfl
  | succ k => rw [met_m5probe_raw_succ, met_m5probe_succ]

theorem met_m5probe_return_tag (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) (__out : kayo_met_m5probeOut)
    (__h : runFuel kayo_met_m5probe_step __k (.call_met_m5probe a held e) = .ok __out) :
    ∃ __v : ((List String) × KoreEnd), __out = .ret_met_m5probe __v ∧ __kayo_fn_met_m5probe_fuel __k a held e = .ok __v := by
  rw [met_m5probe_dispatch] at __h
  cases __r : __kayo_fn_met_m5probe_fuel __k a held e <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem met_m5probe_request_eval {ε : Type} (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    KayoProg.eval (__kayo_req_met_m5probe (ε := ε) a held e) (runFuel kayo_met_m5probe_step __k) =
      match __kayo_fn_met_m5probe_fuel __k a held e with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_met_m5probe KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, met_m5probe_dispatch]
  cases __kayo_fn_met_m5probe_fuel __k a held e <;> rfl

theorem met_m5probe_request_run (__k : Nat) (a : Ask) (held : (List String)) (e : KoreEnd) :
    KayoProg.run (__kayo_req_met_m5probe (ε := Empty) a held e) (runFuel kayo_met_m5probe_step __k) = __kayo_fn_met_m5probe_fuel __k a held e := by
  unfold KayoProg.run
  rw [met_m5probe_request_eval]
  cases __kayo_fn_met_m5probe_fuel __k a held e <;> rfl


theorem may_lack_value_zero (a : Ask) (t : Traits) (p : KorePattern) :
    __kayo_fn_may_lack_value_fuel 0 a t p = .timeout := rfl

theorem may_lack_value_raw_succ (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) :
    runFuel kayo_may_lack_value_step (__k + 1) (.call_may_lack_value a t p) =
      tagOutcome kayo_may_lack_valueOut.ret_may_lack_value (KayoProg.run (__kayo_body_may_lack_value a t p) (runFuel kayo_may_lack_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_may_lack_value a t p) (runFuel kayo_may_lack_value_step __k) kayo_may_lack_valueOut.ret_may_lack_value

theorem may_lack_value_succ (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) :
    __kayo_fn_may_lack_value_fuel (__k + 1) a t p = KayoProg.run (__kayo_body_may_lack_value a t p) (runFuel kayo_may_lack_value_step __k) := by
  unfold __kayo_fn_may_lack_value_fuel
  rw [may_lack_value_raw_succ]
  cases KayoProg.run (__kayo_body_may_lack_value a t p) (runFuel kayo_may_lack_value_step __k) <;> rfl

theorem may_lack_value_dispatch (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) :
    runFuel kayo_may_lack_value_step __k (.call_may_lack_value a t p) = tagOutcome kayo_may_lack_valueOut.ret_may_lack_value (__kayo_fn_may_lack_value_fuel __k a t p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [may_lack_value_raw_succ, may_lack_value_succ]

theorem may_lack_value_return_tag (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) (__out : kayo_may_lack_valueOut)
    (__h : runFuel kayo_may_lack_value_step __k (.call_may_lack_value a t p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_may_lack_value __v ∧ __kayo_fn_may_lack_value_fuel __k a t p = .ok __v := by
  rw [may_lack_value_dispatch] at __h
  cases __r : __kayo_fn_may_lack_value_fuel __k a t p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem may_lack_value_request_eval {ε : Type} (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) :
    KayoProg.eval (__kayo_req_may_lack_value (ε := ε) a t p) (runFuel kayo_may_lack_value_step __k) =
      match __kayo_fn_may_lack_value_fuel __k a t p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_may_lack_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, may_lack_value_dispatch]
  cases __kayo_fn_may_lack_value_fuel __k a t p <;> rfl

theorem may_lack_value_request_run (__k : Nat) (a : Ask) (t : Traits) (p : KorePattern) :
    KayoProg.run (__kayo_req_may_lack_value (ε := Empty) a t p) (runFuel kayo_may_lack_value_step __k) = __kayo_fn_may_lack_value_fuel __k a t p := by
  unfold KayoProg.run
  rw [may_lack_value_request_eval]
  cases __kayo_fn_may_lack_value_fuel __k a t p <;> rfl


theorem asks_value_zero (p : KorePattern) :
    __kayo_fn_asks_value_fuel 0 p = .timeout := rfl

theorem asks_value_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_asks_value_step (__k + 1) (.call_asks_value p) =
      tagOutcome kayo_asks_valueOut.ret_asks_value (KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) kayo_asks_valueOut.ret_asks_value

theorem asks_value_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_asks_value_fuel (__k + 1) p = KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) := by
  unfold __kayo_fn_asks_value_fuel
  rw [asks_value_raw_succ]
  cases KayoProg.run (__kayo_body_asks_value p) (runFuel kayo_asks_value_step __k) <;> rfl

theorem asks_value_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_asks_value_step __k (.call_asks_value p) = tagOutcome kayo_asks_valueOut.ret_asks_value (__kayo_fn_asks_value_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [asks_value_raw_succ, asks_value_succ]

theorem asks_value_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_asks_valueOut)
    (__h : runFuel kayo_asks_value_step __k (.call_asks_value p) = .ok __out) :
    ∃ __v : Bool, __out = .ret_asks_value __v ∧ __kayo_fn_asks_value_fuel __k p = .ok __v := by
  rw [asks_value_dispatch] at __h
  cases __r : __kayo_fn_asks_value_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem asks_value_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_asks_value (ε := ε) p) (runFuel kayo_asks_value_step __k) =
      match __kayo_fn_asks_value_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_asks_value KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, asks_value_dispatch]
  cases __kayo_fn_asks_value_fuel __k p <;> rfl

theorem asks_value_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_asks_value (ε := Empty) p) (runFuel kayo_asks_value_step __k) = __kayo_fn_asks_value_fuel __k p := by
  unfold KayoProg.run
  rw [asks_value_request_eval]
  cases __kayo_fn_asks_value_fuel __k p <;> rfl


theorem plain_reads_zero (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_plain_reads_fuel 0 a ps = .timeout := rfl

theorem plain_reads_raw_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_plain_reads_step (__k + 1) (.call_plain_reads a ps) =
      tagOutcome kayo_plain_readsOut.ret_plain_reads (KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) kayo_plain_readsOut.ret_plain_reads

theorem plain_reads_succ (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    __kayo_fn_plain_reads_fuel (__k + 1) a ps = KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) := by
  unfold __kayo_fn_plain_reads_fuel
  rw [plain_reads_raw_succ]
  cases KayoProg.run (__kayo_body_plain_reads a ps) (runFuel kayo_plain_reads_step __k) <;> rfl

theorem plain_reads_dispatch (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    runFuel kayo_plain_reads_step __k (.call_plain_reads a ps) = tagOutcome kayo_plain_readsOut.ret_plain_reads (__kayo_fn_plain_reads_fuel __k a ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [plain_reads_raw_succ, plain_reads_succ]

theorem plain_reads_return_tag (__k : Nat) (a : Ask) (ps : (List KoreParam)) (__out : kayo_plain_readsOut)
    (__h : runFuel kayo_plain_reads_step __k (.call_plain_reads a ps) = .ok __out) :
    ∃ __v : Bool, __out = .ret_plain_reads __v ∧ __kayo_fn_plain_reads_fuel __k a ps = .ok __v := by
  rw [plain_reads_dispatch] at __h
  cases __r : __kayo_fn_plain_reads_fuel __k a ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem plain_reads_request_eval {ε : Type} (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.eval (__kayo_req_plain_reads (ε := ε) a ps) (runFuel kayo_plain_reads_step __k) =
      match __kayo_fn_plain_reads_fuel __k a ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_plain_reads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, plain_reads_dispatch]
  cases __kayo_fn_plain_reads_fuel __k a ps <;> rfl

theorem plain_reads_request_run (__k : Nat) (a : Ask) (ps : (List KoreParam)) :
    KayoProg.run (__kayo_req_plain_reads (ε := Empty) a ps) (runFuel kayo_plain_reads_step __k) = __kayo_fn_plain_reads_fuel __k a ps := by
  unfold KayoProg.run
  rw [plain_reads_request_eval]
  cases __kayo_fn_plain_reads_fuel __k a ps <;> rfl


end KayoSpec
