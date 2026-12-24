module
public import Spec.BuiltinsFloat

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem isqrt_from_zero (n : Int) (x : Int) :
    __kayo_fn_isqrt_from_fuel 0 n x = .timeout := rfl

theorem isqrt_from_raw_succ (__k : Nat) (n : Int) (x : Int) :
    runFuel kayo_isqrt_from_step (__k + 1) (.call_isqrt_from n x) =
      tagOutcome kayo_isqrt_fromOut.ret_isqrt_from (KayoProg.run (__kayo_body_isqrt_from n x) (runFuel kayo_isqrt_from_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_isqrt_from n x) (runFuel kayo_isqrt_from_step __k) kayo_isqrt_fromOut.ret_isqrt_from

theorem isqrt_from_succ (__k : Nat) (n : Int) (x : Int) :
    __kayo_fn_isqrt_from_fuel (__k + 1) n x = KayoProg.run (__kayo_body_isqrt_from n x) (runFuel kayo_isqrt_from_step __k) := by
  unfold __kayo_fn_isqrt_from_fuel
  rw [isqrt_from_raw_succ]
  cases KayoProg.run (__kayo_body_isqrt_from n x) (runFuel kayo_isqrt_from_step __k) <;> rfl

theorem isqrt_from_dispatch (__k : Nat) (n : Int) (x : Int) :
    runFuel kayo_isqrt_from_step __k (.call_isqrt_from n x) = tagOutcome kayo_isqrt_fromOut.ret_isqrt_from (__kayo_fn_isqrt_from_fuel __k n x) := by
  cases __k with
  | zero => rfl
  | succ k => rw [isqrt_from_raw_succ, isqrt_from_succ]

theorem isqrt_from_return_tag (__k : Nat) (n : Int) (x : Int) (__out : kayo_isqrt_fromOut)
    (__h : runFuel kayo_isqrt_from_step __k (.call_isqrt_from n x) = .ok __out) :
    ∃ __v : Int, __out = .ret_isqrt_from __v ∧ __kayo_fn_isqrt_from_fuel __k n x = .ok __v := by
  rw [isqrt_from_dispatch] at __h
  cases __r : __kayo_fn_isqrt_from_fuel __k n x <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem isqrt_from_request_eval {ε : Type} (__k : Nat) (n : Int) (x : Int) :
    KayoProg.eval (__kayo_req_isqrt_from (ε := ε) n x) (runFuel kayo_isqrt_from_step __k) =
      match __kayo_fn_isqrt_from_fuel __k n x with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_isqrt_from KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, isqrt_from_dispatch]
  cases __kayo_fn_isqrt_from_fuel __k n x <;> rfl

theorem isqrt_from_request_run (__k : Nat) (n : Int) (x : Int) :
    KayoProg.run (__kayo_req_isqrt_from (ε := Empty) n x) (runFuel kayo_isqrt_from_step __k) = __kayo_fn_isqrt_from_fuel __k n x := by
  unfold KayoProg.run
  rw [isqrt_from_request_eval]
  cases __kayo_fn_isqrt_from_fuel __k n x <;> rfl


theorem read_dvs_zero (th : Theory) (ps : (List KorePattern)) :
    __kayo_fn_read_dvs_fuel 0 th ps = .timeout := rfl

theorem read_dvs_raw_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    runFuel kayo_read_dvs_step (__k + 1) (.call_read_dvs th ps) =
      tagOutcome kayo_read_dvsOut.ret_read_dvs (KayoProg.run (__kayo_body_read_dvs th ps) (runFuel kayo_read_dvs_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_read_dvs th ps) (runFuel kayo_read_dvs_step __k) kayo_read_dvsOut.ret_read_dvs

theorem read_dvs_succ (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    __kayo_fn_read_dvs_fuel (__k + 1) th ps = KayoProg.run (__kayo_body_read_dvs th ps) (runFuel kayo_read_dvs_step __k) := by
  unfold __kayo_fn_read_dvs_fuel
  rw [read_dvs_raw_succ]
  cases KayoProg.run (__kayo_body_read_dvs th ps) (runFuel kayo_read_dvs_step __k) <;> rfl

theorem read_dvs_dispatch (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    runFuel kayo_read_dvs_step __k (.call_read_dvs th ps) = tagOutcome kayo_read_dvsOut.ret_read_dvs (__kayo_fn_read_dvs_fuel __k th ps) := by
  cases __k with
  | zero => rfl
  | succ k => rw [read_dvs_raw_succ, read_dvs_succ]

theorem read_dvs_return_tag (__k : Nat) (th : Theory) (ps : (List KorePattern)) (__out : kayo_read_dvsOut)
    (__h : runFuel kayo_read_dvs_step __k (.call_read_dvs th ps) = .ok __out) :
    ∃ __v : (Option (List FD)), __out = .ret_read_dvs __v ∧ __kayo_fn_read_dvs_fuel __k th ps = .ok __v := by
  rw [read_dvs_dispatch] at __h
  cases __r : __kayo_fn_read_dvs_fuel __k th ps <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem read_dvs_request_eval {ε : Type} (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    KayoProg.eval (__kayo_req_read_dvs (ε := ε) th ps) (runFuel kayo_read_dvs_step __k) =
      match __kayo_fn_read_dvs_fuel __k th ps with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_read_dvs KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, read_dvs_dispatch]
  cases __kayo_fn_read_dvs_fuel __k th ps <;> rfl

theorem read_dvs_request_run (__k : Nat) (th : Theory) (ps : (List KorePattern)) :
    KayoProg.run (__kayo_req_read_dvs (ε := Empty) th ps) (runFuel kayo_read_dvs_step __k) = __kayo_fn_read_dvs_fuel __k th ps := by
  unfold KayoProg.run
  rw [read_dvs_request_eval]
  cases __kayo_fn_read_dvs_fuel __k th ps <;> rfl


theorem respell_floats_zero (th : Theory) (p : KorePattern) :
    __kayo_fn_respell_floats_fuel 0 th p = .timeout := rfl

theorem respell_floats_raw_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_respell_floats_step (__k + 1) (.call_respell_floats th p) =
      tagOutcome kayo_respell_floatsOut.ret_respell_floats (KayoProg.run (__kayo_body_respell_floats th p) (runFuel kayo_respell_floats_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_respell_floats th p) (runFuel kayo_respell_floats_step __k) kayo_respell_floatsOut.ret_respell_floats

theorem respell_floats_succ (__k : Nat) (th : Theory) (p : KorePattern) :
    __kayo_fn_respell_floats_fuel (__k + 1) th p = KayoProg.run (__kayo_body_respell_floats th p) (runFuel kayo_respell_floats_step __k) := by
  unfold __kayo_fn_respell_floats_fuel
  rw [respell_floats_raw_succ]
  cases KayoProg.run (__kayo_body_respell_floats th p) (runFuel kayo_respell_floats_step __k) <;> rfl

theorem respell_floats_dispatch (__k : Nat) (th : Theory) (p : KorePattern) :
    runFuel kayo_respell_floats_step __k (.call_respell_floats th p) = tagOutcome kayo_respell_floatsOut.ret_respell_floats (__kayo_fn_respell_floats_fuel __k th p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [respell_floats_raw_succ, respell_floats_succ]

theorem respell_floats_return_tag (__k : Nat) (th : Theory) (p : KorePattern) (__out : kayo_respell_floatsOut)
    (__h : runFuel kayo_respell_floats_step __k (.call_respell_floats th p) = .ok __out) :
    ∃ __v : KorePattern, __out = .ret_respell_floats __v ∧ __kayo_fn_respell_floats_fuel __k th p = .ok __v := by
  rw [respell_floats_dispatch] at __h
  cases __r : __kayo_fn_respell_floats_fuel __k th p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem respell_floats_request_eval {ε : Type} (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.eval (__kayo_req_respell_floats (ε := ε) th p) (runFuel kayo_respell_floats_step __k) =
      match __kayo_fn_respell_floats_fuel __k th p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_respell_floats KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, respell_floats_dispatch]
  cases __kayo_fn_respell_floats_fuel __k th p <;> rfl

theorem respell_floats_request_run (__k : Nat) (th : Theory) (p : KorePattern) :
    KayoProg.run (__kayo_req_respell_floats (ε := Empty) th p) (runFuel kayo_respell_floats_step __k) = __kayo_fn_respell_floats_fuel __k th p := by
  unfold KayoProg.run
  rw [respell_floats_request_eval]
  cases __kayo_fn_respell_floats_fuel __k th p <;> rfl


theorem combos_zero (ls : (List (List FD))) :
    __kayo_fn_combos_fuel 0 ls = .timeout := rfl

theorem combos_raw_succ (__k : Nat) (ls : (List (List FD))) :
    runFuel kayo_combos_step (__k + 1) (.call_combos ls) =
      tagOutcome kayo_combosOut.ret_combos (KayoProg.run (__kayo_body_combos ls) (runFuel kayo_combos_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_combos ls) (runFuel kayo_combos_step __k) kayo_combosOut.ret_combos

theorem combos_succ (__k : Nat) (ls : (List (List FD))) :
    __kayo_fn_combos_fuel (__k + 1) ls = KayoProg.run (__kayo_body_combos ls) (runFuel kayo_combos_step __k) := by
  unfold __kayo_fn_combos_fuel
  rw [combos_raw_succ]
  cases KayoProg.run (__kayo_body_combos ls) (runFuel kayo_combos_step __k) <;> rfl

theorem combos_dispatch (__k : Nat) (ls : (List (List FD))) :
    runFuel kayo_combos_step __k (.call_combos ls) = tagOutcome kayo_combosOut.ret_combos (__kayo_fn_combos_fuel __k ls) := by
  cases __k with
  | zero => rfl
  | succ k => rw [combos_raw_succ, combos_succ]

theorem combos_return_tag (__k : Nat) (ls : (List (List FD))) (__out : kayo_combosOut)
    (__h : runFuel kayo_combos_step __k (.call_combos ls) = .ok __out) :
    ∃ __v : (List (List FD)), __out = .ret_combos __v ∧ __kayo_fn_combos_fuel __k ls = .ok __v := by
  rw [combos_dispatch] at __h
  cases __r : __kayo_fn_combos_fuel __k ls <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem combos_request_eval {ε : Type} (__k : Nat) (ls : (List (List FD))) :
    KayoProg.eval (__kayo_req_combos (ε := ε) ls) (runFuel kayo_combos_step __k) =
      match __kayo_fn_combos_fuel __k ls with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_combos KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, combos_dispatch]
  cases __kayo_fn_combos_fuel __k ls <;> rfl

theorem combos_request_run (__k : Nat) (ls : (List (List FD))) :
    KayoProg.run (__kayo_req_combos (ε := Empty) ls) (runFuel kayo_combos_step __k) = __kayo_fn_combos_fuel __k ls := by
  unfold KayoProg.run
  rw [combos_request_eval]
  cases __kayo_fn_combos_fuel __k ls <;> rfl


theorem root_bits_zero (n : Int) (target : Int) (i : Int) (r : Int) :
    __kayo_fn_root_bits_fuel 0 n target i r = .timeout := rfl

theorem root_bits_raw_succ (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) :
    runFuel kayo_root_bits_step (__k + 1) (.call_root_bits n target i r) =
      tagOutcome kayo_root_bitsOut.ret_root_bits (KayoProg.run (__kayo_body_root_bits n target i r) (runFuel kayo_root_bits_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_root_bits n target i r) (runFuel kayo_root_bits_step __k) kayo_root_bitsOut.ret_root_bits

theorem root_bits_succ (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) :
    __kayo_fn_root_bits_fuel (__k + 1) n target i r = KayoProg.run (__kayo_body_root_bits n target i r) (runFuel kayo_root_bits_step __k) := by
  unfold __kayo_fn_root_bits_fuel
  rw [root_bits_raw_succ]
  cases KayoProg.run (__kayo_body_root_bits n target i r) (runFuel kayo_root_bits_step __k) <;> rfl

theorem root_bits_dispatch (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) :
    runFuel kayo_root_bits_step __k (.call_root_bits n target i r) = tagOutcome kayo_root_bitsOut.ret_root_bits (__kayo_fn_root_bits_fuel __k n target i r) := by
  cases __k with
  | zero => rfl
  | succ k => rw [root_bits_raw_succ, root_bits_succ]

theorem root_bits_return_tag (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) (__out : kayo_root_bitsOut)
    (__h : runFuel kayo_root_bits_step __k (.call_root_bits n target i r) = .ok __out) :
    ∃ __v : Int, __out = .ret_root_bits __v ∧ __kayo_fn_root_bits_fuel __k n target i r = .ok __v := by
  rw [root_bits_dispatch] at __h
  cases __r : __kayo_fn_root_bits_fuel __k n target i r <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem root_bits_request_eval {ε : Type} (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) :
    KayoProg.eval (__kayo_req_root_bits (ε := ε) n target i r) (runFuel kayo_root_bits_step __k) =
      match __kayo_fn_root_bits_fuel __k n target i r with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_root_bits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, root_bits_dispatch]
  cases __kayo_fn_root_bits_fuel __k n target i r <;> rfl

theorem root_bits_request_run (__k : Nat) (n : Int) (target : Int) (i : Int) (r : Int) :
    KayoProg.run (__kayo_req_root_bits (ε := Empty) n target i r) (runFuel kayo_root_bits_step __k) = __kayo_fn_root_bits_fuel __k n target i r := by
  unfold KayoProg.run
  rw [root_bits_request_eval]
  cases __kayo_fn_root_bits_fuel __k n target i r <;> rfl


end KayoSpec
