module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem each_then_zero (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_each_then_fuel 0 es th ps qs = .timeout := rfl

theorem each_then_raw_succ (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_each_then es th ps qs) =
      tagOutcome kayo_each_thenOut.ret_each_then (KayoProg.run (__kayo_body_each_then es th ps qs) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_each_then es th ps qs) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_each_then

theorem each_then_succ (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_each_then_fuel (__k + 1) es th ps qs = KayoProg.run (__kayo_body_each_then es th ps qs) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_each_then_fuel
  rw [each_then_raw_succ]
  cases KayoProg.run (__kayo_body_each_then es th ps qs) (runFuel kayo_each_then_step __k) <;> rfl

theorem each_then_dispatch (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_each_then es th ps qs) = tagOutcome kayo_each_thenOut.ret_each_then (__kayo_fn_each_then_fuel __k es th ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [each_then_raw_succ, each_then_succ]

theorem each_then_return_tag (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_each_then es th ps qs) = .ok __out) :
    ∃ __v : Matches, __out = .ret_each_then __v ∧ __kayo_fn_each_then_fuel __k es th ps qs = .ok __v := by
  rw [each_then_dispatch] at __h
  cases __r : __kayo_fn_each_then_fuel __k es th ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem each_then_request_eval {ε : Type} (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_each_then (ε := ε) es th ps qs) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_each_then_fuel __k es th ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_each_then KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, each_then_dispatch]
  cases __kayo_fn_each_then_fuel __k es th ps qs <;> rfl

theorem each_then_request_run (__k : Nat) (es : (List Env)) (th : Theory) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_each_then (ε := Empty) es th ps qs) (runFuel kayo_each_then_step __k) = __kayo_fn_each_then_fuel __k es th ps qs := by
  unfold KayoProg.run
  rw [each_then_request_eval]
  cases __kayo_fn_each_then_fuel __k es th ps qs <;> rfl


theorem lawful_miss_zero (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    __kayo_fn_lawful_miss_fuel 0 th env f ps qs m = .timeout := rfl

theorem lawful_miss_raw_succ (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    runFuel kayo_each_then_step (__k + 1) (.call_lawful_miss th env f ps qs m) =
      tagOutcome kayo_each_thenOut.ret_lawful_miss (KayoProg.run (__kayo_body_lawful_miss th env f ps qs m) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_lawful_miss th env f ps qs m) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_lawful_miss

theorem lawful_miss_succ (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    __kayo_fn_lawful_miss_fuel (__k + 1) th env f ps qs m = KayoProg.run (__kayo_body_lawful_miss th env f ps qs m) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_lawful_miss_fuel
  rw [lawful_miss_raw_succ]
  cases KayoProg.run (__kayo_body_lawful_miss th env f ps qs m) (runFuel kayo_each_then_step __k) <;> rfl

theorem lawful_miss_dispatch (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    runFuel kayo_each_then_step __k (.call_lawful_miss th env f ps qs m) = tagOutcome kayo_each_thenOut.ret_lawful_miss (__kayo_fn_lawful_miss_fuel __k th env f ps qs m) := by
  cases __k with
  | zero => rfl
  | succ k => rw [lawful_miss_raw_succ, lawful_miss_succ]

theorem lawful_miss_return_tag (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_lawful_miss th env f ps qs m) = .ok __out) :
    ∃ __v : Matches, __out = .ret_lawful_miss __v ∧ __kayo_fn_lawful_miss_fuel __k th env f ps qs m = .ok __v := by
  rw [lawful_miss_dispatch] at __h
  cases __r : __kayo_fn_lawful_miss_fuel __k th env f ps qs m <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem lawful_miss_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    KayoProg.eval (__kayo_req_lawful_miss (ε := ε) th env f ps qs m) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_lawful_miss_fuel __k th env f ps qs m with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_lawful_miss KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, lawful_miss_dispatch]
  cases __kayo_fn_lawful_miss_fuel __k th env f ps qs m <;> rfl

theorem lawful_miss_request_run (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (qs : (List KorePattern)) (m : Matches) :
    KayoProg.run (__kayo_req_lawful_miss (ε := Empty) th env f ps qs m) (runFuel kayo_each_then_step __k) = __kayo_fn_lawful_miss_fuel __k th env f ps qs m := by
  unfold KayoProg.run
  rw [lawful_miss_request_eval]
  cases __kayo_fn_lawful_miss_fuel __k th env f ps qs m <;> rfl


theorem match_args_all_zero (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_match_args_all_fuel 0 th env ps qs = .timeout := rfl

theorem match_args_all_raw_succ (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_args_all th env ps qs) =
      tagOutcome kayo_each_thenOut.ret_match_args_all (KayoProg.run (__kayo_body_match_args_all th env ps qs) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_args_all th env ps qs) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_args_all

theorem match_args_all_succ (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    __kayo_fn_match_args_all_fuel (__k + 1) th env ps qs = KayoProg.run (__kayo_body_match_args_all th env ps qs) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_args_all_fuel
  rw [match_args_all_raw_succ]
  cases KayoProg.run (__kayo_body_match_args_all th env ps qs) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_args_all_dispatch (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_match_args_all th env ps qs) = tagOutcome kayo_each_thenOut.ret_match_args_all (__kayo_fn_match_args_all_fuel __k th env ps qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_args_all_raw_succ, match_args_all_succ]

theorem match_args_all_return_tag (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_args_all th env ps qs) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_args_all __v ∧ __kayo_fn_match_args_all_fuel __k th env ps qs = .ok __v := by
  rw [match_args_all_dispatch] at __h
  cases __r : __kayo_fn_match_args_all_fuel __k th env ps qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_args_all_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_match_args_all (ε := ε) th env ps qs) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_args_all_fuel __k th env ps qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_args_all KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_args_all_dispatch]
  cases __kayo_fn_match_args_all_fuel __k th env ps qs <;> rfl

theorem match_args_all_request_run (__k : Nat) (th : Theory) (env : Env) (ps : (List KorePattern)) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_match_args_all (ε := Empty) th env ps qs) (runFuel kayo_each_then_step __k) = __kayo_fn_match_args_all_fuel __k th env ps qs := by
  unfold KayoProg.run
  rw [match_args_all_request_eval]
  cases __kayo_fn_match_args_all_fuel __k th env ps qs <;> rfl


theorem match_bag_zero (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_match_bag_fuel 0 th env c elems frames vis = .timeout := rfl

theorem match_bag_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_bag th env c elems frames vis) =
      tagOutcome kayo_each_thenOut.ret_match_bag (KayoProg.run (__kayo_body_match_bag th env c elems frames vis) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_bag th env c elems frames vis) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_bag

theorem match_bag_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_match_bag_fuel (__k + 1) th env c elems frames vis = KayoProg.run (__kayo_body_match_bag th env c elems frames vis) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_bag_fuel
  rw [match_bag_raw_succ]
  cases KayoProg.run (__kayo_body_match_bag th env c elems frames vis) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_bag_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_match_bag th env c elems frames vis) = tagOutcome kayo_each_thenOut.ret_match_bag (__kayo_fn_match_bag_fuel __k th env c elems frames vis) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_bag_raw_succ, match_bag_succ]

theorem match_bag_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_bag th env c elems frames vis) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_bag __v ∧ __kayo_fn_match_bag_fuel __k th env c elems frames vis = .ok __v := by
  rw [match_bag_dispatch] at __h
  cases __r : __kayo_fn_match_bag_fuel __k th env c elems frames vis <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_bag_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.eval (__kayo_req_match_bag (ε := ε) th env c elems frames vis) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_bag_fuel __k th env c elems frames vis with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_bag KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_bag_dispatch]
  cases __kayo_fn_match_bag_fuel __k th env c elems frames vis <;> rfl

theorem match_bag_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (elems : (List KorePattern)) (frames : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.run (__kayo_req_match_bag (ε := Empty) th env c elems frames vis) (runFuel kayo_each_then_step __k) = __kayo_fn_match_bag_fuel __k th env c elems frames vis := by
  unfold KayoProg.run
  rw [match_bag_request_eval]
  cases __kayo_fn_match_bag_fuel __k th env c elems frames vis <;> rfl


theorem match_coll_zero (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_coll_fuel 0 th env c p t = .timeout := rfl

theorem match_coll_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_coll th env c p t) =
      tagOutcome kayo_each_thenOut.ret_match_coll (KayoProg.run (__kayo_body_match_coll th env c p t) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_coll th env c p t) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_coll

theorem match_coll_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_coll_fuel (__k + 1) th env c p t = KayoProg.run (__kayo_body_match_coll th env c p t) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_coll_fuel
  rw [match_coll_raw_succ]
  cases KayoProg.run (__kayo_body_match_coll th env c p t) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_coll_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_coll th env c p t) = tagOutcome kayo_each_thenOut.ret_match_coll (__kayo_fn_match_coll_fuel __k th env c p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_coll_raw_succ, match_coll_succ]

theorem match_coll_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_coll th env c p t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_coll __v ∧ __kayo_fn_match_coll_fuel __k th env c p t = .ok __v := by
  rw [match_coll_dispatch] at __h
  cases __r : __kayo_fn_match_coll_fuel __k th env c p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_coll_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_coll (ε := ε) th env c p t) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_coll_fuel __k th env c p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_coll KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_coll_dispatch]
  cases __kayo_fn_match_coll_fuel __k th env c p t <;> rfl

theorem match_coll_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_coll (ε := Empty) th env c p t) (runFuel kayo_each_then_step __k) = __kayo_fn_match_coll_fuel __k th env c p t := by
  unfold KayoProg.run
  rw [match_coll_request_eval]
  cases __kayo_fn_match_coll_fuel __k th env c p t <;> rfl


theorem match_in_zero (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_in_fuel 0 th env p t = .timeout := rfl

theorem match_in_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_in th env p t) =
      tagOutcome kayo_each_thenOut.ret_match_in (KayoProg.run (__kayo_body_match_in th env p t) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_in th env p t) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_in

theorem match_in_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_in_fuel (__k + 1) th env p t = KayoProg.run (__kayo_body_match_in th env p t) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_in_fuel
  rw [match_in_raw_succ]
  cases KayoProg.run (__kayo_body_match_in th env p t) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_in_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_in th env p t) = tagOutcome kayo_each_thenOut.ret_match_in (__kayo_fn_match_in_fuel __k th env p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_in_raw_succ, match_in_succ]

theorem match_in_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_in th env p t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_in __v ∧ __kayo_fn_match_in_fuel __k th env p t = .ok __v := by
  rw [match_in_dispatch] at __h
  cases __r : __kayo_fn_match_in_fuel __k th env p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_in_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_in (ε := ε) th env p t) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_in_fuel __k th env p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_in KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_in_dispatch]
  cases __kayo_fn_match_in_fuel __k th env p t <;> rfl

theorem match_in_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_in (ε := Empty) th env p t) (runFuel kayo_each_then_step __k) = __kayo_fn_match_in_fuel __k th env p t := by
  unfold KayoProg.run
  rw [match_in_request_eval]
  cases __kayo_fn_match_in_fuel __k th env p t <;> rfl


theorem match_last_zero (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    __kayo_fn_match_last_fuel 0 th es p q = .timeout := rfl

theorem match_last_raw_succ (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_last th es p q) =
      tagOutcome kayo_each_thenOut.ret_match_last (KayoProg.run (__kayo_body_match_last th es p q) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_last th es p q) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_last

theorem match_last_succ (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    __kayo_fn_match_last_fuel (__k + 1) th es p q = KayoProg.run (__kayo_body_match_last th es p q) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_last_fuel
  rw [match_last_raw_succ]
  cases KayoProg.run (__kayo_body_match_last th es p q) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_last_dispatch (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_last th es p q) = tagOutcome kayo_each_thenOut.ret_match_last (__kayo_fn_match_last_fuel __k th es p q) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_last_raw_succ, match_last_succ]

theorem match_last_return_tag (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_last th es p q) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_last __v ∧ __kayo_fn_match_last_fuel __k th es p q = .ok __v := by
  rw [match_last_dispatch] at __h
  cases __r : __kayo_fn_match_last_fuel __k th es p q <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_last_request_eval {ε : Type} (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    KayoProg.eval (__kayo_req_match_last (ε := ε) th es p q) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_last_fuel __k th es p q with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_last KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_last_dispatch]
  cases __kayo_fn_match_last_fuel __k th es p q <;> rfl

theorem match_last_request_run (__k : Nat) (th : Theory) (es : (List Env)) (p : KorePattern) (q : KorePattern) :
    KayoProg.run (__kayo_req_match_last (ε := Empty) th es p q) (runFuel kayo_each_then_step __k) = __kayo_fn_match_last_fuel __k th es p q := by
  unfold KayoProg.run
  rw [match_last_request_eval]
  cases __kayo_fn_match_last_fuel __k th es p q <;> rfl


theorem match_members_zero (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    __kayo_fn_match_members_fuel 0 th env p f g qs = .timeout := rfl

theorem match_members_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_members th env p f g qs) =
      tagOutcome kayo_each_thenOut.ret_match_members (KayoProg.run (__kayo_body_match_members th env p f g qs) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_members th env p f g qs) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_members

theorem match_members_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    __kayo_fn_match_members_fuel (__k + 1) th env p f g qs = KayoProg.run (__kayo_body_match_members th env p f g qs) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_members_fuel
  rw [match_members_raw_succ]
  cases KayoProg.run (__kayo_body_match_members th env p f g qs) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_members_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_match_members th env p f g qs) = tagOutcome kayo_each_thenOut.ret_match_members (__kayo_fn_match_members_fuel __k th env p f g qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_members_raw_succ, match_members_succ]

theorem match_members_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_members th env p f g qs) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_members __v ∧ __kayo_fn_match_members_fuel __k th env p f g qs = .ok __v := by
  rw [match_members_dispatch] at __h
  cases __r : __kayo_fn_match_members_fuel __k th env p f g qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_members_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_match_members (ε := ε) th env p f g qs) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_members_fuel __k th env p f g qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_members KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_members_dispatch]
  cases __kayo_fn_match_members_fuel __k th env p f g qs <;> rfl

theorem match_members_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_match_members (ε := Empty) th env p f g qs) (runFuel kayo_each_then_step __k) = __kayo_fn_match_members_fuel __k th env p f g qs := by
  unfold KayoProg.run
  rw [match_members_request_eval]
  cases __kayo_fn_match_members_fuel __k th env p f g qs <;> rfl


theorem match_overload_zero (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_overload_fuel 0 th env p t = .timeout := rfl

theorem match_overload_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_overload th env p t) =
      tagOutcome kayo_each_thenOut.ret_match_overload (KayoProg.run (__kayo_body_match_overload th env p t) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_overload th env p t) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_overload

theorem match_overload_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    __kayo_fn_match_overload_fuel (__k + 1) th env p t = KayoProg.run (__kayo_body_match_overload th env p t) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_overload_fuel
  rw [match_overload_raw_succ]
  cases KayoProg.run (__kayo_body_match_overload th env p t) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_overload_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_overload th env p t) = tagOutcome kayo_each_thenOut.ret_match_overload (__kayo_fn_match_overload_fuel __k th env p t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_overload_raw_succ, match_overload_succ]

theorem match_overload_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_overload th env p t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_overload __v ∧ __kayo_fn_match_overload_fuel __k th env p t = .ok __v := by
  rw [match_overload_dispatch] at __h
  cases __r : __kayo_fn_match_overload_fuel __k th env p t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_overload_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_overload (ε := ε) th env p t) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_overload_fuel __k th env p t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_overload KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_overload_dispatch]
  cases __kayo_fn_match_overload_fuel __k th env p t <;> rfl

theorem match_overload_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_overload (ε := Empty) th env p t) (runFuel kayo_each_then_step __k) = __kayo_fn_match_overload_fuel __k th env p t := by
  unfold KayoProg.run
  rw [match_overload_request_eval]
  cases __kayo_fn_match_overload_fuel __k th env p t <;> rfl


theorem match_preimage_zero (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    __kayo_fn_match_preimage_fuel 0 th env f ps t = .timeout := rfl

theorem match_preimage_raw_succ (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_preimage th env f ps t) =
      tagOutcome kayo_each_thenOut.ret_match_preimage (KayoProg.run (__kayo_body_match_preimage th env f ps t) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_preimage th env f ps t) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_preimage

theorem match_preimage_succ (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    __kayo_fn_match_preimage_fuel (__k + 1) th env f ps t = KayoProg.run (__kayo_body_match_preimage th env f ps t) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_preimage_fuel
  rw [match_preimage_raw_succ]
  cases KayoProg.run (__kayo_body_match_preimage th env f ps t) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_preimage_dispatch (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_preimage th env f ps t) = tagOutcome kayo_each_thenOut.ret_match_preimage (__kayo_fn_match_preimage_fuel __k th env f ps t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_preimage_raw_succ, match_preimage_succ]

theorem match_preimage_return_tag (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_preimage th env f ps t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_preimage __v ∧ __kayo_fn_match_preimage_fuel __k th env f ps t = .ok __v := by
  rw [match_preimage_dispatch] at __h
  cases __r : __kayo_fn_match_preimage_fuel __k th env f ps t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_preimage_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_preimage (ε := ε) th env f ps t) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_preimage_fuel __k th env f ps t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_preimage KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_preimage_dispatch]
  cases __kayo_fn_match_preimage_fuel __k th env f ps t <;> rfl

theorem match_preimage_request_run (__k : Nat) (th : Theory) (env : Env) (f : String) (ps : (List KorePattern)) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_preimage (ε := Empty) th env f ps t) (runFuel kayo_each_then_step __k) = __kayo_fn_match_preimage_fuel __k th env f ps t := by
  unfold KayoProg.run
  rw [match_preimage_request_eval]
  cases __kayo_fn_match_preimage_fuel __k th env f ps t <;> rfl


theorem match_repeated_zero (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    __kayo_fn_match_repeated_fuel 0 th env c pis v t = .timeout := rfl

theorem match_repeated_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_repeated th env c pis v t) =
      tagOutcome kayo_each_thenOut.ret_match_repeated (KayoProg.run (__kayo_body_match_repeated th env c pis v t) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_repeated th env c pis v t) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_repeated

theorem match_repeated_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    __kayo_fn_match_repeated_fuel (__k + 1) th env c pis v t = KayoProg.run (__kayo_body_match_repeated th env c pis v t) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_repeated_fuel
  rw [match_repeated_raw_succ]
  cases KayoProg.run (__kayo_body_match_repeated th env c pis v t) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_repeated_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    runFuel kayo_each_then_step __k (.call_match_repeated th env c pis v t) = tagOutcome kayo_each_thenOut.ret_match_repeated (__kayo_fn_match_repeated_fuel __k th env c pis v t) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_repeated_raw_succ, match_repeated_succ]

theorem match_repeated_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_repeated th env c pis v t) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_repeated __v ∧ __kayo_fn_match_repeated_fuel __k th env c pis v t = .ok __v := by
  rw [match_repeated_dispatch] at __h
  cases __r : __kayo_fn_match_repeated_fuel __k th env c pis v t <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_repeated_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    KayoProg.eval (__kayo_req_match_repeated (ε := ε) th env c pis v t) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_repeated_fuel __k th env c pis v t with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_repeated KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_repeated_dispatch]
  cases __kayo_fn_match_repeated_fuel __k th env c pis v t <;> rfl

theorem match_repeated_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (v : KorePattern) (t : KorePattern) :
    KayoProg.run (__kayo_req_match_repeated (ε := Empty) th env c pis v t) (runFuel kayo_each_then_step __k) = __kayo_fn_match_repeated_fuel __k th env c pis v t := by
  unfold KayoProg.run
  rw [match_repeated_request_eval]
  cases __kayo_fn_match_repeated_fuel __k th env c pis v t <;> rfl


theorem match_seq_zero (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_match_seq_fuel 0 th env c pis vis = .timeout := rfl

theorem match_seq_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_seq th env c pis vis) =
      tagOutcome kayo_each_thenOut.ret_match_seq (KayoProg.run (__kayo_body_match_seq th env c pis vis) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_seq th env c pis vis) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_seq

theorem match_seq_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    __kayo_fn_match_seq_fuel (__k + 1) th env c pis vis = KayoProg.run (__kayo_body_match_seq th env c pis vis) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_seq_fuel
  rw [match_seq_raw_succ]
  cases KayoProg.run (__kayo_body_match_seq th env c pis vis) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_seq_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_match_seq th env c pis vis) = tagOutcome kayo_each_thenOut.ret_match_seq (__kayo_fn_match_seq_fuel __k th env c pis vis) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_seq_raw_succ, match_seq_succ]

theorem match_seq_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_seq th env c pis vis) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_seq __v ∧ __kayo_fn_match_seq_fuel __k th env c pis vis = .ok __v := by
  rw [match_seq_dispatch] at __h
  cases __r : __kayo_fn_match_seq_fuel __k th env c pis vis <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_seq_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.eval (__kayo_req_match_seq (ε := ε) th env c pis vis) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_seq_fuel __k th env c pis vis with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_seq KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_seq_dispatch]
  cases __kayo_fn_match_seq_fuel __k th env c pis vis <;> rfl

theorem match_seq_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (pis : (List KorePattern)) (vis : (List KorePattern)) :
    KayoProg.run (__kayo_req_match_seq (ε := Empty) th env c pis vis) (runFuel kayo_each_then_step __k) = __kayo_fn_match_seq_fuel __k th env c pis vis := by
  unfold KayoProg.run
  rw [match_seq_request_eval]
  cases __kayo_fn_match_seq_fuel __k th env c pis vis <;> rfl


theorem match_siblings_zero (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    __kayo_fn_match_siblings_fuel 0 th env p f g qs = .timeout := rfl

theorem match_siblings_raw_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step (__k + 1) (.call_match_siblings th env p f g qs) =
      tagOutcome kayo_each_thenOut.ret_match_siblings (KayoProg.run (__kayo_body_match_siblings th env p f g qs) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_match_siblings th env p f g qs) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_match_siblings

theorem match_siblings_succ (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    __kayo_fn_match_siblings_fuel (__k + 1) th env p f g qs = KayoProg.run (__kayo_body_match_siblings th env p f g qs) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_match_siblings_fuel
  rw [match_siblings_raw_succ]
  cases KayoProg.run (__kayo_body_match_siblings th env p f g qs) (runFuel kayo_each_then_step __k) <;> rfl

theorem match_siblings_dispatch (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    runFuel kayo_each_then_step __k (.call_match_siblings th env p f g qs) = tagOutcome kayo_each_thenOut.ret_match_siblings (__kayo_fn_match_siblings_fuel __k th env p f g qs) := by
  cases __k with
  | zero => rfl
  | succ k => rw [match_siblings_raw_succ, match_siblings_succ]

theorem match_siblings_return_tag (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_match_siblings th env p f g qs) = .ok __out) :
    ∃ __v : Matches, __out = .ret_match_siblings __v ∧ __kayo_fn_match_siblings_fuel __k th env p f g qs = .ok __v := by
  rw [match_siblings_dispatch] at __h
  cases __r : __kayo_fn_match_siblings_fuel __k th env p f g qs <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem match_siblings_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    KayoProg.eval (__kayo_req_match_siblings (ε := ε) th env p f g qs) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_match_siblings_fuel __k th env p f g qs with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_match_siblings KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, match_siblings_dispatch]
  cases __kayo_fn_match_siblings_fuel __k th env p f g qs <;> rfl

theorem match_siblings_request_run (__k : Nat) (th : Theory) (env : Env) (p : KorePattern) (f : String) (g : String) (qs : (List KorePattern)) :
    KayoProg.run (__kayo_req_match_siblings (ε := Empty) th env p f g qs) (runFuel kayo_each_then_step __k) = __kayo_fn_match_siblings_fuel __k th env p f g qs := by
  unfold KayoProg.run
  rw [match_siblings_request_eval]
  cases __kayo_fn_match_siblings_fuel __k th env p f g qs <;> rfl


theorem seq_frame_zero (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    __kayo_fn_seq_frame_fuel 0 th env c frame rest vis k = .timeout := rfl

theorem seq_frame_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    runFuel kayo_each_then_step (__k + 1) (.call_seq_frame th env c frame rest vis k) =
      tagOutcome kayo_each_thenOut.ret_seq_frame (KayoProg.run (__kayo_body_seq_frame th env c frame rest vis k) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_seq_frame th env c frame rest vis k) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_seq_frame

theorem seq_frame_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    __kayo_fn_seq_frame_fuel (__k + 1) th env c frame rest vis k = KayoProg.run (__kayo_body_seq_frame th env c frame rest vis k) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_seq_frame_fuel
  rw [seq_frame_raw_succ]
  cases KayoProg.run (__kayo_body_seq_frame th env c frame rest vis k) (runFuel kayo_each_then_step __k) <;> rfl

theorem seq_frame_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    runFuel kayo_each_then_step __k (.call_seq_frame th env c frame rest vis k) = tagOutcome kayo_each_thenOut.ret_seq_frame (__kayo_fn_seq_frame_fuel __k th env c frame rest vis k) := by
  cases __k with
  | zero => rfl
  | succ k => rw [seq_frame_raw_succ, seq_frame_succ]

theorem seq_frame_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_seq_frame th env c frame rest vis k) = .ok __out) :
    ∃ __v : Matches, __out = .ret_seq_frame __v ∧ __kayo_fn_seq_frame_fuel __k th env c frame rest vis k = .ok __v := by
  rw [seq_frame_dispatch] at __h
  cases __r : __kayo_fn_seq_frame_fuel __k th env c frame rest vis k <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem seq_frame_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    KayoProg.eval (__kayo_req_seq_frame (ε := ε) th env c frame rest vis k) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_seq_frame_fuel __k th env c frame rest vis k with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_seq_frame KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, seq_frame_dispatch]
  cases __kayo_fn_seq_frame_fuel __k th env c frame rest vis k <;> rfl

theorem seq_frame_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) :
    KayoProg.run (__kayo_req_seq_frame (ε := Empty) th env c frame rest vis k) (runFuel kayo_each_then_step __k) = __kayo_fn_seq_frame_fuel __k th env c frame rest vis k := by
  unfold KayoProg.run
  rw [seq_frame_request_eval]
  cases __kayo_fn_seq_frame_fuel __k th env c frame rest vis k <;> rfl


theorem seq_splits_zero (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    __kayo_fn_seq_splits_fuel 0 th env c frame rest vis k most = .timeout := rfl

theorem seq_splits_raw_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    runFuel kayo_each_then_step (__k + 1) (.call_seq_splits th env c frame rest vis k most) =
      tagOutcome kayo_each_thenOut.ret_seq_splits (KayoProg.run (__kayo_body_seq_splits th env c frame rest vis k most) (runFuel kayo_each_then_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_seq_splits th env c frame rest vis k most) (runFuel kayo_each_then_step __k) kayo_each_thenOut.ret_seq_splits

theorem seq_splits_succ (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    __kayo_fn_seq_splits_fuel (__k + 1) th env c frame rest vis k most = KayoProg.run (__kayo_body_seq_splits th env c frame rest vis k most) (runFuel kayo_each_then_step __k) := by
  unfold __kayo_fn_seq_splits_fuel
  rw [seq_splits_raw_succ]
  cases KayoProg.run (__kayo_body_seq_splits th env c frame rest vis k most) (runFuel kayo_each_then_step __k) <;> rfl

theorem seq_splits_dispatch (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    runFuel kayo_each_then_step __k (.call_seq_splits th env c frame rest vis k most) = tagOutcome kayo_each_thenOut.ret_seq_splits (__kayo_fn_seq_splits_fuel __k th env c frame rest vis k most) := by
  cases __k with
  | zero => rfl
  | succ k => rw [seq_splits_raw_succ, seq_splits_succ]

theorem seq_splits_return_tag (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) (__out : kayo_each_thenOut)
    (__h : runFuel kayo_each_then_step __k (.call_seq_splits th env c frame rest vis k most) = .ok __out) :
    ∃ __v : Matches, __out = .ret_seq_splits __v ∧ __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most = .ok __v := by
  rw [seq_splits_dispatch] at __h
  cases __r : __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem seq_splits_request_eval {ε : Type} (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    KayoProg.eval (__kayo_req_seq_splits (ε := ε) th env c frame rest vis k most) (runFuel kayo_each_then_step __k) =
      match __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_seq_splits KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, seq_splits_dispatch]
  cases __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most <;> rfl

theorem seq_splits_request_run (__k : Nat) (th : Theory) (env : Env) (c : Coll) (frame : KorePattern) (rest : (List KorePattern)) (vis : (List KorePattern)) (k : Int) (most : Int) :
    KayoProg.run (__kayo_req_seq_splits (ε := Empty) th env c frame rest vis k most) (runFuel kayo_each_then_step __k) = __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most := by
  unfold KayoProg.run
  rw [seq_splits_request_eval]
  cases __kayo_fn_seq_splits_fuel __k th env c frame rest vis k most <;> rfl


end KayoSpec
