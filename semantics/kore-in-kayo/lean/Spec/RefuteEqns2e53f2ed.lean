module
public import Spec.Refute

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem rf_sort_uses_zero (ps : (List String)) (s : KoreSort) :
    __kayo_fn_rf_sort_uses_fuel 0 ps s = .timeout := rfl

theorem rf_sort_uses_raw_succ (__k : Nat) (ps : (List String)) (s : KoreSort) :
    runFuel kayo_rf_sort_uses_step (__k + 1) (.call_rf_sort_uses ps s) =
      tagOutcome kayo_rf_sort_usesOut.ret_rf_sort_uses (KayoProg.run (__kayo_body_rf_sort_uses ps s) (runFuel kayo_rf_sort_uses_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_sort_uses ps s) (runFuel kayo_rf_sort_uses_step __k) kayo_rf_sort_usesOut.ret_rf_sort_uses

theorem rf_sort_uses_succ (__k : Nat) (ps : (List String)) (s : KoreSort) :
    __kayo_fn_rf_sort_uses_fuel (__k + 1) ps s = KayoProg.run (__kayo_body_rf_sort_uses ps s) (runFuel kayo_rf_sort_uses_step __k) := by
  unfold __kayo_fn_rf_sort_uses_fuel
  rw [rf_sort_uses_raw_succ]
  cases KayoProg.run (__kayo_body_rf_sort_uses ps s) (runFuel kayo_rf_sort_uses_step __k) <;> rfl

theorem rf_sort_uses_dispatch (__k : Nat) (ps : (List String)) (s : KoreSort) :
    runFuel kayo_rf_sort_uses_step __k (.call_rf_sort_uses ps s) = tagOutcome kayo_rf_sort_usesOut.ret_rf_sort_uses (__kayo_fn_rf_sort_uses_fuel __k ps s) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_sort_uses_raw_succ, rf_sort_uses_succ]

theorem rf_sort_uses_return_tag (__k : Nat) (ps : (List String)) (s : KoreSort) (__out : kayo_rf_sort_usesOut)
    (__h : runFuel kayo_rf_sort_uses_step __k (.call_rf_sort_uses ps s) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_sort_uses __v ∧ __kayo_fn_rf_sort_uses_fuel __k ps s = .ok __v := by
  rw [rf_sort_uses_dispatch] at __h
  cases __r : __kayo_fn_rf_sort_uses_fuel __k ps s <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_sort_uses_request_eval {ε : Type} (__k : Nat) (ps : (List String)) (s : KoreSort) :
    KayoProg.eval (__kayo_req_rf_sort_uses (ε := ε) ps s) (runFuel kayo_rf_sort_uses_step __k) =
      match __kayo_fn_rf_sort_uses_fuel __k ps s with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_sort_uses KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_sort_uses_dispatch]
  cases __kayo_fn_rf_sort_uses_fuel __k ps s <;> rfl

theorem rf_sort_uses_request_run (__k : Nat) (ps : (List String)) (s : KoreSort) :
    KayoProg.run (__kayo_req_rf_sort_uses (ε := Empty) ps s) (runFuel kayo_rf_sort_uses_step __k) = __kayo_fn_rf_sort_uses_fuel __k ps s := by
  unfold KayoProg.run
  rw [rf_sort_uses_request_eval]
  cases __kayo_fn_rf_sort_uses_fuel __k ps s <;> rfl


theorem rf_cover_heads_zero (bound : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_rf_cover_heads_fuel 0 bound p = .timeout := rfl

theorem rf_cover_heads_raw_succ (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_rf_cover_heads_step (__k + 1) (.call_rf_cover_heads bound p) =
      tagOutcome kayo_rf_cover_headsOut.ret_rf_cover_heads (KayoProg.run (__kayo_body_rf_cover_heads bound p) (runFuel kayo_rf_cover_heads_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_cover_heads bound p) (runFuel kayo_rf_cover_heads_step __k) kayo_rf_cover_headsOut.ret_rf_cover_heads

theorem rf_cover_heads_succ (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    __kayo_fn_rf_cover_heads_fuel (__k + 1) bound p = KayoProg.run (__kayo_body_rf_cover_heads bound p) (runFuel kayo_rf_cover_heads_step __k) := by
  unfold __kayo_fn_rf_cover_heads_fuel
  rw [rf_cover_heads_raw_succ]
  cases KayoProg.run (__kayo_body_rf_cover_heads bound p) (runFuel kayo_rf_cover_heads_step __k) <;> rfl

theorem rf_cover_heads_dispatch (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    runFuel kayo_rf_cover_heads_step __k (.call_rf_cover_heads bound p) = tagOutcome kayo_rf_cover_headsOut.ret_rf_cover_heads (__kayo_fn_rf_cover_heads_fuel __k bound p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_cover_heads_raw_succ, rf_cover_heads_succ]

theorem rf_cover_heads_return_tag (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) (__out : kayo_rf_cover_headsOut)
    (__h : runFuel kayo_rf_cover_heads_step __k (.call_rf_cover_heads bound p) = .ok __out) :
    ∃ __v : (Option (List (String × (List KoreSort)))), __out = .ret_rf_cover_heads __v ∧ __kayo_fn_rf_cover_heads_fuel __k bound p = .ok __v := by
  rw [rf_cover_heads_dispatch] at __h
  cases __r : __kayo_fn_rf_cover_heads_fuel __k bound p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_cover_heads_request_eval {ε : Type} (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_cover_heads (ε := ε) bound p) (runFuel kayo_rf_cover_heads_step __k) =
      match __kayo_fn_rf_cover_heads_fuel __k bound p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_cover_heads KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_cover_heads_dispatch]
  cases __kayo_fn_rf_cover_heads_fuel __k bound p <;> rfl

theorem rf_cover_heads_request_run (__k : Nat) (bound : (List KorePattern)) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_cover_heads (ε := Empty) bound p) (runFuel kayo_rf_cover_heads_step __k) = __kayo_fn_rf_cover_heads_fuel __k bound p := by
  unfold KayoProg.run
  rw [rf_cover_heads_request_eval]
  cases __kayo_fn_rf_cover_heads_fuel __k bound p <;> rfl


theorem rf_parts_zero (p : KorePattern) :
    __kayo_fn_rf_parts_fuel 0 p = .timeout := rfl

theorem rf_parts_raw_succ (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_parts_step (__k + 1) (.call_rf_parts p) =
      tagOutcome kayo_rf_partsOut.ret_rf_parts (KayoProg.run (__kayo_body_rf_parts p) (runFuel kayo_rf_parts_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_parts p) (runFuel kayo_rf_parts_step __k) kayo_rf_partsOut.ret_rf_parts

theorem rf_parts_succ (__k : Nat) (p : KorePattern) :
    __kayo_fn_rf_parts_fuel (__k + 1) p = KayoProg.run (__kayo_body_rf_parts p) (runFuel kayo_rf_parts_step __k) := by
  unfold __kayo_fn_rf_parts_fuel
  rw [rf_parts_raw_succ]
  cases KayoProg.run (__kayo_body_rf_parts p) (runFuel kayo_rf_parts_step __k) <;> rfl

theorem rf_parts_dispatch (__k : Nat) (p : KorePattern) :
    runFuel kayo_rf_parts_step __k (.call_rf_parts p) = tagOutcome kayo_rf_partsOut.ret_rf_parts (__kayo_fn_rf_parts_fuel __k p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_parts_raw_succ, rf_parts_succ]

theorem rf_parts_return_tag (__k : Nat) (p : KorePattern) (__out : kayo_rf_partsOut)
    (__h : runFuel kayo_rf_parts_step __k (.call_rf_parts p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_rf_parts __v ∧ __kayo_fn_rf_parts_fuel __k p = .ok __v := by
  rw [rf_parts_dispatch] at __h
  cases __r : __kayo_fn_rf_parts_fuel __k p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_parts_request_eval {ε : Type} (__k : Nat) (p : KorePattern) :
    KayoProg.eval (__kayo_req_rf_parts (ε := ε) p) (runFuel kayo_rf_parts_step __k) =
      match __kayo_fn_rf_parts_fuel __k p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_parts KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_parts_dispatch]
  cases __kayo_fn_rf_parts_fuel __k p <;> rfl

theorem rf_parts_request_run (__k : Nat) (p : KorePattern) :
    KayoProg.run (__kayo_req_rf_parts (ε := Empty) p) (runFuel kayo_rf_parts_step __k) = __kayo_fn_rf_parts_fuel __k p := by
  unfold KayoProg.run
  rw [rf_parts_request_eval]
  cases __kayo_fn_rf_parts_fuel __k p <;> rfl


theorem rf_inside_zero (outer : KorePattern) (inner : KorePattern) :
    __kayo_fn_rf_inside_fuel 0 outer inner = .timeout := rfl

theorem rf_inside_raw_succ (__k : Nat) (outer : KorePattern) (inner : KorePattern) :
    runFuel kayo_rf_inside_step (__k + 1) (.call_rf_inside outer inner) =
      tagOutcome kayo_rf_insideOut.ret_rf_inside (KayoProg.run (__kayo_body_rf_inside outer inner) (runFuel kayo_rf_inside_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_rf_inside outer inner) (runFuel kayo_rf_inside_step __k) kayo_rf_insideOut.ret_rf_inside

theorem rf_inside_succ (__k : Nat) (outer : KorePattern) (inner : KorePattern) :
    __kayo_fn_rf_inside_fuel (__k + 1) outer inner = KayoProg.run (__kayo_body_rf_inside outer inner) (runFuel kayo_rf_inside_step __k) := by
  unfold __kayo_fn_rf_inside_fuel
  rw [rf_inside_raw_succ]
  cases KayoProg.run (__kayo_body_rf_inside outer inner) (runFuel kayo_rf_inside_step __k) <;> rfl

theorem rf_inside_dispatch (__k : Nat) (outer : KorePattern) (inner : KorePattern) :
    runFuel kayo_rf_inside_step __k (.call_rf_inside outer inner) = tagOutcome kayo_rf_insideOut.ret_rf_inside (__kayo_fn_rf_inside_fuel __k outer inner) := by
  cases __k with
  | zero => rfl
  | succ k => rw [rf_inside_raw_succ, rf_inside_succ]

theorem rf_inside_return_tag (__k : Nat) (outer : KorePattern) (inner : KorePattern) (__out : kayo_rf_insideOut)
    (__h : runFuel kayo_rf_inside_step __k (.call_rf_inside outer inner) = .ok __out) :
    ∃ __v : Bool, __out = .ret_rf_inside __v ∧ __kayo_fn_rf_inside_fuel __k outer inner = .ok __v := by
  rw [rf_inside_dispatch] at __h
  cases __r : __kayo_fn_rf_inside_fuel __k outer inner <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem rf_inside_request_eval {ε : Type} (__k : Nat) (outer : KorePattern) (inner : KorePattern) :
    KayoProg.eval (__kayo_req_rf_inside (ε := ε) outer inner) (runFuel kayo_rf_inside_step __k) =
      match __kayo_fn_rf_inside_fuel __k outer inner with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_rf_inside KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, rf_inside_dispatch]
  cases __kayo_fn_rf_inside_fuel __k outer inner <;> rfl

theorem rf_inside_request_run (__k : Nat) (outer : KorePattern) (inner : KorePattern) :
    KayoProg.run (__kayo_req_rf_inside (ε := Empty) outer inner) (runFuel kayo_rf_inside_step __k) = __kayo_fn_rf_inside_fuel __k outer inner := by
  unfold KayoProg.run
  rw [rf_inside_request_eval]
  cases __kayo_fn_rf_inside_fuel __k outer inner <;> rfl


end KayoSpec
