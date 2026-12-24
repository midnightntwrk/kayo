module
public import Spec.Matching

public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384

namespace KayoSpec

theorem pat_items_zero (c : Coll) (p : KorePattern) :
    __kayo_fn_pat_items_fuel 0 c p = .timeout := rfl

theorem pat_items_raw_succ (__k : Nat) (c : Coll) (p : KorePattern) :
    runFuel kayo_pat_items_step (__k + 1) (.call_pat_items c p) =
      tagOutcome kayo_pat_itemsOut.ret_pat_items (KayoProg.run (__kayo_body_pat_items c p) (runFuel kayo_pat_items_step __k)) :=
  KayoProg.run_map_ret (__kayo_body_pat_items c p) (runFuel kayo_pat_items_step __k) kayo_pat_itemsOut.ret_pat_items

theorem pat_items_succ (__k : Nat) (c : Coll) (p : KorePattern) :
    __kayo_fn_pat_items_fuel (__k + 1) c p = KayoProg.run (__kayo_body_pat_items c p) (runFuel kayo_pat_items_step __k) := by
  unfold __kayo_fn_pat_items_fuel
  rw [pat_items_raw_succ]
  cases KayoProg.run (__kayo_body_pat_items c p) (runFuel kayo_pat_items_step __k) <;> rfl

theorem pat_items_dispatch (__k : Nat) (c : Coll) (p : KorePattern) :
    runFuel kayo_pat_items_step __k (.call_pat_items c p) = tagOutcome kayo_pat_itemsOut.ret_pat_items (__kayo_fn_pat_items_fuel __k c p) := by
  cases __k with
  | zero => rfl
  | succ k => rw [pat_items_raw_succ, pat_items_succ]

theorem pat_items_return_tag (__k : Nat) (c : Coll) (p : KorePattern) (__out : kayo_pat_itemsOut)
    (__h : runFuel kayo_pat_items_step __k (.call_pat_items c p) = .ok __out) :
    ∃ __v : (List KorePattern), __out = .ret_pat_items __v ∧ __kayo_fn_pat_items_fuel __k c p = .ok __v := by
  rw [pat_items_dispatch] at __h
  cases __r : __kayo_fn_pat_items_fuel __k c p <;> rw [__r] at __h <;> cases __h
  exact ⟨_, rfl, rfl⟩

theorem pat_items_request_eval {ε : Type} (__k : Nat) (c : Coll) (p : KorePattern) :
    KayoProg.eval (__kayo_req_pat_items (ε := ε) c p) (runFuel kayo_pat_items_step __k) =
      match __kayo_fn_pat_items_fuel __k c p with
      | .ok __v => .ok (.ok __v)
      | .refused __c => .refused __c
      | .timeout => .timeout := by
  unfold __kayo_req_pat_items KayoBody.bind KayoBody.request
  rw [KayoProg.eval_request_bind, pat_items_dispatch]
  cases __kayo_fn_pat_items_fuel __k c p <;> rfl

theorem pat_items_request_run (__k : Nat) (c : Coll) (p : KorePattern) :
    KayoProg.run (__kayo_req_pat_items (ε := Empty) c p) (runFuel kayo_pat_items_step __k) = __kayo_fn_pat_items_fuel __k c p := by
  unfold KayoProg.run
  rw [pat_items_request_eval]
  cases __kayo_fn_pat_items_fuel __k c p <;> rfl


end KayoSpec
