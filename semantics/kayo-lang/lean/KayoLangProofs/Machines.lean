import Spec.Check
import Spec.EvalEqns

open KayoSpec
namespace KayoLangProofs

abbrev Tapes := KayoMap String KVal

theorem other_tape (m : Tapes) (x y : String) (v : KVal) (ne : x ≠ y) :
    (m.insert x v).get y = m.get y := by
  cases m with
  | mk entries =>
    induction entries with
    | nil => simp [KayoMap.insert, KayoMap.insert.go, KayoMap.get, ne]
    | cons p ps ih =>
      rcases p with ⟨k, val⟩
      simp only [KayoMap.insert, KayoMap.insert.go, KayoMap.get] at *
      by_cases e : x = k
      · subst k; simp [ne]
      · cases KayoKeyOrd.kLt x k <;> by_cases eq : k = y <;> simp [e, ne, eq, ih]

def protects (name : String) : List KTapeDiff → Prop
  | [] => True
  | .Read _ _ :: rest => protects name rest
  | .Write k _ _ :: rest => k ≠ name ∧ protects name rest

theorem checked_protects (name : String) (ty : KType) (decls : KayoMap String (Bool × KType))
    (env : CheckEnv) (emits : Bool) (hooks : KayoSet String) (ds : List KTapeDiff)
    (ro : decls.get name = some (true, ty))
    (ok : __kayo_fn_check_rule_diffs ds decls env emits hooks = .ok (.ok ())) :
    protects name ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    cases d with
    | Read k p =>
      rw [__kayo_fn_check_rule_diffs] at ok
      simp only [KayoProg.run, KayoProg.eval_finish, KayoProg.eval_bind, KayoProg.eval_err,
        KayoProg.eval_lift, Bind.bind, pure] at ok
      cases h : decls.contains k <;> rw [h] at ok
      · cases ok
      apply ih
      cases ht : __kayo_fn_check_rule_diffs ds decls env emits hooks <;>
        rw [ht] at ok <;> first | exact ok | contradiction
    | Write k p rhs =>
      rw [__kayo_fn_check_rule_diffs] at ok
      simp only [KayoProg.run, KayoProg.eval_finish, KayoProg.eval_bind, KayoProg.eval_err,
        KayoProg.eval_lift, Bind.bind, pure] at ok
      cases h : decls.get k with
      | none =>
        rw [h] at ok
        cases ok
      | some pair =>
        rcases pair with ⟨flag, t⟩
        cases flag <;>
          rw [h] at ok
        case true => cases ok
        dsimp only at ok
        refine ⟨(fun e => by rw [e, ro] at h; cases h), ih ?_⟩
        cases he : __kayo_fn_check_expr_static rhs env true true emits hooks with
        | ok r =>
          cases r <;> rw [he] at ok
          case error => cases ok
          cases hc : __kayo_fn_check_expected rhs t env with
          | ok rc =>
            cases rc <;> rw [hc] at ok
            case error => cases ok
            cases ht : __kayo_fn_check_rule_diffs ds decls env emits hooks <;>
              rw [ht] at ok <;> first | exact ok | contradiction
          | _ => rw [hc] at ok; contradiction
        | _ => rw [he] at ok; contradiction

abbrev Run := kayo_eval_trace_method_callIn → Outcome kayo_eval_trace_method_callOut
abbrev Body := KayoBody kayo_eval_trace_method_callIn kayo_eval_trace_method_callOut Empty

theorem run_bind {α β : Type} (x : Body α) (k : α → Body β) (f : Run) :
    (x >>= k).run f = (x.run f >>= fun a => (k a).run f) := by
  change KayoProg.run (x >>= k) f = (KayoProg.run x f >>= fun a => (k a).run f)
  rw [KayoProg.run_bind]
  cases KayoProg.run x f <;> rfl

theorem run_bind_fn {α β : Type} (x : Body α) (k : α → Body β) (f : Run) :
    (KayoProg.bind x k).run f = (x.run f >>= fun a => (k a).run f) := run_bind x k f

theorem run_request (s : kayo_eval_trace_method_callIn) (f : Run) :
    (KayoBody.request s : Body _).run f = f s :=
  KayoProg.run_request s f

theorem run_pure {α : Type} (a : α) (f : Run) :
    (pure a : Body α).run f = .ok a := rfl

theorem bind_ok {α β : Type} {r : Outcome α} {k : α → Outcome β} {b : β}
    (h : (r >>= k) = .ok b) : ∃ a, r = .ok a ∧ k a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | _ => contradiction

theorem ok_bind {α β : Type} (a : α) (k : α → Outcome β) : (Outcome.ok a >>= k) = k a := rfl

abbrev dispatch := runFuel kayo_eval_trace_method_call_step

theorem writes_preserve (name : String) (tys : KayoMap String KType) (w : EvalWorld)
    (env before after effs effs' : Tapes) (ds : List KTapeDiff) (fuel : Nat)
    (safe : protects name ds)
    (hit : dispatch fuel (.call_apply_rule_writes_eff ds tys before w env effs) =
      .ok (.ret_apply_rule_writes_eff (.ok after, effs'))) :
    after.get name = before.get name := by
  induction ds generalizing fuel before effs with
  | nil =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      change ((do
        let v ← __kayo_body_apply_rule_writes_eff [] tys before w env effs
        pure (kayo_eval_trace_method_callOut.ret_apply_rule_writes_eff v)) : Body _).run
          (dispatch n) = _ at hit
      rw [run_bind] at hit
      obtain ⟨v, hv, ret⟩ := bind_ok hit
      rw [run_pure] at ret
      cases ret
      simp only [__kayo_body_apply_rule_writes_eff, run_bind] at hv
      obtain ⟨_, _, hv⟩ := bind_ok hv
      rw [run_pure] at hv
      cases hv
      rfl
  | cons d ds ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      change ((do
        let v ← __kayo_body_apply_rule_writes_eff (d :: ds) tys before w env effs
        pure (kayo_eval_trace_method_callOut.ret_apply_rule_writes_eff v)) : Body _).run
          (dispatch n) = _ at hit
      rw [run_bind] at hit
      obtain ⟨v, hv, ret⟩ := bind_ok hit
      rw [run_pure] at ret
      cases ret
      cases d with
      | Read k p =>
        simp only [__kayo_body_apply_rule_writes_eff, __kayo_req_apply_rule_writes_eff,
          run_bind, run_bind_fn, run_request] at hv
        obtain ⟨_, _, hv⟩ := bind_ok hv
        obtain ⟨out, call, ret⟩ := bind_ok hv
        split at ret <;> try contradiction
        rw [run_pure] at ret
        cases ret
        exact ih before effs n safe call
      | Write k p rhs =>
        simp only [__kayo_body_apply_rule_writes_eff, __kayo_req_eval_expr_eff,
          __kayo_req_apply_rule_writes_eff, run_bind, run_bind_fn, run_request] at hv
        obtain ⟨_, _, hv⟩ := bind_ok hv
        obtain ⟨resPair, _, cont⟩ := bind_ok hv
        cases resPair with
        | mk flow effs1 =>
          cases flow <;> try (cases cont)
          simp only [run_bind, run_bind_fn, run_request] at cont
          obtain ⟨cv, _, next⟩ := bind_ok cont
          obtain ⟨pruned, _, next2⟩ := bind_ok next
          obtain ⟨out, call, ret⟩ := bind_ok next2
          split at ret <;> try contradiction
          rw [run_pure] at ret
          cases ret
          obtain ⟨ne, rest⟩ := safe
          exact (ih _ effs1 n rest call).trans (other_tape before k name pruned ne)

theorem readonly_preserved (name : String) (ty : KType) (decls : KayoMap String (Bool × KType))
    (ctx : CheckEnv) (emits : Bool) (hooks : KayoSet String) (ds : List KTapeDiff)
    (tys : KayoMap String KType) (w : EvalWorld) (env before after effs effs' : Tapes)
    (ro : decls.get name = some (true, ty))
    (ok : __kayo_fn_check_rule_diffs ds decls ctx emits hooks = .ok (.ok ()))
    (hit : __kayo_fn_apply_rule_writes_eff ds tys before w env effs = .ok (.ok after, effs')) :
    after.get name = before.get name := by
  unfold __kayo_fn_apply_rule_writes_eff __kayo_fn_apply_rule_writes_eff_fuel at hit
  obtain ⟨out, call, ret⟩ := bind_ok hit
  split at ret <;> try contradiction
  change Outcome.ok _ = _ at ret
  cases ret
  exact writes_preserve name tys w env before after effs effs' ds defaultFuel
    (checked_protects name ty decls ctx emits hooks ds ro ok) call

theorem first_enabled (sm : SealedMachine) (r : SealedRule) (rs : List SealedRule)
    (cur next value : KVal) (w : EvalWorld) (n : Nat) (auto : r.has_params = false)
    (hit : __kayo_fn_try_fire_rule_fuel n sm r [] cur w = .ok (.Fired next value)) :
    __kayo_fn_try_auto_rules_fuel (n+1) sm (r :: rs) cur w = .ok (.Fired next value) := by
  unfold __kayo_fn_try_fire_rule_fuel at hit
  obtain ⟨out, call, ret⟩ := bind_ok hit
  split at ret <;> try contradiction
  change Outcome.ok _ = _ at ret
  cases ret
  unfold __kayo_fn_try_auto_rules_fuel
  rw [runFuel]
  simp only [kayo_eval_trace_method_call_step, kayo_eval_trace_method_call_body,
    __kayo_body_try_auto_rules, __kayo_req_try_fire_rule, __kayo_req_try_auto_rules,
    run_bind, run_bind_fn, run_pure, ok_bind, auto, Bool.false_eq_true,
    ↓reduceIte, run_request, call]
  rfl

theorem skip_disabled (sm : SealedMachine) (r : SealedRule) (rs : List SealedRule)
    (cur : KVal) (w : EvalWorld) (n : Nat) (auto : r.has_params = false)
    (miss : __kayo_fn_try_fire_rule_fuel n sm r [] cur w = .ok .NotEnabled) :
    __kayo_fn_try_auto_rules_fuel (n+1) sm (r :: rs) cur w =
    __kayo_fn_try_auto_rules_fuel n sm rs cur w := by
  unfold __kayo_fn_try_fire_rule_fuel at miss
  obtain ⟨out, call, ret⟩ := bind_ok miss
  split at ret <;> try contradiction
  change Outcome.ok _ = _ at ret
  cases ret
  unfold __kayo_fn_try_auto_rules_fuel
  rw [runFuel]
  simp only [kayo_eval_trace_method_call_step, kayo_eval_trace_method_call_body,
    __kayo_body_try_auto_rules, __kayo_req_try_fire_rule, __kayo_req_try_auto_rules,
    run_bind, run_bind_fn, run_pure, ok_bind, auto, Bool.false_eq_true,
    ↓reduceIte, run_request, call]
  cases runFuel kayo_eval_trace_method_call_step n (.call_try_auto_rules sm rs cur w) with
  | ok v =>
    simp only [ok_bind]
    split <;> simp [KayoProg.run, KayoProg.eval, KayoProg.run_kRefuse, Outcome.bind, bind, pure]
  | _ => rfl

theorem machine_budget_exhausted (sm : SealedMachine) (steps : List KVal) (cur : KVal)
    (arms : List KHandleArm) (w : EvalWorld) (env : Tapes) (n : Nat) (budget : Int)
    (exhausted : budget ≤ 0) {next value : KVal}
    (hit : __kayo_fn_try_auto_rules_fuel n sm sm.rls cur w = .ok (.Fired next value)) :
    __kayo_fn_machine_run_loop_fuel (n + 1) sm steps cur arms w env budget =
      .ok (.Incomplete (__kayo_fn_machine_fuel_reason w.limits)) := by
  rw [machine_run_loop_succ]
  simp only [__kayo_body_machine_run_loop, KayoProg.run_bind, try_auto_rules_request_run,
    hit, KayoProg.run_pure, decide_eq_true_eq, exhausted, ↓reduceIte]

theorem guard_rollback (sm : SealedMachine) (r : SealedRule) (args : List KVal)
    (machine : String) (tps ro params matched bindings effs effs1 : Tapes) (st ev : KVal)
    (w : EvalWorld) (block : KBlock) (n : Nat)
    (reads : __kayo_fn_bind_readonly_tapes tps.entries sm.ro_tps .empty = .ok ro)
    (bound : __kayo_fn_bind_fn_params r.params args ro = .ok params)
    (state : (match r.trans with
      | none => Outcome.ok (some params)
      | some (pat, _) => __kayo_fn_match_state_pat pat sm.state_owner st params) = .ok (some matched))
    (diffs : __kayo_fn_match_rule_diffs r.diffs tps matched = .ok (some bindings))
    (guard : r.wh = some block)
    (failed : __kayo_fn_eval_rule_where_eff_fuel n block
      (if w.in_rule_mode = true then w else { w with in_rule_mode := true })
      bindings .NoneVal effs = .ok (.Rollback, effs1)) :
    __kayo_fn_try_fire_rule_eff_fuel (n+1) sm r args (.Step machine tps st ev) w effs =
      .ok (.NotEnabled, effs1) := by
  unfold __kayo_fn_eval_rule_where_eff_fuel at failed
  obtain ⟨out, call, ret⟩ := bind_ok failed
  split at ret <;> try contradiction
  change Outcome.ok _ = _ at ret
  cases ret
  unfold __kayo_fn_try_fire_rule_eff_fuel
  rw [runFuel]
  simp only [kayo_eval_trace_method_call_step, kayo_eval_trace_method_call_body,
    __kayo_body_try_fire_rule_eff, __kayo_req_eval_rule_where_eff,
    run_bind, run_pure, ok_bind, reads, bound,
    KayoProg.run_lift, KayoProg.run_kLift]
  cases trans : r.trans with
  | none =>
    rw [trans] at state
    cases state
    cases hmode : w.in_rule_mode <;>
      simp only [hmode, Bool.false_eq_true, ↓reduceIte, run_bind, run_bind_fn, run_pure,
        ok_bind, run_request, diffs, guard, KayoProg.run_lift] at call ⊢ <;>
      rw [call] <;> rfl
  | some pair =>
    rcases pair with ⟨pat, target⟩
    rw [trans] at state
    change __kayo_fn_match_state_pat pat sm.state_owner st params = _ at state
    cases hmode : w.in_rule_mode <;>
      simp only [hmode, Bool.false_eq_true, ↓reduceIte, state, run_bind, run_bind_fn, run_pure,
        ok_bind, run_request, diffs, guard, KayoProg.run_lift] at call ⊢ <;>
      rw [call] <;> rfl

end KayoLangProofs
