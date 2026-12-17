import KoreLean.Proofs.Substitution.Equation
import KoreLean.Proofs.WrittenProfiles

namespace KoreLean.Exec.Context

variable {ctx : Context} {eqn : Equation} {args : List Pat} {env : Bindings}

theorem bindWitness_checked (ctx : Context) (env : Bindings) (x : Var) (written : Pat)
    (ok : Bindings.Checked ctx.singleton env) :
    Bindings.Checked ctx.singleton (ctx.bindWitness env x written) ∧
      Bindings.Extends (ctx.bindWitness env x written) env := by
  unfold bindWitness
  dsimp only
  split
  · cases hit : matchEquation ctx.singleton env (.var x)
        (written.subst KSort.var (fun y => env.lookup y)) with
    | none => exact ⟨ok, .refl _⟩
    | some out =>
      obtain ⟨checked, ext, _⟩ := matchEquation_spec ctx.singleton env _ _ out ok hit
      exact ⟨checked, ext⟩
  · exact ⟨ok, .refl _⟩

private theorem hint_checked (ctx : Context) (goal : Pat) (env : Bindings) (pattern value : Pat)
    (ok : Bindings.Checked ctx.singleton env) :
    Bindings.Checked ctx.singleton ((ctx.hint goal env pattern value).getD env) ∧
      Bindings.Extends ((ctx.hint goal env pattern value).getD env) env := by
  cases found : ctx.hint goal env pattern value with
  | none => exact ⟨ok, .refl _⟩
  | some out =>
    obtain ⟨candidate, _, inner⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨written, _, hit⟩ := List.exists_of_findSome?_eq_some inner
    unfold tryHint at hit
    obtain ⟨bs, picked, rest⟩ := Option.bind_eq_some_iff.mp hit
    have eq : bs = out := Option.some.inj (Written.after_guard rest).2
    subst bs
    exact matchHint_spec ctx.singleton env written candidate out ok picked

theorem infer_checked (ctx : Context) (goal : Pat) (env : Bindings) (p : Pat)
    (ok : Bindings.Checked ctx.singleton env) :
    Bindings.Checked ctx.singleton (ctx.inferArguments goal env p) ∧
      Bindings.Extends (ctx.inferArguments goal env p) env := by
  fun_induction inferArguments ctx goal env p
  case case1 first second =>
    obtain ⟨checked, one⟩ := first ok
    obtain ⟨out, two⟩ := second checked
    exact ⟨out, two.trans one⟩
  all_goals first
    | exact bindWitness_checked ctx _ _ _ ok
    | exact hint_checked ctx goal _ _ _ ok
    | exact ⟨ok, .refl _⟩

theorem inferRounds_checked (ctx : Context) (goal : Pat) (n : Nat) (env : Bindings)
    (ok : Bindings.Checked ctx.singleton env) :
    Bindings.Checked ctx.singleton (ctx.inferRounds goal n env) ∧
      Bindings.Extends (ctx.inferRounds goal n env) env := by
  induction n generalizing env with
  | zero => exact ⟨ok, .refl _⟩
  | succ n ih =>
    obtain ⟨checked, one⟩ := infer_checked ctx goal env goal ok
    unfold inferRounds
    dsimp only
    split
    · exact ⟨checked, one⟩
    · obtain ⟨out, two⟩ := ih _ checked
      exact ⟨out, two.trans one⟩

theorem matchCall_spec (hit : ctx.matchCall eqn args = some env) :
    Bindings.Checked ctx.singleton env ∧
    (Pat.app eqn.head eqn.args).subst KSort.var (fun x => env.lookup x) = .app eqn.head args ∧
    ∀ x p, env.lookup x = some p →
      ctx.sig.result? p = some x.ty ∧ p.every (P1.nodeOK ctx.sig []) = true := by
  unfold matchCall at hit
  obtain ⟨initial, base, rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ok, _, rebuild⟩ :=
    matchEquationArgs_spec ctx.singleton [] eqn.args args initial (.nil _) base
  let out := match eqn.premise with
    | none => initial
    | some p => ctx.inferRounds p premiseRounds initial
  have growth : Bindings.Checked ctx.singleton out ∧ Bindings.Extends out initial := by
    unfold out
    cases eqn.premise with
    | none => exact ⟨ok, .refl _⟩
    | some p => exact inferRounds_checked _ p _ _ ok
  obtain ⟨typed, returned⟩ := Written.after_guard rest
  have same : out = env := Option.some.inj returned
  have types : out.all (fun pair =>
      ctx.sig.result? pair.2 == some pair.1.ty && pair.2.every (P1.nodeOK ctx.sig [])) = true :=
    typed
  subst env
  refine ⟨growth.1, ?_, ?_⟩
  · rw [Pat.subst, Head.subst_id, rebuild out growth.2]
  · intro x p lookup
    have member : (x,p) ∈ out := by
      obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp lookup
      rw [eq]
      exact List.mem_append_right _ (.head _)
    have h := List.all_eq_true.mp types (x,p) member
    exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context

variable {ctx : Context} {eqn : Equation} {args : List Pat} {env : Bindings}

theorem matchCall_rebuild (hit : ctx.matchCall eqn args = some env) {more : Bindings}
    (ext : Bindings.Extends more env) :
    (Pat.app eqn.head eqn.args).subst KSort.var (fun x => more.lookup x) = .app eqn.head args := by
  unfold matchCall at hit
  obtain ⟨initial, base, rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨ok, _, rebuild⟩ :=
    matchEquationArgs_spec ctx.singleton [] eqn.args args initial (.nil _) base
  let out := match eqn.premise with
    | none => initial
    | some p => ctx.inferRounds p premiseRounds initial
  have growth : Bindings.Extends out initial := by
    unfold out
    cases eqn.premise with
    | none => exact .refl _
    | some p => exact (inferRounds_checked _ p _ _ ok).2
  obtain ⟨_, returned⟩ := Written.after_guard rest
  have same : out = env := Option.some.inj returned
  subst env
  rw [Pat.subst, Head.subst_id, rebuild more (ext.trans growth)]

/-- The binding facts every accepted candidate carries. -/
def CallFacts (ctx : Context) (env : Bindings) : Prop :=
  Bindings.Checked ctx.singleton env ∧
    ∀ x p, env.lookup x = some p →
      ctx.sig.result? p = some x.ty ∧ p.every (P1.nodeOK ctx.sig []) = true

private theorem witness_facts {args : List Pat} {x : Var} {c : Pat} (mem : c ∈ ctx.witnesses args x) :
    ctx.singleton c = true ∧ c.closed = true ∧ ctx.sig.result? c = some x.ty ∧
      c.every (P1.nodeOK ctx.sig []) = true := by
  unfold witnesses at mem
  have cond := (List.mem_filter.mp mem).2
  simp only [Bool.and_eq_true, beq_iff_eq] at cond
  obtain ⟨⟨⟨closed, result⟩, nodes⟩, single⟩ := cond
  exact ⟨single, closed, result, nodes⟩

private theorem lookup_cons (x y : Var) (c : Pat) (env : Bindings) :
    List.lookup y ((x, c) :: env) = if y = x then some c else env.lookup y := by
  by_cases same : y = x
  · subst same
    simp [List.lookup]
  · have ne : (y == x) = false := beq_eq_false_iff_ne.mpr same
    simp [List.lookup, ne, same]

theorem complete_facts {args : List Pat} {xs : List Var} {env out : Bindings} (facts : CallFacts ctx env)
    (mem : out ∈ ctx.complete args xs env) : CallFacts ctx out ∧ Bindings.Extends out env := by
  induction xs generalizing env with
  | nil =>
    rw [complete, List.mem_singleton] at mem
    subst out
    exact ⟨facts, .refl _⟩
  | cons x xs ih =>
    rw [complete] at mem
    split at mem
    · exact ih facts mem
    · rename_i fresh
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at fresh
      obtain ⟨plain, unbound⟩ := fresh
      obtain ⟨c, picked, inner⟩ := List.mem_flatMap.mp mem
      obtain ⟨single, closed, result, nodes⟩ := witness_facts picked
      have step : CallFacts ctx ((x, c) :: env) ∧ Bindings.Extends ((x, c) :: env) env := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro y v hit
          rw [lookup_cons] at hit
          split at hit
          · rename_i same
            subst same
            cases Option.some.inj hit
            exact ⟨plain, single, closed⟩
          · exact facts.1 y v hit
        · intro y v hit
          rw [lookup_cons] at hit
          split at hit
          · rename_i same
            subst same
            cases Option.some.inj hit
            exact ⟨result, nodes⟩
          · exact facts.2 y v hit
        · intro y v hit
          rw [lookup_cons]
          split
          · rename_i same
            subst same
            rw [unbound] at hit
            cases hit
          · exact hit
      obtain ⟨done, grown⟩ := ih step.1 inner
      exact ⟨done, grown.trans step.2⟩

theorem callBindings_spec (mem : env ∈ ctx.callBindings eqn args) :
    Bindings.Checked ctx.singleton env ∧
    (Pat.app eqn.head eqn.args).subst KSort.var (fun x => env.lookup x) = .app eqn.head args ∧
    ∀ x p, env.lookup x = some p →
      ctx.sig.result? p = some x.ty ∧ p.every (P1.nodeOK ctx.sig []) = true := by
  unfold callBindings at mem
  split at mem
  · cases mem
  · rename_i base matched
    obtain ⟨ok, _, typed⟩ := matchCall_spec matched
    have facts : CallFacts ctx base := ⟨ok, typed⟩
    have result : CallFacts ctx env ∧ Bindings.Extends env base := by
      dsimp only at mem
      split at mem
      · rw [List.mem_singleton] at mem
        subst env
        exact ⟨facts, .refl _⟩
      · exact complete_facts facts mem
    exact ⟨result.1.1, matchCall_rebuild matched result.2, result.1.2⟩

end KoreLean.Exec.Context
