import KoreLean.Proofs.Substitution.Denotation
import KoreLean.Proofs.Substitution.Match
import KoreLean.Interpreter.Step

namespace KoreLean

namespace Valuation

variable {M : Model} {ρ η : Valuation M} {θ : Var → Option Pat} {sig : Signature}

/-- All occurrences use the same chosen element. Unassigned variables
    retain their component of the ambient valuation. -/
def WithTerms (ρ η : Valuation M) (θ : Var → Option Pat) : Prop :=
  ∀ x, ρ.ReplacesAt η KSort.var KSort.var θ x

theorem WithTerms.denotes (h : ρ.WithTerms η θ) {p : Pat}
    (kind : p.binderKinds = true) :
    M.denotes ρ (p.subst KSort.var θ) = M.denotes η p :=
  Model.denote_subst KSort.var KSort.var θ ρ η p kind
    (Pat.NoCapture.id kind) (fun x _ => h x)

/-- Build one sorted valuation for every use of a simultaneous
    substitution, even if the original patterns have different supports. -/
theorem withTerms_of_singletons (sorted : ρ.Sorted sig KSort.var)
    (images : ∀ x p, θ x = some p →
      x.isSet = false ∧ p.closed = true ∧ p.binderKinds = true ∧
        ∃ z, M.carrier x.ty z ∧ M.denotes ρ p = (fun y => y = z)) :
    ∃ η : Valuation M, η.Sorted sig KSort.var ∧ ρ.WithTerms η θ := by
  have pick : ∀ x : Var, ∃ v : M.Val,
      (sig.sortOK [] x.ty = true → M.carrier x.ty v) ∧
      (θ x = none → v = ρ.elem x) ∧
      (∀ p, θ x = some p → x.isSet = false ∧ ∀ ξ, M.denotes ξ p = (fun y => y = v)) := by
    intro x
    cases hx : θ x with
    | none =>
      refine ⟨ρ.elem x, ?_, fun _ => rfl, ?_⟩
      · have ok := sorted x
        rw [KSort.subst_id] at ok
        exact fun h => (ok h).1
      · intro p hit
        contradiction
    | some p =>
      obtain ⟨elem, closed, kind, z, hz, value⟩ := images x p hx
      refine ⟨z, fun _ => hz, ?_, ?_⟩
      · intro miss
        contradiction
      · intro q hit
        have eq := Option.some.inj hit
        subst q
        exact ⟨elem, fun ξ => (Model.denote_closed KSort.var ξ ρ kind closed).trans value⟩
  let e := fun x => Classical.choose (pick x)
  let η : Valuation M := ⟨e, ρ.sets⟩
  refine ⟨η, ?_, ?_⟩
  · intro x hx
    have old := sorted x hx
    rw [KSort.subst_id] at hx old ⊢
    exact ⟨(Classical.choose_spec (pick x)).1 hx, old.2⟩
  · intro x
    have spec := Classical.choose_spec (pick x)
    unfold ReplacesAt
    cases hx : θ x with
    | none =>
      have eq : η.elem x = ρ.elem x := spec.2.1 hx
      have sets : η.sets = ρ.sets := rfl
      simp only [Var.subst_id, Model.denote, eq, sets]
    | some p =>
      obtain ⟨elem, value⟩ := spec.2.2 p hx
      intro ξ
      rw [Model.denote, ite_eq_right (by simp [elem])]
      exact value ξ

end Valuation

namespace Exec

mutual
  theorem Context.singleton_binderKinds (ctx : Context) (p : Pat)
      (ok : ctx.singleton p = true) : p.binderKinds = true := by
    cases p with
    | app h ps =>
      rw [Context.singleton, Bool.or_eq_true] at ok
      rcases ok with funH | host
      · exact (Pat.every_app_iff Pat.binderKind h ps).mpr
          ⟨rfl, ctx.singletonArgs_binderKinds ps
            (List.all_eq_true.mp (Bool.and_eq_true_iff.mp funH).2)⟩
      · exact P1.binderKinds_of_nodes (Bool.and_eq_true_iff.mp host).2
    | var _ | dv _ _ => rfl
    | _ => simp [Context.singleton] at ok

  theorem Context.singletonArgs_binderKinds (ctx : Context) (ps : List Pat)
      (ok : ∀ p ∈ ps, ctx.singleton p = true) : ∀ p ∈ ps, p.binderKinds = true := by
    cases ps with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons p ps =>
      rw [List.forall_mem_cons]
      exact ⟨ctx.singleton_binderKinds p (ok p (.head _)),
        ctx.singletonArgs_binderKinds ps (fun q hq => ok q (.tail _ hq))⟩
end

variable {M : Model} {ρ η : Valuation M} {ctx : Context} {env : Bindings}

/-- The remaining model obligation for each accepted binding. The caller
    must justify both the singleton and its membership in the declared sort. -/
def Bindings.Interpreted (ctx : Context) (ρ : Valuation M) (env : Bindings) : Prop :=
  ∀ x p, env.lookup x = some p → ctx.singleton p = true →
    ∃ z, M.carrier x.ty z ∧ M.denotes ρ p = (fun y => y = z)

theorem Bindings.Checked.valuation (ok : Bindings.Checked ctx.singleton env)
    (sorted : ρ.Sorted ctx.sig KSort.var) (values : Bindings.Interpreted ctx ρ env) :
    ∃ η : Valuation M, η.Sorted ctx.sig KSort.var ∧ ρ.WithTerms η (fun x => env.lookup x) := by
  apply Valuation.withTerms_of_singletons sorted
  intro x p hit
  obtain ⟨elem, single, closed⟩ := ok x p hit
  exact ⟨elem, closed, ctx.singleton_binderKinds p single, values x p hit single⟩

/-- The rewrite path normalizes after substitution.
    Its remaining proof obligation is local to this call to normalize. -/
theorem Context.denotes_applyBindings {p : Pat}
    (assigned : ρ.WithTerms η (fun x => env.lookup x)) (kind : p.binderKinds = true)
    (normal : let q := p.subst KSort.var (fun x => env.lookup x)
              M.denotes ρ (ctx.normalize q) = M.denotes ρ q) :
    M.denotes ρ (ctx.applyBindings env p) = M.denotes η p :=
  Eq.trans normal (assigned.denotes kind)

end Exec
end KoreLean
