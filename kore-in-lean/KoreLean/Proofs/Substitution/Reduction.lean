import KoreLean.Proofs.Substitution.Call

namespace KoreLean.Exec

namespace Bindings

def applyTo (env : Bindings) (p : Pat) : Pat := p.subst KSort.var (fun x => env.lookup x)

end Bindings

namespace Context

variable {M : Model} {ρ : Valuation M} {ctx : Context} {eqn : Equation}
  {h : Head} {args : List Pat} {result : Pat} {t : KSort}

variable {check : Pat → Pat} {cap : Nat}

/-- Expose the successful branches of the actual equation reducer. -/
theorem reduceEquation_spec (hit : ctx.reduceEquation? check cap h args eqn = some result) :
    h = eqn.head ∧ ∃ env,
      env ∈ ctx.callBindings eqn args ∧
      (∀ p, eqn.premise = some p →
        (Bindings.applyTo env p).closed = true ∧
        isTop (check (Bindings.applyTo env p)) = true) ∧
      (Bindings.applyTo env eqn.rhs).closed = true ∧
      ctx.simplify (Bindings.applyTo env eqn.rhs) = result := by
  unfold reduceEquation? at hit
  obtain ⟨same, rest⟩ := Written.after_guard hit
  obtain ⟨env, found, rest⟩ := Option.bind_eq_some_iff.mp rest
  have matched := List.mem_of_find?_eq_some found
  have premise := List.find?_some found
  obtain ⟨closed, returned⟩ := Written.after_guard rest
  refine ⟨eq_of_beq same, env, matched, ?_, (Bool.and_eq_true_iff.mp closed).2,
    Option.some.inj returned⟩
  intro p hp
  rw [hp, acceptPremise] at premise
  obtain ⟨ok, top⟩ := Bool.and_eq_true_iff.mp premise
  exact ⟨(Bool.and_eq_true_iff.mp ok).2, top⟩

/-- The remaining normalization and singleton obligations are local to
    accepted bindings and to calls made by this reduction. -/
structure EquationChecks (ctx : Context) (check : Pat → Pat) (ρ : Valuation M) (eqn : Equation)
    (args : List Pat) (t : KSort) : Prop where
  values : ∀ env, env ∈ ctx.callBindings eqn args →
    Bindings.Interpreted ctx ρ env
  premise : ∀ env, env ∈ ctx.callBindings eqn args →
    ∀ p, eqn.premise = some p → (Bindings.applyTo env p).closed = true →
    isTop (check (Bindings.applyTo env p)) = true →
    Included (M.carrier t) (M.denotes ρ (Bindings.applyTo env p))
  rhs : ∀ env, env ∈ ctx.callBindings eqn args →
    (Bindings.applyTo env eqn.rhs).closed = true →
    M.denotes ρ (ctx.simplify (Bindings.applyTo env eqn.rhs)) =
      M.denotes ρ (Bindings.applyTo env eqn.rhs)

theorem denotes_reduceEquation (sorted : ρ.Sorted ctx.sig KSort.var)
    (bound : eqn.Bound) (valid : eqn.ValidAt ctx.sig M t)
    (checks : ctx.EquationChecks check ρ eqn args t)
    (hit : ctx.reduceEquation? check cap h args eqn = some result) :
    M.denotes ρ (.app h args) = M.denotes ρ result := by
  obtain ⟨rfl, env, matched, guards, closed, rfl⟩ := reduceEquation_spec hit
  obtain ⟨ok, reconstruct, _⟩ := callBindings_spec matched
  obtain ⟨η, sortedη, assigned⟩ := ok.valuation sorted (checks.values env matched)
  have prem : ∀ p, eqn.premise = some p → Included (M.carrier t) (M.denotes η p) := by
    intro p hp
    obtain ⟨ground, top⟩ := guards p hp
    rw [← assigned.denotes (bound.premise p hp)]
    exact checks.premise env matched p hp ground top
  have left := assigned.denotes bound.lhs
  rw [reconstruct] at left
  exact left.trans ((valid η sortedη prem).trans
    ((assigned.denotes bound.rhs).symm.trans (checks.rhs env matched closed).symm))

end Context
end KoreLean.Exec
