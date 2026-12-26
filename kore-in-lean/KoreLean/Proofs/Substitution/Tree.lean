import KoreLean.Interpreter.Match
import KoreLean.Proofs.Substitution.Bindings

/-! The rewrite matcher reads subtrees of a closed source only by
descending through applications. It therefore never binds a variable to
a term with a free variable bound by an enclosing quantifier. -/

namespace KoreLean

theorem Pat.closed_app_children {h : Head} {ps : List Pat}
    (closed : (Pat.app h ps).closed = true) : ∀ p ∈ ps, p.closed = true := by
  intro p hp
  have empty : (Pat.app h ps).freeVars = [] := List.isEmpty_iff.mp closed
  rw [Pat.freeVars_app] at empty
  rw [Pat.closed, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  intro x hx
  have mem : x ∈ (ps.map Pat.freeVars).flatten :=
    List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, hx⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

namespace Exec.Context

open Bindings

section
variable {M : Model} {ρ η : Valuation M} {ctx : Context} {env : Bindings}

/-- The rewrite path normalizes after substitution.
    Its remaining proof obligation is local to this call to normalize. -/
theorem denotes_applyBindings {p : Pat}
    (assigned : ρ.WithTerms η (fun x => env.lookup x)) (kind : p.binderKinds = true)
    (normal : let q := p.subst KSort.var (fun x => env.lookup x)
              M.denotes ρ (ctx.normalize q) = M.denotes ρ q) :
    M.denotes ρ (ctx.applyBindings env p) = M.denotes η p :=
  Eq.trans normal (assigned.denotes kind)

end

mutual
  theorem bindTree_checked (ctx : Context) (env : Bindings) (p q : Pat) (out : Bindings)
      (ok : Checked ctx.singleton env) (closed : q.closed = true)
      (hit : ctx.bindTree env p q = some out) :
      Checked ctx.singleton out ∧ Extends out env := by
    cases p with
    | var x =>
      rw [bindTree] at hit
      cases allowed : (!x.isSet && ctx.singleton q) with
      | false =>
        rw [allowed] at hit
        change (none : Option Bindings) = some out at hit
        contradiction
      | true =>
        rw [allowed] at hit
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at allowed
        cases old : env.lookup x with
        | none =>
          rw [old] at hit
          have eq : (x, q) :: env = out := Option.some.inj hit
          subst out
          exact ⟨ok.cons allowed.1 allowed.2 closed, Extends.cons old q⟩
        | some v =>
          rw [old] at hit
          change (if v == q then some env else none) = some out at hit
          split at hit
          · have eq := Option.some.inj hit
            subst out
            exact ⟨ok, Extends.refl _⟩
          · contradiction
    | app h ps =>
      cases q with
      | app g qs =>
        rw [bindTree] at hit
        cases sameHead : (h == g) with
        | false =>
          rw [sameHead] at hit
          change (none : Option Bindings) = some out at hit
          contradiction
        | true =>
          rw [sameHead] at hit
          cases sameArgs : (ps == qs) with
          | true =>
            rw [sameArgs] at hit
            have eq : env = out := Option.some.inj hit
            subst out
            exact ⟨ok, Extends.refl _⟩
          | false =>
            rw [sameArgs] at hit
            cases inj : ctx.injective h with
            | false =>
              rw [inj] at hit
              change (none : Option Bindings) = some out at hit
              contradiction
            | true =>
              rw [inj] at hit
              exact bindArgs_checked ctx env ps qs out ok (Pat.closed_app_children closed) hit
      | _ => simp [bindTree] at hit
    | bin op _ left right =>
      cases op with
      | conj =>
        rw [bindTree] at hit
        obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨good, ext⟩ := bindTree_checked ctx env left q mid ok closed first
        obtain ⟨final, more⟩ := bindTree_checked ctx mid right q out good closed rest
        exact ⟨final, more.trans ext⟩
      | _ =>
        simp only [bindTree] at hit
        split at hit
        · cases hit; exact ⟨ok, Extends.refl _⟩
        · contradiction
    | top _ =>
      have eq : env = out := Option.some.inj hit
      subst out
      exact ⟨ok, Extends.refl _⟩
    | _ =>
      simp only [bindTree] at hit
      split at hit
      · have eq := Option.some.inj hit
        subst out
        exact ⟨ok, Extends.refl _⟩
      · contradiction

  theorem bindArgs_checked (ctx : Context) (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (ok : Checked ctx.singleton env)
      (closed : ∀ q ∈ qs, q.closed = true)
      (hit : ctx.bindArgs env ps qs = some out) :
      Checked ctx.singleton out ∧ Extends out env := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact ⟨ok, Extends.refl _⟩
      | cons _ _ => simp [bindArgs] at hit
    | cons p ps =>
      cases qs with
      | nil => simp [bindArgs] at hit
      | cons q qs =>
        rw [bindArgs] at hit
        change (ctx.bindTree env p q).bind
          (fun tmp => ctx.bindArgs tmp ps qs) = some out at hit
        obtain ⟨tmp, hdHit, tlHit⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨mid, first⟩ := bindTree_checked ctx env p q tmp ok (closed q (.head _)) hdHit
        obtain ⟨checked, last⟩ := bindArgs_checked ctx tmp ps qs out mid
          (fun r hr => closed r (.tail _ hr)) tlHit
        exact ⟨checked, last.trans first⟩
end

/-- One sorted rule valuation suffices for the condition, the RHS before
    ensures and the full RHS. This lemma concerns variable replacement.
    Whether a decomposition covers all matches requires separate evidence
    for injectivity and the shape of the source. -/
theorem bindTree_valuation {M : Model} {ctx : Context} {ρ : Valuation M}
    {p q : Pat} {env : Bindings}
    (sorted : ρ.Sorted ctx.sig KSort.var) (closed : q.closed = true)
    (hit : ctx.bindTree [] p q = some env) (values : Interpreted ctx ρ env) :
    ∃ η : Valuation M, η.Sorted ctx.sig KSort.var ∧
      ∀ r : Pat, r.binderKinds = true →
        M.denotes ρ (ctx.normalize (r.subst KSort.var (fun x => env.lookup x))) =
          M.denotes ρ (r.subst KSort.var (fun x => env.lookup x)) →
        M.denotes ρ (ctx.applyBindings env r) = M.denotes η r := by
  have ok := (ctx.bindTree_checked [] p q env (Checked.nil ctx.singleton) closed hit).1
  obtain ⟨η, sortedη, assigned⟩ := ok.valuation sorted values
  exact ⟨η, sortedη, fun _ kind norm => denotes_applyBindings assigned kind norm⟩

end Exec.Context
end KoreLean
