import KoreLean.Proofs.Substitution.Scope

namespace KoreLean.Pat

mutual
  theorem subst_eq_self (θ : Var → Option Pat) (p : Pat)
      (miss : ∀ x ∈ p.freeVars, θ x = none) : p.subst KSort.var θ = p := by
    cases p with
    | var x =>
      have hx := miss x (by simp [freeVars, fold])
      simp [subst, hx, Var.subst_id]
    | lit _ => rfl
    | top _ | bot _ | dv _ _ => simp only [subst, KSort.subst_id]
    | app h ps =>
      rw [freeVars_app] at miss
      have args : ∀ q ∈ ps, ∀ x ∈ q.freeVars, θ x = none := by
        intro q hq x hx
        exact miss x (List.mem_flatten.mpr
          ⟨q.freeVars, List.mem_map.mpr ⟨q, hq, rfl⟩, hx⟩)
      rw [subst, Head.subst_id, substList_eq_self θ ps args]
    | bind b s x p =>
      rw [freeVars_bind] at miss
      have body : ∀ y ∈ p.freeVars, shadow x θ y = none := by
        intro y hy
        by_cases eq : y = x
        · simp [shadow, eq]
        · simp [shadow, miss y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr eq⟩)]
      rw [subst_bind, KSort.subst_id, Var.subst_id, subst_eq_self (shadow x θ) p body]
    | un _ _ p | test _ _ _ p =>
      simp only [freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil] at miss
      simp only [subst, KSort.subst_id, subst_eq_self θ p miss]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil] at miss
      change ∀ x ∈ p.freeVars ++ q.freeVars, θ x = none at miss
      have left := subst_eq_self θ p (fun x hx => miss x (List.mem_append_left _ hx))
      have right := subst_eq_self θ q (fun x hx => miss x (List.mem_append_right _ hx))
      simp only [subst, KSort.subst_id, left, right]

  theorem substList_eq_self (θ : Var → Option Pat) (ps : List Pat)
      (miss : ∀ p ∈ ps, ∀ x ∈ p.freeVars, θ x = none) : substList KSort.var θ ps = ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [substList, subst_eq_self θ p (miss p (.head _)),
        substList_eq_self θ ps (fun q hq => miss q (.tail _ hq))]
end

theorem subst_closed (θ : Var → Option Pat) {p : Pat} (h : p.closed = true) :
    p.subst KSort.var θ = p := by
  apply subst_eq_self
  have empty : p.freeVars = [] := List.isEmpty_iff.mp h
  simp [empty]

def ClosedRange (θ : Var → Option Pat) : Prop :=
  ∀ x v, θ x = some v → v.closed = true

theorem ClosedRange.shadow {θ : Var → Option Pat} (h : ClosedRange θ) (x : Var) :
    ClosedRange (Pat.shadow x θ) := by
  intro y v hv
  rw [Pat.shadow] at hv
  split at hv
  · contradiction
  · exact h y v hv

private theorem free_app_iff (h : Head) (ps : List Pat) (x : Var) :
    x ∈ (app h ps).freeVars ↔ ∃ p ∈ ps, x ∈ p.freeVars := by
  rw [freeVars_app]
  constructor
  · intro hx
    obtain ⟨vs, hvs, mem⟩ := List.mem_flatten.mp hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hvs
    exact ⟨p, hp, mem⟩
  · rintro ⟨p, hp, mem⟩
    exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, mem⟩

private theorem free_cons (p : Pat) (ps : List Pat) (y : Var) :
    (∃ q ∈ p :: ps, y ∈ q.freeVars) ↔ y ∈ p.freeVars ∨ ∃ q ∈ ps, y ∈ q.freeVars := by
  simp [List.mem_cons, or_and_right, exists_or]

mutual
  /-- Closed terms erase exactly the free occurrences in their domain.
      A binder temporarily removes its variable from this domain. -/
  theorem mem_free_subst (θ : Var → Option Pat) (closed : ClosedRange θ)
      (p : Pat) (y : Var) :
      y ∈ (p.subst KSort.var θ).freeVars ↔ y ∈ p.freeVars ∧ θ y = none := by
    cases p with
    | var x =>
      cases hx : θ x with
      | none =>
        by_cases eq : y = x <;> simp [subst, hx, Var.subst_id, freeVars, fold, eq]
      | some v =>
        have empty : v.freeVars = [] := List.isEmpty_iff.mp (closed x v hx)
        rw [subst, hx]
        change y ∈ v.freeVars ↔ _
        rw [empty]
        by_cases eq : y = x <;> simp [freeVars, fold, eq, hx]
    | lit _ | top _ | bot _ | dv _ _ => simp [subst, freeVars, fold]
    | app h ps =>
      rw [subst, free_app_iff, free_app_iff]
      exact mem_free_substArgs θ closed ps y
    | bind b s x p =>
      rw [subst_bind, freeVars_bind, freeVars_bind, List.mem_filter, List.mem_filter,
        Var.subst_id, mem_free_subst (shadow x θ) (closed.shadow x) p y]
      by_cases eq : y = x
      · simp [eq]
      · simp [shadow, eq, Ne.symm eq]
    | un _ _ p | test _ _ _ p =>
      simp only [subst, freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil]
      exact mem_free_subst θ closed p y
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [subst, freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append]
      exact (or_congr (mem_free_subst θ closed p y) (mem_free_subst θ closed q y)).trans
        (or_and_right.symm)

  theorem mem_free_substArgs (θ : Var → Option Pat) (closed : ClosedRange θ)
      (ps : List Pat) (y : Var) :
      (∃ v ∈ substList KSort.var θ ps, y ∈ v.freeVars) ↔
        (∃ p ∈ ps, y ∈ p.freeVars) ∧ θ y = none := by
    cases ps with
    | nil => simp [substList]
    | cons p ps =>
      rw [substList, free_cons, free_cons,
        mem_free_subst θ closed p y, mem_free_substArgs θ closed ps y]
      exact or_and_right.symm
end

theorem closed_subst_iff {θ : Var → Option Pat} (closed : ClosedRange θ) (p : Pat) :
    (p.subst KSort.var θ).closed = true ↔ ∀ x ∈ p.freeVars, θ x ≠ none := by
  rw [Pat.closed, List.isEmpty_iff]
  constructor
  · intro h x hx miss
    have mem := (mem_free_subst θ closed p x).mpr ⟨hx, miss⟩
    rw [h] at mem
    exact List.not_mem_nil mem
  · intro covered
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨mem, miss⟩ := (mem_free_subst θ closed p x).mp hx
    exact covered x mem miss

end KoreLean.Pat
