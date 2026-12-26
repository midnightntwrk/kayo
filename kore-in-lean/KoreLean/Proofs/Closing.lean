import KoreLean.Interpreter.Conditions
import KoreLean.Semantics.Applications

namespace KoreLean

namespace Valuation

variable {M : Model} {sig : Signature} {σ : SortEnv}

def copy (ρ η : Valuation M) (xs : List Var) : Valuation M :=
  xs.foldl (fun ν x => ν.put x (η.elem x)) ρ

theorem copy_other {x : Var} (η : Valuation M) (xs : List Var) (h : x ∉ xs)
    (ρ : Valuation M) : (ρ.copy η xs).elem x = ρ.elem x := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons y ys ih =>
    have ne : x ≠ y := fun eq => h (List.mem_cons.mpr (.inl eq))
    have rest : x ∉ ys := fun hx => h (.tail _ hx)
    change ((ρ.put y (η.elem y)).copy η ys).elem x = ρ.elem x
    rw [ih (ρ := ρ.put y (η.elem y)) rest]
    simp [put, ne]

theorem copy_member {x : Var} (η : Valuation M) (xs : List Var) (h : x ∈ xs)
    (ρ : Valuation M) : (ρ.copy η xs).elem x = η.elem x := by
  induction xs generalizing ρ with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons y ys ih =>
    change ((ρ.put y (η.elem y)).copy η ys).elem x = η.elem x
    by_cases rest : x ∈ ys
    · exact ih (ρ := ρ.put y (η.elem y)) rest
    · rw [copy_other η ys rest]
      have eq := (List.mem_cons.mp h).resolve_right rest
      subst y
      simp [put]

theorem Sorted.copy {ρ η : Valuation M} (hρ : ρ.Sorted sig σ) (hη : η.Sorted sig σ)
    {xs : List Var} (valid : ∀ x ∈ xs, sig.sortOK [] (x.ty.subst σ) = true) :
    (ρ.copy η xs).Sorted sig σ := by
  induction xs generalizing ρ with
  | nil => exact hρ
  | cons x xs ih =>
    have hx := (hη x (valid x (.head _))).1
    exact ih (ρ := ρ.put x (η.elem x)) (hρ.put (x := x) hx) (fun y hy => valid y (.tail _ hy))

end Valuation

namespace Exec

def bindList (s : KSort) (xs : List Var) (p : Pat) : Pat :=
  xs.foldr (fun x body => .bind .ex s x body) p

variable {M : Model} {sig : Signature} {η ρ : Valuation M}
  {s : KSort} {p : Pat} {y : M.Val}

theorem bind_elim (hρ : ρ.Sorted sig KSort.var) {xs : List Var}
    (h : M.denotes ρ (bindList s xs p) y) :
    ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes ν p y := by
  induction xs generalizing ρ with
  | nil => exact ⟨ρ, hρ, h⟩
  | cons x xs ih =>
    change M.denote KSort.var ρ (.bind .ex s x (bindList s xs p)) y at h
    rw [Model.denote, Model.quantify] at h
    obtain ⟨v, hv, body⟩ := h
    exact ih (ρ := ρ.put x v) (hρ.put (x := x) hv) body

theorem bind_intro (hη : η.Sorted sig KSort.var) {xs : List Var}
    (valid : ∀ x ∈ xs, sig.sortOK [] (x.ty.subst KSort.var) = true)
    (h : M.denotes (ρ.copy η xs) p y) : M.denotes ρ (bindList s xs p) y := by
  induction xs generalizing ρ with
  | nil => exact h
  | cons x xs ih =>
    change M.denote KSort.var ρ (.bind .ex s x (bindList s xs p)) y
    rw [Model.denote, Model.quantify]
    refine ⟨η.elem x, (hη x (valid x (.head _))).1, ?_⟩
    exact ih (ρ := ρ.put x (η.elem x)) (fun z hz => valid z (.tail _ hz)) h

/-- The required free-variable lemma only concerns element variables.
    No scheduled row keeps a free set variable. -/
def ElementSupport (M : Model) (sig : Signature) (p : Pat) : Prop :=
  ∀ ρ η : Valuation M, ρ.Sorted sig KSort.var → η.Sorted sig KSort.var →
    (∀ x ∈ p.freeVars, ρ.elem x = η.elem x) →
    SameRegion (M.denotes ρ p) (M.denotes η p)

structure Closable (M : Model) (sig : Signature) (p : Pat) : Prop where
  sorts : ∀ x ∈ p.freeVars, sig.sortOK [] (x.ty.subst KSort.var) = true
  support : ElementSupport M sig p

theorem close_iff (hρ : ρ.Sorted sig KSort.var) (hp : Closable M sig p) :
    M.denotes ρ (close s p) y ↔
      ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes ν p y := by
  change M.denotes ρ (bindList s p.freeVars.eraseDups p) y ↔ _
  refine ⟨bind_elim hρ, ?_⟩
  rintro ⟨ν, hν, hy⟩
  have ok : ∀ x ∈ p.freeVars.eraseDups, sig.sortOK [] (x.ty.subst KSort.var) = true :=
    fun x hx => hp.sorts x (List.mem_eraseDups.mp hx)
  apply bind_intro hν ok
  have same := hp.support _ _ (hρ.copy hν ok) hν
    (fun x hx => Valuation.copy_member ν _ (List.mem_eraseDups.mpr hx) ρ)
  exact (same y).mpr hy

/-- Denotational specification of the residual target, before algebraic
    simplification. One and the same assignment must satisfy the applicable
    region at the input and the result at the output. -/
def residual (s : KSort) (src domain rhs : Pat) : Pat :=
  .bin .conj s rhs (.test .ceil s s (.bin .conj s src domain))

theorem residual_image {src domain rhs : Pat}
    (hρ : ρ.Sorted sig KSort.var) (hp : Closable M sig (residual s src domain rhs))
    (fixed : ∀ ν : Valuation M, ν.Sorted sig KSort.var → SameRegion (M.denotes ν src) (M.denotes ρ src))
    (typed : ∀ ν : Valuation M, ν.Sorted sig KSort.var →
      Included (M.denotes ν rhs) (M.carrier (s.subst KSort.var))) :
    M.denotes ρ (close s (residual s src domain rhs)) y ↔
    ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes ν rhs y ∧
      ∃ z, M.denotes ρ src z ∧ M.denotes ν domain z := by
  rw [close_iff hρ hp]
  simp only [residual, Model.denotes, Model.denote, Model.binary, Model.testRegion, Inhabits]
  constructor
  · rintro ⟨ν, hν, hy, _, z, hz, hd⟩
    exact ⟨ν, hν, hy, z, (fixed ν hν z).mp hz, hd⟩
  · rintro ⟨ν, hν, hy, z, hz, hd⟩
    exact ⟨ν, hν, hy, typed ν hν y hy, z, (fixed ν hν z).mpr hz, hd⟩

end Exec
end KoreLean
