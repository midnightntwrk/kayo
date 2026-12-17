import KoreLean.Proofs.Substitution.Bindings
import KoreLean.Semantics.Applications

namespace KoreLean.Exec.Witness

variable {M : Model} {ρ : Valuation M} {x : Var} {p q v : Pat} {z : M.Val}

def Coincide {α : Type} (a b : Region α) : Prop :=
  SameRegion a b ∨ ∃ u, a u ∧ b u

theorem Coincide.symm {α : Type} {a b : Region α} (h : Coincide a b) : Coincide b a := by
  rcases h with same | ⟨u, ha, hb⟩
  · exact .inl (fun y => (same y).symm)
  · exact .inr ⟨u, hb, ha⟩

private theorem at_element {a : Region M.Val} (elem : x.isSet = false)
    (common : Coincide (M.denotes ρ (.var x)) a) : a (ρ.elem x) := by
  rcases common with same | ⟨u, eq, ha⟩
  · exact (same _).mp ((Model.elem_iff elem).mpr rfl)
  · have unique := (Model.elem_iff elem).mp eq
    rwa [unique] at ha

private theorem pair_value (elem : x.isSet = false)
    (ok : pair? x p q = some v) (common : Coincide (M.denotes ρ p) (M.denotes ρ q)) :
    M.denotes ρ v (ρ.elem x) := by
  unfold pair? at ok
  split at ok
  next yes =>
    have eq := eq_of_beq (Bool.and_eq_true_iff.mp yes).1
    rw [eq] at common
    cases ok
    exact at_element elem common
  next =>
    split at ok
    next yes =>
      have eq := eq_of_beq (Bool.and_eq_true_iff.mp yes).1
      rw [eq] at common
      cases ok
      exact at_element elem common.symm
    · contradiction

private theorem common_value (elem : x.isSet = false)
    (ok : common? x p = some v) (live : Inhabits (M.denotes ρ p)) :
    M.denotes ρ v (ρ.elem x) := by
  cases p with
  | bin op _ a b =>
    cases op with
    | conj => exact pair_value (p := a) (q := b) elem ok (.inr live)
    | _ => contradiction
  | _ => contradiction

/-- The witness is forced by every satisfying assignment. In particular,
    moving it out from under *another* existential needs closedness. -/
theorem forced_value {ρ : Valuation M} {p : Pat} (elem : x.isSet = false) (closed : v.closed = true)
    (kind : v.binderKinds = true) (ok : forced? x p = some v)
    (sat : M.denotes ρ p z) : M.denotes ρ v (ρ.elem x) := by
  cases p with
  | cmp op _ _ a b =>
    have common : Coincide (M.denotes ρ a) (M.denotes ρ b) := by
      cases op with
      | eq => exact .inl sat.2
      | mem => exact .inr sat.2
    exact pair_value elem ok common
  | test op _ _ a =>
    cases op with
    | ceil => exact common_value (p := a) elem ok sat.2
    | floor => contradiction
  | bin op _ a b =>
    cases op with
    | conj =>
      change M.denotes ρ a z ∧ M.denotes ρ b z at sat
      rw [forced?] at ok
      cases left : forced? x a with
      | none =>
        rw [left] at ok
        exact forced_value (p := b) elem closed kind ok sat.2
      | some value =>
        rw [left] at ok
        have eq : value = v := Option.some.inj ok
        subst value
        exact forced_value (p := a) elem closed kind left sat.1
    | _ => contradiction
  | bind op _ y body =>
    cases op with
    | ex =>
      rw [forced?] at ok
      split at ok
      · contradiction
      next diff =>
        have ne : x ≠ y := fun eq => diff (beq_of_eq eq.symm)
        obtain ⟨u, _, member⟩ := sat
        have found := forced_value (p := body) (ρ := ρ.put y u) elem closed kind ok member
        have same : (ρ.put y u).elem x = ρ.elem x := by simp [Valuation.put, ne]
        rw [same] at found
        unfold Model.denotes at found ⊢
        rwa [Model.denote_closed KSort.var (ρ.put y u) ρ kind closed] at found
    | _ => contradiction
  | _ => contradiction
termination_by structural p

theorem assigned {u : M.Val} (elem : x.isSet = false)
    (constant : ∀ ξ : Valuation M, M.denotes ξ v = (fun y => y = u)) :
    ρ.WithTerms (ρ.put x u) (assign x v) := by
  intro y
  by_cases eq : y = x
  · subst y
    simp only [Valuation.ReplacesAt, assign, beq_self_eq_true, ite_true]
    intro ξ
    simpa only [Model.denotes, Model.denote, elem, Bool.false_eq_true, ite_false,
      Valuation.put, beq_self_eq_true, ite_true] using constant ξ
  · simp [Valuation.ReplacesAt, assign, eq, Var.subst_id, Model.denote, Valuation.put]

/-- Eliminate a forced existential in either polarity. Two-way equality
    is needed when the enclosing context is a priority exclusion. -/
theorem eliminate {u : M.Val} {s : KSort}
    (elem : x.isSet = false) (closed : v.closed = true)
    (kind : v.binderKinds = true) (body : p.binderKinds = true)
    (ok : forced? x p = some v) (inside : M.carrier (x.ty.subst KSort.var) u)
    (constant : ∀ ξ : Valuation M, M.denotes ξ v = (fun y => y = u)) :
    M.denotes ρ (.bind .ex s x p) = M.denotes ρ (p.subst KSort.var (assign x v)) := by
  rw [(assigned (ρ := ρ) elem constant).denotes body]
  funext z
  apply propext
  constructor
  · rintro ⟨y, _, member⟩
    have forced := forced_value (ρ := ρ.put x y) elem closed kind ok member
    rw [constant] at forced
    have eq : y = u := by simpa [Valuation.put] using forced
    subst y
    exact member
  · exact fun h => ⟨u, inside, h⟩

end KoreLean.Exec.Witness
