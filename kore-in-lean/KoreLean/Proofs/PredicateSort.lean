import KoreLean.Interpreter.Exclusion
import KoreLean.Proofs.FreeVars
import KoreLean.Proofs.ValiditySpecInstantiation

namespace KoreLean.EquationOrder

variable {M : Model} {σ τ : SortEnv} {t : KSort}

private theorem at_sort {p : Pat} {u : KSort}
    (eq : t.subst τ = t.subst σ) (ok : independent t p = true) (mem : u ∈ p.localSorts) :
    u.subst τ = u.subst σ := by
  unfold independent at ok
  have choice := List.all_eq_true.mp ok u mem
  rcases Bool.or_eq_true_iff.mp choice with same | fixed
  · rw [eq_of_beq same]
    exact eq
  · exact (KSort.subst_ground _ _ fixed).trans (KSort.subst_ground _ _ fixed).symm

mutual
  /-- Sort substitutions in competing equations are chosen independently.
      Agreement at the predicate sort suffices for the checked fragment. -/
  theorem independent_denote (eq : t.subst τ = t.subst σ) (ρ : Valuation M)
      (p : Pat) (ok : p.every (independent t) = true) :
      M.denote τ ρ p = M.denote σ ρ p := by
    cases p with
    | var _ | bot _ | lit _ => rfl
    | top s | dv s _ =>
      simp only [Pat.every, Pat.fold, Bool.and_eq_true] at ok
      have same := at_sort (u := s) eq ok.1 (.head _)
      simp only [Model.denote, same]
    | app h ps =>
      obtain ⟨head, args⟩ := (Pat.every_app_iff _ h ps).mp ok
      have same : h.subst τ = h.subst σ := by
        unfold Head.subst
        have subs : h.sorts.map (KSort.subst τ) = h.sorts.map (KSort.subst σ) :=
          List.map_congr_left (fun u hu => at_sort (u := u) eq head hu)
        rw [KSort.substList_map, KSort.substList_map, subs]
      simp only [Model.denote, same, independent_args eq ρ ps args]
    | un op s p =>
      change (independent t (.un op s p) && (p.every (independent t) && true)) = true at ok
      simp only [Bool.and_true, Bool.and_eq_true] at ok
      have same := at_sort (u := s) eq ok.1 (.head _)
      simp only [Model.denote, same, independent_denote eq ρ p ok.2]
    | test op a s p =>
      change (independent t (.test op a s p) && (p.every (independent t) && true)) = true at ok
      simp only [Bool.and_true, Bool.and_eq_true] at ok
      have arg := at_sort (u := a) eq ok.1 (.head _)
      have same := at_sort (u := s) eq ok.1 (.tail _ (.head _))
      simp only [Model.denote, arg, same, independent_denote eq ρ p ok.2]
    | bin op s p q =>
      change (independent t (.bin op s p q) && (p.every (independent t) &&
        (q.every (independent t) && true))) = true at ok
      simp only [Bool.and_true, Bool.and_eq_true] at ok
      have same := at_sort (u := s) eq ok.1 (.head _)
      simp only [Model.denote, same, independent_denote eq ρ p ok.2.1,
        independent_denote eq ρ q ok.2.2]
    | cmp op a s p q =>
      change (independent t (.cmp op a s p q) && (p.every (independent t) &&
        (q.every (independent t) && true))) = true at ok
      simp only [Bool.and_true, Bool.and_eq_true] at ok
      have same := at_sort (u := s) eq ok.1 (.tail _ (.head _))
      simp only [Model.denote, same, independent_denote eq ρ p ok.2.1,
        independent_denote eq ρ q ok.2.2]
    | bind op s x p =>
      change (independent t (.bind op s x p) && (p.every (independent t) && true)) = true at ok
      simp only [Bool.and_true, Bool.and_eq_true] at ok
      have same := at_sort (u := s) eq ok.1 (.head _)
      have ty := at_sort (u := x.ty) eq ok.1 (.tail _ (.head _))
      have child := fun η : Valuation M => independent_denote eq η p ok.2
      simp only [Model.denote, Model.quantify, same, ty, child]

  theorem independent_args (eq : t.subst τ = t.subst σ) (ρ : Valuation M)
      (ps : List Pat) (ok : ∀ p ∈ ps, p.every (independent t) = true) :
      M.denoteArgs τ ρ ps = M.denoteArgs σ ρ ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have left := independent_denote eq ρ p (ok _ (.head _))
      have rest := independent_args eq ρ ps (fun q hq => ok _ (.tail _ hq))
      simp only [Model.denoteArgs, left, rest]
end

end KoreLean.EquationOrder
