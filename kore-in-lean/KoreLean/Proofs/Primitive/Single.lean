import KoreLean.Proofs.Rules
import KoreLean.Proofs.SortIdentity
import KoreLean.Interpreter.Consistency

namespace KoreLean.Frame

/-- If both sides are fixed singletons under every instantiation,
    closure and the positive rewrite law completely determine the edge.
    No reading for absent priorities or blocking is needed. -/
structure SingleRule (w : Frame) (r : Rule) (a b : w.M.Val) : Prop where
  lawful : w.Lawful
  only : w.sig.rules = [r]
  mono : r.params = []
  left : ∀ σ ρ z, w.M.denote σ ρ r.lhs z ↔ a = z
  right : ∀ σ ρ z, w.M.denote σ ρ r.rhs z ↔ b = z

namespace SingleRule

variable {w : Frame} {r : Rule} {a b : w.M.Val}

theorem step (h : SingleRule w r a b) : w.M.step r.ty a b := by
  obtain ⟨ρ,typed⟩ := Exec.valuation_exists h.lawful.text.sorted KSort.var a
  have matched : w.MatchAt r.ty r KSort.var ρ a :=
    ⟨by rw [h.only]; exact .head _,
      by rw [h.mono]; exact fun _ mem => False.elim (List.not_mem_nil mem),
      KSort.subst_id _,typed,(h.left _ _ _).mpr rfl⟩
  have value := (h.right KSort.var ρ b).mpr rfl
  exact step_of_unique h.lawful (enabled_single h.only (applies_of_result matched ⟨b,value⟩))
    matched value (fun z hz => ((h.right _ _ z).mp hz).symm)

theorem edge (h : SingleRule w r a b) (x y : w.M.Val) :
    w.M.step r.ty x y ↔ a = x ∧ b = y := by
  constructor
  · intro hs
    obtain ⟨other,σ,ρ,_,matched,value⟩ := h.lawful.closure _ _ _ hs
    have mem := matched.1
    rw [h.only,List.mem_singleton] at mem
    subst other
    exact ⟨(h.left σ ρ x).mp matched.2.2.2.2,(h.right σ ρ y).mp value⟩
  · rintro ⟨rfl,rfl⟩
    exact h.step

theorem final (h : SingleRule w r a b) (z : w.M.Val) : w.Final r.ty z ↔ a ≠ z := by
  constructor
  · rintro stop rfl
    exact final_no_step h.lawful stop h.step
  · rintro ne other ⟨σ,ρ,matched,_⟩
    have mem := matched.1
    rw [h.only,List.mem_singleton] at mem
    subst other
    exact ne ((h.left σ ρ z).mp matched.2.2.2.2)

theorem fin (h : SingleRule w r a b) (ρ : Valuation w.M) (z : w.M.Val) :
    w.Fin r.ty (w.M.denotes ρ r.lhs) z ↔ a ≠ b ∧ b = z := by
  constructor
  · rintro ⟨⟨u,initial,path⟩,stop⟩
    have start := (h.left KSort.var ρ u).mp initial
    subst u
    have diff := (h.final z).mp stop
    by_cases loop : a = b
    · have stuck : ∀ u v, Path (w.M.step r.ty) u v → u = v := by
        intro u v route
        induction route with
        | refl => rfl
        | cons hs _ ih =>
          obtain ⟨source,target⟩ := (h.edge _ _).mp hs
          exact source.symm.trans (loop.trans (target.trans ih))
      exact False.elim (diff (stuck _ _ path))
    · refine ⟨loop,?_⟩
      cases path with
      | refl => exact False.elim (diff rfl)
      | cons hs tail =>
        have first := ((h.edge _ _).mp hs).2
        rw [← first] at tail
        exact final_path h.lawful ((h.final _).mpr loop) tail
  · rintro ⟨ne,rfl⟩
    exact ⟨⟨a,(h.left KSort.var ρ a).mpr rfl,.cons h.step (.refl _)⟩,(h.final _).mpr ne⟩

end SingleRule
end KoreLean.Frame
