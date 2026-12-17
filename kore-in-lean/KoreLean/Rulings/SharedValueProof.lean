import KoreLean.Rulings.SharedValue
import KoreLean.Rulings.SeparationProof

namespace KoreLean.Rulings.SharedValue
open Exec Exec.Refute Exec.Normalize Exec.Guards

variable {ctx : Context} {M : Model} {ρ : Valuation M}

theorem impossible (h : Separation.Facts ctx M ρ) {w : Found} (ok : w.check ctx = true) : False := by
  simp only [Found.check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨dis,alive⟩,cr⟩,cf⟩,cs⟩,nl⟩,nr⟩,law⟩ := ok
  obtain ⟨inside,e,he⟩ := Separation.live h alive
  have cl := checkedAt_sound (ctx := ctx) (s := w.sort) (p := w.left) (by
    simp only [vertex,Bool.and_eq_true] at alive
    simp only [checkedAt,Bool.and_eq_true]
    exact alive.1)
  have same := (h.force _ _ law e (inside e he)).2
  have other : M.denotes ρ w.right e := by
    rw [h.normal _ _ (checkedAt_sound cr),nr,← h.normal _ _ (checkedAt_sound cs)]
    refine (same e).mp ?_
    change M.denotes ρ w.first e
    rw [h.normal _ _ (checkedAt_sound cf),← nl,← h.normal _ _ cl]
    exact he
  rcases Bool.or_eq_true_iff.mp (Apartness.sound dis) with lt|gt
  · exact h.separates _ _ _ cl (checkedAt_sound cr) ρ h.sorted lt _ he other
  · exact h.separates _ _ _ (checkedAt_sound cr) cl ρ h.sorted gt _ other he

theorem found {host : Builtin.Host} {x : Request} {es : List Entry}
    (ok : citations host x = some es) : ∃ w : Found, w.check (Context.make x host) = true := by
  unfold citations at ok
  obtain ⟨w,hit,_⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨w,List.find?_some hit⟩

end KoreLean.Rulings.SharedValue
