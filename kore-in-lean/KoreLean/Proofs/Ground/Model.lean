import KoreLean.Proofs.Ground.Selection
import KoreLean.Proofs.Ground.Applicability
import KoreLean.Proofs.TermModel

namespace KoreLean.Exec.Ground

variable {x : Request} {s : KSort} {sig : Signature} {c : Choice} {std : Standard}

mutual
  theorem tree_final (s : KSort) (p : Pat) (hp : tree sig s p = true) :
      p.finalForm = true ∧ ∀ side, beforeEnsures side p = p := by
    cases p with
    | app h ps =>
      obtain ⟨ts, _, _, children⟩ := decompose hp
      exact ⟨trees_final ts ps children, fun _ => rfl⟩
    | _ => simp [tree] at hp

  theorem trees_final (ts : List KSort) (ps : List Pat) (hp : trees sig ts ps = true) :
      Pat.finalArgs ps = true := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      cases ts with
      | nil => simp [trees] at hp
      | cons t ts =>
        rw [trees, Bool.and_eq_true] at hp
        rw [Pat.finalArgs, Bool.and_eq_true]
        exact ⟨(tree_final t p hp.1).1, trees_final ts ps hp.2⟩
end

theorem Ready.static (h : Ready x s) (w : Frame) (eq : w.sig = x.signature) :
    w.StaticRules := by
  intro r hr
  rw [eq] at hr
  have rule := h.checked r hr
  refine ⟨(tree_final s _ rule.lhs).1, ?_⟩
  rcases rule.rhs with live | empty
  · obtain ⟨final, same⟩ := tree_final s _ live
    rw [same]
    exact ⟨final, final⟩
  · rw [empty_iff.mp empty.1]
    exact ⟨rfl, rfl⟩

theorem Ready.has_model (h : Ready x s)
    (reading : c Point.constructorMeaning.key = "no-confusion")
    (assign : ExtendsReadings c x.readings) (allowed : std.admissible c)
    (hooks : std.hooks x.signature c (TermModel.base std x.signature c).maximal.M)
    (extra : std.conventions x.signature c (TermModel.base std x.signature c).maximal.M) :
    P3 std x :=
  TermModel.model h.clear reading assign allowed
    (h.static (TermModel.base std x.signature c) rfl) hooks extra

/-- The pure theory keeps the supplied admissibility and priority policies.
    This specialization applies when the user asks only about KoreLean's
    explicit laws, without extra hook graphs or application conventions. -/
theorem model_pure (ok : supports x s = true) (admitChoice : Choice → Prop)
    (priority : Choice → Formula → Nat)
    (reading : c Point.constructorMeaning.key = "no-confusion")
    (assign : ExtendsReadings c x.readings) (allowed : admitChoice c) :
    P3 (Standard.withoutExtras admitChoice priority) x :=
  (ready ok).has_model (std := Standard.withoutExtras admitChoice priority)
    reading assign allowed trivial trivial

end KoreLean.Exec.Ground
