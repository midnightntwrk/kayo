import KoreLean.Theory

namespace KoreLean.CellErratum

variable {p : Plan} {sig : Signature} {f : Formula}

theorem classify_cell (p : Plan) (f : Formula) (q : Pat) (w : Witness) :
    p.classify f q = some (receipt f w) ↔
      f.params = [] ∧ q = w.body ∧ w.Allowed p.sorts p.symbols := by
  rw [← direct_iff]
  unfold Plan.classify
  cases direct? p.sorts p.symbols f.params q with
  | some v => simp [receipt]
  | none =>
    simp only [receipt]
    split <;> simp

theorem inspect_iff (p : Plan) (f : Formula) (w : Witness) :
    p.inspect f = .ok (some (receipt f w)) ↔
      possible f.body = true ∧ f.params = [] ∧
        p.expansion f = .ok w.body ∧ w.Allowed p.sorts p.symbols := by
  unfold Plan.inspect
  cases possible f.body <;> simp
  cases p.expansion f with
  | error => simp
  | ok q => simp [classify_cell]

theorem omitted_iff (sig : Signature) (f : Formula) :
    kept sig f = false ↔ ∃ e, inspect sig f = .ok (some e) := by
  unfold kept
  cases inspect sig f with
  | error _ => simp
  | ok answer => cases answer <;> simp

theorem retained_iff (sig : Signature) (f : Formula) :
    retained sig f = true ↔ inspect sig f = .ok none := by
  change (match inspect sig f with | .ok none => true | _ => false) = true ↔ _
  cases inspect sig f with
  | error _ => simp
  | ok answer => cases answer <;> simp

theorem unresolved {why : Boundary.Reason} (h : inspect sig f = .error why) :
    kept sig f = true ∧ retained sig f = false := by
  simp [kept, h, Bool.eq_false_iff, retained_iff]

theorem expansion_plain (plain : p.aliases = []) (f : Formula) :
    p.expansion f = .ok f.body := by
  unfold Plan.expansion
  rw [plain]
  rfl

/-- In the absence of aliases the statement is entirely about the
    written pattern. In particular, neither axiom attributes nor the
    choice at t260 enters the recognition theorem. -/
theorem plain_iff (plain : (plan sig).aliases = []) (f : Formula) (w : Witness) :
    inspect sig f = .ok (some (receipt f w)) ↔ f.params = [] ∧
      f.body = w.body ∧ w.Allowed (plan sig).sorts sig.declarations := by
  rw [inspect, inspect_iff, expansion_plain plain, Except.ok.injEq]
  exact ⟨And.right, fun h => ⟨by rw [h.2.1]; rfl, h⟩⟩

theorem plain_dropped (plain : (plan sig).aliases = []) (f : Formula) (w : Witness)
    (shape : f.params = [] ∧ f.body = w.body ∧ w.Allowed (plan sig).sorts sig.declarations) :
    kept sig f = false :=
  (omitted_iff sig f).mpr ⟨_, (plain_iff plain f w).mpr shape⟩

/-- Every confirmed exclusion appears in the audit, and every audit
    entry for an exclusion came from an axiom in the selected scope. -/
theorem audit_iff (sig : Signature) (e : Exclusion) :
    Except.ok e ∈ audit sig ↔ ∃ f ∈ sig.axioms, inspect sig f = .ok (some e) := by
  simp only [audit, List.mem_filterMap, inspect]
  apply exists_congr
  intro f
  apply and_congr_right
  intro _
  cases (plan sig).inspect f with
  | error _ => simp
  | ok answer => cases answer <;> simp

theorem audit_error_iff (sig : Signature) (f : Formula) (why : Boundary.Reason) :
    Except.error (f, why) ∈ audit sig ↔ f ∈ sig.axioms ∧ inspect sig f = .error why := by
  simp only [audit, List.mem_filterMap, inspect]
  constructor
  · rintro ⟨g, source, hit⟩
    cases hg : (plan sig).inspect g with
    | ok answer =>
      rw [hg] at hit
      cases answer <;> simp at hit
    | error reason =>
      rw [hg] at hit
      have same : (g, reason) = (f, why) := Except.error.inj (Option.some.inj hit)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨source, hg⟩
  · rintro ⟨source, issue⟩
    exact ⟨f, source, by rw [issue]⟩

theorem reported (source : f ∈ sig.axioms) (omitted : kept sig f = false) :
    ∃ e, Except.ok e ∈ audit sig := by
  obtain ⟨e, checked⟩ := (omitted_iff sig f).mp omitted
  exact ⟨e, (audit_iff sig _).mpr ⟨f, source, checked⟩⟩

end KoreLean.CellErratum
