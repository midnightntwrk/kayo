import KoreLean.Proofs.Normalize.Traversal
import KoreLean.Proofs.Substitution.Equation

namespace KoreLean.Exec.Normalize

open Guards

variable {sig : Signature} {M : Model} {s : KSort} {p q : Pat}
  {rules acc : List (Pat × Pat)} {e : Pat × Pat}

/-- Both sides have one sort and one denotation at every sorted valuation. -/
def TieLaw (sig : Signature) (M : Model) (e : Pat × Pat) : Prop :=
  ∃ s, Checked sig [] s e.1 ∧ Checked sig [] s e.2 ∧
    ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → M.denotes ρ e.1 = M.denotes ρ e.2

namespace Tie

theorem keep (hp : Checked sig [] s p)
    (same : ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → M.denotes ρ p = M.denotes ρ q) :
    Replaces sig M s p (Exec.Tie.keep sig p q) := by
  unfold Exec.Tie.keep
  split
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok
    exact ⟨⟨ok.1.1.trans hp.1, ok.1.2⟩, ok.2, same⟩
  · exact .refl hp

theorem root (laws : ∀ e ∈ rules, TieLaw sig M e) :
    Preserves sig M (Exec.Tie.root sig rules) := by
  intro s p hp
  unfold Exec.Tie.root
  split
  next e found =>
    have hit := List.find?_some found
    have eq : e.1 = p := eq_of_beq hit
    obtain ⟨_, _, _, same⟩ := laws e (List.mem_of_find?_eq_some found)
    exact keep hp fun ρ sorted => eq ▸ same ρ sorted
  · exact .refl hp

theorem normal (laws : ∀ e ∈ rules, TieLaw sig M e) (n : Nat) :
    Preserves sig M (Exec.Tie.normal sig rules n) := by
  induction n with
  | zero => exact fun _ _ hp => .refl hp
  | succ n ih =>
    intro s p hp
    simp only [Exec.Tie.normal]
    split
    · exact .refl hp
    · have first := (root laws).bottomUp s p hp
      exact first.trans (ih s _ first.checked)

theorem swap (law : TieLaw sig M e) : TieLaw sig M (e.2, e.1) := by
  obtain ⟨s, left, right, same⟩ := law
  exact ⟨s, right, left, fun ρ sorted => (same ρ sorted).symm⟩

theorem orient (law : TieLaw sig M e) : TieLaw sig M (Exec.Tie.orient sig e) := by
  unfold Exec.Tie.orient
  split
  · exact swap law
  · exact law

theorem rewritten (laws : ∀ e ∈ acc, TieLaw sig M e) (law : TieLaw sig M e) (n : Nat) :
    TieLaw sig M (Exec.Tie.normal sig acc n e.1, Exec.Tie.normal sig acc n e.2) := by
  obtain ⟨s, left, right, same⟩ := law
  have l := normal laws n s e.1 left
  have r := normal laws n s e.2 right
  exact ⟨s, l.checked, r.checked, fun ρ sorted =>
    (l.meaning ρ sorted).symm.trans ((same ρ sorted).trans (r.meaning ρ sorted))⟩

theorem insert (laws : ∀ e ∈ acc, TieLaw sig M e) (law : TieLaw sig M e) :
    ∀ x ∈ Exec.Tie.insert sig acc e, TieLaw sig M x := by
  unfold Exec.Tie.insert
  simp only []
  split
  · exact laws
  · intro x hx
    rcases List.mem_append.mp hx with old | new
    · exact laws x old
    · rw [List.mem_singleton.mp new]
      exact orient (rewritten laws law _)

theorem fold (es : List (Pat × Pat)) (given : ∀ e ∈ es, TieLaw sig M e) :
    ∀ acc, (∀ e ∈ acc, TieLaw sig M e) →
      ∀ x ∈ es.foldl (Exec.Tie.insert sig) acc, TieLaw sig M x := by
  induction es with
  | nil => exact fun _ laws => laws
  | cons e es ih =>
    intro acc laws
    exact ih (fun x hx => given x (List.mem_cons_of_mem _ hx)) _
      (insert laws (given e List.mem_cons_self))

theorem round (laws : ∀ e ∈ rules, TieLaw sig M e) :
    ∀ x ∈ Exec.Tie.round sig rules, TieLaw sig M x := by
  unfold Exec.Tie.round
  exact fold _ (fun e he => laws e (List.mem_mergeSort.mp he)) [] (fun _ h => nomatch h)

theorem complete (n : Nat) : ∀ rules : List (Pat × Pat), (∀ e ∈ rules, TieLaw sig M e) →
    ∀ x ∈ Exec.Tie.complete sig n rules, TieLaw sig M x := by
  induction n with
  | zero => exact fun _ laws => laws
  | succ n ih =>
    intro rules laws
    simp only [Exec.Tie.complete]
    split
    · exact laws
    · exact ih _ (round laws)

/-- A justified equation of closed terms under no condition is a law of
    its two sides. -/
theorem sides {eqn : Equation}
    (proof : ∃ t s, eqn.ValidAt sig M t ∧ eqn.Bound ∧
      Checked sig [] s (.app eqn.head eqn.args) ∧ Checked sig [] s eqn.rhs ∧
      (∀ p, eqn.premise = some p → Checked sig [] t p))
    (found : Exec.Tie.sides? eqn = some e) : TieLaw sig M e := by
  obtain ⟨t, s, valid, _, left, right, premise⟩ := proof
  unfold Exec.Tie.sides? at found
  split at found
  next ok =>
    cases Option.some.inj found
    refine ⟨s, left, right, fun ρ sorted => valid ρ sorted ?_⟩
    intro c hc
    have typed := premise c hc
    simp only [Bool.and_eq_true] at ok
    have bare := ok.1.1
    rw [hc] at bare
    cases c with
    | top u =>
      have out : u = t := Option.some.inj typed.1
      subst out
      intro z hz
      simpa [Model.denotes, Model.denote, KSort.subst_id] using hz
    | _ => simp [Exec.Tie.plain] at bare
  · cases found

end Tie
end KoreLean.Exec.Normalize
