import KoreLean.Proofs.Certificate

namespace KoreLean

namespace Frame

/-- The configurations left over after processing all smaller priorities. -/
def Remaining (w : Frame) (s : KSort) (a : Region w.M.Val) (n : Int) : Region w.M.Val :=
  fun x => a x ∧ ∀ r, w.priority r < n → ¬ w.Applies s r x

theorem Applies.mem {w : Frame} {s : KSort} {r : Rule} {x : w.M.Val}
    (applies : w.Applies s r x) : r ∈ w.sig.rules := by
  obtain ⟨_, _, matched, _⟩ := applies
  exact matched.1

/-- Priorities can be negative. Finiteness of the visible axioms gives a
    first applicable rank even though the integers have no first element. -/
theorem Applies.enabled {w : Frame} {s : KSort} {r : Rule} {x : w.M.Val}
    (applies : w.Applies s r x) : ∃ t, w.Enabled s t x := by
  classical
  let candidates := w.sig.rules.filter fun t => decide (w.Applies s t x)
  have member {t : Rule} (h : w.Applies s t x) : w.priority t ∈ candidates.map w.priority :=
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨h.mem, decide_eq_true h⟩, rfl⟩
  cases h : (candidates.map w.priority).min? with
  | none =>
    have mem := member applies
    rw [List.min?_eq_none_iff.mp h] at mem
    exact False.elim (List.not_mem_nil mem)
  | some n =>
    obtain ⟨present, least⟩ := List.min?_eq_some_iff.mp h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp present
    refine ⟨t, of_decide_eq_true (List.mem_filter.mp ht).2, ?_⟩
    exact fun u lt hu => Int.not_lt_of_ge (least _ (member hu)) lt

theorem remaining_first (w : Frame) (s : KSort) (a : Region w.M.Val) (n : Int)
    (first : ∀ r ∈ w.sig.rules, n ≤ w.priority r) : SameRegion (w.Remaining s a n) a :=
  fun _ => ⟨And.left, fun h => ⟨h, fun r lt applies =>
    Int.not_lt_of_ge (first r applies.mem) lt⟩⟩

theorem remaining_succ (w : Frame) (s : KSort) (a : Region w.M.Val) (n : Int) (x : w.M.Val) :
    w.Remaining s a (n+1) x ↔
      w.Remaining s a n x ∧ ∀ r, w.priority r = n → ¬ w.Applies s r x := by
  constructor
  · rintro ⟨ha, hn⟩
    exact ⟨⟨ha, fun r hr => hn r (Int.lt_add_one_iff.mpr (Int.le_of_lt hr))⟩,
      fun r hr => hn r (Int.lt_add_one_iff.mpr (Int.le_of_eq hr))⟩
  · rintro ⟨⟨ha, hn⟩, equal⟩
    refine ⟨ha, ?_⟩
    intro r hr
    cases Int.lt_or_eq_of_le (Int.lt_add_one_iff.mp hr) with
    | inl h => exact hn r h
    | inr h => exact equal r h

theorem remaining_done {w : Frame} {s : KSort} {a : Region w.M.Val} {n : Int}
    (bound : ∀ r ∈ w.sig.rules, w.priority r < n) (x : w.M.Val) :
    w.Remaining s a n x ↔ a x ∧ w.Final s x := by
  constructor
  · rintro ⟨ha, remaining⟩
    refine ⟨ha, ?_⟩
    intro r applies
    have mem : r ∈ w.sig.rules := by
      obtain ⟨_, _, matched, _⟩ := applies
      exact matched.1
    exact remaining r (bound r mem) applies
  · exact fun h => ⟨h.1, fun r _ => h.2 r⟩

/-- Taking the image of a rule after removing strictly earlier blockers.
    An applying instance with an empty result contributes no element. -/
def RuleImage (w : Frame) (s : KSort) (a : Region w.M.Val) (r : Rule) : Region w.M.Val :=
  fun y => ∃ x σ ρ, w.Remaining s a (w.priority r) x ∧ w.Applies s r x ∧
    w.MatchAt s r σ ρ x ∧ w.M.denote σ ρ r.rhs y

theorem permitted_image (w : Frame) (s : KSort) (a : Region w.M.Val) (y : w.M.Val) :
    (∃ x, a x ∧ w.Transition s x y) ↔ ∃ r ∈ w.sig.rules, w.RuleImage s a r y := by
  constructor
  · rintro ⟨x, hx, hs⟩
    obtain ⟨r, σ, ρ, enabled, matched, result⟩ := hs
    exact ⟨r, matched.1, x, σ, ρ, ⟨hx, enabled.2⟩, enabled.1, matched, result⟩
  · rintro ⟨r, _, x, σ, ρ, ⟨hx, guard⟩, applies, matched, result⟩
    exact ⟨x, hx, r, σ, ρ, ⟨applies, guard⟩, matched, result⟩

theorem image_iff {w : Frame} (hw : w.Lawful) (s : KSort) (hu : w.UniqueResults s)
    (a : Region w.M.Val) (y : w.M.Val) :
    (∃ x, a x ∧ w.M.step s x y) ↔ ∃ r ∈ w.sig.rules, w.RuleImage s a r y := by
  rw [← permitted_image]
  simp only [Frame.step_iff hw hu]

theorem priority_excludes {w : Frame} {s : KSort} {a b : Rule} {x : w.M.Val}
    (ha : w.Applies s a x) (earlier : w.priority a < w.priority b) : ¬ w.Enabled s b x :=
  fun hb => hb.2 a earlier ha

end Frame

namespace Exec.Exact

variable {w : Frame} {s : KSort} {ρ : Valuation w.M} {p : Pat}

theorem stationary (hw : w.Lawful) (final : Included (w.M.denotes ρ p) (w.Final s)) :
    Exec.Exact w s ρ ⟨p, ⟨[p], []⟩⟩ := by
  constructor
  · intro z
    change w.M.unionOf ρ [p] z ↔ w.M.denotes ρ p z ∧ w.Final s z
    simp only [Model.unionOf, List.mem_singleton, exists_eq_left]
    exact ⟨fun h => ⟨h, final _ h⟩, And.left⟩
  · intro y
    constructor
    · rintro ⟨_, h, _⟩
      exact False.elim (List.not_mem_nil h)
    · rintro ⟨x, hx, hs⟩
      exact False.elim (Frame.final_no_step hw (final x hx) hs)

theorem of_cover (rows : Certificate)
    (cover : ∀ z, w.M.denotes ρ p z ↔ ∃ r ∈ rows, w.M.denotes ρ r.source z)
    (localRows : ∀ r ∈ rows, Exec.Exact w s ρ r) :
    Exec.Exact w s ρ ⟨p, ⟨outputs rows, rows.flatMap (fun r => r.result.successors)⟩⟩ := by
  constructor
  · intro z
    constructor
    · rintro ⟨term, hterm, hz⟩
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp hterm
      have h := ((localRows r hr).terminal z).mp ⟨term, ht, hz⟩
      exact ⟨(cover z).mpr ⟨r, hr, h.1⟩, h.2⟩
    · rintro ⟨hp, final⟩
      obtain ⟨r, hr, hz⟩ := (cover z).mp hp
      obtain ⟨q, hq, h⟩ := ((localRows r hr).terminal z).mpr ⟨hz, final⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨r, hr, hq⟩, h⟩
  · intro y
    constructor
    · rintro ⟨q, hq, hy⟩
      obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp hq
      obtain ⟨z, hz, hs⟩ := ((localRows r hr).image y).mp ⟨q, ht, hy⟩
      exact ⟨z, (cover z).mpr ⟨r, hr, hz⟩, hs⟩
    · rintro ⟨z, hz, hs⟩
      obtain ⟨r, hr, hm⟩ := (cover z).mp hz
      obtain ⟨q, hq, h⟩ := ((localRows r hr).image y).mpr ⟨z, hm, hs⟩
      exact ⟨q, List.mem_flatMap.mpr ⟨r, hr, hq⟩, h⟩

end Exec.Exact
end KoreLean
