import KoreLean.Interpreter.Step
import KoreLean.Proofs.Certificate
import KoreLean.Proofs.FreeVars

namespace KoreLean.Exec.Arrange

variable {M : Model} {σ : SortEnv}

theorem mem_insert {p r : Pat} {qs : List Pat} : r ∈ insert p qs ↔ r = p ∨ r ∈ qs := by
  induction qs with
  | nil => simp [insert]
  | cons q qs ih =>
    unfold insert
    split
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h) <;> simp_all
      · rintro (rfl | rfl | h) <;> simp_all
    · simp

theorem mem_sortOps {r : Pat} {ps : List Pat} : r ∈ sortOps ps ↔ r ∈ ps := by
  induction ps with
  | nil => simp [sortOps]
  | cons p ps ih => simp [sortOps, mem_insert, ih]

theorem conjuncts_holds {ρ : Valuation M} (s : KSort) (p : Pat) (z : M.Val) :
    M.denote σ ρ p z ↔ ∀ r ∈ conjuncts s p, M.denote σ ρ r z := by
  induction p using conjuncts.induct s with
  | case1 t a b same iha ihb =>
    rw [conjuncts]; simp only [same, ↓reduceIte]
    simp only [List.mem_append]
    change (M.denote σ ρ a z ∧ M.denote σ ρ b z) ↔ _
    rw [iha, ihb]
    constructor
    · rintro ⟨ha, hb⟩ r (hr | hr)
      · exact ha r hr
      · exact hb r hr
    · intro h
      exact ⟨fun r hr => h r (.inl hr), fun r hr => h r (.inr hr)⟩
  | case2 t a b other =>
    rw [conjuncts]; simp only [other]
    simp
  | case3 p notConj =>
    rw [conjuncts]
    · simp
    · exact notConj

theorem conjuncts_ne_nil (s : KSort) (p : Pat) : conjuncts s p ≠ [] := by
  induction p using conjuncts.induct s with
  | case1 t a b same iha _ =>
    rw [conjuncts]; simp only [same, ↓reduceIte]
    simp [iha]
  | case2 t a b other => rw [conjuncts]; simp only [other]; simp
  | case3 p notConj =>
    rw [conjuncts]
    · simp
    · exact notConj

theorem rebuild_holds {ρ : Valuation M} (s : KSort) (z : M.Val) :
    ∀ ps : List Pat, ps ≠ [] →
      (M.denote σ ρ (rebuild s ps) z ↔ ∀ r ∈ ps, M.denote σ ρ r z)
  | [], empty => absurd rfl empty
  | [p], _ => by simp [rebuild]
  | p :: q :: qs, _ => by
    rw [rebuild]
    case x_1 => exact List.cons_ne_nil _ _
    change (M.denote σ ρ p z ∧ M.denote σ ρ (rebuild s (q :: qs)) z) ↔ _
    rw [rebuild_holds s z (q :: qs) (List.cons_ne_nil _ _)]
    simp

theorem kind_eq : kind = Pat.binderKind := by
  funext p
  cases p <;> rfl

/-- A closed operand holds under a closure's binders exactly where it
    holds outside them. -/
theorem into_denote (s : KSort) (cs : List Pat) (some : cs ≠ [])
    (fixed : ∀ c ∈ cs, c.binderKinds = true ∧ c.closed = true) (e : Pat) :
    ∀ (ρ : Valuation M) (z : M.Val),
      M.denote σ ρ (into s cs e) z ↔ (∀ c ∈ cs, M.denote σ ρ c z) ∧ M.denote σ ρ e z := by
  obtain ⟨c0, hc0⟩ := List.exists_mem_of_ne_nil _ some
  induction e using into.induct s with
  | case1 t x b same ih =>
    intro ρ z
    rw [into]; simp only [same, ↓reduceIte]
    change (∃ v, _ ∧ M.denote σ (ρ.put x v) (into s cs b) z) ↔
      _ ∧ ∃ v, _ ∧ M.denote σ (ρ.put x v) b z
    constructor
    · rintro ⟨v, dom, body⟩
      obtain ⟨outer, inner⟩ := (ih (ρ.put x v) z).mp body
      refine ⟨fun c hc => ?_, v, dom, inner⟩
      rw [Model.denote_closed σ ρ (ρ.put x v) (fixed c hc).1 (fixed c hc).2]
      exact outer c hc
    · rintro ⟨outer, v, dom, inner⟩
      refine ⟨v, dom, (ih (ρ.put x v) z).mpr ⟨fun c hc => ?_, inner⟩⟩
      rw [← Model.denote_closed σ ρ (ρ.put x v) (fixed c hc).1 (fixed c hc).2]
      exact outer c hc
  | case2 t x b other =>
    intro ρ z
    rw [into]; simp only [other, Bool.false_eq_true, ↓reduceIte]
    have nonempty : (sortOps (cs ++ [Pat.bind .ex t x b])).eraseDups ≠ [] :=
      List.ne_nil_of_mem (List.mem_eraseDups.mpr (mem_sortOps.mpr (List.mem_append_left _ hc0)))
    rw [rebuild_holds s z _ nonempty]
    simp only [List.mem_eraseDups, mem_sortOps, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun c hc => h c (.inl hc), h _ (.inr rfl)⟩
    · rintro ⟨outer, inner⟩ r (hr | rfl)
      · exact outer r hr
      · exact inner
  | case3 b notEx =>
    intro ρ z
    rw [into]
    · have nonempty : (sortOps (cs ++ conjuncts s b)).eraseDups ≠ [] :=
        List.ne_nil_of_mem (List.mem_eraseDups.mpr (mem_sortOps.mpr (List.mem_append_left _ hc0)))
      rw [rebuild_holds s z _ nonempty, conjuncts_holds s b z]
      simp only [List.mem_eraseDups, mem_sortOps, List.mem_append]
      constructor
      · intro h
        exact ⟨fun c hc => h c (.inl hc), fun r hr => h r (.inr hr)⟩
      · rintro ⟨outer, inner⟩ r (hr | hr)
        · exact outer r hr
        · exact inner r hr
    · exact notEx

/-- Writing closed operands under a closure changes no denotation. -/
theorem inward_denote (s : KSort) (p : Pat) (ρ : Valuation M) :
    M.denote σ ρ (inward s p) = M.denote σ ρ p := by
  unfold inward
  simp only []
  split
  next e c cs closures others =>
    split
    next ok =>
      funext z
      apply propext
      simp only [Bool.and_eq_true, List.all_eq_true, kind_eq] at ok
      rw [into_denote s (c :: cs) (List.cons_ne_nil _ _)
        (fun a ha => ⟨(ok.2 a ha).2, (ok.2 a ha).1⟩) e ρ z, conjuncts_holds s p z]
      constructor
      · rintro ⟨outer, inner⟩ r hr
        cases shape : closure r
        · exact outer r (others ▸ List.mem_filter.mpr ⟨hr, by simp [shape]⟩)
        · have mem : r ∈ (conjuncts s p).filter closure := List.mem_filter.mpr ⟨hr, shape⟩
          rw [closures] at mem
          cases List.mem_singleton.mp mem
          exact inner
      · intro h
        refine ⟨fun a ha => h a ?_, h e ?_⟩
        · exact (List.mem_filter.mp (others ▸ ha)).1
        · exact (List.mem_filter.mp (closures ▸ List.mem_singleton.mpr rfl)).1
    · rfl
  · rfl

/-- Arranging a conjunction's operands changes no denotation. -/
theorem canonical_denote (p : Pat) :
    ∀ ρ : Valuation M, M.denote σ ρ (canonical p) = M.denote σ ρ p := by
  induction p using canonical.induct with
  | case1 s a b iha ihb =>
    intro ρ
    funext z
    apply propext
    rw [canonical]
    have parts := conjuncts_ne_nil s (canonical a)
    obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil _ parts
    have nonempty : (sortOps (conjuncts s (canonical a) ++ conjuncts s (canonical b))).eraseDups ≠ [] :=
      List.ne_nil_of_mem (List.mem_eraseDups.mpr (mem_sortOps.mpr (List.mem_append_left _ hr0)))
    rw [rebuild_holds s z _ nonempty]
    change _ ↔ (M.denote σ ρ a z ∧ M.denote σ ρ b z)
    rw [← iha ρ, ← ihb ρ, conjuncts_holds s (canonical a) z, conjuncts_holds s (canonical b) z]
    simp only [List.mem_eraseDups, mem_sortOps, List.mem_append]
    constructor
    · intro h
      exact ⟨fun r hr => h r (.inl hr), fun r hr => h r (.inr hr)⟩
    · rintro ⟨ha, hb⟩ r (hr | hr)
      · exact ha r hr
      · exact hb r hr
  | case2 s p ih =>
    intro ρ
    rw [canonical]
    simp only [Model.denote, ih ρ]
  | case3 a s p ih =>
    intro ρ
    rw [canonical]
    simp only [Model.denote, inward_denote, ih ρ]
  | case4 s x p ih =>
    intro ρ
    rw [canonical]
    simp only [Model.denote, ih]
  | case5 p notConj notNeg notCeil notEx =>
    intro ρ
    rw [canonical]
    all_goals first
      | exact notConj
      | exact notNeg
      | exact notCeil
      | exact notEx

/-- The whole carrier is what `\exists x. x` denotes at its own sort. -/
theorem whole_denote (s : KSort) (p : Pat) (ρ : Valuation M) :
    M.denote KSort.var ρ (whole s p) = M.denote KSort.var ρ p := by
  unfold whole
  split
  · split
    next ok =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
      obtain ⟨⟨element, rfl⟩, rfl⟩ := ok
      funext z
      apply propext
      simp [Model.denote, Model.quantify, element, Valuation.put]
    · rfl
  · rfl

theorem deny_denote (s : KSort) (p : Pat) (ρ : Valuation M) :
    M.denote σ ρ (deny s p) = M.denote σ ρ (.un .neg s p) := by
  fun_induction deny s p with
  | case1 t a b iha ihb =>
    funext z
    apply propext
    change (M.denote σ ρ (deny s a) z ∧ M.denote σ ρ (deny s b) z) ↔
      (M.carrier (s.subst σ) z ∧ ¬ (M.denote σ ρ a z ∨ M.denote σ ρ b z))
    rw [iha, ihb]
    exact ⟨fun ⟨⟨hz, na⟩, _, nb⟩ => ⟨hz, fun h => h.elim na nb⟩,
      fun ⟨hz, no⟩ => ⟨⟨hz, fun h => no (.inl h)⟩, hz, fun h => no (.inr h)⟩⟩
  | case2 p _ => rfl

theorem cuts_denote (p : Pat) (ρ : Valuation M) :
    M.denote σ ρ (cuts p) = M.denote σ ρ p := by
  fun_induction cuts p with
  | case1 s a b iha ihb => rw [Model.denote, iha, ihb, Model.denote]
  | case2 s p => exact deny_denote s p ρ
  | case3 p _ _ => rfl

theorem anchored_carrier {s : KSort} {ρ : Valuation M} {z : M.Val} (q : Pat)
    (ok : anchored s q = true) (hz : M.denote σ ρ q z) : M.carrier (s.subst σ) z := by
  fun_induction anchored s q with
  | case1 t a b iha ihb =>
    rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact iha h hz.1
    · exact ihb h hz.2
  | case2 o a t p =>
    rw [← eq_of_beq ok]
    exact hz.1
  | case3 p _ _ => cases ok

theorem variants_union {s : KSort} {ρ : Valuation M} {z : M.Val} {q : Pat}
    (ok : anchored s q = true) (cs : List Pat) :
    (∃ r ∈ variants s q cs, M.denote σ ρ r z) ↔ M.denote σ ρ q z := by
  induction cs with
  | nil => exact ⟨fun ⟨r, hr, hz⟩ => List.mem_singleton.mp hr ▸ hz, fun hz => ⟨q, .head _, hz⟩⟩
  | cons c cs ih =>
    rw [variants]
    constructor
    · rintro ⟨r, hr, hz⟩
      obtain ⟨t, ht, mem⟩ := List.mem_flatMap.mp hr
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ih.mp ⟨t, ht, hz.1⟩
      · rw [List.mem_singleton] at mem
        subst mem
        exact ih.mp ⟨t, ht, hz.1⟩
    · intro hz
      obtain ⟨t, ht, tz⟩ := ih.mpr hz
      by_cases holds : M.denote σ ρ c z
      · exact ⟨_, List.mem_flatMap.mpr ⟨t, ht, .head _⟩, tz, holds⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨t, ht, .tail _ (.head _)⟩, tz,
          anchored_carrier q ok hz, holds⟩

end KoreLean.Exec.Arrange

namespace KoreLean.Exec.Sweep

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {e : Expansion}

theorem arranged (h : Exact w s η ⟨p,e⟩) : Exact w s η ⟨p, Arrange.finals s e⟩ := by
  refine ⟨fun z => Iff.trans ?_ (h.terminal z), fun y => Iff.trans ?_ (h.image y)⟩
  rotate_left
  · constructor
    · rintro ⟨q, hq, hy⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact ⟨r, hr, by rw [Model.denotes, ← Arrange.whole_denote s r η]; exact hy⟩
    · rintro ⟨r, hr, hy⟩
      exact ⟨Arrange.whole s r, List.mem_map.mpr ⟨r, hr, rfl⟩,
        by rw [Model.denotes, Arrange.whole_denote s r η]; exact hy⟩
  constructor
  · rintro ⟨q, hq, hz⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    exact ⟨r, hr, by
      rw [Model.denotes, ← Arrange.cuts_denote r η, ← Arrange.canonical_denote _ η]; exact hz⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨Arrange.canonical (Arrange.cuts r), List.mem_map.mpr ⟨r, hr, rfl⟩,
      by rw [Model.denotes, Arrange.canonical_denote _ η, Arrange.cuts_denote r η]; exact hz⟩

theorem verdicts (h : Exact w s η ⟨p,e⟩) : Exact w s η ⟨p, Arrange.verdicts s e⟩ := by
  refine ⟨h.terminal, fun y => Iff.trans ?_ (h.image y)⟩
  constructor
  · rintro ⟨r, hr, hy⟩
    obtain ⟨q, hq, mem⟩ := List.mem_flatMap.mp hr
    dsimp only at mem
    split at mem
    next ok =>
      exact ⟨q, hq, (Arrange.variants_union (Bool.and_eq_true_iff.mp ok).1 _).mp ⟨r, mem, hy⟩⟩
    next =>
      rw [List.mem_singleton] at mem
      exact ⟨q, hq, mem ▸ hy⟩
  · rintro ⟨q, hq, hy⟩
    cases test : (Arrange.anchored s q &&
        decide ((Arrange.peerVerdicts s (splitConditions q).2
          (e.successors.map fun q => (splitConditions q).2)).length ≤ 2)) with
    | true =>
      obtain ⟨r, hr, ry⟩ := (Arrange.variants_union (Bool.and_eq_true_iff.mp test).1
        (Arrange.peerVerdicts s (splitConditions q).2
          (e.successors.map fun q => (splitConditions q).2))).mpr hy
      exact ⟨r, List.mem_flatMap.mpr ⟨q, hq, by simp only [test, ↓reduceIte]; exact hr⟩, ry⟩
    | false =>
      exact ⟨q, List.mem_flatMap.mpr ⟨q, hq, by
        simp only [test, ↓reduceIte, Bool.false_eq_true, List.mem_singleton]⟩, hy⟩

end KoreLean.Exec.Sweep
