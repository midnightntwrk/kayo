import KoreLean.Proofs.Normalize.Cases

/-! A state that holds a term under facts is read under each list of
    facts. The reading is exact because at most one list holds, and an
    application of a term no list admits denotes nothing. -/

namespace KoreLean.Exec.Normalize

open Guards Context

variable {ctx : Context} {M : Model} {r s : KSort} {ρ : Valuation M} {z : M.Val}

def Holds (M : Model) (ρ : Valuation M) : Pat → Prop
  | .test .ceil _ _ body => Inhabits (M.denotes ρ body)
  | .un .neg _ (.test .ceil _ _ body) => ¬ Inhabits (M.denotes ρ body)
  | _ => False

theorem held_iff {c : Pat} (held : heldCondition c = true) (ty : ctx.sig.result? c = some r) :
    M.denotes ρ c z ↔ M.carrier r z ∧ Holds M ρ c := by
  unfold heldCondition at held
  split at held
  next k t body =>
    cases Option.some.inj ty
    simp only [Model.denotes, Model.denote, Model.testRegion, KSort.subst_id, Holds]
  next t k u body =>
    cases Option.some.inj ty
    cases eq_of_beq held
    simp only [Model.denotes, Model.denote, Model.unary, Model.testRegion, KSort.subst_id, Holds]
    exact ⟨fun ⟨inside, no⟩ => ⟨inside, fun yes => no ⟨inside, yes⟩⟩,
      fun ⟨inside, no⟩ => ⟨inside, fun yes => no yes.2⟩⟩
  next => contradiction

theorem atSort_iff {c : Pat} (held : heldCondition c = true) :
    M.denotes ρ (atSort s c) z ↔ M.carrier s z ∧ Holds M ρ c := by
  unfold heldCondition at held
  split at held
  next k t body =>
    simp only [atSort, Model.denotes, Model.denote, Model.testRegion, KSort.subst_id, Holds]
  next t k u body =>
    simp only [atSort, Model.denotes, Model.denote, Model.unary, Model.testRegion,
      KSort.subst_id, Holds]
    exact ⟨fun ⟨inside, no⟩ => ⟨inside, fun yes => no ⟨inside, yes⟩⟩,
      fun ⟨inside, no⟩ => ⟨inside, fun yes => no yes.2⟩⟩
  next => contradiction

theorem complement_holds {c d : Pat} (hc : heldCondition c = true) (hd : heldCondition d = true)
    (opposite : complement c d = true) : Holds M ρ c ↔ ¬ Holds M ρ d := by
  unfold heldCondition at hc hd
  split at hc
  next k t body =>
    split at hd
    next => simp [complement] at opposite
    next t' k' u' body' =>
      simp only [complement, beq_iff_eq] at opposite
      cases opposite
      simp only [Holds, Classical.not_not]
    next => contradiction
  next t k u body =>
    split at hd
    next k' t' body' =>
      simp only [complement, beq_iff_eq] at opposite
      cases opposite
      simp only [Holds]
    next => simp [complement] at opposite
    next => contradiction
  next => contradiction

mutual
  theorem dead_empty {σ : SortEnv} : ∀ (p : Pat), dead p = true → ∀ z, ¬ M.denote σ ρ p z
    | .bot _, _, _ => fun h => h
    | .app _ args, h, _ => by
      rw [dead] at h
      rintro ⟨xs, values, _⟩
      exact deadArgs_empty args h xs values
    | .var _, h, _ | .lit _, h, _ | .top _, h, _ | .un .., h, _ | .bin .., h, _
    | .bind .., h, _ | .test .., h, _ | .cmp .., h, _ | .dv .., h, _ => by
      simp [dead] at h

  theorem deadArgs_empty {σ : SortEnv} :
      ∀ (ps : List Pat), deadArgs ps = true → ∀ xs, ¬ M.denoteArgs σ ρ ps xs
    | [], h, _ => by simp [deadArgs] at h
    | p :: ps, h, xs => by
      rw [deadArgs, Bool.or_eq_true] at h
      rintro ⟨v, vs, _, head, tail⟩
      rcases h with first | rest
      · exact dead_empty p first v head
      · exact deadArgs_empty ps rest vs tail
end

/-- The values of a held term: each where its facts hold, none where no
    list of facts holds. -/
structure Reads (M : Model) (ρ : Valuation M) (g : Pat) (alts : List (Pat × List Pat)) : Prop where
  facts : ∀ alt ∈ alts, ∀ c ∈ alt.2, heldCondition c = true
  value : ∀ alt ∈ alts, (∀ c ∈ alt.2, Holds M ρ c) → M.denotes ρ g = M.denotes ρ alt.1
  none : (∀ alt ∈ alts, ¬ ∀ c ∈ alt.2, Holds M ρ c) → ∀ z, ¬ M.denotes ρ g z

theorem guarded_iff (sorts : SoundSort ctx.sig [] r M KSort.var ρ) {g : Pat}
    (hg : Checked ctx.sig [] r g) (held : (splitConditions g).2.all heldCondition = true) (z : M.Val) :
    M.denotes ρ g z ↔
      M.denotes ρ (splitConditions g).1 z ∧ ∀ c ∈ (splitConditions g).2, Holds M ρ c := by
  have spec := split_spec g hg
  have inside := sorts _ spec.base
  rw [KSort.subst_id] at inside
  refine (spec.meaning M KSort.var ρ z).trans ⟨fun ⟨base, all⟩ => ⟨base, fun c m => ?_⟩,
    fun ⟨base, all⟩ => ⟨base, fun c m => ?_⟩⟩
  · exact ((held_iff (List.all_eq_true.mp held c m) (spec.conditions c m).1.1).mp (all c m)).2
  · exact (held_iff (List.all_eq_true.mp held c m) (spec.conditions c m).1.1).mpr
      ⟨inside z base, all c m⟩

theorem heldValues_sound (sorts : SoundSort ctx.sig [] r M KSort.var ρ) {g : Pat}
    {alts : List (Pat × List Pat)} (hg : Checked ctx.sig [] r g) (hit : heldValues g = some alts) :
    Reads M ρ g alts := by
  unfold heldValues at hit
  split at hit
  next t left right =>
    cases Option.some.inj hg.1
    obtain ⟨hl, hr⟩ := hg.binary
    split at hit
    next v c w d sl sr =>
      split at hit
      next ok =>
        cases Option.some.inj hit
        simp only [Bool.and_eq_true] at ok
        obtain ⟨⟨hc, hd⟩, opposite⟩ := ok
        have exclusive := complement_holds (M := M) (ρ := ρ) hc hd opposite
        have ml := guarded_iff sorts hl (by rw [sl]; simp [hc])
        have mr := guarded_iff sorts hr (by rw [sr]; simp [hd])
        rw [sl] at ml
        rw [sr] at mr
        simp only [List.mem_singleton, forall_eq] at ml mr
        have whole : ∀ z, M.denotes ρ (.bin .disj r left right) z ↔
            M.denotes ρ left z ∨ M.denotes ρ right z := fun _ => Iff.rfl
        refine ⟨?_, ?_, ?_⟩
        · intro alt m x mx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          rcases m with rfl | rfl
          · rw [List.mem_singleton.mp mx]; exact hc
          · rw [List.mem_singleton.mp mx]; exact hd
        · intro alt m all
          simp only [List.mem_cons, List.not_mem_nil, or_false] at m
          funext z
          apply propext
          rcases m with rfl | rfl
          · have yes : Holds M ρ c := all c (.head _)
            exact (whole z).trans ⟨fun h => h.elim (fun l => ((ml z).mp l).1)
              (fun x => False.elim (exclusive.mp yes ((mr z).mp x).2)),
              fun h => .inl ((ml z).mpr ⟨h, yes⟩)⟩
          · have yes : Holds M ρ d := all d (.head _)
            exact (whole z).trans ⟨fun h => h.elim
              (fun l => False.elim (exclusive.mp ((ml z).mp l).2 yes))
              (fun x => ((mr z).mp x).1), fun h => .inr ((mr z).mpr ⟨h, yes⟩)⟩
        · intro no z hz
          rcases (whole z).mp hz with l | x
          · exact no (v, [c]) (.head _) fun y my => by
              rw [List.mem_singleton.mp my]; exact ((ml z).mp l).2
          · exact no (w, [d]) (.tail _ (.head _)) fun y my => by
              rw [List.mem_singleton.mp my]; exact ((mr z).mp x).2
      next => contradiction
    next => contradiction
  next t p c =>
    split at hit
    next v d ds parts =>
      split at hit
      next ok =>
        cases Option.some.inj hit
        have meaning := guarded_iff sorts hg (by rw [parts]; exact ok)
        rw [parts] at meaning
        refine ⟨?_, ?_, ?_⟩
        · intro alt m x mx
          rw [List.mem_singleton.mp m] at mx
          exact List.all_eq_true.mp ok x mx
        · intro alt m all
          cases List.mem_singleton.mp m
          funext z
          exact propext ((meaning z).trans ⟨And.left, fun h => ⟨h, all⟩⟩)
        · intro no z hz
          exact no (v, d :: ds) (.head _) ((meaning z).mp hz).2
      next => contradiction
    next => contradiction
  next => contradiction

theorem heldPart_iff (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {conds facts : List Pat} {base : Pat} (hb : Checked ctx.sig [] s base)
    (held : ∀ c ∈ facts, heldCondition c = true)
    (typed : ∀ c ∈ facts, Checked ctx.sig [] s (atSort s c))
    (checked : ∀ c ∈ conds, Checked ctx.sig [] s c) (z : M.Val) :
    M.denotes ρ (heldPart s conds base facts) z ↔
      M.denotes ρ base z ∧ (∀ c ∈ facts, Holds M ρ c) ∧ AllAt M KSort.var ρ conds z := by
  have sorts := soundSort_of_sorted (s := s) b.model sorted
  have inside := sorts _ hb
  rw [KSort.subst_id] at inside
  have fold := fold_iff (M := M) (ρ := ρ) (z := z) (s := s) (facts.map (atSort s)) base
  unfold heldPart
  refine (attach_iff sorts (fold_checked (b.sort s base hb) _ _ hb fun c m => by
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp m
    exact typed d md) checked z).trans ?_
  constructor
  · rintro ⟨folded, all⟩
    obtain ⟨base, each⟩ := fold.mp folded
    exact ⟨base, fun c m => ((atSort_iff (held c m)).mp
      (each _ (List.mem_map.mpr ⟨c, m, rfl⟩))).2, all⟩
  · rintro ⟨base, each, all⟩
    refine ⟨fold.mpr ⟨base, fun c m => ?_⟩, all⟩
    obtain ⟨d, md, rfl⟩ := List.mem_map.mp m
    exact (atSort_iff (held d md)).mpr ⟨inside z base, each d md⟩

/-- The parts a state is read in denote the state between them. -/
theorem heldParts_sound (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var) {q : Pat}
    (hq : Checked ctx.sig [] s q) :
    (∀ p ∈ ctx.heldParts s q, Checked ctx.sig [] s p) ∧
      SameRegion (M.denotes ρ q) (M.unionOf ρ (ctx.heldParts s q)) := by
  have whole : (∀ p ∈ [q], Checked ctx.sig [] s p) ∧
      SameRegion (M.denotes ρ q) (M.unionOf ρ [q]) :=
    ⟨fun p mem => by rw [List.mem_singleton.mp mem]; exact hq,
      fun z => ⟨fun hz => ⟨q, .head _, hz⟩, fun ⟨p, mem, hz⟩ => by
        rw [List.mem_singleton.mp mem] at hz; exact hz⟩⟩
  unfold Context.heldParts
  dsimp only
  split
  · exact whole
  · split
    next g alts found =>
      split
      next r sort =>
        split
        next ok =>
          obtain ⟨g', _, hit⟩ := List.exists_of_findSome?_eq_some found
          obtain ⟨alts', read, eq⟩ := Option.map_eq_some_iff.mp hit
          cases eq
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
          obtain ⟨⟨⟨⟨⟨gOK, gClosed⟩, botOK⟩, empty⟩, each⟩, outOK⟩ := ok
          have spec := split_spec q hq
          have condsOK : ∀ c ∈ (splitConditions q).2, Checked ctx.sig [] s c :=
            fun c m => (spec.conditions c m).1
          have reads := heldValues_sound (M := M) (ρ := ρ)
            (soundSort_of_sorted (s := r) b.model sorted) gOK read
          have part : ∀ alt ∈ alts, ∀ z,
              M.denotes ρ (heldPart s (splitConditions q).2
                (Context.swap g alt.1 (splitConditions q).1) alt.2) z ↔
              M.denotes ρ (Context.swap g alt.1 (splitConditions q).1) z ∧
                (∀ c ∈ alt.2, Holds M ρ c) ∧ AllAt M KSort.var ρ (splitConditions q).2 z :=
            fun alt m z => heldPart_iff b sorted (each alt m).1.2 (reads.facts alt m)
              (fun c mc => (each alt m).2 c mc) condsOK z
          have same : ∀ alt ∈ alts, (∀ c ∈ alt.2, Holds M ρ c) →
              M.denotes ρ (splitConditions q).1 =
                M.denotes ρ (Context.swap g alt.1 (splitConditions q).1) :=
            fun alt m all => swap_meaning gOK (each alt m).1.1.1 gClosed (each alt m).1.1.2
              sorted (reads.value alt m all) spec.base
          constructor
          · intro p m
            obtain ⟨alt, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
            exact outOK _ (List.mem_map.mpr ⟨alt, listed, rfl⟩)
          · intro z
            constructor
            · intro hz
              obtain ⟨hb, conds⟩ := (spec.meaning M KSort.var ρ z).mp hz
              by_cases some : ∃ alt ∈ alts, ∀ c ∈ alt.2, Holds M ρ c
              · obtain ⟨alt, listed, all⟩ := some
                have holds := (part alt listed z).mpr
                  ⟨Eq.mp (congrFun (same alt listed all) z) hb, all, conds⟩
                refine ⟨_, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨alt, listed, rfl⟩, ?_⟩, holds⟩
                cases gone : isBot (heldPart s (splitConditions q).2
                    (Context.swap g alt.1 (splitConditions q).1) alt.2) with
                | false => rfl
                | true => exact False.elim (bot_empty gone z holds)
              · have nothing : M.denotes ρ g = M.denotes ρ (.bot r) := by
                  funext y
                  exact propext ⟨fun hy => reads.none
                    (fun alt m all => some ⟨alt, m, all⟩) y hy, False.elim⟩
                have swapped := swap_meaning gOK botOK gClosed rfl sorted nothing spec.base
                exact False.elim (dead_empty _ empty z (Eq.mp (congrFun swapped z) hb))
            · rintro ⟨p, m, holds⟩
              obtain ⟨alt, listed, rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
              obtain ⟨base, all, conds⟩ := (part alt listed z).mp holds
              exact (spec.meaning M KSort.var ρ z).mpr
                ⟨Eq.mpr (congrFun (same alt listed all) z) base, conds⟩
        · exact whole
      · exact whole
    · exact whole

theorem stateParts_sound (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) {q : Pat} (hq : Checked ctx.sig [] s q) :
    (∀ p ∈ ctx.stateParts s q, Checked ctx.sig [] s p) ∧
      SameRegion (M.denotes ρ q) (M.unionOf ρ (ctx.stateParts s q)) := by
  obtain ⟨typed, cover⟩ := caseParts_sound (ρ := ρ) b sep eqs sorted hq
  unfold Context.stateParts
  constructor
  · intro p m
    obtain ⟨a, ma, mp⟩ := List.mem_flatMap.mp m
    exact (heldParts_sound (ρ := ρ) b sorted (typed a ma)).1 p mp
  · intro z
    constructor
    · intro hz
      obtain ⟨a, ma, ha⟩ := (cover z).mp hz
      obtain ⟨p, mp, hp⟩ := ((heldParts_sound (ρ := ρ) b sorted (typed a ma)).2 z).mp ha
      exact ⟨p, List.mem_flatMap.mpr ⟨a, ma, mp⟩, hp⟩
    · rintro ⟨p, m, hp⟩
      obtain ⟨a, ma, mp⟩ := List.mem_flatMap.mp m
      exact (cover z).mpr ⟨a, ma, ((heldParts_sound (ρ := ρ) b sorted (typed a ma)).2 z).mpr
        ⟨p, mp, hp⟩⟩

end KoreLean.Exec.Normalize
