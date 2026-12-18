import KoreLean.Proofs.PredicateSort
import KoreLean.Proofs.Closing
import KoreLean.Proofs.WrittenProfiles

namespace KoreLean.EquationOrder

variable {sig : Signature} {M : Model} {η ρ : Valuation M} {σ τ : SortEnv}
  {p test : Pat} {z : M.Val} {vs : List M.Val} {lhs sibling : Lhs} {f g : Formula} {stem : String} {params : List String}

private theorem shared_value {x : Var} {ps qs : List Pat}
    (elem : x.isSet = false) (found : shared x ps qs = true)
    (left : M.denoteArgs σ ρ ps vs) (right : M.denoteArgs τ η qs vs) :
    ρ.elem x = η.elem x := by
  induction ps generalizing qs vs with
  | nil => cases found
  | cons p ps ih =>
    cases qs with
    | nil => cases found
    | cons q qs =>
      rw [Model.denoteArgs] at left right
      obtain ⟨v, xs, rfl, hp, hps⟩ := left
      obtain ⟨w, ys, eq, hq, hqs⟩ := right
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [shared] at found
      rcases Bool.or_eq_true_iff.mp found with common | tail
      · simp only [Bool.and_eq_true, beq_iff_eq] at common
        rw [common.1] at hp
        rw [common.2] at hq
        exact ((Model.elem_iff elem).mp hp).symm.trans ((Model.elem_iff elem).mp hq)
      · exact ih tail hps hqs

private theorem aligned_kinds {v u : Var} {ps qs : List Pat}
    (found : (v, u) ∈ aligned ps qs) : v.isSet = false ∧ u.isSet = false := by
  induction ps, qs using aligned.induct with
  | case1 u' ps v' qs cond ih =>
    rw [aligned, ite_eq_left cond] at found
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
    rcases List.mem_cons.mp found with same | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨cond.2, cond.1.2⟩
    · exact ih tail
  | case2 u' ps v' qs cond ih =>
    rw [aligned, ite_eq_right cond] at found
    exact ih found
  | case3 p ps q qs notBoth ih =>
    rw [aligned] at found
    · exact ih found
    · exact notBoth
  | case4 ps qs empty other =>
    match ps, qs with
    | [], _ => simp [aligned] at found
    | _ :: _, [] => simp [aligned] at found
    | p :: ps, q :: qs => exact absurd rfl (other p ps q qs rfl)

private theorem aligned_ty {v u : Var} {ps qs : List Pat}
    (found : (v, u) ∈ aligned ps qs) : v.ty = u.ty := by
  induction ps, qs using aligned.induct with
  | case1 u' ps v' qs cond ih =>
    rw [aligned, ite_eq_left cond] at found
    simp only [Bool.and_eq_true] at cond
    rcases List.mem_cons.mp found with same | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact eq_of_beq cond.1.1.2
    · exact ih tail
  | case2 u' ps v' qs cond ih =>
    rw [aligned, ite_eq_right cond] at found
    exact ih found
  | case3 p ps q qs notBoth ih =>
    rw [aligned] at found
    · exact ih found
    · exact notBoth
  | case4 ps qs empty other =>
    match ps, qs with
    | [], _ => simp [aligned] at found
    | _ :: _, [] => simp [aligned] at found
    | p :: ps, q :: qs => exact absurd rfl (other p ps q qs rfl)

private theorem aligned_value {v u : Var} {ps qs : List Pat}
    (found : (v, u) ∈ aligned ps qs)
    (left : M.denoteArgs σ ρ ps vs) (right : M.denoteArgs τ η qs vs) :
    ρ.elem u = η.elem v := by
  induction ps, qs using aligned.induct generalizing vs with
  | case1 u' ps v' qs cond ih =>
    rw [Model.denoteArgs] at left right
    obtain ⟨a, xs, rfl, ha, hxs⟩ := left
    obtain ⟨b, ys, eq, hb, hys⟩ := right
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    rw [aligned, ite_eq_left cond] at found
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at cond
    rcases List.mem_cons.mp found with same | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ((Model.elem_iff cond.1.2).mp ha).symm.trans ((Model.elem_iff cond.2).mp hb)
    · exact ih tail hxs hys
  | case2 u' ps v' qs cond ih =>
    rw [Model.denoteArgs] at left right
    obtain ⟨a, xs, rfl, _, hxs⟩ := left
    obtain ⟨b, ys, eq, _, hys⟩ := right
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    rw [aligned, ite_eq_right cond] at found
    exact ih found hxs hys
  | case3 p ps q qs notBoth ih =>
    rw [Model.denoteArgs] at left right
    obtain ⟨a, xs, rfl, _, hxs⟩ := left
    obtain ⟨b, ys, eq, _, hys⟩ := right
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    rw [aligned] at found
    · exact ih found hxs hys
    · exact notBoth
  | case4 ps qs empty other =>
    match ps, qs with
    | [], _ => simp [aligned] at found
    | _ :: _, [] => simp [aligned] at found
    | p :: ps, q :: qs => exact absurd rfl (other p ps q qs rfl)

private theorem linked_holds {t : KSort} {ξ : Valuation M} {pairs : List (Var × Var)}
    {premise : Pat} (carrier : M.carrier (t.subst σ) z) (base : M.denote σ ξ premise z)
    (each : ∀ pair ∈ pairs, pair.1.isSet = false ∧ pair.2.isSet = false ∧
      ξ.elem pair.1 = ξ.elem pair.2) :
    M.denote σ ξ (linked t pairs premise) z := by
  induction pairs with
  | nil => exact base
  | cons pair rest ih =>
    obtain ⟨v, u⟩ := pair
    obtain ⟨ev, eu, same⟩ := each (v, u) (.head _)
    refine ⟨⟨carrier, fun w => ?_⟩, ih (fun q hq => each q (.tail _ hq))⟩
    change M.denote σ ξ (.var v) w ↔ M.denote σ ξ (.var u) w
    rw [Model.elem_iff ev, Model.elem_iff eu, same]

private theorem close_intro {xs : List Var} {t : KSort}
    (typed : ∀ x ∈ xs, M.carrier (x.ty.subst σ) (η.elem x))
    (holds : M.denote σ (ρ.copy η xs) p z) :
    M.denote σ ρ (close t xs p) z := by
  induction xs generalizing ρ with
  | nil => exact holds
  | cons x xs ih =>
    change M.denote σ ρ (.bind .ex t x (close t xs p)) z
    exact ⟨η.elem x, typed x (.head _),
      ih (ρ := ρ.put x (η.elem x)) (fun y hy => typed y (.tail _ hy)) holds⟩

private theorem injective_on {α β : Type} {f : α → β} {l : List α} {a b : α}
    (nodup : (l.map f).Nodup) (ha : a ∈ l) (hb : b ∈ l) (eq : f a = f b) : a = b := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    rcases List.mem_cons.mp ha with rfl | ta <;> rcases List.mem_cons.mp hb with rfl | tb
    · rfl
    · exact False.elim (nodup.1 (eq ▸ List.mem_map_of_mem tb))
    · exact False.elim (nodup.1 (eq ▸ List.mem_map_of_mem ta))
    · exact ih nodup.2 ta tb

private theorem relayFrom_mem {i : Nat} {ps : List (Var × Var)} {r : Var × Var × Var}
    (mem : r ∈ relayFrom stem i ps) : ∃ j, (r.1, r.2.2) ∈ ps ∧ r.2.1 = relayVar stem j r.2.2 := by
  induction ps generalizing i with
  | nil => cases mem
  | cons pair rest ih =>
    obtain ⟨v, u⟩ := pair
    rw [relayFrom] at mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨i, .head _, rfl⟩
    · obtain ⟨j, inside, named⟩ := ih tail
      exact ⟨j, .tail _ inside, named⟩

private theorem relay_facts :
    ((relays stem lhs sibling).map (·.2.1)).Nodup ∧
      ∀ r ∈ relays stem lhs sibling, (r.1, r.2.2) ∈ aligned lhs.args sibling.args ∧
        r.1 ∈ sibling.premise.freeVars ∧ r.2.1.ty = r.2.2.ty ∧ r.2.1.isSet = false ∧
        r.2.1 ∉ sibling.premise.freeVars ∧
        ∀ pair ∈ aligned lhs.args sibling.args, pair.2 ≠ r.2.1 := by
  unfold relays
  dsimp only
  split
  next fresh =>
    unfold relayFresh at fresh
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq] at fresh
    refine ⟨fresh.1, fun r mem => ?_⟩
    obtain ⟨j, inside, named⟩ := relayFrom_mem mem
    obtain ⟨raw, keep⟩ := List.mem_filter.mp inside
    simp only [Bool.and_eq_true] at keep
    obtain ⟨notIn, notAligned⟩ := fresh.2 r mem
    refine ⟨raw, List.contains_iff_mem.mp keep.1, by rw [named]; rfl, by rw [named]; rfl,
      ?_, fun pair hp eq => notAligned pair hp eq⟩
    intro hit
    have found := List.contains_iff_mem.mpr hit
    rw [notIn] at found
    cases found
  · exact ⟨List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩

/-- Every actual competitor witnesses the computed blocker, including
    when its premise has variables absent from the chosen equation.
    No inverse match or property of the earlier RHS is assumed. -/
theorem linkedBlocker_complete
    (ok : linkedBlocker? sig stem params lhs sibling = some test)
    (same : sibling.predicate.subst τ = lhs.predicate.subst σ)
    (sorted : η.Sorted sig τ) (holds : M.denote τ η sibling.premise z)
    (left : M.denoteArgs σ ρ lhs.args vs) (right : M.denoteArgs τ η sibling.args vs)
    (carrier : M.carrier (lhs.predicate.subst σ) z) :
    M.denote σ ρ test z := by
  unfold linkedBlocker? at ok
  obtain ⟨predEq, ok⟩ := Written.after_guard ok
  obtain ⟨fixed, ok⟩ := Written.after_guard ok
  obtain ⟨nodes, ok⟩ := Written.after_guard ok
  obtain ⟨free, result⟩ := Written.after_guard ok
  have eq : close lhs.predicate ((relays stem lhs sibling).map (·.2.1))
      (linked lhs.predicate ((relays stem lhs sibling).map fun r => (r.2.1, r.2.2))
        (close lhs.predicate (locals lhs sibling) (linked lhs.predicate (links lhs sibling)
          (linked lhs.predicate ((relays stem lhs sibling).map fun r => (r.1, r.2.1))
            sibling.premise)))) = test :=
    Option.some.inj result
  subst test
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at free
  rw [eq_of_beq predEq] at same
  rw [independent_denote same η _ fixed] at holds
  obtain ⟨nodup, facts⟩ := relay_facts (stem := stem) (lhs := lhs) (sibling := sibling)
  let rs := relays stem lhs sibling
  let ws := rs.map (·.2.1)
  have ground_ty : ∀ x ∈ sibling.premise.freeVars, ∀ (σ' : SortEnv),
      x.ty.subst σ' = x.ty := fun x hx σ' =>
    KSort.subst_ground σ' _ (sig.sortOK_ground _ (free x hx).2)
  have value : ∀ x ∈ sibling.premise.freeVars, M.carrier x.ty (η.elem x) := by
    intro x hx
    have ty := (free x hx).2
    have v := (sorted x (by rw [ground_ty x hx τ]; exact ty)).1
    rwa [ground_ty x hx τ] at v
  -- The relay valuation reads each relay at its left-side variable.
  let relayed : Valuation M := ⟨fun x => match rs.find? (fun r => r.2.1 == x) with
    | some r => ρ.elem r.2.2
    | none => ρ.elem x, ρ.sets⟩
  have at_relay : ∀ r ∈ rs, relayed.elem r.2.1 = ρ.elem r.2.2 := by
    intro r mem
    change (match rs.find? (fun q => q.2.1 == r.2.1) with
      | some q => ρ.elem q.2.2
      | none => ρ.elem r.2.1) = ρ.elem r.2.2
    cases found : rs.find? (fun q => q.2.1 == r.2.1) with
    | none =>
      have := List.find?_eq_none.mp found r mem
      simp at this
    | some q =>
      have qmem := List.mem_of_find?_eq_some found
      have qeq : q.2.1 = r.2.1 := eq_of_beq (List.find?_some (p := fun q : Var × Var × Var => q.2.1 == r.2.1) found)
      have same := injective_on nodup qmem mem qeq
      rw [same]
  have relay_eq : ∀ r ∈ rs, ρ.elem r.2.2 = η.elem r.1 :=
    fun r mem => aligned_value (facts r mem).1 left right
  have outsideWs : ∀ pair ∈ aligned lhs.args sibling.args, pair.2 ∉ ws := by
    intro pair hp hw
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp hw
    exact (facts r mem).2.2.2.2.2 pair hp eq.symm
  have premiseOutsideWs : ∀ x ∈ sibling.premise.freeVars, x ∉ ws := by
    intro x hx hw
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp hw
    exact (facts r mem).2.2.2.2.1 (eq ▸ hx)
  apply close_intro (η := relayed)
  · intro w hw
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp hw
    obtain ⟨raw, inV, tyEq, _, _, _⟩ := facts r mem
    rw [at_relay r mem, relay_eq r mem, tyEq, ← aligned_ty raw, ground_ty r.1 inV σ]
    exact value r.1 inV
  let ρ1 := ρ.copy relayed ws
  have carrier1 : M.carrier (lhs.predicate.subst σ) z := carrier
  refine linked_holds carrier1 ?_ ?_
  · apply close_intro (η := η)
    · intro x hx
      have member := (List.mem_filter.mp (List.mem_eraseDups.mp hx)).1
      rw [ground_ty x member σ]
      exact value x member
    · have agrees : (ρ1.copy η (locals lhs sibling)).AgreeOn η sibling.premise.freeVars := by
        intro x hx
        have elem := (free x hx).1
        simp only [Valuation.SameAt, elem, Bool.false_eq_true, ite_false]
        by_cases mem : x ∈ locals lhs sibling
        · exact Valuation.copy_member η _ mem ρ1
        · have common : shared x lhs.args sibling.args = true := by
            cases found : shared x lhs.args sibling.args with
            | true => rfl
            | false =>
              exact False.elim (mem (List.mem_eraseDups.mpr
                (List.mem_filter.mpr ⟨hx, by rw [found]; rfl⟩)))
          rw [Valuation.copy_other η _ mem ρ1,
            Valuation.copy_other relayed _ (premiseOutsideWs x hx) ρ]
          exact shared_value elem common left right
      have base : M.denote σ (ρ1.copy η (locals lhs sibling)) sibling.premise z := by
        rw [Model.coincidence σ _ η _ (P1.binderKinds_of_nodes nodes) agrees]
        exact holds
      have localsInPremise : ∀ x ∈ locals lhs sibling, x ∈ sibling.premise.freeVars :=
        fun x hx => (List.mem_filter.mp (List.mem_eraseDups.mp hx)).1
      have inner : M.denote σ (ρ1.copy η (locals lhs sibling))
          (linked lhs.predicate (rs.map fun r => (r.1, r.2.1)) sibling.premise) z := by
        refine linked_holds carrier base ?_
        intro pair member
        obtain ⟨r, mem, rfl⟩ := List.mem_map.mp member
        obtain ⟨raw, inV, _, wSet, wOut, _⟩ := facts r mem
        have ev : r.1.isSet = false := (free r.1 inV).1
        refine ⟨ev, wSet, ?_⟩
        have atV := agrees r.1 inV
        simp only [Valuation.SameAt, ev, Bool.false_eq_true, ite_false] at atV
        have notLocal : r.2.1 ∉ locals lhs sibling := fun h => wOut (localsInPremise _ h)
        rw [atV, Valuation.copy_other η _ notLocal ρ1,
          Valuation.copy_member relayed _ (List.mem_map.mpr ⟨r, mem, rfl⟩) ρ,
          at_relay r mem, relay_eq r mem]
      refine linked_holds carrier inner ?_
      intro pair member
      obtain ⟨v, u⟩ := pair
      unfold links at member
      obtain ⟨raw, keep⟩ := List.mem_filter.mp member
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at keep
      have inV : v ∈ sibling.premise.freeVars := List.contains_iff_mem.mp keep.1.1
      have notU : u ∉ sibling.premise.freeVars := by
        intro h
        have hit := List.contains_iff_mem.mpr h
        rw [keep.1.2] at hit
        cases hit
      have ev : v.isSet = false := (free v inV).1
      have eu : u.isSet = false := (aligned_kinds raw).2
      have outside : u ∉ locals lhs sibling := fun hu => notU (localsInPremise u hu)
      refine ⟨ev, eu, ?_⟩
      have atV := agrees v inV
      simp only [Valuation.SameAt, ev, Bool.false_eq_true, ite_false] at atV
      rw [atV, Valuation.copy_other η _ outside ρ1,
        Valuation.copy_other relayed _ (outsideWs (v, u) raw) ρ]
      exact (aligned_value raw left right).symm
  · intro pair member
    obtain ⟨r, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨raw, _, _, wSet, _, _⟩ := facts r mem
    refine ⟨wSet, (aligned_kinds raw).2, ?_⟩
    change ρ1.elem r.2.1 = ρ1.elem r.2.2
    rw [Valuation.copy_member relayed _ (List.mem_map.mpr ⟨r, mem, rfl⟩) ρ,
      Valuation.copy_other relayed _ (outsideWs (r.1, r.2.2) raw) ρ, at_relay r mem]

private theorem copy_sets (η : Valuation M) (xs : List Var) (ρ : Valuation M) :
    (ρ.copy η xs).sets = ρ.sets := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons y ys ih => exact ih (ρ := ρ.put y (η.elem y))

private theorem ordered_mem {vars : List Var} {body : Pat} {x : Var} :
    x ∈ ordered vars body ↔ x ∈ vars := by
  unfold ordered
  dsimp only
  split
  next both =>
    simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at both
    exact ⟨both.2 x, both.1 x⟩
  · exact Iff.rfl

private theorem conjAll_holds {t : KSort} {ξ : Valuation M} {cs : List Pat}
    (carrier : M.carrier (t.subst σ) z) (each : ∀ c ∈ cs, M.denote σ ξ c z) :
    M.denote σ ξ (conjAll t cs) z := by
  induction cs with
  | nil => exact carrier
  | cons c cs ih =>
    cases cs with
    | nil => exact each c (.head _)
    | cons d ds =>
      exact ⟨each c (.head _), ih (fun q hq => each q (.tail _ hq))⟩

private theorem memberships_hold {t : KSort} {ξ : Valuation M} {ps qs tests : List Pat}
    (built : memberships sig t ps qs = some tests)
    (carrier : M.carrier (t.subst σ) z)
    (left : M.denoteArgs σ ξ ps vs) (right : M.denoteArgs σ ξ qs vs) :
    ∀ c ∈ tests, M.denote σ ξ c z := by
  induction ps generalizing qs vs tests with
  | nil =>
    cases qs with
    | nil =>
      cases Option.some.inj built
      exact fun _ h => False.elim (List.not_mem_nil h)
    | cons _ _ => cases built
  | cons p ps ih =>
    cases qs with
    | nil => cases built
    | cons q qs =>
      rw [Model.denoteArgs] at left right
      obtain ⟨a, xs, rfl, ha, hxs⟩ := left
      obtain ⟨b, ys, eq, hb, hys⟩ := right
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      rw [memberships] at built
      obtain ⟨rest, tail, built⟩ := Option.bind_eq_some_iff.mp built
      have inner := ih tail hxs hys
      split at built
      · cases Option.some.inj built
        exact inner
      · obtain ⟨u, _, built⟩ := Option.bind_eq_some_iff.mp built
        obtain ⟨_, built⟩ := Written.after_guard built
        cases Option.some.inj built
        intro c mem
        rcases List.mem_cons.mp mem with rfl | old
        · exact ⟨carrier, a, ha, hb⟩
        · exact inner c old

private theorem sharpBlocker_complete
    (ok : sharpBlocker? sig params lhs sibling = some test)
    (same : sibling.predicate.subst τ = lhs.predicate.subst σ)
    (sorted : η.Sorted sig τ) (holds : M.denote τ η sibling.premise z)
    (left : M.denoteArgs σ ρ lhs.args vs) (right : M.denoteArgs τ η sibling.args vs)
    (carrier : M.carrier (lhs.predicate.subst σ) z) :
    M.denote σ ρ test z := by
  unfold sharpBlocker? at ok
  obtain ⟨predEq, ok⟩ := Written.after_guard ok
  obtain ⟨fixed, ok⟩ := Written.after_guard ok
  obtain ⟨nodes, ok⟩ := Written.after_guard ok
  obtain ⟨argsOK, ok⟩ := Written.after_guard ok
  obtain ⟨bound, ok⟩ := Written.after_guard ok
  obtain ⟨tests, built, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨free, ok⟩ := Written.after_guard ok
  obtain ⟨apart, result⟩ := Written.after_guard ok
  cases Option.some.inj result
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.mem_append,
    List.mem_flatMap] at free argsOK bound apart
  rw [eq_of_beq predEq] at same
  rw [independent_denote same η _ fixed] at holds
  rw [independent_args same η _ (fun q hq => (argsOK q hq).1)] at right
  let read := sibling.args.flatMap Pat.freeVars ++ sibling.premise.freeVars
  let vars := (read.filter fun x => !shared x lhs.args sibling.args).eraseDups
  let body := conjAll lhs.predicate (tests ++ [sibling.premise])
  let xs := ordered vars body
  have inVars : ∀ x, x ∈ xs ↔ (x ∈ read ∧ shared x lhs.args sibling.args = false) := by
    intro x
    rw [ordered_mem, List.mem_eraseDups, List.mem_filter]
    simp
  have readFacts : ∀ x ∈ read, x.isSet = false ∧ sig.sortOK [] x.ty = true := by
    intro x hx
    rcases List.mem_append.mp hx with inArgs | inPremise
    · obtain ⟨q, hq, hxq⟩ := List.mem_flatMap.mp inArgs
      exact free x (.inl ⟨q, hq, hxq⟩)
    · exact free x (.inr inPremise)
  have agrees : ∀ x ∈ read, (ρ.copy η xs).SameAt η x := by
    intro x hx
    have elem := (readFacts x hx).1
    simp only [Valuation.SameAt, elem, Bool.false_eq_true, ite_false]
    by_cases mem : x ∈ xs
    · exact Valuation.copy_member η _ mem ρ
    · have common : shared x lhs.args sibling.args = true := by
        cases found : shared x lhs.args sibling.args with
        | true => rfl
        | false => exact False.elim (mem ((inVars x).mpr ⟨hx, found⟩))
      rw [Valuation.copy_other η _ mem ρ]
      exact shared_value elem common left right
  have leftAgrees : ∀ p ∈ lhs.args, (ρ.copy η xs).AgreeOn ρ p.freeVars := by
    intro p hp x hx
    have outside : x ∉ xs := by
      intro mem
      have hit := apart x ⟨p, hp, hx⟩
      have inside : x ∈ vars := ordered_mem.mp mem
      rw [List.contains_iff_mem.mpr inside] at hit
      cases hit
    unfold Valuation.SameAt
    split
    · rw [copy_sets]
    · exact Valuation.copy_other η _ outside ρ
  have left' : M.denoteArgs σ (ρ.copy η xs) lhs.args vs := by
    rw [Model.coincidence_args σ _ ρ _
      (fun p hp => Pat.every_implies (fun q hq => by cases q <;> first | rfl | exact hq) _
        (bound p hp)) leftAgrees]
    exact left
  have right' : M.denoteArgs σ (ρ.copy η xs) sibling.args vs := by
    rw [Model.coincidence_args σ _ η _
      (fun q hq => P1.binderKinds_of_nodes (argsOK q hq).2)
      (fun q hq x hx => agrees x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hx⟩)))]
    exact right
  have premise' : M.denote σ (ρ.copy η xs) sibling.premise z := by
    rw [Model.coincidence σ _ η _ (P1.binderKinds_of_nodes nodes)
      (fun x hx => agrees x (List.mem_append_right _ hx))]
    exact holds
  apply close_intro (η := η)
  · intro x hx
    obtain ⟨inRead, _⟩ := (inVars x).mp hx
    have ty := (readFacts x inRead).2
    have ground := sig.sortOK_ground _ ty
    have v := (sorted x (by rw [KSort.subst_ground τ _ ground]; exact ty)).1
    rwa [KSort.subst_ground τ _ ground, ← KSort.subst_ground σ _ ground] at v
  · apply conjAll_holds carrier
    intro c mem
    rcases List.mem_append.mp mem with inTests | last
    · exact memberships_hold built carrier left' right' c inTests
    · rw [List.mem_singleton.mp last]
      exact premise'

private theorem exchange_twice (x : Var) (name : String) (y : Var) :
    exchange x name (exchange x name y) = y := by
  by_cases h : y = x
  · subst y
    simp [exchange]
    split <;> grind
  by_cases k : y = { x with name }
  · subst y
    simp [exchange, h]
  · simp [exchange, h, k]

private def exchanged (x : Var) (name : String) (η : Valuation M) : Valuation M :=
  ⟨η.elem ∘ exchange x name, η.sets ∘ exchange x name⟩

private theorem exchange_beq (x : Var) (name : String) (y u : Var) :
    (exchange x name u == y) = (u == exchange x name y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro eq; rw [← eq, exchange_twice]
  · intro eq; rw [eq, exchange_twice]

private theorem exchange_put (x : Var) (name : String) (η : Valuation M) (y : Var) (v : M.Val) :
    (exchanged x name η).put (exchange x name y) v = exchanged x name (η.put y v) := by
  simp only [exchanged, Valuation.put, Function.comp_def, exchange_beq]

private theorem exchange_putSet (x : Var) (name : String) (η : Valuation M) (y : Var)
    (a : Region M.Val) :
    (exchanged x name η).putSet (exchange x name y) a = exchanged x name (η.putSet y a) := by
  simp only [exchanged, Valuation.putSet, Function.comp_def, exchange_beq]

mutual
  private theorem exchange_denote (x : Var) (name : String) (η : Valuation M) (p : Pat) :
      M.denote τ (exchanged x name η) (exchangePat x name p) = M.denote τ η p := by
    cases p with
    | var y =>
      have kind : (exchange x name y).isSet = y.isSet := rfl
      simp only [exchangePat, Model.denote, kind, exchanged, Function.comp_apply, exchange_twice]
    | app h ps => simp only [exchangePat, Model.denote, exchange_args x name η ps]
    | un _ _ p | test _ _ _ p =>
      simp only [exchangePat, Model.denote, exchange_denote x name η p]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [exchangePat, Model.denote, exchange_denote x name η p, exchange_denote x name η q]
    | bind b s y p =>
      have ty : (exchange x name y).ty = y.ty := rfl
      have ih := fun ρ : Valuation M => exchange_denote x name ρ p
      simp only [exchangePat, Model.denote, Model.quantify, ty, exchange_put, exchange_putSet, ih]
    | _ => rfl

  private theorem exchange_args (x : Var) (name : String) (η : Valuation M) (ps : List Pat) :
      M.denoteArgs τ (exchanged x name η) (exchangeArgs x name ps) = M.denoteArgs τ η ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [exchangeArgs, Model.denoteArgs, exchange_denote x name η p, exchange_args x name η ps]
end

theorem freshen_complete (pairs : List (Var × String))
    (sorted : η.Sorted sig τ) (holds : M.denote τ η sibling.premise z)
    (right : M.denoteArgs τ η sibling.args vs) :
    let other := freshen sibling pairs
    other.predicate = sibling.predicate ∧ ∃ ν : Valuation M, ν.Sorted sig τ ∧
      M.denote τ ν other.premise z ∧ M.denoteArgs τ ν other.args vs := by
  induction pairs generalizing sibling η with
  | nil => exact ⟨rfl, η, sorted, holds, right⟩
  | cons pair rest ih =>
    obtain ⟨x, name⟩ := pair
    let next := { sibling with
      premise := exchangePat x name sibling.premise
      args := exchangeArgs x name sibling.args }
    exact ih (sibling := next) (η := exchanged x name η)
      (fun y hy => sorted (exchange x name y) hy)
      ((congrFun (exchange_denote x name η sibling.premise) z).symm ▸ holds)
      ((congrFun (exchange_args x name η sibling.args) vs).symm ▸ right)

theorem blocker_complete
    (ok : blocker? sig f lhs g = some test)
    (key : lhs? g.body = some sibling)
    (same : sibling.predicate.subst τ = lhs.predicate.subst σ)
    (sorted : η.Sorted sig τ) (holds : M.denote τ η sibling.premise z)
    (left : M.denoteArgs σ ρ lhs.args vs) (right : M.denoteArgs τ η sibling.args vs)
    (carrier : M.carrier (lhs.predicate.subst σ) z) :
    M.denote σ ρ test z := by
  unfold blocker? at ok
  rw [key] at ok
  let target := Schemas.keys f.body
  let stem := freshStem (target ++ Schemas.keys g.body)
  let pairs := changes stem target lhs sibling
  let other := freshen sibling pairs
  obtain ⟨pred, ν, sorted', holds', right'⟩ := freshen_complete pairs sorted holds right
  have same' : other.predicate.subst τ = lhs.predicate.subst σ := by rw [pred, same]
  change (match sharpBlocker? sig g.params lhs other with
    | some p => some p
    | none => linkedBlocker? sig stem g.params lhs other) = some test at ok
  split at ok
  next sharp =>
    cases ok
    exact sharpBlocker_complete sharp same' sorted' holds' left right' carrier
  next => exact linkedBlocker_complete ok same' sorted' holds' left right' carrier

end KoreLean.EquationOrder
