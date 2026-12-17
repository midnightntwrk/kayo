import KoreLean.Proofs.Normalize.Witness

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {s : KSort} {x : Var} {p v : Pat}

private theorem typed (check : Checked ctx.sig [] x.ty v) :
    TypedTerms ctx.sig (Witness.assign x v) := by
  intro y q found
  unfold Witness.assign at found
  split at found
  next same =>
    have eq := eq_of_beq same
    subst y
    cases found
    exact check
  · contradiction

private theorem kinds {sig : Signature} {q : Pat} (hq : Checked sig [] s q) :
    q.binderKinds = true := P1.binderKinds_of_nodes hq.2

mutual
  /-- Without binders a substitution need only read right at the one
      valuation, so its terms may have variables of their own. -/
  private theorem denote_open (θ : Var → Option Pat) (ρ η : Valuation M) (p : Pat)
      (free : p.every Context.binderFree = true)
      (values : ∀ y ∈ p.freeVars,
        M.denote KSort.var ρ ((Pat.var y).subst KSort.var θ) = M.denote KSort.var η (.var y)) :
      M.denote KSort.var ρ (p.subst KSort.var θ) = M.denote KSort.var η p := by
    cases p with
    | var y => exact values y (by simp [Pat.freeVars, Pat.fold])
    | lit _ | bot _ => rfl
    | top _ | dv _ _ => simp only [Pat.subst, Model.denote, KSort.subst_id]
    | app h ps =>
      have frees := ((Pat.every_app_iff Context.binderFree h ps).mp free).2
      rw [Pat.freeVars_app] at values
      have args : ∀ q ∈ ps, ∀ y ∈ q.freeVars,
          M.denote KSort.var ρ ((Pat.var y).subst KSort.var θ) =
            M.denote KSort.var η (.var y) := by
        intro q hq y hy
        exact values y (List.mem_flatten.mpr ⟨q.freeVars, List.mem_map.mpr ⟨q, hq, rfl⟩, hy⟩)
      have ih := denote_openArgs θ ρ η ps frees args
      simp only [Pat.subst, Model.denote, Head.subst_id, ih]
    | un _ _ p | test _ _ _ p =>
      simp only [Pat.every, Pat.fold, Context.binderFree, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.true_and] at free
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      have ih := denote_open θ ρ η p free values
      simp only [Pat.subst, Model.denote, KSort.subst_id, ih]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [Pat.every, Pat.fold, Context.binderFree, List.all_cons, List.all_nil, id_eq,
        Bool.and_true, Bool.true_and, Bool.and_eq_true] at free
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      have left := denote_open θ ρ η p free.1
        (fun y hy => values y (List.mem_append_left _ hy))
      have right := denote_open θ ρ η q free.2
        (fun y hy => values y (List.mem_append_right _ hy))
      simp only [Pat.subst, Model.denote, KSort.subst_id, left, right]
    | bind _ _ _ _ =>
      simp [Pat.every, Pat.fold, Context.binderFree] at free

  private theorem denote_openArgs (θ : Var → Option Pat) (ρ η : Valuation M) (ps : List Pat)
      (free : ∀ p ∈ ps, p.every Context.binderFree = true)
      (values : ∀ p ∈ ps, ∀ y ∈ p.freeVars,
        M.denote KSort.var ρ ((Pat.var y).subst KSort.var θ) = M.denote KSort.var η (.var y)) :
      M.denoteArgs KSort.var ρ (Pat.substList KSort.var θ ps) = M.denoteArgs KSort.var η ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have head := denote_open θ ρ η p (free p (.head _)) (values p (.head _))
      have rest := denote_openArgs θ ρ η ps (fun q hq => free q (.tail _ hq))
        (fun q hq => values q (.tail _ hq))
      simp only [Pat.substList, Model.denoteArgs, head, rest]
end

/-- A body without binders reads at the one value of the assigned term
    as it reads with the term written in. -/
theorem assigned_open {ρ : Valuation M} {u : M.Val} (elem : x.isSet = false)
    (free : p.every Context.binderFree = true)
    (value : M.denotes ρ v = fun y => y = u) :
    M.denotes ρ (p.subst KSort.var (Witness.assign x v)) = M.denotes (ρ.put x u) p := by
  apply denote_open
  · exact free
  · intro y _
    by_cases eq : y = x
    · subst y
      simp only [Pat.subst, Witness.assign, beq_self_eq_true, ite_true, Option.getD_some]
      simpa only [Model.denotes, Model.denote, elem, Bool.false_eq_true, ite_false,
        Valuation.put, beq_self_eq_true, ite_true] using value
    · simp [Pat.subst, Witness.assign, eq, Var.subst_id, Model.denote, Valuation.put]

private theorem pair_spec {a c : Pat} (hit : Context.pairOpen? x a c = some v) :
    (a = .var x ∧ c = v ∨ c = .var x ∧ a = v) ∧ x ∉ v.freeVars := by
  unfold Context.pairOpen? at hit
  split at hit
  next ok =>
    cases hit
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
    exact ⟨.inl ⟨ok.1, rfl⟩, fun mem => by
      rw [List.contains_iff_mem.mpr mem] at ok
      cases ok.2⟩
  next =>
    split at hit
    next ok =>
      cases hit
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
      exact ⟨.inr ⟨ok.1, rfl⟩, fun mem => by
        rw [List.contains_iff_mem.mpr mem] at ok
        cases ok.2⟩
    · cases hit

private theorem var_assigned : (Pat.var x).subst KSort.var (Witness.assign x v) = v := by
  simp [Pat.subst, Witness.assign]

/-- The conjunct that places the variable gives the term the variable's
    value, and written at the term it gives the term an element. -/
private theorem forcedOpen_spec {strict : Bool} :
    ∀ p : Pat, Context.forcedOpen? x p = some (v, strict) → x.isSet = false →
      x ∉ v.freeVars ∧
      (∀ (ρ : Valuation M) (z : M.Val), M.denotes ρ p z → M.denotes ρ v (ρ.elem x)) ∧
      (∀ (ρ : Valuation M) (z : M.Val),
        M.denotes ρ (p.subst KSort.var (Witness.assign x v)) z → strict = false →
          Inhabits (M.denotes ρ v))
  | .cmp .eq _ _ a c, hit, elem => by
    rw [Context.forcedOpen?] at hit
    obtain ⟨w, found, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨shape, fresh⟩ := pair_spec found
    refine ⟨fresh, fun ρ z holds => ?_, fun _ _ _ no => by cases no⟩
    obtain ⟨_, same⟩ := holds
    rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (same (ρ.elem x)).mp ((Model.elem_iff elem).mpr rfl)
    · exact (same (ρ.elem x)).mpr ((Model.elem_iff elem).mpr rfl)
  | .cmp .mem _ _ a c, hit, elem => by
    rw [Context.forcedOpen?] at hit
    obtain ⟨w, found, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨shape, fresh⟩ := pair_spec found
    refine ⟨fresh, fun ρ z holds => ?_, fun ρ z holds _ => ?_⟩
    · obtain ⟨_, y, ha, hc⟩ := holds
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [(Model.elem_iff elem).mp ha] at hc
      · rwa [(Model.elem_iff elem).mp hc] at ha
    · rw [Pat.subst] at holds
      obtain ⟨_, y, ha, hc⟩ := holds
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [var_assigned] at ha
        exact ⟨y, ha⟩
      · rw [var_assigned] at hc
        exact ⟨y, hc⟩
  | .test .ceil _ _ (.bin .conj _ a c), hit, elem => by
    rw [Context.forcedOpen?] at hit
    obtain ⟨w, found, eq⟩ := Option.map_eq_some_iff.mp hit
    cases eq
    obtain ⟨shape, fresh⟩ := pair_spec found
    refine ⟨fresh, fun ρ z holds => ?_, fun ρ z holds _ => ?_⟩
    · obtain ⟨_, y, ha, hc⟩ := holds
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [(Model.elem_iff elem).mp ha] at hc
      · rwa [(Model.elem_iff elem).mp hc] at ha
    · rw [Pat.subst, Pat.subst] at holds
      obtain ⟨_, y, ha, hc⟩ := holds
      rcases shape with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [var_assigned] at ha
        exact ⟨y, ha⟩
      · rw [var_assigned] at hc
        exact ⟨y, hc⟩
  | .bin .conj _ a c, hit, elem => by
    rw [Context.forcedOpen?] at hit
    cases first : Context.forcedOpen? x a with
    | none =>
      rw [first] at hit
      obtain ⟨fresh, value, lives⟩ := forcedOpen_spec c hit elem
      refine ⟨fresh, fun ρ z holds => value ρ z holds.2, fun ρ z holds no => ?_⟩
      rw [Pat.subst] at holds
      exact lives ρ z holds.2 no
    | some w =>
      rw [first] at hit
      cases hit
      obtain ⟨fresh, value, lives⟩ := forcedOpen_spec a first elem
      refine ⟨fresh, fun ρ z holds => value ρ z holds.1, fun ρ z holds no => ?_⟩
      rw [Pat.subst] at holds
      exact lives ρ z holds.1 no

theorem openWitness (b : Basis ctx M) (sep : Separates ctx M) (cap : Nat) :
    Preserves ctx.sig M (ctx.openWitness cap) := by
  intro s a hp
  unfold Context.openWitness
  split
  next t x p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    · exact .refl hp
    next shape =>
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
        Bool.not_eq_false] at shape
      obtain ⟨elem, free⟩ := shape
      split
      · exact .refl hp
      next v strict hit =>
        split
        next ok =>
          simp only [Bool.and_eq_true, beq_iff_eq] at ok
          obtain ⟨⟨⟨one, result⟩, nodes⟩, _⟩ := ok
          have check : Checked ctx.sig [] x.ty v := ⟨result, nodes⟩
          dsimp only
          split
          · have reassigned := (typed (ctx := ctx) (x := x) check).substitute hp.body
            obtain ⟨fresh, value, lives⟩ := forcedOpen_spec (M := M) p hit elem
            apply retain hp
            intro ρ sorted
            refine Eq.trans ?_ ((simplify b sep _ _ reassigned).meaning ρ sorted)
            have most : AtMostOne (M.denotes ρ v) := by
              cases strict with
              | true =>
                obtain ⟨u, single⟩ := b.single ρ sorted v nodes one
                exact fun y w hy hw => ((single y).mp hy).trans ((single w).mp hw).symm
              | false => exact b.atMostOne sorted check one
            have only : ∀ u, M.denotes ρ v u → M.denotes ρ v = fun y => y = u := fun u hu =>
              funext fun y => propext ⟨fun hy => most y u hy hu, fun eq => eq ▸ hu⟩
            funext z
            apply propext
            constructor
            · rintro ⟨u, _, member⟩
              have placed : M.denote KSort.var (ρ.put x u) v ((ρ.put x u).elem x) :=
                value (ρ.put x u) z member
              have at_x : (ρ.put x u).elem x = u := by simp [Valuation.put]
              rw [at_x, Model.denote_put_of_fresh KSort.var ρ (kinds check) fresh u] at placed
              have here : M.denotes ρ v u := placed
              rw [assigned_open elem free (only u here)]
              exact member
            · intro holds
              have alive : Inhabits (M.denotes ρ v) := by
                cases strict with
                | true =>
                  obtain ⟨u, single⟩ := b.single ρ sorted v nodes one
                  exact ⟨u, (single u).mpr rfl⟩
                | false => exact lives ρ z holds rfl
              obtain ⟨u, hu⟩ := alive
              rw [assigned_open elem free (only u hu)] at holds
              exact ⟨u, (b.sorted sorted check).inside u hu, holds⟩
          · exact .refl hp
        · exact .refl hp
  · exact .refl hp

theorem ownValue (b : Basis ctx M) : Preserves ctx.sig M ctx.ownValue := by
  intro s a hp
  unfold Context.ownValue
  split
  next t x y =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    next ok =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
      obtain ⟨rfl, elem⟩ := ok
      have ty : y.ty = s := Option.some.inj hp.body.1
      apply retain hp
      intro ρ _
      funext z
      apply propext
      change (∃ u, M.carrier (y.ty.subst KSort.var) u ∧ M.denote KSort.var (ρ.put y u) (.var y) z) ↔
        M.carrier (s.subst KSort.var) z
      rw [ty]
      constructor
      · rintro ⟨u, hu, same⟩
        rw [(Model.elem_iff elem).mp same]
        simpa [Valuation.put] using hu
      · exact fun hz => ⟨z, hz, (Model.elem_iff elem).mpr (by simp [Valuation.put])⟩
    · exact .refl hp
  next t x u y q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    next ok =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
      obtain ⟨⟨rfl, elem⟩, absent⟩ := ok
      have us : u = s := Option.some.inj hp.body.1
      subst u
      obtain ⟨hy, hq⟩ := hp.body.binary
      have ty : y.ty = s := Option.some.inj hy.1
      have fresh : y ∉ q.freeVars := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at absent
        cases absent
      apply retain hp
      intro ρ sorted
      have same := Model.denote_put_of_fresh KSort.var ρ (kinds hq) fresh
      funext z
      apply propext
      change (∃ w, M.carrier (y.ty.subst KSort.var) w ∧
          (M.denote KSort.var (ρ.put y w) (.var y) z ∧ M.denote KSort.var (ρ.put y w) q z)) ↔
        M.denote KSort.var ρ q z
      rw [ty]
      constructor
      · rintro ⟨w, _, _, hqz⟩
        rwa [same w] at hqz
      · intro hqz
        exact ⟨z, (b.sorted sorted hq).inside z hqz,
          (Model.elem_iff elem).mpr (by simp [Valuation.put]), by rwa [same z]⟩
    · exact .refl hp
  next t x u q y _ =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    next ok =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
      obtain ⟨⟨rfl, elem⟩, absent⟩ := ok
      have us : u = s := Option.some.inj hp.body.1
      subst u
      obtain ⟨hq, hy⟩ := hp.body.binary
      have ty : y.ty = s := Option.some.inj hy.1
      have fresh : y ∉ q.freeVars := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at absent
        cases absent
      apply retain hp
      intro ρ sorted
      have same := Model.denote_put_of_fresh KSort.var ρ (kinds hq) fresh
      funext z
      apply propext
      change (∃ w, M.carrier (y.ty.subst KSort.var) w ∧
          (M.denote KSort.var (ρ.put y w) q z ∧ M.denote KSort.var (ρ.put y w) (.var y) z)) ↔
        M.denote KSort.var ρ q z
      rw [ty]
      constructor
      · rintro ⟨w, _, hqz, _⟩
        rwa [same w] at hqz
      · intro hqz
        exact ⟨z, (b.sorted sorted hq).inside z hqz, by rwa [same z],
          (Model.elem_iff elem).mpr (by simp [Valuation.put])⟩
    · exact .refl hp
  · exact .refl hp

theorem constantWitness (b : Basis ctx M) (sep : Separates ctx M) (cap : Nat) :
    Preserves ctx.sig M (ctx.constantWitness cap) := by
  intro s a hp
  unfold Context.constantWitness
  split
  next t x p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    next ok =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at ok
      obtain ⟨elem, c, listed, _, top⟩ := ok
      unfold Context.constants at listed
      obtain ⟨_, facts⟩ := List.mem_filter.mp listed
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨result, nodes⟩, single⟩, closed⟩ := facts
      have check : Checked ctx.sig [] x.ty c := ⟨result, nodes⟩
      have reassigned := (typed (ctx := ctx) (x := x) check).substitute hp.body
      apply retain hp
      intro ρ sorted
      obtain ⟨u, unique⟩ := b.single ρ sorted c nodes single
      have inside := (b.sorted sorted check).inside u ((unique u).mpr rfl)
      have constant : ∀ ξ : Valuation M, M.denotes ξ c = (fun y => y = u) :=
        fun ξ => (Model.denote_closed KSort.var ξ ρ (kinds check) closed).trans
          (funext fun y => propext (unique y))
      have simple := simplify b sep _ _ reassigned
      funext z
      apply propext
      constructor
      · exact fun holds => (b.sorted sorted hp).inside z holds
      · intro hz
        have full : M.denotes ρ (ctx.simplify (p.subst KSort.var (Witness.assign x c))) z :=
          top_full (b.sorted sorted simple.checked) top hz
        rw [← simple.meaning ρ sorted,
          (Witness.assigned (ρ := ρ) elem constant).denotes (kinds hp.body)] at full
        exact ⟨u, inside, full⟩
    · exact .refl hp
  · exact .refl hp

theorem emptyAll (b : Basis ctx M) : Preserves ctx.sig M ctx.emptyAll := by
  intro s a hp
  unfold Context.emptyAll
  split
  next t x u =>
    have same : s = t := (Option.some.inj hp.1).symm
    subst s
    have eq : u = t := Option.some.inj hp.body.1
    subst u
    apply retain hp
    intro ρ _
    funext z
    apply propext
    change (M.carrier (t.subst KSort.var) z ∧
      ∀ w, M.carrier (x.ty.subst KSort.var) w → M.carrier (t.subst KSort.var) z) ↔ _
    exact ⟨And.left, fun h => ⟨h, fun _ _ => h⟩⟩
  next t x u =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    split
    next ok =>
      cases found : ctx.constants x.ty with
      | nil => simp [found] at ok
      | cons c rest =>
        have listed : c ∈ ctx.constants x.ty := by rw [found]; exact .head _
        unfold Context.constants at listed
        obtain ⟨_, facts⟩ := List.mem_filter.mp listed
        simp only [Bool.and_eq_true, beq_iff_eq] at facts
        obtain ⟨⟨⟨result, nodes⟩, single⟩, _⟩ := facts
        have check : Checked ctx.sig [] x.ty c := ⟨result, nodes⟩
        apply retain hp
        intro ρ sorted
        obtain ⟨v, unique⟩ := b.single ρ sorted c nodes single
        have inside := (b.sorted sorted check).inside v ((unique v).mpr rfl)
        funext z
        apply propext
        change (M.carrier (s.subst KSort.var) z ∧
          ∀ w, M.carrier (x.ty.subst KSort.var) w → False) ↔ False
        exact ⟨fun h => h.2 v inside, False.elim⟩
    · exact .refl hp
  · exact .refl hp

private theorem equates_value {t : Pat} (elem : x.isSet = false) {ρ : Valuation M} {z : M.Val} :
    ∀ c : Pat, Context.equates x t c = true → M.denotes ρ c z → M.denotes ρ t (ρ.elem x) := by
  intro c
  fun_induction Context.equates x t c with
  | case1 _ _ y u =>
    intro ok holds
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact (holds.2 (ρ.elem y)).mp ((Model.elem_iff elem).mpr rfl)
  | case2 _ _ u y _ =>
    intro ok holds
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    exact (holds.2 (ρ.elem y)).mpr ((Model.elem_iff elem).mpr rfl)
  | case3 _ a c iha ihc =>
    intro ok holds
    rcases Bool.or_eq_true_iff.mp ok with l | r
    · exact iha l holds.1
    · exact ihc r holds.2
  | case4 => exact fun ok => by cases ok

/-- A condition that places a variable in a term holds wherever the
    variable has a value of the term. -/
private theorem member_holds {a t : Pat} {ρ : Valuation M} {z : M.Val}
    (found : Context.memberOfVar? a = some (x, t)) (elem : x.isSet = false)
    (ha : Checked ctx.sig [] s a) (hz : M.carrier (s.subst KSort.var) z)
    (value : M.denotes ρ t (ρ.elem x)) : M.denotes ρ a z := by
  unfold Context.memberOfVar? at found
  split at found
  all_goals first | cases found | skip
  · have eq := Option.some.inj ha.1
    cases eq
    exact ⟨hz, ρ.elem x, (Model.elem_iff elem).mpr rfl, value⟩
  · have eq := Option.some.inj ha.1
    cases eq
    exact ⟨hz, ρ.elem x, value, (Model.elem_iff elem).mpr rfl⟩
  · have eq := Option.some.inj ha.1
    cases eq
    exact ⟨hz, ρ.elem x, (Model.elem_iff elem).mpr rfl, value⟩

theorem absorb (b : Basis ctx M) : Preserves ctx.sig M ctx.absorb := by
  intro s raw hp
  unfold Context.absorb
  split
  next u a c =>
    have eq : u = s := Option.some.inj hp.1
    subst u
    obtain ⟨ha, hc⟩ := hp.binary
    split
    next ok =>
      cases found : Context.memberOfVar? a with
      | none => simp [found] at ok
      | some pair =>
        obtain ⟨x, t⟩ := pair
        simp only [found, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at ok
        apply retain hp
        intro ρ sorted
        funext z
        apply propext
        change M.denotes ρ a z ∧ M.denotes ρ c z ↔ M.denotes ρ c z
        exact ⟨And.right, fun holds => ⟨member_holds found ok.1 ha
          ((b.sorted sorted hc).inside z holds) (equates_value ok.1 c ok.2 holds), holds⟩⟩
    next =>
      split
      next ok =>
        cases found : Context.memberOfVar? c with
        | none => simp [found] at ok
        | some pair =>
          obtain ⟨x, t⟩ := pair
          simp only [found, Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at ok
          apply retain hp
          intro ρ sorted
          funext z
          apply propext
          change M.denotes ρ a z ∧ M.denotes ρ c z ↔ M.denotes ρ a z
          exact ⟨And.left, fun holds => ⟨holds, member_holds found ok.1 hc
            ((b.sorted sorted ha).inside z holds) (equates_value ok.1 a ok.2 holds)⟩⟩
      · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
