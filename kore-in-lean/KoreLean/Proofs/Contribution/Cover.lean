import KoreLean.Proofs.Contribution.Setup
import KoreLean.Proofs.Match.Tree
import KoreLean.Proofs.Match.Solve

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src a : Pat} {r : Schemas.Instance}
  {env : Bindings} {z : w.M.Val}

theorem Base.guard_iff (d : Base ctx w η p src r)
    (g : Guarded ctx w η src r env a) (hz : w.M.denotes η src z) :
    w.M.denotes η (close r.sort a) z ↔ Sweep.AppliesAt w r.Fits r.sort r.source z := by
  rw [closed_iff d.sorted g.part d.elems, d.applies]
  constructor
  · rintro ⟨ρ, hρ, guard⟩
    obtain ⟨ν, hν, assigned⟩ := g.bindings.assign d.basis hρ
    exact ⟨ν, hν, (g.exactAt ρ ν hρ hν assigned z hz).mp guard⟩
  · rintro ⟨ν, hν, left, blocks⟩
    have forced := g.force ν hν z hz left
    exact ⟨ν, hν, (g.exactAt ν ν hν hν forced.assigned z hz).mpr ⟨left, blocks⟩⟩

theorem Setup.no_overlap (d : Setup ctx w η p src r)
    (g : Guarded ctx w η src r env a) (dead : isBot (ctx.both r.sort src a) = true) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨.bot r.sort, .bot r.sort⟩ := by
  apply d.empty
  intro z hz applies
  have guard := (d.guard_iff g hz).mpr applies
  obtain ⟨ν, hν, here⟩ := (closed_iff d.sorted g.part d.elems z).mp guard
  have source : w.M.denotes ν src z := by rw [d.fixed ν]; exact hz
  exact bot_empty dead z ((both_meaning d.basis d.sep hν d.source.checked g.part.checked z).mpr
    ⟨source, here⟩)

def output (ctx : Context) (src : Pat) (r : Schemas.Instance) (env : Bindings) (a : Pat) : Pat :=
  ctx.both r.sort (ctx.applyBindings env r.rhs) (ctx.defined r.sort r.sort (ctx.both r.sort src a))

theorem Setup.target (d : Setup ctx w η p src r) (g : Guarded ctx w η src r env a) :
    Part ctx.sig r.sort (vars r) (output ctx src r env a) ∧
      ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ∀ y,
        w.M.denotes ρ (output ctx src r env a) y ↔
          w.M.denotes ρ (ctx.applyBindings env r.rhs) y ∧
            ∃ x, w.M.denotes η src x ∧ w.M.denotes ρ a x := by
  have overlap := Part.both ctx d.ty (from_closed d.source (vars r)) g.part
  have test := Part.defined ctx d.ty d.ty overlap
  have rhs : Part ctx.sig r.sort (vars r) (ctx.applyBindings env r.rhs) :=
    widen (g.bindings.part d.norm d.right) (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  refine ⟨Part.both ctx d.ty rhs test, ?_⟩
  intro ρ hρ y
  have sat := defined_iff (ctx := ctx) (σ := KSort.var) (ρ := ρ)
    (a := ctx.both r.sort src a) (d.basis.inhabited ρ hρ _ overlap.checked.2) r.sort r.sort y
  have definedAt : w.M.denotes ρ (ctx.defined r.sort r.sort (ctx.both r.sort src a)) y ↔
      w.M.carrier (r.sort.subst KSort.var) y ∧ Inhabits (w.M.denotes ρ (ctx.both r.sort src a)) := sat
  rw [output, both_meaning d.basis d.sep hρ rhs.checked test.checked y, definedAt]
  have common := both_meaning d.basis d.sep hρ d.source.checked g.part.checked
  rw [d.fixed ρ] at common
  constructor
  · rintro ⟨hy, _, x, hx⟩
    exact ⟨hy, x, (common x).mp hx⟩
  · rintro ⟨hy, x, hx⟩
    exact ⟨hy, (d.basis.sorted hρ rhs.checked).inside y hy, x, (common x).mpr hx⟩

/-- For the forward inclusion one witness satisfies the domain, guard
    and RHS. In the converse direction an actual RHS result supplies
    its own pre-ensures witness, independently of which instance made
    the rule applicable. -/
theorem Setup.image (d : Setup ctx w η p src r) (g : Guarded ctx w η src r env a) :
    SameRegion (w.M.denotes η (close r.sort (output ctx src r env a)))
      (Sweep.ImageAt w r.Fits r.sort (w.M.denotes η p) r.source) := by
  obtain ⟨good, target⟩ := d.target g
  intro y
  rw [closed_iff d.sorted good d.elems]
  constructor
  · rintro ⟨ρ, hρ, hy⟩
    obtain ⟨rhs, x, hx, guarded⟩ := (target ρ hρ y).mp hy
    obtain ⟨ν, hν, assigned⟩ := g.bindings.assign d.basis hρ
    obtain ⟨left, blocks⟩ := (g.exactAt ρ ν hρ hν assigned x hx).mp guarded
    rw [g.bindings.meaning d.norm d.right hρ assigned] at rhs
    obtain ⟨μ, matched, obs⟩ := d.toMatch hν left
    unfold Allows at blocks
    rw [← obs.blocker] at blocks
    rw [← obs.rhs] at rhs
    exact ⟨x, _, μ, (d.rem x).mp hx, ⟨_, μ, r.fits_env, matched, blocks⟩, r.fits_env,
      matched, rhs⟩
  · rintro ⟨x, σ, ν, rem, _, fits, matched, rhs⟩
    have pre := beforeEnsures_includes r.source.post σ ν r.source.rhs y rhs
    obtain ⟨μ, hμ, left, obs⟩ := d.unpack fits matched
    replace rhs := obs.rhs y rhs
    replace pre := obs.blocker y pre
    have hx := (d.rem x).mpr rem
    have fit := g.force μ hμ x hx left
    have blocks : Allows w μ r.blocker := .inr ⟨y, pre⟩
    have guard := (g.exactAt μ μ hμ hμ fit.assigned x hx).mpr ⟨left, blocks⟩
    refine ⟨μ, hμ, (target μ hμ y).mpr ⟨?_, x, hx, guard⟩⟩
    rw [g.bindings.meaning d.norm d.right hμ fit.assigned]
    exact rhs

theorem Setup.piece (d : Setup ctx w η p src r) (g : Guarded ctx w η src r env a)
    (one : ∀ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var →
      AtMostOne (w.M.denotes μ (ctx.applyBindings env r.rhs))) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨close r.sort a, close r.sort (output ctx src r env a)⟩ := by
  refine ⟨?_, ?_, fun x rem => d.guard_iff g ((d.rem x).mpr rem), d.image g, ?_⟩
  · rw [d.sig]
    exact (close_domain d.ty g.part d.elems).checked
  · rw [d.sig]
    exact (close_domain d.ty (d.target g).1 d.elems).checked
  · intro x σ ν hx enabled fits matched
    obtain ⟨μ, hμ, left, obs⟩ := d.unpack fits matched
    have fit := g.force μ hμ x ((d.rem x).mpr ⟨hx, enabled.2⟩) left
    have single := one μ hμ
    rw [g.bindings.meaning d.norm d.right hμ fit.assigned] at single
    exact fun y z hy hz => single y z (obs.rhs y hy) (obs.rhs z hz)

theorem imageBound {M : Model} {μ : Valuation M} {s : KSort}
    (b : Basis ctx M) (sorted : μ.Sorted ctx.sig KSort.var)
    (hp : Checked ctx.sig [] s p) (hit : ctx.imageBound s p = true) :
    AtMostOne (M.denotes μ p) := by
  simp only [Context.imageBound, Bool.or_eq_true] at hit
  rcases hit with ((bound | single) | small) | written
  · exact (b.one μ sorted).one (residual := true) _ hp.2 bound
  · obtain ⟨z,hz⟩ := b.single μ sorted _ hp.2 single
    exact fun u v hu hv => ((hz u).mp hu).trans ((hz v).mp hv).symm
  · exact fun u v hu hv => Normalize.oneSort b sorted _ _ small u v
      (b.model.of_every _ _ hp.2 hp.1 μ sorted u hu)
      (b.model.of_every _ _ hp.2 hp.1 μ sorted v hv)
  obtain ⟨_,_,test⟩ := List.any_eq_true.mp written
  split at test
  next =>
    obtain ⟨pair,law⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨one,typed⟩ := Bool.and_eq_true_iff.mp pair
    have hq := Checked.of_patternOK (lawTyped typed).1 (lawTyped typed).2
    have unique := (b.one μ sorted).one (residual := true) _ hq.2 one
    obtain ⟨z,hz⟩ := b.model.nonempty s (b.sort _ _ hp)
    intro u v hu hv
    rcases Bool.or_eq_true_iff.mp law with left | right
    · have same := (b.stated _ _ left μ sorted z hz).2
      exact unique u v ((same u).mp hu) ((same v).mp hv)
    · have same := (b.stated _ _ right μ sorted z hz).2
      exact unique u v ((same u).mpr hu) ((same v).mpr hv)
  · contradiction

theorem Setup.single (d : Setup ctx w η p src r) (g : Guarded ctx w η src r env a)
    (one : (ctx.imageBound r.sort (ctx.applyBindings env r.rhs) ||
      ctx.imageBound r.sort (r.rhs.subst KSort.var (fun x => env.lookup x))) = true) :
    ∀ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var →
      AtMostOne (w.M.denotes μ (ctx.applyBindings env r.rhs)) := by
  intro μ hμ
  rcases Bool.or_eq_true_iff.mp one with normal | written
  · exact imageBound d.basis hμ (g.bindings.part d.norm d.right).checked normal
  · have raw := TypedTerms.substitute g.bindings.typed d.right
    have single := imageBound d.basis hμ raw written
    rw [(d.norm r.sort _ raw).meaning μ hμ] at single
    exact single

end KoreLean.Exec.Contribution

/-! A syntactic instance of the left side lies inside it. Where the right
    side is closed its image does not depend on which valuation matched. -/

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {M : Model} {η : Valuation M} {s t : KSort} {p q : Pat} {h : Head}

private theorem unchanged_inhabits {test : Bool} {env out : Bindings}
    (ok : ∀ x v, env.lookup x = some v → Inhabits (M.denotes η v))
    (hit : (if test then some env else none) = some out) :
    ∀ x v, out.lookup x = some v → Inhabits (M.denotes η v) := by
  split at hit
  · cases hit; exact ok
  · contradiction

mutual
  /-- Application is strict, so each term bound below applications of an
      inhabited term is inhabited. -/
  theorem matchEquation_inhabits (one : Pat → Bool) (env : Bindings) (p q : Pat)
      (out : Bindings) (ok : ∀ x v, env.lookup x = some v → Inhabits (M.denotes η v))
      (alive : Inhabits (M.denotes η q)) (hit : matchEquation one env p q = some out) :
      ∀ x v, out.lookup x = some v → Inhabits (M.denotes η v) := by
    cases p with
    | var x =>
      rw [matchEquation] at hit
      cases allowed : (!x.isSet && one q && q.closed) with
      | false =>
        rw [allowed] at hit
        change (none : Option Bindings) = _ at hit
        contradiction
      | true =>
        rw [allowed] at hit
        cases old : env.lookup x with
        | none =>
          rw [old] at hit
          have eq : (x, q) :: env = out := Option.some.inj hit
          subst out
          intro y v found
          by_cases same : y = x
          · subst y
            rw [List.lookup_cons_self] at found
            cases found
            exact alive
          · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr same] at found
            exact ok y v found
        | some v =>
          rw [old] at hit
          exact unchanged_inhabits (test := v == q) ok hit
    | app h ps =>
      cases q with
      | app g qs =>
        rw [matchEquation] at hit
        split at hit
        next =>
          obtain ⟨z, hz⟩ := alive
          rw [Model.denotes, Model.denote] at hz
          obtain ⟨xs, args, _⟩ := hz
          exact matchEquationArgs_inhabits one env ps qs out ok ⟨xs, args⟩ hit
        · contradiction
      | _ =>
        rw [matchEquation] at hit <;> try simp
        exact unchanged_inhabits ok hit
    | _ =>
      rw [matchEquation] at hit <;> try simp
      exact unchanged_inhabits ok hit

  theorem matchEquationArgs_inhabits (one : Pat → Bool) (env : Bindings) (ps qs : List Pat)
      (out : Bindings) (ok : ∀ x v, env.lookup x = some v → Inhabits (M.denotes η v))
      (alive : ∃ xs, M.denoteArgs KSort.var η qs xs)
      (hit : matchEquationArgs one env ps qs = some out) :
      ∀ x v, out.lookup x = some v → Inhabits (M.denotes η v) := by
    cases ps with
    | nil =>
      cases qs with
      | nil =>
        have eq : env = out := Option.some.inj hit
        subst out
        exact ok
      | cons _ _ => contradiction
    | cons p ps =>
      cases qs with
      | nil => contradiction
      | cons q qs =>
        rw [matchEquationArgs] at hit
        change (matchEquation one env p q).bind
          (fun mid => matchEquationArgs one mid ps qs) = _ at hit
        obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨xs, args⟩ := alive
        rw [Model.denoteArgs] at args
        obtain ⟨a, tail, _, ha, ht⟩ := args
        have head := matchEquation_inhabits one env p q mid ok ⟨a, ha⟩ first
        exact matchEquationArgs_inhabits one mid ps qs out head ⟨tail, ht⟩ rest
end

variable {w : Frame} {ν : Valuation w.M} {src lhs shape cond view : Pat} {r : Schemas.Instance}
  {θ : Bindings} {c : Contribution}

/-- The bound terms are singletons at the source valuation, so one rule
    valuation reads the whole source as the left side. -/
theorem Setup.covers (d : Setup ctx w ν p src r)
    (parts : Match.Split ctx.sig w.M r.sort lhs shape cond)
    (hv : Checked ctx.sig [] r.sort view)
    (hit : matchEquation ctx.atMostOne [] shape view = some θ)
    (full : isTop (ctx.applyBindings θ cond) = true) :
    ∀ z, w.M.denotes ν view z →
      ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
  intro z hz
  obtain ⟨checked, _, rebuilt⟩ :=
    matchEquation_spec ctx.atMostOne [] shape view θ (Bindings.Checked.nil _) hit
  have typed := matchEquation_typed ctx.atMostOne [] shape view θ (Bindings.Typed.nil _)
    parts.shapeOK hv hit
  have alive := matchEquation_inhabits (η := ν) ctx.atMostOne [] shape view θ
    (fun _ _ h => nomatch h) ⟨z, hz⟩ hit
  obtain ⟨μ, hμ, assigned⟩ := Valuation.withTerms_of_singletons (θ := fun x => θ.lookup x)
    d.sorted (by
      intro x q found
      obtain ⟨elem, one, closed⟩ := checked x q found
      have hq := typed x q found
      obtain ⟨v, value⟩ := alive x q found
      have inside := (d.basis.sorted d.sorted hq).inside v value
      rw [KSort.subst_id] at inside
      refine ⟨elem, closed, P1.binderKinds_of_nodes hq.2, v, inside, ?_⟩
      funext y
      exact propext ⟨fun hy => d.basis.atMostOne d.sorted hq one y v hy value,
        fun eq => eq ▸ value⟩)
  refine ⟨μ, hμ, (parts.meaning μ hμ z).mpr ⟨?_, ?_⟩⟩
  · rw [← assigned.denotes (P1.binderKinds_of_nodes parts.shapeOK.2), rebuilt θ (.refl _)]
    exact hz
  · have rep := d.norm r.sort _ (TypedTerms.substitute typed parts.condition.checked)
    rw [← assigned.denotes (P1.binderKinds_of_nodes parts.condition.checked.2),
      rep.meaning ν d.sorted]
    exact top_full (d.basis.sorted d.sorted rep.checked) full
      ((d.basis.sorted d.sorted hv).inside z hz)

private theorem Setup.directInstance (d : Setup ctx w ν p src r)
    (hl : Checked ctx.sig [] r.sort lhs) (hv : Checked ctx.sig [] r.sort view)
    (hit : (ctx.directInstance? r.sort lhs view).isSome = true) :
    ∀ z, w.M.denotes ν view z →
      ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
  have plain : Match.Split ctx.sig w.M r.sort lhs lhs (.top r.sort) :=
    ⟨hl, Part.top d.ty, fun _ hμ z =>
      ⟨fun h => ⟨h, (d.basis.sorted hμ hl).inside z h⟩, And.left⟩⟩
  have finish : ∀ {shape cond : Pat}, Match.Split ctx.sig w.M r.sort lhs shape cond →
      (match matchEquation ctx.atMostOne [] shape view with
        | some θ => if isTop (ctx.applyBindings θ cond) then some θ else none
        | none => none).isSome = true →
      ∀ z, w.M.denotes ν view z →
        ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
    intro shape cond parts found
    cases matched : matchEquation ctx.atMostOne [] shape view with
    | none => simp [matched] at found
    | some θ =>
      simp only [matched] at found
      split at found
      next full => exact d.covers parts hv matched full
      next => contradiction
  cases lhs with
  | bin op t a b =>
    cases op with
    | conj =>
      have eq : t = r.sort := Option.some.inj hl.1
      subst t
      exact finish ⟨hl.binary.1, Part.right a hl.binary.2, fun _ _ _ => Iff.rfl⟩ hit
    | _ => exact finish plain hit
  | _ => exact finish plain hit

theorem Setup.instance (d : Setup ctx w ν p src r)
    (hl : Checked ctx.sig [] r.sort lhs) (hv : Checked ctx.sig [] r.sort view)
    (hit : (ctx.instance? r.sort lhs view).isSome = true) :
    ∀ z, w.M.denotes ν view z →
      ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
  unfold Context.instance? at hit
  split at hit
  next θ direct => exact d.directInstance hl hv (by simp [direct])
  next =>
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨_,rest⟩ := Builtin.CheckedCall.guard_some found
    obtain ⟨θ,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨ok,_⟩ := Builtin.CheckedCall.guard_some rest
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨flat,values⟩,typed⟩,eq⟩ := ok
    obtain ⟨μ,sorted,vals⟩ := realizeBindings d.basis d.sorted θ _ values
    have ty := lawTyped typed
    have same := (d.norm r.sort _ (Checked.of_patternOK ty.1 ty.2)).meaning ν d.sorted
    rw [eq,Model.denotes,denote_plug _ _ flat vals] at same
    exact fun z hz => ⟨μ,sorted,by rw [Model.denotes,same]; exact hz⟩

end KoreLean.Exec.Contribution

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {M : Model} {η : Valuation M} {s : KSort}

theorem both_checked (ctx : Context) (ty : ctx.sig.sortOK [] s = true) {a b : Pat}
    (ha : Checked ctx.sig [] s a) (hb : Checked ctx.sig [] s b) :
    Checked ctx.sig [] s (ctx.both s a b) :=
  (Part.both ctx ty (widen (Part.self ha) (fun _ h => List.mem_append_left _ h))
    (widen (Part.self hb) (fun _ h => List.mem_append_right a.freeVars h))).checked

theorem defined_checked (ctx : Context) (ty : ctx.sig.sortOK [] s = true) {a : Pat}
    (ha : Checked ctx.sig [] s a) : Checked ctx.sig [] s (ctx.defined s s a) :=
  (Part.defined ctx ty ty (.self ha)).checked

theorem cutParts_checked (c : Pat) (dom : Checked ctx.sig [] s c) :
    ∀ k ∈ cutParts c, Checked ctx.sig [] s k := by
  have plain : cutParts c = [c] → ∀ k ∈ cutParts c, Checked ctx.sig [] s k := by
    intro eq k hk
    rw [eq, List.mem_singleton] at hk
    exact hk ▸ dom
  cases c with
  | bin op t a b =>
    cases op with
    | disj =>
      have eq : t = s := Option.some.inj dom.1
      subst t
      intro k hk
      rw [cutParts, List.mem_append] at hk
      rcases hk with h | h
      · exact cutParts_checked a dom.binary.1 k h
      · exact cutParts_checked b dom.binary.2 k h
    | _ => exact plain rfl
  | _ => exact plain rfl

theorem cutParts_iff (c : Pat) (z : M.Val) :
    M.denotes η c z ↔ ∃ k ∈ cutParts c, M.denotes η k z := by
  have plain : cutParts c = [c] → (M.denotes η c z ↔ ∃ k ∈ cutParts c, M.denotes η k z) := by
    intro eq
    rw [eq]
    simp
  cases c with
  | bin op t a b =>
    cases op with
    | disj =>
      have left := cutParts_iff a z
      have right := cutParts_iff b z
      change M.denotes η a z ∨ M.denotes η b z ↔ _
      rw [left, right, cutParts]
      simp only [List.mem_append]
      constructor
      · rintro (⟨k, hk, h⟩ | ⟨k, hk, h⟩)
        · exact ⟨k, .inl hk, h⟩
        · exact ⟨k, .inr hk, h⟩
      · rintro ⟨k, hk | hk, h⟩
        · exact .inl ⟨k, hk, h⟩
        · exact .inr ⟨k, hk, h⟩
    | _ => exact plain rfl
  | _ => exact plain rfl

theorem peel_spec (sorts : SoundSort ctx.sig [] s M KSort.var η) (src : Pat)
    (dom : Checked ctx.sig [] s src) :
    Checked ctx.sig [] s (peel src).1 ∧ (∀ c ∈ (peel src).2, Checked ctx.sig [] s c) ∧
      ∀ z, M.denotes η src z ↔
        M.denotes η (peel src).1 z ∧ ∀ c ∈ (peel src).2, ¬ M.denotes η c z := by
  have plain : peel src = (src, []) →
      Checked ctx.sig [] s (peel src).1 ∧ (∀ c ∈ (peel src).2, Checked ctx.sig [] s c) ∧
        ∀ z, M.denotes η src z ↔
          M.denotes η (peel src).1 z ∧ ∀ c ∈ (peel src).2, ¬ M.denotes η c z := by
    intro eq
    rw [eq]
    exact ⟨dom, fun _ h => False.elim (List.not_mem_nil h),
      fun z => ⟨fun h => ⟨h, fun _ hc => False.elim (List.not_mem_nil hc)⟩, And.left⟩⟩
  cases src with
  | bin op t p q =>
    cases op with
    | conj =>
      cases q with
      | un o u c =>
        cases o with
        | neg =>
          have eq : t = s := Option.some.inj dom.1
          subst t
          obtain ⟨hp, hq⟩ := dom.binary
          have same : u = s := Option.some.inj hq.1
          subst u
          have hc := hq.unary
          obtain ⟨state, cuts, meaning⟩ := peel_spec sorts p hp
          have parts := cutParts_checked c hc
          have shape : peel (.bin .conj s p (.un .neg s c)) =
              ((peel p).1, (peel p).2 ++ cutParts c) := rfl
          rw [shape]
          refine ⟨state, ?_, ?_⟩
          · intro k hk
            exact (List.mem_append.mp hk).elim (cuts k) (parts k)
          · intro z
            change M.denotes η p z ∧ (M.carrier (s.subst KSort.var) z ∧ ¬ M.denotes η c z) ↔ _
            rw [meaning z, cutParts_iff (η := η) c z]
            constructor
            · rintro ⟨⟨hs, old⟩, _, fresh⟩
              refine ⟨hs, fun k hk => ?_⟩
              rcases List.mem_append.mp hk with h | h
              · exact old k h
              · exact fun hz => fresh ⟨k, h, hz⟩
            · rintro ⟨hs, all⟩
              have inside : M.denotes η p z :=
                (meaning z).mpr ⟨hs, fun k hk => all k (List.mem_append.mpr (.inl hk))⟩
              exact ⟨⟨hs, fun k hk => all k (List.mem_append.mpr (.inl hk))⟩,
                sorts p hp z inside,
                fun ⟨k, hk, hz⟩ => all k (List.mem_append.mpr (.inr hk)) hz⟩
        | next => exact plain rfl
      | _ => exact plain rfl
    | _ => exact plain rfl
  | _ => exact plain rfl

theorem carried_spec (b : Basis ctx M) (sep : Separates ctx M)
    (ty : ctx.sig.sortOK [] s = true) {state : Pat}
    (hs : Checked ctx.sig [] s state) :
    ∀ (cuts : List Pat) (base : Pat), (∀ c ∈ cuts, Checked ctx.sig [] s c) →
      Checked ctx.sig [] s base →
      Checked ctx.sig [] s (ctx.carried s state cuts base) ∧
        ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → ∀ y,
          M.denotes ρ (ctx.carried s state cuts base) y ↔
            M.denotes ρ base y ∧ ∀ c ∈ cuts, ¬ ∃ x, M.denotes ρ state x ∧ M.denotes ρ c x
  | [], base, _, hb =>
    ⟨hb, fun _ _ _ => ⟨fun h => ⟨h, fun _ hc => False.elim (List.not_mem_nil hc)⟩, And.left⟩⟩
  | c :: cuts, base, hc, hb => by
    have hcut := hc c (.head _)
    have overlap := both_checked ctx ty hs hcut
    have test := defined_checked ctx ty overlap
    have step := Sweep.Typed.both ty hb (Sweep.Typed.negated ty test)
    obtain ⟨part, meaning⟩ := carried_spec b sep ty hs cuts _ (fun k hk => hc k (.tail _ hk)) step
    refine ⟨part, ?_⟩
    intro ρ hρ y
    have unfolded : ctx.carried s state (c :: cuts) base =
        ctx.carried s state cuts
          (conjoin s base (neg s (ctx.defined s s (ctx.both s state c)))) := rfl
    have sortedTest := b.sorted hρ test
    have child := b.child hρ test
    have denied := neg_iff sortedTest child y
    have alive := defined_iff (ctx := ctx) (σ := KSort.var) (ρ := ρ)
      (a := ctx.both s state c) (b.inhabited ρ hρ _ overlap.2) s s y
    have common := both_meaning b sep hρ hs hcut
    rw [unfolded, meaning ρ hρ y]
    unfold Model.denotes at *
    rw [conjoin_iff (b.sorted hρ hb) (sorted_neg sortedTest child) y, denied, alive]
    constructor
    · rintro ⟨⟨hy, _, fresh⟩, old⟩
      refine ⟨hy, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | h
      · rintro ⟨x, hx⟩
        exact fresh ⟨(b.sorted hρ hb).inside y hy, x, (common x).mpr hx⟩
      · exact old k h
    · rintro ⟨hy, all⟩
      have inside := (b.sorted hρ hb).inside y hy
      refine ⟨⟨hy, inside, ?_⟩, fun k hk => all k (.tail _ hk)⟩
      rintro ⟨_, x, hx⟩
      exact all c (.head _) ⟨x, (common x).mp hx⟩

theorem reach_spec (b : Basis ctx M) (sep : Separates ctx M)
    (ty : ctx.sig.sortOK [] s = true) {q result a : Pat}
    (hq : Checked ctx.sig [] s q) (hr : Checked ctx.sig [] s result)
    (ha : Checked ctx.sig [] s a) :
    Checked ctx.sig [] s (ctx.both s result (ctx.defined s s (ctx.both s q a))) ∧
      ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → ∀ y,
        M.denotes ρ (ctx.both s result (ctx.defined s s (ctx.both s q a))) y ↔
          M.denotes ρ result y ∧ ∃ x, M.denotes ρ q x ∧ M.denotes ρ a x := by
  have overlap := both_checked ctx ty hq ha
  have test := defined_checked ctx ty overlap
  refine ⟨both_checked ctx ty hr test, ?_⟩
  intro ρ hρ y
  have alive : M.denotes ρ (ctx.defined s s (ctx.both s q a)) y ↔
      M.carrier (s.subst KSort.var) y ∧ Inhabits (M.denotes ρ (ctx.both s q a)) :=
    defined_iff (ctx := ctx) (σ := KSort.var) (ρ := ρ)
      (a := ctx.both s q a) (b.inhabited ρ hρ _ overlap.2) s s y
  have common := both_meaning b sep hρ hq ha
  rw [both_meaning b sep hρ hr test y, alive]
  constructor
  · rintro ⟨hy, _, x, hx⟩
    exact ⟨hy, x, (common x).mp hx⟩
  · rintro ⟨hy, x, hx⟩
    exact ⟨hy, (b.sorted hρ hr).inside y hy, x, (common x).mpr hx⟩

end KoreLean.Exec.Contribution
