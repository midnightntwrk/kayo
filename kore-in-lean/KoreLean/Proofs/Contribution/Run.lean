import KoreLean.Proofs.Contribution.Setup
import KoreLean.Proofs.Contribution.Cover
import KoreLean.Proofs.WrittenGuard
import KoreLean.Proofs.Contribution.Settle

namespace KoreLean.Exec.Contribution
open Guards Normalize

section View

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src : Pat} {r : Schemas.Instance}

theorem Base.viewOf (d : Base ctx w η p src r) (lhs : Pat) {q : Pat}
    (hq : Checked ctx.sig [] r.sort q) :
    Replaces ctx.sig w.M r.sort q (ctx.matchView lhs q) := by
  unfold Context.matchView
  split
  · split
    · exact .refl hq
    · exact (through d.basis _).bottomUp _ _ hq
  split
  · exact ((through d.basis _).thenDo (collapse d.basis)).bottomUp _ _ hq
  · exact .refl hq

theorem Setup.view (d : Setup ctx w η p src r) (lhs : Pat) :
    Replaces ctx.sig w.M r.sort src (ctx.matchView lhs src) :=
  d.viewOf lhs d.source.checked

theorem Base.sorts (d : Base ctx w η p src r) :
    SoundSort ctx.sig [] r.sort w.M KSort.var η :=
  fun _ hq => (d.basis.sorted d.sorted hq).inside

theorem Base.cuts (d : Base ctx w η p src r) (one : ctx.atMostOne (peel src).1 = true) :
    ∀ x, w.M.denotes η (peel src).1 x →
      ((∀ c ∈ (peel src).2, ¬ ∃ z, w.M.denotes η (peel src).1 z ∧ w.M.denotes η c z) ↔
        w.M.denotes η src x) := by
  obtain ⟨state, _, meaning⟩ := peel_spec d.sorts src d.scope
  have single := d.basis.atMostOne d.sorted state one
  intro x hx
  rw [meaning x]
  constructor
  · exact fun all => ⟨hx, fun c hc hz => all c hc ⟨x, hx, hz⟩⟩
  · rintro ⟨_, all⟩ c hc ⟨z, hz, hcz⟩
    exact all c hc (single z x hz hx ▸ hcz)

theorem Base.consumed (d : Base ctx w η p src r) {result : Pat}
    (hr : Checked ctx.sig [] r.sort result) :
    Checked ctx.sig [] r.sort (ctx.consumed r.sort src result) ∧
      ∀ y, w.M.denotes η (ctx.consumed r.sort src result) y ↔
        w.M.denotes η result y ∧ Inhabits (w.M.denotes η src) := by
  obtain ⟨state, cuts, meaning⟩ := peel_spec d.sorts src d.scope
  have inside := (d.basis.sorted d.sorted hr).inside
  unfold Context.consumed
  dsimp only
  split
  next =>
    obtain ⟨reachOK, alive⟩ := reachable_spec d.basis d.sorted d.ty d.scope
    have target := Part.both ctx d.ty
      (widen (Part.self hr) (fun _ h => List.mem_append_left _ h))
      (widen (Part.self reachOK) (fun _ h => List.mem_append_right result.freeVars h))
    refine ⟨target.checked, fun y => ?_⟩
    rw [both_meaning d.basis d.sep d.sorted hr reachOK y, alive y]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside y h.1, h.2⟩⟩
  next =>
    split
    next one =>
      obtain ⟨reachOK, alive⟩ := reachable_spec d.basis d.sorted d.ty state
      have base := Part.both ctx d.ty
        (widen (Part.self hr) (fun _ h => List.mem_append_left _ h))
        (widen (Part.self reachOK) (fun _ h => List.mem_append_right result.freeVars h))
      obtain ⟨part, carried⟩ := carried_spec d.basis d.sep d.ty state _ _ cuts base.checked
      refine ⟨part, fun y => ?_⟩
      rw [carried η d.sorted y, both_meaning d.basis d.sep d.sorted hr reachOK y, alive y]
      constructor
      · rintro ⟨⟨hy, _, x, hx⟩, free⟩
        exact ⟨hy, x, (d.cuts one x hx).mp free⟩
      · rintro ⟨hy, x, hx⟩
        have hs := ((meaning x).mp hx).1
        exact ⟨⟨hy, inside y hy, x, hs⟩, (d.cuts one x hs).mpr hx⟩
    next =>
      have test := Part.defined ctx d.ty d.ty (Part.self d.scope)
      have target := Part.both ctx d.ty
        (widen (Part.self hr) (fun _ h => List.mem_append_left _ h))
        (widen test (fun _ h => List.mem_append_right result.freeVars h))
      refine ⟨target.checked, fun y => ?_⟩
      have alive : w.M.denotes η (ctx.defined r.sort r.sort src) y ↔
          w.M.carrier (r.sort.subst KSort.var) y ∧ Inhabits (w.M.denotes η src) :=
        defined_iff (ctx := ctx) (σ := KSort.var) (ρ := η) (a := src)
          (d.basis.inhabited η d.sorted _ d.scope.2) r.sort r.sort y
      rw [both_meaning d.basis d.sep d.sorted hr test.checked y, alive]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, inside y h.1, h.2⟩⟩

end View

section Settle

open Match

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src : Pat} {r : Schemas.Instance}

/-- The successor test of `emit`, for any result and applicability part. -/
theorem Setup.reach (d : Setup ctx w η p src r) {result a : Pat}
    (hr : Part ctx.sig r.sort (vars r) result) (ha : Part ctx.sig r.sort (vars r) a) :
    Part ctx.sig r.sort (vars r)
        (ctx.both r.sort result (ctx.defined r.sort r.sort (ctx.both r.sort src a))) ∧
      ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ∀ y,
        w.M.denotes ρ (ctx.both r.sort result
          (ctx.defined r.sort r.sort (ctx.both r.sort src a))) y ↔
          w.M.denotes ρ result y ∧ ∃ x, w.M.denotes η src x ∧ w.M.denotes ρ a x := by
  have overlap := Part.both ctx d.ty (from_closed d.source (vars r)) ha
  have test := Part.defined ctx d.ty d.ty overlap
  refine ⟨Part.both ctx d.ty hr test, ?_⟩
  intro ρ hρ y
  have sat := defined_iff (ctx := ctx) (σ := KSort.var) (ρ := ρ)
    (a := ctx.both r.sort src a) (d.basis.inhabited ρ hρ _ overlap.checked.2) r.sort r.sort y
  have definedAt : w.M.denotes ρ (ctx.defined r.sort r.sort (ctx.both r.sort src a)) y ↔
      w.M.carrier (r.sort.subst KSort.var) y ∧ Inhabits (w.M.denotes ρ (ctx.both r.sort src a)) := sat
  rw [both_meaning d.basis d.sep hρ hr.checked test.checked y, definedAt]
  have common := both_meaning d.basis d.sep hρ d.source.checked ha.checked
  rw [d.fixed ρ] at common
  constructor
  · rintro ⟨hy, _, x, hx⟩
    exact ⟨hy, x, (common x).mp hx⟩
  · rintro ⟨hy, x, hx⟩
    exact ⟨hy, (d.basis.sorted hρ hr.checked).inside y hy, x, (common x).mpr hx⟩

/-- One solved form, as a condition on the rule valuation. -/
theorem Setup.solvedCase (d : Setup ctx w η p src r) {c : Bindings × Pat} {guardPat result : Pat}
    (entries : Entries ctx c.1) (hb : Part ctx.sig r.sort (vars r) c.2)
    (hg : Part ctx.sig r.sort (vars r) guardPat) (hr : Part ctx.sig r.sort (vars r) result) :
    Sweep.Domain ctx.sig r.sort (ctx.solvedCase r.sort src guardPat result c).blocks ∧
      Sweep.Domain ctx.sig r.sort (ctx.solvedCase r.sort src guardPat result c).target ∧
      (∀ z, w.M.denotes η src z →
        (w.M.denotes η (ctx.solvedCase r.sort src guardPat result c).blocks z ↔
          ∃ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var ∧ Fits ρ c.1 ∧
            w.M.denotes ρ c.2 z ∧ w.M.denotes ρ guardPat z)) ∧
      ∀ y, w.M.denotes η (ctx.solvedCase r.sort src guardPat result c).target y ↔
        ∃ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var ∧ Fits ρ c.1 ∧
          w.M.denotes ρ result y ∧
          ∃ x, w.M.denotes η src x ∧ w.M.denotes ρ c.2 x ∧ w.M.denotes ρ guardPat x := by
  have sub := entries.substitution
  have pb : Part ctx.sig r.sort (vars r) (ctx.applyBindings c.1 c.2) :=
    widen (sub.part d.norm hb.checked) hb.support
  have pg : Part ctx.sig r.sort (vars r) (ctx.applyBindings c.1 guardPat) :=
    widen (sub.part d.norm hg.checked) hg.support
  have pr : Part ctx.sig r.sort (vars r) (ctx.applyBindings c.1 result) :=
    widen (sub.part d.norm hr.checked) hr.support
  have pa := Part.both ctx d.ty pb pg
  have applied : ∀ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var → ∀ z,
      w.M.denotes ν (ctx.both r.sort (ctx.applyBindings c.1 c.2)
        (ctx.applyBindings c.1 guardPat)) z ↔
        w.M.denotes ν (ctx.applyBindings c.1 c.2) z ∧
          w.M.denotes ν (ctx.applyBindings c.1 guardPat) z :=
    fun ν hν z => both_meaning d.basis d.sep hν pb.checked pg.checked z
  have down : ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → Fits ρ c.1 → ∀ z,
      w.M.denotes ρ c.2 z → w.M.denotes ρ guardPat z →
      w.M.denotes ρ (ctx.both r.sort (ctx.applyBindings c.1 c.2)
        (ctx.applyBindings c.1 guardPat)) z := by
    intro ρ hρ fit z hbz hgz
    refine (applied ρ hρ z).mpr ⟨?_, ?_⟩
    · rw [sub.meaning d.norm hb.checked hρ fit.assigned]
      exact hbz
    · rw [sub.meaning d.norm hg.checked hρ fit.assigned]
      exact hgz
  have up : ∀ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var →
      ∃ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var ∧ Fits ρ c.1 ∧
        (∀ q, Checked ctx.sig [] r.sort q →
          w.M.denotes ν (ctx.applyBindings c.1 q) = w.M.denotes ρ q) := by
    intro ν hν
    obtain ⟨ρ, hρ, assigned⟩ := sub.assign d.basis hν
    exact ⟨ρ, hρ, Fits.of_terms assigned, fun q hq => sub.meaning d.norm hq hν assigned⟩
  unfold Context.solvedCase
  dsimp only
  split
  next dead =>
    have never : ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → Fits ρ c.1 → ∀ z,
        w.M.denotes η src z → w.M.denotes ρ c.2 z → w.M.denotes ρ guardPat z → False := by
      intro ρ hρ fit z hz hbz hgz
      have here : w.M.denotes ρ src z := by rw [d.fixed ρ]; exact hz
      exact bot_empty dead z ((both_meaning d.basis d.sep hρ d.source.checked pa.checked z).mpr
        ⟨here, down ρ hρ fit z hbz hgz⟩)
    refine ⟨Sweep.Domain.bot d.ty, Sweep.Domain.bot d.ty, ?_, ?_⟩
    · intro z hz
      exact ⟨False.elim, fun ⟨ρ, hρ, fit, hbz, hgz⟩ => never ρ hρ fit z hz hbz hgz⟩
    · intro y
      exact ⟨False.elim, fun ⟨ρ, hρ, fit, _, x, hx, hbx, hgx⟩ => never ρ hρ fit x hx hbx hgx⟩
  next =>
    obtain ⟨good, target⟩ := d.reach pr pa
    refine ⟨close_domain d.ty pa d.elems, close_domain d.ty good d.elems, ?_, ?_⟩
    · intro z _
      rw [closed_iff d.sorted pa d.elems]
      constructor
      · rintro ⟨ν, hν, holds⟩
        obtain ⟨ρ, hρ, fit, same⟩ := up ν hν
        obtain ⟨hbz, hgz⟩ := (applied ν hν z).mp holds
        rw [same _ hb.checked] at hbz
        rw [same _ hg.checked] at hgz
        exact ⟨ρ, hρ, fit, hbz, hgz⟩
      · rintro ⟨ρ, hρ, fit, hbz, hgz⟩
        exact ⟨ρ, hρ, down ρ hρ fit z hbz hgz⟩
    · intro y
      rw [closed_iff d.sorted good d.elems]
      constructor
      · rintro ⟨ν, hν, holds⟩
        obtain ⟨ρ, hρ, fit, same⟩ := up ν hν
        obtain ⟨hy, x, hx, both⟩ := (target ν hν y).mp holds
        obtain ⟨hbx, hgx⟩ := (applied ν hν x).mp both
        rw [same _ hr.checked] at hy
        rw [same _ hb.checked] at hbx
        rw [same _ hg.checked] at hgx
        exact ⟨ρ, hρ, fit, hy, x, hx, hbx, hgx⟩
      · rintro ⟨ρ, hρ, fit, hy, x, hx, hbx, hgx⟩
        refine ⟨ρ, hρ, (target ρ hρ y).mpr ⟨?_, x, hx, down ρ hρ fit x hbx hgx⟩⟩
        rw [sub.meaning d.norm hr.checked hρ fit.assigned]
        exact hy

theorem unaryDomain {M : Model} {ν : Valuation M} {lhs view : Pat} {z : M.Val}
    (b : Basis ctx M) (sorted : ν.Sorted ctx.sig KSort.var)
    (hit : ctx.unaryDomain lhs view = true) (hz : M.denotes ν view z) :
    ∃ μ : Valuation M, μ.Sorted ctx.sig KSort.var ∧ M.denotes μ lhs z := by
  unfold Context.unaryDomain at hit
  split at hit
  next h x g q =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hit
    obtain ⟨⟨⟨rfl, elem⟩, ty⟩, nodes⟩ := hit
    obtain ⟨v, hv, vz⟩ := Model.app_unary.mp hz
    refine ⟨ν.put x v, sorted.put ((b.sorted sorted ⟨ty, nodes⟩).inside v hv), ?_⟩
    exact Model.app_unary.mpr ⟨v, by simp [Model.denote, elem, Valuation.put], vz⟩
  · contradiction

/-- The source is inside the domain at one valuation, and the closed
    result does not depend on it. -/
theorem Setup.within (d : Setup ctx w η p src r) {domain guardPat : Pat}
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (hit : ctx.inside r.sort src domain guardPat = true) :
    ∀ z, w.M.denotes η src z → ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧
      w.M.denotes μ (ctx.both r.sort domain guardPat) z := by
  simp only [Context.inside, Bool.and_eq_true] at hit
  obtain ⟨full, found⟩ := hit
  obtain ⟨state, _, meaning⟩ := peel_spec d.sorts src d.scope
  have seen := d.viewOf domain state
  intro z hz
  have inside := (d.basis.sorted d.sorted d.scope).inside z hz
  have at_ := ((meaning z).mp hz).1
  rw [seen.meaning η d.sorted] at at_
  have matched : ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧
      w.M.denotes μ domain z := by
    rcases Bool.or_eq_true_iff.mp found with single | unary
    · exact d.instance hd.checked seen.checked single z at_
    · exact unaryDomain d.basis d.sorted unary at_
  obtain ⟨μ, hμ, holds⟩ := matched
  exact ⟨μ, hμ, (both_meaning d.basis d.sep hμ hd.checked hg.checked z).mpr
    ⟨holds, top_full (d.basis.sorted hμ hg.checked) full inside⟩⟩

theorem Setup.swallowed (d : Setup ctx w η p src r) {domain guardPat result : Pat}
    {c : Contribution}
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (piece : Sweep.Share w r.sort η p r.source r.Fits
      ⟨close r.sort (ctx.both r.sort domain guardPat),
        close r.sort (ctx.both r.sort result (ctx.defined r.sort r.sort
          (ctx.both r.sort src (ctx.both r.sort domain guardPat))))⟩)
    (other : Sweep.Share w r.sort η p r.source r.Fits c)
    (hit : ctx.inside r.sort src domain guardPat = true) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨src, c.target⟩ := by
  have every := d.within hd hg hit
  have pa := Part.both ctx d.ty hd hg
  refine ⟨?_, other.target, ?_, other.image, other.unique⟩
  · rw [d.sig]
    exact d.scope
  · intro z rem
    have hz := (d.rem z).mpr rem
    refine ⟨fun _ => (piece.guard z rem).mp ?_, fun _ => hz⟩
    change w.M.denotes η (close r.sort (ctx.both r.sort domain guardPat)) z
    exact (closed_iff d.sorted pa d.elems z).mpr (every z hz)

theorem Setup.covered (d : Setup ctx w η p src r) {domain guardPat result : Pat}
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (hr : Part ctx.sig r.sort (vars r) result)
    (piece : Sweep.Share w r.sort η p r.source r.Fits
      ⟨close r.sort (ctx.both r.sort domain guardPat),
        close r.sort (ctx.both r.sort result (ctx.defined r.sort r.sort
          (ctx.both r.sort src (ctx.both r.sort domain guardPat))))⟩)
    (hit : ctx.covers r.sort src domain guardPat result = true) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨src, ctx.consumed r.sort src result⟩ := by
  simp only [Context.covers, Bool.and_eq_true] at hit
  obtain ⟨closed, found⟩ := hit
  have every := d.within hd hg found
  have pa := Part.both ctx d.ty hd hg
  obtain ⟨good, reach⟩ := d.reach hr pa
  have fixed : ∀ μ : Valuation w.M, w.M.denotes μ result = w.M.denotes η result := fun μ =>
    Model.denote_closed KSort.var μ η (P1.binderKinds_of_nodes hr.checked.2) closed
  obtain ⟨target, alive⟩ := d.consumed hr.checked
  have whole := d.swallowed hd hg piece piece found
  refine ⟨whole.blocks, ?_, whole.guard, ?_, piece.unique⟩
  · rw [d.sig]
    exact target
  · intro y
    refine Iff.trans ?_ (piece.image y)
    change w.M.denotes η (ctx.consumed r.sort src result) y ↔
      w.M.denotes η (close r.sort (ctx.both r.sort result (ctx.defined r.sort r.sort
        (ctx.both r.sort src (ctx.both r.sort domain guardPat))))) y
    rw [closed_iff d.sorted good d.elems, alive y]
    constructor
    · rintro ⟨hy, x, hx⟩
      obtain ⟨μ, hμ, holds⟩ := every x hx
      exact ⟨μ, hμ, (reach μ hμ y).mpr ⟨by rw [fixed μ]; exact hy, x, hx, holds⟩⟩
    · rintro ⟨μ, hμ, holds⟩
      obtain ⟨hy, x, hx, _⟩ := (reach μ hμ y).mp holds
      rw [fixed μ] at hy
      exact ⟨hy, x, hx⟩

/-- Instantiating the solved forms keeps the guard on the source and the
    whole image. Uniqueness of the right side does not mention the pattern. -/
theorem Setup.resolved (d : Setup ctx w η p src r) {domain guardPat result : Pat}
    {base : Contribution}
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (hr : Part ctx.sig r.sort (vars r) result)
    (piece : Sweep.Share w r.sort η p r.source r.Fits
      ⟨close r.sort (ctx.both r.sort domain guardPat),
        close r.sort (ctx.both r.sort result (ctx.defined r.sort r.sort
          (ctx.both r.sort src (ctx.both r.sort domain guardPat))))⟩)
    (written : Sweep.Share w r.sort η p r.source r.Fits base) :
    Sweep.Share w r.sort η p r.source r.Fits
      (ctx.resolve r.sort src domain guardPat result base) := by
  unfold Context.resolve
  cases found : unsolved r.sort domain with
  | none => exact written
  | some cases =>
    dsimp only
    split
    next fine =>
      obtain ⟨distinct, checks⟩ := fine
      have written := unsolved_sound found
      subst domain
      have entries : ∀ c ∈ cases, Entries ctx c.1 := by
        intro c hc e he
        have ok := List.all_eq_true.mp (List.all_eq_true.mp checks c hc) e he
        simp only [Context.checkedBinding, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
        exact ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ok.1.2, ok.2⟩
      have bodies := solved_bodies hd
      have each := fun c hc => d.solvedCase (entries c hc) (bodies c hc) hg hr
      obtain ⟨blocks, target, guard, image⟩ := join_spec d.basis d.sorted d.ty
        (parts := cases.map (ctx.solvedCase r.sort src guardPat result)) (by
          intro k hk
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
          exact ⟨(each c hc).1, (each c hc).2.1⟩)
      have pa := Part.both ctx d.ty hd hg
      obtain ⟨good, reach⟩ := d.reach hr pa
      have domainAt : ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ∀ z,
          w.M.denotes ρ (solved r.sort cases) z ↔
            ∃ c ∈ cases, Fits ρ c.1 ∧ w.M.denotes ρ c.2 z := by
        intro ρ hρ z
        rw [solved_iff]
        refine exists_congr fun c => and_congr_right fun hc => ?_
        refine equated_iff d.basis hρ (entries c hc) (distinct c hc) ?_
        intro hcz
        have h := (d.basis.sorted hρ (bodies c hc).checked).inside z hcz
        rwa [KSort.subst_id] at h
      refine ⟨?_, ?_, ?_, ?_, piece.unique⟩
      · rw [d.sig]
        exact blocks.checked
      · rw [d.sig]
        exact target.checked
      · intro z rem
        have hz := (d.rem z).mpr rem
        refine Iff.trans ?_ (piece.guard z rem)
        rw [guard z]
        change _ ↔ w.M.denotes η (close r.sort (ctx.both r.sort (solved r.sort cases) guardPat)) z
        rw [closed_iff d.sorted pa d.elems]
        constructor
        · rintro ⟨k, hk, holds⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
          obtain ⟨ρ, hρ, fit, hbz, hgz⟩ := ((each c hc).2.2.1 z hz).mp holds
          exact ⟨ρ, hρ, (both_meaning d.basis d.sep hρ hd.checked hg.checked z).mpr
            ⟨(domainAt ρ hρ z).mpr ⟨c, hc, fit, hbz⟩, hgz⟩⟩
        · rintro ⟨ρ, hρ, holds⟩
          obtain ⟨hdz, hgz⟩ := (both_meaning d.basis d.sep hρ hd.checked hg.checked z).mp holds
          obtain ⟨c, hc, fit, hbz⟩ := (domainAt ρ hρ z).mp hdz
          exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩,
            ((each c hc).2.2.1 z hz).mpr ⟨ρ, hρ, fit, hbz, hgz⟩⟩
      · intro y
        refine Iff.trans ?_ (piece.image y)
        rw [image y]
        change _ ↔ w.M.denotes η (close r.sort (ctx.both r.sort result
          (ctx.defined r.sort r.sort (ctx.both r.sort src
            (ctx.both r.sort (solved r.sort cases) guardPat))))) y
        rw [closed_iff d.sorted good d.elems]
        constructor
        · rintro ⟨k, hk, holds⟩
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
          obtain ⟨ρ, hρ, fit, hy, x, hx, hbx, hgx⟩ := ((each c hc).2.2.2 y).mp holds
          exact ⟨ρ, hρ, (reach ρ hρ y).mpr ⟨hy, x, hx,
            (both_meaning d.basis d.sep hρ hd.checked hg.checked x).mpr
              ⟨(domainAt ρ hρ x).mpr ⟨c, hc, fit, hbx⟩, hgx⟩⟩⟩
        · rintro ⟨ρ, hρ, holds⟩
          obtain ⟨hy, x, hx, both⟩ := (reach ρ hρ y).mp holds
          obtain ⟨hdx, hgx⟩ := (both_meaning d.basis d.sep hρ hd.checked hg.checked x).mp both
          obtain ⟨c, hc, fit, hbx⟩ := (domainAt ρ hρ x).mp hdx
          exact ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩,
            ((each c hc).2.2.2 y).mpr ⟨ρ, hρ, fit, hy, x, hx, hbx, hgx⟩⟩
    next => exact written

theorem Setup.settled (d : Setup ctx w η p src r) {domain guardPat result : Pat}
    {base : Contribution}
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (hr : Part ctx.sig r.sort (vars r) result)
    (piece : Sweep.Share w r.sort η p r.source r.Fits
      ⟨close r.sort (ctx.both r.sort domain guardPat),
        close r.sort (ctx.both r.sort result (ctx.defined r.sort r.sort
          (ctx.both r.sort src (ctx.both r.sort domain guardPat))))⟩)
    (written : Sweep.Share w r.sort η p r.source r.Fits base) :
    Sweep.Share w r.sort η p r.source r.Fits
      (ctx.settle r.sort src domain guardPat result base) := by
  unfold Context.settle
  split
  next hit => exact d.covered hd hg hr piece hit
  next =>
    have inner := d.resolved hd hg hr piece written
    dsimp only
    split
    next hit => exact d.swallowed hd hg piece inner hit
    next => exact inner

theorem Setup.lifted (d : Setup ctx w η p src r) {result a : Pat}
    (hr : Part ctx.sig r.sort (vars r) result) (ha : Part ctx.sig r.sort (vars r) a)
    (closed : result.closed = true) :
    Checked ctx.sig [] r.sort (ctx.both r.sort result
        (ctx.defined r.sort r.sort (ctx.both r.sort src (close r.sort a)))) ∧
      SameRegion
        (w.M.denotes η (ctx.both r.sort result
          (ctx.defined r.sort r.sort (ctx.both r.sort src (close r.sort a)))))
        (w.M.denotes η (close r.sort (ctx.both r.sort result
          (ctx.defined r.sort r.sort (ctx.both r.sort src a))))) := by
  obtain ⟨good, reach⟩ := d.reach hr ha
  obtain ⟨inner, bound⟩ := d.reach hr (from_closed (close_domain d.ty ha d.elems) (vars r))
  have fixed : ∀ μ : Valuation w.M, w.M.denotes μ result = w.M.denotes η result := fun μ =>
    Model.denote_closed KSort.var μ η (P1.binderKinds_of_nodes hr.checked.2) closed
  refine ⟨inner.checked, ?_⟩
  intro y
  rw [bound η d.sorted y, closed_iff d.sorted good d.elems]
  constructor
  · rintro ⟨hy, x, hx, held⟩
    obtain ⟨μ, hμ, at_⟩ := (closed_iff d.sorted ha d.elems x).mp held
    exact ⟨μ, hμ, (reach μ hμ y).mpr ⟨by rw [fixed μ]; exact hy, x, hx, at_⟩⟩
  · rintro ⟨μ, hμ, holds⟩
    obtain ⟨hy, x, hx, at_⟩ := (reach μ hμ y).mp holds
    rw [fixed μ] at hy
    exact ⟨hy, x, hx, (closed_iff d.sorted ha d.elems x).mpr ⟨μ, hμ, at_⟩⟩

theorem Setup.imaged (d : Setup ctx w η p src r) {result a : Pat}
    (hr : Part ctx.sig r.sort (vars r) result) (ha : Part ctx.sig r.sort (vars r) a)
    (piece : Sweep.Share w r.sort η p r.source r.Fits
      ⟨close r.sort a, close r.sort (ctx.both r.sort result
        (ctx.defined r.sort r.sort (ctx.both r.sort src a)))⟩) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨close r.sort a, ctx.image r.sort src a result⟩ := by
  unfold Context.image
  dsimp only
  split
  next closed =>
    obtain ⟨checked, same⟩ := d.lifted hr ha closed
    split
    next carry =>
      have one := (Bool.and_eq_true_iff.mp carry).2
      obtain ⟨state, cuts, meaning⟩ := peel_spec d.sorts src d.scope
      have bound := close_domain d.ty ha d.elems
      obtain ⟨base, at_⟩ := reach_spec d.basis d.sep d.ty state hr.checked bound.checked
      obtain ⟨part, carried⟩ := carried_spec d.basis d.sep d.ty state _ _ cuts base
      obtain ⟨_, whole⟩ := d.reach hr (from_closed bound (vars r))
      refine ⟨piece.blocks, ?_, piece.guard, fun y => Iff.trans ?_ ((same y).trans (piece.image y)),
        piece.unique⟩
      · rw [d.sig]
        exact part
      · change w.M.denotes η (ctx.carried r.sort (peel src).1 (peel src).2 _) y ↔ _
        rw [carried η d.sorted y, at_ η d.sorted y, whole η d.sorted y]
        constructor
        · rintro ⟨⟨hy, x, hx, held⟩, free⟩
          exact ⟨hy, x, (d.cuts one x hx).mp free, held⟩
        · rintro ⟨hy, x, hx, held⟩
          have hs := ((meaning x).mp hx).1
          exact ⟨⟨hy, x, hs, held⟩, (d.cuts one x hs).mpr hx⟩
    next =>
      split
      next =>
        refine ⟨piece.blocks, ?_, piece.guard, fun y => (same y).trans (piece.image y),
          piece.unique⟩
        rw [d.sig]
        exact checked
      next => exact piece
  next => exact piece

end Settle

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src : Pat}
  {r : Schemas.Instance} {env : Bindings} {domain guardPat : Pat} {c : Contribution}

theorem Setup.emit (d : Setup ctx w η p src r)
    (g : Guarded ctx w η src r env (ctx.both r.sort domain guardPat))
    (hd : Part ctx.sig r.sort (vars r) domain) (hg : Part ctx.sig r.sort (vars r) guardPat)
    (hit : ctx.emit r.sort src domain guardPat (fun _ => ctx.applyBindings env r.rhs)
      (fun _ => r.rhs.subst KSort.var (fun x => env.lookup x)) = .ok c) :
    Sweep.Share w r.sort η p r.source r.Fits c := by
  simp only [Context.emit] at hit
  split at hit
  next dead =>
    cases hit
    exact d.no_overlap g dead
  next =>
    split at hit
    next one =>
      cases hit
      have hr : Part ctx.sig r.sort (vars r) (ctx.applyBindings env r.rhs) :=
        widen (g.bindings.part d.norm d.right)
          (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
      have piece := d.piece g (d.single g one)
      exact d.settled hd hg hr piece (d.imaged hr (Part.both ctx d.ty hd hg) piece)
    next => contradiction

theorem Setup.attempt (d : Setup ctx w η p src r)
    (spec : Match.Specialized ctx w.M r.sort src r.lhs env domain)
    (hit : ctx.attempt src r env domain = .ok c) :
    Sweep.Share w r.sort η p r.source r.Fits c := by
  simp only [Context.attempt] at hit
  split at hit
  next dead =>
    cases hit
    exact d.no_domain spec dead
  next =>
    cases gate : ctx.blocker r.sort (ctx.applyBindings env r.blocker) with
    | error err => simp [gate] at hit
    | ok guardPat =>
      simp only [gate] at hit
      have subst := spec.bindings.part d.norm d.pre
      have hd : Part ctx.sig r.sort (vars r) domain :=
        widen spec.domain (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
      have hg : Part ctx.sig r.sort (vars r) guardPat :=
        widen (d.blocker subst.checked gate).1
          (fun x h => List.mem_append_right _ (subst.support x h))
      exact d.emit (d.guarded spec gate) hd hg hit

theorem excludesMeet {s : KSort} {x y : Pat} {ν : Valuation w.M} {z : w.M.Val}
    (law : w.Lawful) (sig : w.sig = ctx.sig) (inside : w.M.carrier s z)
    (sorted : ν.Sorted ctx.sig KSort.var) (hit : ctx.excludesMeet s x y = true)
    (left : w.M.denotes ν x z) (right : w.M.denotes ν y z) : False := by
  obtain ⟨f, mem, test⟩ := List.any_eq_true.mp hit
  split at test
  next t u a b body =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at test
    obtain ⟨⟨⟨⟨rfl, rfl⟩, sides⟩, params⟩, fact⟩ := test
    rw [← sig] at mem fact sorted
    have h := law.text.fact f mem fact _ (by rw [body]; rfl)
      KSort.var (by simp [GroundEnv, params]) ν sorted z (by rwa [KSort.subst_id])
    simp only [body, Model.denote, Model.unary, Model.binary] at h
    rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h.2 ⟨left,right⟩
    · exact h.2 ⟨right,left⟩
  · contradiction

theorem Setup.contribution (d : Setup ctx w η p src r)
    (law : w.Lawful) (guards : Context.GuardSound ctx w.M) (hit : ctx.contribution src r = .ok c) :
    Sweep.Share w r.sort η p r.source r.Fits c := by
  have normal := d.norm _ _ d.left
  have view := d.view (ctx.normalize r.lhs)
  simp only [Context.contribution] at hit
  split at hit
  next skip =>
    cases hit
    apply d.empty
    intro z hz app
    obtain ⟨ν, hν, left, _⟩ := d.applies.mp app
    have here : w.M.denotes ν src z := by rw [d.fixed ν]; exact hz
    rw [normal.meaning ν hν] at left
    simp only [Bool.or_eq_true] at skip
    rcases skip with (((dead | sep) | sep) | denied) | disjoint
    · exact bot_empty dead z here
    · rw [view.meaning ν hν] at here
      exact d.sep _ _ _ normal.checked view.checked ν hν sep z left here
    · rw [view.meaning ν hν] at here
      have parts := split_spec _ normal.checked
      exact d.sep _ _ _ view.checked parts.base ν hν sep z here
        ((parts.meaning _ _ ν z).mp left).1
    · exact guards _ denied ν hν z left
    · rw [view.meaning ν hν] at here
      have inside := (d.basis.sorted hν normal.checked).inside z left
      rw [KSort.subst_id] at inside
      exact excludesMeet law d.sig inside hν disjoint left here
  next =>
    have spec := (Match.specialize d.basis d.norm (view.domain d.source) normal.checked d.sep d.inj).precompose normal
    generalize ctx.specialize r.sort (ctx.normalize r.lhs) (ctx.matchView (ctx.normalize r.lhs) src) =
      pair at spec hit
    cases pair with
    | mk env domain =>
      have guard := resolveGuard d.basis law d.sig _ _ spec.domain.checked
      refine d.attempt (env := env) (domain := ctx.resolveGuard domain)
        ⟨spec.bindings, ⟨guard.checked, fun x hx => spec.domain.support x (guard.support x hx)⟩, ?_, ?_⟩ hit
      · intro ν hν z hz
        rw [view.meaning ν hν] at hz
        exact spec.force ν hν z hz
      · intro ρ ν hρ hν assigned z hz
        rw [view.meaning ν hν] at hz
        rw [← guard.meaning ρ hρ]
        exact spec.exactAt ρ ν hρ hν assigned z hz

end KoreLean.Exec.Contribution
