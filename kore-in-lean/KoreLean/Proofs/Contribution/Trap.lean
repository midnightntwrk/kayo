import KoreLean.Proofs.Contribution.Open
import KoreLean.Proofs.Contribution.Void
import KoreLean.Proofs.ValiditySpecWeakening
import KoreLean.Proofs.Rules

/-! The rows of one rule at several assignments contribute their union. -/

namespace KoreLean.Exec

/-- Two lists related position by position. -/
inductive Paired {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Paired R [] []
  | cons {x y xs ys} : R x y → Paired R xs ys → Paired R (x :: xs) (y :: ys)

theorem Paired.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : Paired R xs ys) (step : ∀ x ∈ xs, ∀ y, R x y → S x y) : Paired S xs ys := by
  induction h with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons (step _ (.head _) _ head) (ih fun x hx => step x (.tail _ hx))

theorem mapM_ok {α β ε : Type} {f : α → Except ε β} : ∀ {xs : List α} {ys : List β},
    xs.mapM f = .ok ys → Paired (fun x y => f x = .ok y) xs ys
  | [], ys, h => by
    cases h
    exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hr : xs.mapM f with
      | error e => simp [hx, hr, bind, Except.bind] at h
      | ok rest =>
        simp only [hx, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact .cons hx (mapM_ok hr)

theorem mapM_error {α β ε : Type} {f : α → Except ε β} {e : ε} : ∀ {xs : List α},
    xs.mapM f = .error e → ∃ x ∈ xs, f x = .error e
  | [], h => by cases h
  | x :: xs, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | error d =>
      simp only [hx, bind, Except.bind, Except.error.injEq] at h
      subst h
      exact ⟨x, .head _, hx⟩
    | ok y =>
      cases hr : xs.mapM f with
      | error d =>
        simp only [hx, hr, bind, Except.bind, Except.error.injEq] at h
        subst h
        obtain ⟨z, hz, bad⟩ := mapM_error hr
        exact ⟨z, .tail _ hz, bad⟩
      | ok rest => simp [hx, hr, bind, Except.bind, pure, Except.pure] at h

namespace Sweep

open Guards

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {r : Rule}
  {A B : SortEnv → Prop} {c d : Contribution}

/-- A successor of a match is evidence that the rule applied there. -/
theorem AppliesAt.of_value {σ : SortEnv} {ρ : Valuation w.M} {x y : w.M.Val} (fits : A σ)
    (matched : w.MatchAt s r σ ρ x) (rhs : w.M.denote σ ρ r.rhs y) : AppliesAt w A s r x :=
  ⟨σ, ρ, fits, matched, .inr ⟨y, beforeEnsures_includes _ σ ρ _ y rhs⟩⟩

theorem Share.congr (h : Share w s η p r A c) (same : ∀ σ, A σ ↔ B σ) : Share w s η p r B c := by
  have eq : A = B := funext fun σ => propext (same σ)
  subst eq
  exact h

theorem Share.none (ty : w.sig.sortOK [] s = true) :
    Share w s η p r (fun _ => False) ⟨.bot s, .bot s⟩ :=
  ⟨Typed.bot ty, Typed.bot ty,
    fun z _ => ⟨fun h => (bot_empty rfl z h).elim, fun ⟨_, _, no, _⟩ => no.elim⟩,
    fun y => ⟨fun h => (bot_empty rfl y h).elim, fun ⟨_, _, _, _, _, no, _⟩ => no.elim⟩,
    fun _ _ _ _ _ no => no.elim⟩

theorem unite_checked {sig : Signature} {a b : Pat} (ty : sig.sortOK [] s = true)
    (ha : Checked sig [] s a) (hb : Checked sig [] s b) : Checked sig [] s (unite s a b) := by
  unfold unite
  split
  · exact ha
  · split
    · exact hb
    · exact Typed.binary .disj ty ha hb

theorem Share.either (ty : w.sig.sortOK [] s = true)
    (sorts : ∀ q, Checked w.sig [] s q → SortedAt w.sig w.M KSort.var η s q)
    (ha : Share w s η p r A c) (hb : Share w s η p r B d) :
    Share w s η p r (fun σ => A σ ∨ B σ)
      ⟨disjoin s c.blocks d.blocks, unite s c.target d.target⟩ := by
  refine ⟨Typed.either ty ha.blocks hb.blocks, unite_checked ty ha.target hb.target, ?_, ?_, ?_⟩
  · intro z rem
    refine (disjoin_iff (sorts _ ha.blocks) (sorts _ hb.blocks) z).trans ?_
    refine (or_congr (ha.guard z rem) (hb.guard z rem)).trans ?_
    constructor
    · rintro (⟨σ, ρ, fits, rest⟩ | ⟨σ, ρ, fits, rest⟩)
      · exact ⟨σ, ρ, .inl fits, rest⟩
      · exact ⟨σ, ρ, .inr fits, rest⟩
    · rintro ⟨σ, ρ, fits | fits, rest⟩
      · exact .inl ⟨σ, ρ, fits, rest⟩
      · exact .inr ⟨σ, ρ, fits, rest⟩
  · intro y
    refine (Contribution.unite_iff s _ _ y).trans ?_
    refine (or_congr (ha.image y) (hb.image y)).trans ?_
    constructor
    · rintro (⟨x, σ, ρ, rem, _, fits, matched, rhs⟩ | ⟨x, σ, ρ, rem, _, fits, matched, rhs⟩)
      · exact ⟨x, σ, ρ, rem, .of_value (.inl fits) matched rhs, .inl fits, matched, rhs⟩
      · exact ⟨x, σ, ρ, rem, .of_value (.inr fits) matched rhs, .inr fits, matched, rhs⟩
    · rintro ⟨x, σ, ρ, rem, _, fits | fits, matched, rhs⟩
      · exact .inl ⟨x, σ, ρ, rem, .of_value fits matched rhs, fits, matched, rhs⟩
      · exact .inr ⟨x, σ, ρ, rem, .of_value fits matched rhs, fits, matched, rhs⟩
  · intro z σ ρ hz en fits matched
    rcases fits with fits | fits
    · exact ha.unique z σ ρ hz en fits matched
    · exact hb.unique z σ ρ hz en fits matched

/-- The joined contribution answers for every assignment some row fits. -/
theorem Share.join (ty : w.sig.sortOK [] s = true)
    (sorts : ∀ q, Checked w.sig [] s q → SortedAt w.sig w.M KSort.var η s q)
    {rows : List Schemas.Instance} {parts : List Contribution}
    (each : Paired (fun m c => Share w s η p r m.Fits c) rows parts) :
    Share w s η p r (fun σ => ∃ m ∈ rows, m.Fits σ) (Contribution.join s parts) := by
  induction each with
  | nil => exact (Share.none ty).congr fun σ => ⟨False.elim, fun ⟨_, h, _⟩ => nomatch h⟩
  | cons head _ ih =>
    refine (Share.either ty sorts head ih).congr fun σ => ⟨?_, ?_⟩
    · rintro (fits | ⟨m, hm, fits⟩)
      · exact ⟨_, .head _, fits⟩
      · exact ⟨m, .tail _ hm, fits⟩
    · rintro ⟨m, hm, fits⟩
      rcases List.mem_cons.mp hm with rfl | later
      · exact .inl fits
      · exact .inr ⟨m, later, fits⟩

end Sweep
end KoreLean.Exec

namespace KoreLean.Exec.Contribution
open Guards Normalize

variable {w : Frame} {s : KSort} {η : Valuation w.M}
  {ctx : Context} {p lhs : Pat} {z : w.M.Val}

theorem writtenOverlap (law : w.Lawful) (sig : w.sig = ctx.sig)
    (b : Basis ctx w.M) (sorted : η.Sorted ctx.sig KSort.var)
    (typed : Checked ctx.sig [] s p) (hz : w.M.denotes η p z)
    (hit : ctx.writtenOverlap s lhs p = true) :
    ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
  obtain ⟨one, facts⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨f, mem, test⟩ := List.any_eq_true.mp facts
  split at test
  next t r a q body =>
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    obtain ⟨⟨eq, key⟩, fact⟩ := test
    let σ : SortEnv := fun _ => s
    obtain ⟨ν, hν, rel⟩ := Schemas.Related.from_ground (Schemas.keys a ++ Schemas.keys q) σ sorted
    have ty := b.sort _ _ typed
    have here := (b.sorted sorted typed).inside z hz
    rw [KSort.subst_id] at here
    rw [← sig] at mem fact ty hν
    have h := law.text.fact f mem fact (.var r) (by rw [body]; rfl)
      σ (fun _ _ => ty) ν hν z here
    rw [body, Model.denote, Model.compareRegion] at h
    obtain ⟨u, hu, hp⟩ := h.2
    rw [rel.denote q (fun _ h => List.mem_append_right _ h), eq] at hp
    rw [rel.denote a (fun _ h => List.mem_append_left _ h), key] at hu
    obtain ⟨μ, hμ, other⟩ := Schemas.Related.from_ground (Schemas.keys lhs) KSort.var sorted
    refine ⟨μ, hμ, ?_⟩
    rw [Model.denotes, other.denote lhs (fun _ h => h), b.atMostOne sorted typed one z u hz hp]
    exact hu
  · contradiction

theorem edgeAt {sig : Signature} {a b : KSort} (ty : sig.sortOK [] s = true)
    (hit : Context.edgeAt sig s a b = true) : Below sig a b := by
  obtain ⟨f, mem, attrs⟩ := List.any_eq_true.mp hit
  obtain ⟨attr, ha, test⟩ := List.any_eq_true.mp attrs
  split at test
  next _ u v =>
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    exact .edge ⟨f, mem, u, v, ha, fun _ => s, fun _ _ => ty, test.1.symm, test.2.symm⟩
  · contradiction

theorem castDomain (b : Basis ctx w.M) (sorted : η.Sorted ctx.sig KSort.var)
    (ty : ctx.sig.sortOK [] s = true) (hz : w.M.denotes η p z)
    (hit : Context.castDomain ctx.sig s lhs p = true) :
    ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧ w.M.denotes μ lhs z := by
  unfold Context.castDomain at hit
  split at hit
  next _ _ a t x m u c d q =>
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hit
    obtain ⟨⟨⟨⟨⟨checked, e₁⟩, e₂⟩, e₃⟩, e₄⟩, unique⟩ := hit
    obtain ⟨⟨⟨⟨⟨paths, out⟩, nodes⟩, prof⟩, tc⟩, ta⟩ := checked
    obtain ⟨⟨⟨⟨⟨shape, cm⟩, ms⟩, cs⟩, ca⟩, as'⟩ := paths
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, xTy⟩, elem⟩ := shape
    rw [Model.denotes, Model.app_unary] at hz
    obtain ⟨v, hv, vz⟩ := hz
    rw [Model.app_unary] at hv
    obtain ⟨k, hk, kv⟩ := hv
    rw [Head.subst_id] at kv vz
    have kc := (b.sorted sorted ⟨out, nodes⟩).inside k hk
    rw [KSort.subst_id] at kc
    have kz := (b.casts.triangle _ _ _ (edgeAt ty e₁) (edgeAt ty e₂) unique cm ms cs k z kc).mpr
      ⟨v, kv, vz⟩
    obtain ⟨y, ky, yz⟩ := (b.casts.triangle _ _ _ (edgeAt ty e₃) (edgeAt ty e₄) unique ca as' cs k z kc).mp kz
    have ya := b.model.symbols _ _ _ prof (by simp [injection, tc, ta]) [k]
      (by simp [Model.TypedArgs, kc]) y ky
    refine ⟨η.put x y, sorted.put (by rwa [KSort.subst_id, xTy]), ?_⟩
    rw [Model.denotes, Model.app_unary, Head.subst_id]
    exact ⟨y, by simp [Model.denote, elem, Valuation.put], yz⟩
  · contradiction

theorem impossibleArg (b : Basis ctx w.M) (sep : Separates ctx w.M)
    (sorted : η.Sorted ctx.sig KSort.var) (test : ctx.impossibleArg p = true)
    (hz : w.M.denotes η p z) : False := by
  unfold Context.impossibleArg at test
  split at test
  next h q =>
    obtain ⟨d, _, found⟩ := List.any_eq_true.mp test
    obtain ⟨one, apart⟩ := Bool.and_eq_true_iff.mp found
    obtain ⟨t, listed, ok⟩ := List.any_eq_true.mp one
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨tq, ta⟩, nq⟩, na⟩, inh⟩ := ok
    obtain ⟨u, hu, _⟩ := Model.app_unary.mp hz
    obtain ⟨v, hv⟩ := b.inhabited η sorted _ na inh
    have ut := (b.sorted sorted ⟨tq, nq⟩).inside u hu
    have vt := (b.sorted sorted ⟨ta, na⟩).inside v hv
    rw [KSort.subst_id] at ut vt
    cases b.oneSort t listed u v ut vt
    exact sep _ _ _ ⟨tq, nq⟩ ⟨ta, na⟩ η sorted apart u hu hv
  · contradiction

theorem disjointRegions (b : Basis ctx w.M) (sep : Separates ctx w.M)
    {μ : Valuation w.M} (sorted : η.Sorted ctx.sig KSort.var) (hμ : μ.Sorted ctx.sig KSort.var)
    (left : Checked ctx.sig [] s lhs) (right : Checked ctx.sig [] s p)
    (test : ctx.disjointRegions lhs p = true) (hl : w.M.denotes μ lhs z) (hp : w.M.denotes η p z) :
    False := by
  simp only [Context.disjointRegions, Bool.or_eq_true, Bool.and_eq_true] at test
  rcases test with ⟨closed | closed, apart⟩ | impossible
  · have eq := Model.denote_closed KSort.var μ η (P1.binderKinds_of_nodes left.2) closed
    exact sep _ _ _ left right η sorted apart z (eq ▸ hl) hp
  · have eq := Model.denote_closed KSort.var η μ (P1.binderKinds_of_nodes right.2) closed
    exact sep _ _ _ left right μ hμ apart z hl (eq ▸ hp)
  · exact impossibleArg b sep sorted impossible hp

end KoreLean.Exec.Contribution

namespace KoreLean.Exec
open Guards Normalize

variable {x : Request} {std : Standard} {host : Builtin.Host}
  {w : Frame} {s : KSort} {η : Valuation w.M}

/-- The static facts for a row that fills a member of its rule's family. -/
theorem Contribution.base (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    {seed r : Schemas.Instance} {p src : Pat}
    (member : Schemas.Member w.sig r.sort seed) (fills : Schemas.Fills seed r)
    (vars : ∀ v ∈ r.freeVars, v.isSet ≠ true) (dom : Checked w.sig [] r.sort src)
    (same : SameRegion (w.M.denotes η src)
      (w.Remaining r.sort (w.M.denotes η p) (w.priority r.source))) :
    Contribution.Base (Context.make x host) w η p src r := by
  have inScope := member
  rw [hw.2.1] at inScope
  have checked := (inScope.valid valid).2
  have pr := valid.1.requestPresents x
  have asChecked : ∀ q, P1.Spec.Typed (x.definition.Visible x.root) [] q seed.sort →
      Checked x.signature [] seed.sort q := fun q ok =>
    ⟨(P1.Spec.result_iff pr q _).mpr ok.2.2,
      (P1.Spec.every_iff (P1.Spec.nodeOK_iff pr []) q).mpr ok.2.1⟩
  have typed : Schemas.Typed x.signature seed :=
    ⟨asChecked _ checked.lhs, asChecked _ checked.rhs, asChecked _ checked.guard⟩
  obtain ⟨left, right, pre⟩ := fills.typed typed
  have real : Schemas.Realizes w r :=
    fills.realizes (by rw [hw.2.1]; exact typed) (member.realizes valid hw.2.1)
  rw [hw.2.1] at dom sorted
  exact ⟨b, separates valid hw b.tokens, Match.decomposes valid hw, of_basis valid hw b,
    hw.2.1, hw.2.2.1, sorted, real, b.sort _ _ left,
    left, right, pre, vars, dom, same⟩

namespace Contribution

variable {ctx : Context} {rules : List Ranked} {p : Pat}

theorem noEdges (law : w.Lawful) (sorted : η.Sorted w.sig KSort.var)
    (sig : w.sig = ctx.sig) (none : ctx.noEdges s = true) :
    ∀ a b, ¬ w.M.step s a b := by
  unfold Context.noEdges at none
  rw [← sig] at none
  obtain ⟨f, mem, test⟩ := List.any_eq_true.mp none
  split at test
  next t u v body =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff] at test
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, ty⟩, elem⟩, params⟩, fact⟩ := test
    intro a b edge
    obtain ⟨ha, hb⟩ := law.text.sorted.steps _ _ _ edge
    have val : w.M.carrier (v.ty.subst KSort.var) b := by rwa [KSort.subst_id, ty]
    have sat := law.text.fact f mem fact u (by rw [body]; rfl) KSort.var
      (by simp [GroundEnv, params]) (η.put v b) (sorted.put val) a (by rwa [KSort.subst_id])
    simp only [body, Model.denote, KSort.subst_id, Model.unary, elem, Bool.false_eq_true,
      ↓reduceIte] at sat
    exact sat.2 ⟨b, edge, by simp [Valuation.put]⟩
  · contradiction

def Static (ctx : Context) (w : Frame) (s : KSort) (r : Schemas.Instance) : Prop :=
  r.sort = s ∧ Schemas.Realizes w r ∧ Checked ctx.sig [] s r.lhs ∧
    Checked ctx.sig [] s r.rhs ∧ Checked ctx.sig [] s r.blocker

theorem staticRow (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    (ty : w.sig.sortOK [] s = true) {r : Schemas.Instance} (el : Schedule.Eligible w.sig s r) :
    Static (Context.make x host) w s r := by
  have eq := el.sort
  subst s
  obtain ⟨_, seed, built, mem, fills⟩ := el.built
  have member := (Schemas.Member.of_compiled built mem).1
  have d := base valid hw b sorted (p := .bot r.sort) member fills el.variables
    (Sweep.Domain.bot ty).checked (fun _ => ⟨False.elim, And.left⟩)
  exact ⟨rfl, d.real, d.left, d.right, d.pre⟩

set_option maxHeartbeats 600000 in
theorem blockedRegion (hw : w.Realizes std x) (b : Basis (Context.make x host) w.M)
    (norm : Preserves x.signature w.M (Context.make x host).normalize)
    (data : ∀ i ∈ rules, Static (Context.make x host) w s i.row)
    (typed : Checked x.signature [] s p) (sorted : η.Sorted x.signature KSort.var)
    (hit : (Context.make x host).alwaysBlocked rules p = true) :
    ∀ z, w.M.denotes η p z → ¬ w.Final s z := by
  let c := Context.make x host
  obtain ⟨i, mem, test⟩ := List.any_eq_true.mp hit
  obtain ⟨eq, real, left, _, pre⟩ := data i mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at test
  intro z hz final
  have found : ∃ μ : Valuation w.M, μ.Sorted x.signature KSort.var ∧
      w.M.denotes μ i.row.lhs z := by
    rcases test.2 with ((((same | direct) | other) | cover) | written) | cast
    · exact ⟨η, sorted, by rw [same]; exact hz⟩
    · exact openInstance_spec b sorted direct z hz
    rotate_left
    · rw [eq] at cover
      have inside := (b.sorted sorted typed).inside z hz
      rw [KSort.subst_id] at inside
      exact ⟨η, sorted, (b.only s _ cover η sorted).2.2 z inside⟩
    · rw [eq] at written
      exact writtenOverlap hw.2.2.2 hw.2.1 b sorted typed hz written
    · rw [eq] at cast
      exact castDomain b sorted (b.sort _ _ typed) hz cast
    have src := norm s p typed
    have view : Replaces x.signature w.M s (c.normalize p)
        (c.matchView (c.normalize i.row.lhs) (c.normalize p)) := by
      unfold Context.matchView
      split
      · split
        · exact .refl src.checked
        · exact (through b _).bottomUp _ _ src.checked
      split
      · exact ((through b _).thenDo (collapse b)).bottomUp _ _ src.checked
      · exact .refl src.checked
    rw [src.meaning η sorted, view.meaning η sorted] at hz
    have matched : ∃ μ : Valuation w.M, μ.Sorted x.signature KSort.var ∧
        w.M.denotes μ (c.normalize i.row.lhs) z := by
      rcases other with same | direct
      · exact ⟨η, sorted, by rw [show c.normalize i.row.lhs = _ from same]; exact hz⟩
      · exact openInstance_spec b sorted direct z hz
    obtain ⟨μ, hμ, h⟩ := matched
    exact ⟨μ, hμ, by rw [(norm s _ left).meaning μ hμ]; exact h⟩
  obtain ⟨μ, hμ, h⟩ := found
  obtain ⟨ν, matched, obs⟩ := real.recover μ z (by rw [hw.2.1]; exact hμ) h
  rw [eq] at matched
  apply final i.rule
  refine ⟨_, ν, matched, ?_⟩
  rcases test.1 with (applied | total) | normalized
  · exact .inl (hw.2.2.1.of_selected (p := Point.blocking) applied)
  · right
    rw [obs.blocker]
    exact b.inhabited μ hμ _ pre.2 total
  · right
    rw [obs.blocker]
    have same := norm s _ pre
    rw [same.meaning μ hμ]
    exact b.inhabited μ hμ _ same.checked.2 normalized

theorem fits {r : Schemas.Instance} (el : Schedule.Eligible w.sig s r)
    (fixed : (Schemas.determines r.source = true ∨ Schemas.sole w.sig s = true) ∨
      Schemas.bound r.source = true) {σ : SortEnv} {z : w.M.Val}
    (matched : w.MatchAt s r.source σ η z) : r.Fits σ := by
  obtain ⟨_, seed, built, mem, fills⟩ := el.built
  obtain ⟨member, plain⟩ := Schemas.Member.of_compiled built mem
  rw [fills.fits]
  exact member.fits_exact plain (by rw [← fills.source]; exact fixed)
    (by rw [← fills.source]; exact matched.2.1) (by rw [← fills.source]; exact matched.2.2.1)

theorem trap (valid : P1.Answerable x) (hw : w.Realizes std x)
    (b : Basis (Context.make x host) w.M) (sorted : η.Sorted w.sig KSort.var)
    (rules : List Ranked) (p : Pat) (plan : Schedule.Indexed w s rules)
    (typed : Checked w.sig [] s p) (hit : (Context.make x host).trapped s rules p = true) :
    SoundRow w s η ⟨p, ⟨[], []⟩⟩ := by
  let ctx := Context.make x host
  have sig : w.sig = ctx.sig := hw.2.1
  have hp : Checked ctx.sig [] s p := by rw [← sig]; exact typed
  have ty : w.sig.sortOK [] s = true := by rw [sig]; exact b.sort _ _ hp
  have data := fun i hi => staticRow valid hw b sorted ty (plan.source i hi).2
  have norm := of_basis valid hw b
  have hη : η.Sorted ctx.sig KSort.var := by rw [← sig]; exact sorted
  simp only [Context.trapped, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hit
  have start := blockedRegion hw b norm data hp hη hit.1
  refine .inr ⟨rfl, fun z => ⟨fun ⟨_, h, _⟩ => False.elim (List.not_mem_nil h), ?_⟩⟩
  rintro ⟨⟨a, ha, path⟩, final⟩
  exfalso
  rcases hit.2 with none | ⟨fixed, targets⟩
  · cases path with
    | refl => exact start _ ha final
    | cons step _ => exact noEdges hw.2.2.2 sorted sig none _ _ step
  let region := fun u => w.M.denotes η p u ∨
    ∃ i ∈ rules, ∃ μ : Valuation w.M, μ.Sorted ctx.sig KSort.var ∧
      w.M.denotes μ i.row.rhs u ∧ ctx.alwaysBlocked rules i.row.rhs = true
  have initial : region a := .inl ha
  clear ha
  induction path with
  | refl =>
    rcases initial with here | ⟨i, hi, μ, hμ, here, blocked⟩
    · exact start _ here final
    · exact blockedRegion hw b norm data (data i hi).2.2.2.1 hμ blocked _ here final
  | @cons u v z step _ ih =>
    apply ih final
    obtain ⟨r, σ, ρ, enabled, matched, rhs⟩ := hw.2.2.2.closure _ _ _ step
    obtain ⟨i, hi, rfl⟩ := plan.complete r u enabled.1
    have ok := fits (plan.source i hi).2 (by rw [sig]; exact fixed i hi) matched
    obtain ⟨eq, real, left, _⟩ := data i hi
    obtain ⟨μ, hμ, lhs, obs⟩ := real.emit σ ρ u ok (by rw [eq]; exact matched)
    rw [sig] at hμ
    have away := separates valid hw b.tokens
    rcases targets i hi with (blocked | impossible) | ⟨sep, others⟩
    · exact .inr ⟨i, hi, μ, hμ, obs.rhs v rhs, blocked⟩
    · exact False.elim (impossibleArg b away hμ impossible (obs.rhs v rhs))
    exfalso
    rcases initial with here | ⟨j, hj, ν, hν, here, _⟩
    · exact disjointRegions b away hη hμ left hp sep lhs here
    · exact disjointRegions b away hν hμ left (data j hj).2.2.2.1 (others j hj) lhs here

end Contribution
end KoreLean.Exec
