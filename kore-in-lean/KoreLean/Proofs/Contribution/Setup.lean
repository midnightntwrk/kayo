import KoreLean.Proofs.Match.Candidates
import KoreLean.Proofs.Normalize
import KoreLean.Proofs.Support
import KoreLean.Proofs.SortIndependence
import KoreLean.Proofs.Substitution.Fill
import KoreLean.Proofs.Sweep.Share
import KoreLean.Proofs.Rules
import KoreLean.Proofs.Normalize.Total

namespace KoreLean.Exec.Contribution
open Guards Normalize

variable {sig : Signature} {s : KSort} {p : Pat} {vs : List Var}

theorem before (side : Option Bool) (p : Pat) (hp : Checked sig [] s p) :
    Part sig s p.freeVars (beforeEnsures side p) := by
  cases p with
  | bin op t a b =>
    cases op with
    | conj =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      rw [beforeEnsures]
      split
      · exact Part.left hp.binary.1 b
      · split
        · exact Part.right a hp.binary.2
        · exact .self hp
    | _ => exact .self hp
  | bind op t v body =>
    cases op with
    | ex =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have ih := before side body hp.body
      rw [beforeEnsures]
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · have node : P1.nodeOK sig [] (.bind .ex s v (beforeEnsures side body)) = true := by
          simpa only [P1.nodeOK, Pat.localSorts, hp.body.1, ih.checked.1] using
            P1.checked_node hp.2
        change (P1.nodeOK sig [] (.bind .ex s v (beforeEnsures side body)) &&
          ((beforeEnsures side body).every (P1.nodeOK sig []) && true)) = true
        rw [node, ih.checked.2] <;> rfl
      · intro x hx
        rw [Pat.freeVars_bind, List.mem_filter] at hx ⊢
        exact ⟨ih.support x hx.1, hx.2⟩
    | _ => exact .self hp
  | _ => exact .self hp

theorem bind_checked (ty : sig.sortOK [] s = true) (hp : Checked sig [] s p)
    (xs : List Var) (ok : ∀ x ∈ xs, x.isSet = false ∧ sig.sortOK [] x.ty = true) :
    Checked sig [] s (bindList s xs p) := by
  induction xs with
  | nil => exact hp
  | cons x xs ih =>
    obtain ⟨kind, valid⟩ := ok x (.head _)
    have body := ih (fun v hv => ok v (.tail _ hv))
    have node : P1.nodeOK sig [] (.bind .ex s x (bindList s xs p)) = true := by
      simp [P1.nodeOK, Pat.localSorts, kind, Binder.fixed, valid, ty, body.1]
    refine ⟨rfl, ?_⟩
    change (P1.nodeOK sig [] (.bind .ex s x (bindList s xs p)) &&
      ((bindList s xs p).every (P1.nodeOK sig []) && true)) = true
    rw [node, body.2] <;> rfl

theorem close_domain (ty : sig.sortOK [] s = true) (a : Part sig s vs p)
    (elements : ∀ x ∈ vs, x.isSet ≠ true) : Sweep.Domain sig s (close s p) := by
  refine ⟨bind_checked ty a.checked p.freeVars.eraseDups ?_,
    List.isEmpty_iff.mp (close_closed s p)⟩
  intro x hx
  have free := List.mem_eraseDups.mp hx
  exact ⟨Bool.eq_false_iff.mpr (elements x (a.support x free)),
    P1.sortOK_of_free a.checked.2 x free⟩

theorem closed_iff {M : Model} {ρ : Valuation M}
    (sorted : ρ.Sorted sig KSort.var) (a : Part sig s vs p)
    (elements : ∀ x ∈ vs, x.isSet ≠ true) (z : M.Val) :
    M.denotes ρ (close s p) z ↔ ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes ν p z :=
  close_iff sorted (closable_of_nodes a.checked.2
    (List.any_eq_false.mpr fun x hx => elements x (a.support x hx)))

theorem from_closed (dom : Sweep.Domain sig s p) (vs : List Var) : Part sig s vs p := by
  refine ⟨dom.checked, ?_⟩
  intro x hx
  rw [dom.free] at hx
  exact False.elim (List.not_mem_nil hx)

theorem widen {ws : List Var} (a : Part sig s vs p) (inc : ∀ x ∈ vs, x ∈ ws) :
    Part sig s ws p :=
  ⟨a.checked, fun x hx => inc x (a.support x hx)⟩

end KoreLean.Exec.Contribution

namespace KoreLean.Exec.Contribution

open Guards Normalize

/-- Static facts at one invocation, before examining any result of
    contribution. In particular there is no enabling or uniqueness premise. -/
structure Base (ctx : Context) (w : Frame) (η : Valuation w.M)
    (p src : Pat) (r : Schemas.Instance) : Prop where
  basis : Basis ctx w.M
  sep : Separates ctx w.M
  inj : Match.Decomposes ctx w.M
  norm : Preserves ctx.sig w.M ctx.normalize
  sig : w.sig = ctx.sig
  reads : ExtendsReadings w.choice ctx.readings
  sorted : η.Sorted ctx.sig KSort.var
  real : Schemas.Realizes w r
  ty : ctx.sig.sortOK [] r.sort = true
  left : Checked ctx.sig [] r.sort r.lhs
  right : Checked ctx.sig [] r.sort r.rhs
  pre : Checked ctx.sig [] r.sort r.blocker
  elems : ∀ v ∈ r.freeVars, v.isSet ≠ true
  scope : Checked ctx.sig [] r.sort src
  rem : SameRegion (w.M.denotes η src) (w.Remaining r.sort (w.M.denotes η p) (w.priority r.source))

structure Setup (ctx : Context) (w : Frame) (η : Valuation w.M)
    (p src : Pat) (r : Schemas.Instance) : Prop extends Base ctx w η p src r where
  ground : src.freeVars = []

variable {ctx : Context} {w : Frame} {η ρ : Valuation w.M} {p src : Pat}
  {r : Schemas.Instance} {σ : SortEnv} {z : w.M.Val}

theorem Setup.source (d : Setup ctx w η p src r) : Sweep.Domain ctx.sig r.sort src :=
  ⟨d.scope, d.ground⟩

theorem Setup.fixed (d : Setup ctx w η p src r) (ν : Valuation w.M) :
    w.M.denotes ν src = w.M.denotes η src :=
  Model.denote_closed KSort.var ν η (P1.binderKinds_of_nodes d.scope.2)
    (List.isEmpty_iff.mpr d.ground)

namespace Base

/-- The denotation equalities are simultaneous. A choice of source
    valuation for the guard cannot be changed for the target. -/
theorem toMatch (d : Base ctx w η p src r)
    (sorted : ρ.Sorted ctx.sig KSort.var) (left : w.M.denotes ρ r.lhs z) :
    ∃ ν : Valuation w.M, w.MatchAt r.sort r.source r.env ν z ∧
      Schemas.Observes w.M r.env r.source r ν ρ := by
  rw [← d.sig] at sorted
  exact d.real.recover ρ z sorted left

theorem unpack (d : Base ctx w η p src r) (fits : r.Fits σ)
    (matchAt : w.MatchAt r.sort r.source σ ρ z) :
    ∃ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var ∧ w.M.denotes ν r.lhs z ∧
      Schemas.Within w.M σ r.source r ρ ν := by
  rw [← d.sig]
  exact d.real.emit σ ρ z fits matchAt

theorem applies (d : Base ctx w η p src r) :
    Sweep.AppliesAt w r.Fits r.sort r.source z ↔ ∃ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var ∧
      w.M.denotes ν r.lhs z ∧ (w.choice Point.blocking.key = "applied-blocks" ∨
        Inhabits (w.M.denotes ν r.blocker)) := by
  constructor
  · rintro ⟨σ, ν, fits, matched, blocks⟩
    obtain ⟨μ, sorted, left, obs⟩ := d.unpack fits matched
    exact ⟨μ, sorted, left, blocks.imp id (fun ⟨y, hy⟩ => ⟨y, obs.blocker y hy⟩)⟩
  · rintro ⟨ν, sorted, left, blocks⟩
    obtain ⟨μ, matched, obs⟩ := d.toMatch sorted left
    rw [← obs.blocker] at blocks
    exact ⟨_, μ, r.fits_env, matched, blocks⟩

theorem empty (d : Base ctx w η p src r)
    (absent : ∀ z, w.M.denotes η src z → ¬ Sweep.AppliesAt w r.Fits r.sort r.source z) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨.bot r.sort, .bot r.sort⟩ := by
  have ty : w.sig.sortOK [] r.sort = true := by rw [d.sig]; exact d.ty
  refine ⟨(Sweep.Domain.bot ty).checked, (Sweep.Domain.bot ty).checked, ?_, ?_, ?_⟩
  · intro z rem
    exact ⟨False.elim, fun h => False.elim (absent z ((d.rem z).mpr rem) h)⟩
  · intro y
    refine ⟨False.elim, ?_⟩
    rintro ⟨z, _, _, rem, applies, _⟩
    exact absent z ((d.rem z).mpr rem) applies
  · intro z σ ρ hz en fits matched y _ hy _
    exact False.elim (absent z ((d.rem z).mpr ⟨hz, en.2⟩)
      ⟨σ, ρ, fits, matched, .inr ⟨y, beforeEnsures_includes _ σ ρ _ y hy⟩⟩)

end Base
end KoreLean.Exec.Contribution

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {M : Model} {η : Valuation M} {s t : KSort} {p q : Pat} {h : Head}

theorem narrow_spec (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var) :
    ∀ (n : Nat) (s : KSort) (p : Pat), Checked ctx.sig [] s p →
      (∃ t, Checked ctx.sig [] t (ctx.narrow n p)) ∧
        (Inhabits (M.denotes η p) ↔ Inhabits (M.denotes η (ctx.narrow n p))) := by
  intro n
  induction n with
  | zero =>
    intro s p hp
    rw [Context.narrow]
    exact ⟨⟨s, hp⟩, Iff.rfl⟩
  | succ n ih =>
    intro s p hp
    by_cases shape : ∃ h q, p = .app h [q]
    · obtain ⟨h, q, rfl⟩ := shape
      simp only [Context.narrow]
      split
      next total =>
        obtain ⟨t, _, _, hq⟩ := unary_parts hp
        obtain ⟨typed, same⟩ := ih t q hq
        refine ⟨typed, Iff.trans ?_ same⟩
        constructor
        · rintro ⟨y, hy⟩
          obtain ⟨a, ha, _⟩ := Model.app_unary.mp hy
          exact ⟨a, ha⟩
        · exact total_unary b sorted hp total
      next => exact ⟨⟨s, hp⟩, Iff.rfl⟩
    · rw [Context.narrow]
      · exact ⟨⟨s, hp⟩, Iff.rfl⟩
      · intro h q eq
        exact shape ⟨h, q, eq⟩

theorem reachable_spec (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var)
    (ty : ctx.sig.sortOK [] s = true) (hp : Checked ctx.sig [] s p) :
    Checked ctx.sig [] s (ctx.reachable s p) ∧
      ∀ y, M.denotes η (ctx.reachable s p) y ↔
        M.carrier (s.subst KSort.var) y ∧ Inhabits (M.denotes η p) := by
  obtain ⟨⟨t, hq⟩, same⟩ := narrow_spec b sorted Context.narrowFuel s p hp
  simp only [Context.reachable, hq.1]
  refine ⟨(Part.defined ctx (b.sort t _ hq) ty (.self hq)).checked, ?_⟩
  intro y
  rw [same]
  exact defined_iff (ctx := ctx) (σ := KSort.var) (ρ := η) (b.inhabited η sorted _ hq.2) t s y

theorem narrow_support : ∀ (n : Nat) (p : Pat), ∀ x ∈ (ctx.narrow n p).freeVars, x ∈ p.freeVars := by
  intro n
  induction n with
  | zero =>
    intro p x hx
    rw [Context.narrow] at hx
    exact hx
  | succ n ih =>
    intro p x hx
    by_cases shape : ∃ h q, p = .app h [q]
    · obtain ⟨h, q, rfl⟩ := shape
      simp only [Context.narrow] at hx
      split at hx
      · have inner := ih q x hx
        rw [Pat.freeVars_app]
        simpa using inner
      · exact hx
    · rw [Context.narrow] at hx
      · exact hx
      · intro h q eq
        exact shape ⟨h, q, eq⟩

theorem reachable_support (s : KSort) (p : Pat) :
    ∀ x ∈ (ctx.reachable s p).freeVars, x ∈ p.freeVars := by
  intro x hx
  unfold Context.reachable at hx
  dsimp only at hx
  have within : ∀ (a : KSort) (q : Pat), (∀ y ∈ q.freeVars, y ∈ p.freeVars) →
      x ∈ (ctx.defined a s q).freeVars → x ∈ p.freeVars := by
    intro a q sub mem
    unfold Context.defined at mem
    split at mem
    · cases mem
    · split at mem
      · cases mem
      · have inner : x ∈ q.freeVars ++ [] := mem
        rw [List.append_nil] at inner
        exact sub x inner
  split at hx
  · exact within _ _ (narrow_support _ p) hx
  · exact within _ _ (fun _ h => h) hx

end KoreLean.Exec.Contribution

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src g pre : Pat} {r : Schemas.Instance}
  {env : Bindings} {domain : Pat}

def Allows (w : Frame) (ν : Valuation w.M) (pre : Pat) : Prop :=
  w.choice Point.blocking.key = "applied-blocks" ∨ Inhabits (w.M.denotes ν pre)

/-- The blocker is a predicate evaluated at a source element, and may
    depend on the substituted rule valuation. -/
theorem Base.blocker (d : Base ctx w η p src r)
    (hp : Checked ctx.sig [] r.sort pre) (hit : ctx.blocker r.sort pre = .ok g) :
    Part ctx.sig r.sort pre.freeVars g ∧ ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var →
      ∀ z, w.M.denotes η src z → (w.M.denotes ρ g z ↔ Allows w ρ pre) := by
  have inside := (d.basis.sorted d.sorted d.scope).inside
  unfold Context.blocker at hit
  split at hit
  next total =>
    cases hit
    exact ⟨Part.top d.ty, fun ρ sorted z hz =>
      ⟨fun _ => .inr (d.basis.inhabited ρ sorted pre hp.2 total), fun _ => inside z hz⟩⟩
  next =>
    cases choice : selected ctx.readings Point.blocking with
    | none => simp [choice] at hit
    | some v =>
      have known := d.reads.of_selected choice
      simp only [choice] at hit
      split at hit
      next applied =>
        cases hit
        exact ⟨Part.top d.ty, fun _ _ z hz =>
          ⟨fun _ => .inl (known.trans applied), fun _ => inside z hz⟩⟩
      next other =>
        split at hit
        · cases hit
          have plain : ∀ q : Pat, Checked ctx.sig [] r.sort q →
              Part ctx.sig r.sort q.freeVars (ctx.reachable r.sort q) ∧
              ∀ ρ : Valuation w.M, ρ.Sorted ctx.sig KSort.var →
                ∀ z, w.M.denotes η src z →
                  (w.M.denotes ρ (ctx.reachable r.sort q) z ↔ Allows w ρ q) := by
            intro q hq
            refine ⟨⟨(reachable_spec (M := w.M) (η := η) d.basis d.sorted d.ty hq).1,
              reachable_support _ q⟩, ?_⟩
            intro ρ sorted z hz
            refine ((reachable_spec d.basis sorted d.ty hq).2 z).trans ?_
            exact ⟨fun h => .inr h.2, fun h => ⟨inside z hz,
              Or.resolve_left h (fun yes => other (known.symm.trans yes))⟩⟩
          unfold Context.alive
          split
          next t q c _ =>
            split
            next ok =>
              simp only [Bool.and_eq_true, beq_iff_eq] at ok
              obtain ⟨⟨sort, pred⟩, value⟩ := ok
              subst t
              obtain ⟨hq, hc⟩ := hp.binary
              refine ⟨⟨hc, fun x hx => ?_⟩, ?_⟩
              · change x ∈ q.freeVars ++ (c.freeVars ++ [])
                exact List.mem_append_right _ (List.mem_append_left _ hx)
              · intro ρ sorted z hz
                have here := inside z hz
                constructor
                · intro holds
                  obtain ⟨y, hy⟩ := d.basis.inhabited ρ sorted q hq.2 value
                  have there := (d.basis.sorted sorted hq).inside y hy
                  exact .inr ⟨y, hy, (predicate_uniform c hc pred ρ y z there here).mpr holds⟩
                · intro allowed
                  obtain ⟨y, hy, cond⟩ :=
                    Or.resolve_left allowed (fun yes => other (known.symm.trans yes))
                  have there := (d.basis.sorted sorted hq).inside y hy
                  exact (predicate_uniform c hc pred ρ y z there here).mp cond
            · exact plain _ hp
          · exact plain _ hp
        · contradiction

abbrev vars (r : Schemas.Instance) := r.freeVars

/-- Keep the precondition and the full RHS distinct. Stripping an ensures
    clause can create a blocker without creating a successor. -/
structure Guarded (ctx : Context) (w : Frame) (η : Valuation w.M)
    (src : Pat) (r : Schemas.Instance) (env : Bindings) (a : Pat) : Prop where
  bindings : Match.Substitution ctx env
  part : Part ctx.sig r.sort (vars r) a
  force : ∀ ν : Valuation w.M, ν.Sorted ctx.sig KSort.var →
    ∀ z, w.M.denotes η src z → w.M.denotes ν r.lhs z → Match.Fits ν env
  exactAt : ∀ ρ ν : Valuation w.M, ρ.Sorted ctx.sig KSort.var → ν.Sorted ctx.sig KSort.var →
    ρ.WithTerms ν (fun x => env.lookup x) → ∀ z, w.M.denotes η src z →
    (w.M.denotes ρ a z ↔ w.M.denotes ν r.lhs z ∧ Allows w ν r.blocker)

theorem Setup.guarded (d : Setup ctx w η p src r)
    (spec : Match.Specialized ctx w.M r.sort src r.lhs env domain)
    (hit : ctx.blocker r.sort (ctx.applyBindings env r.blocker) = .ok g) :
    Guarded ctx w η src r env (ctx.both r.sort domain g) := by
  have subst := spec.bindings.part d.norm d.pre
  obtain ⟨guardPart, guardMeaning⟩ := d.blocker subst.checked hit
  have hd : Part ctx.sig r.sort (vars r) domain :=
    widen spec.domain (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))
  have hg : Part ctx.sig r.sort (vars r) g :=
    widen guardPart (fun x h => List.mem_append_right _ (subst.support x h))
  refine ⟨spec.bindings, Part.both ctx d.ty hd hg, ?_, ?_⟩
  · intro ν hν z hz
    exact spec.force ν hν z (by rw [d.fixed ν]; exact hz)
  · intro ρ ν hρ hν assigned z hz
    have hz' : w.M.denotes ν src z := by rw [d.fixed ν]; exact hz
    rw [both_meaning d.basis d.sep hρ hd.checked hg.checked z,
      spec.exactAt ρ ν hρ hν assigned z hz', guardMeaning ρ hρ z hz]
    unfold Allows
    rw [spec.bindings.meaning d.norm d.pre hρ assigned]

theorem Setup.no_domain (d : Setup ctx w η p src r)
    (spec : Match.Specialized ctx w.M r.sort src r.lhs env domain)
    (dead : isBot (ctx.both r.sort src domain) = true) :
    Sweep.Share w r.sort η p r.source r.Fits ⟨.bot r.sort, .bot r.sort⟩ := by
  apply d.empty
  intro z hz applies
  obtain ⟨ν, sorted, left, _⟩ := d.applies.mp applies
  have here : w.M.denotes ν src z := by rw [d.fixed ν]; exact hz
  have fit := spec.force ν sorted z here left
  have dom := (spec.exactAt ν ν sorted sorted fit.assigned z here).mpr left
  exact bot_empty dead z ((both_meaning d.basis d.sep sorted d.source.checked
    spec.domain.checked z).mpr ⟨here, dom⟩)

end KoreLean.Exec.Contribution

namespace KoreLean.Exec

open Bindings

variable {M : Model} {η μ : Valuation M}

mutual
  /-- Without binders, substituting terms that take the values of the
      variables they replace moves the valuation instead. -/
  theorem denote_plug (θ : Var → Option Pat) (p : Pat) (plain : Context.flat p = true)
      (values : ∀ x ∈ p.freeVars, ∃ t, θ x = some t ∧
        M.denote KSort.var η t = M.denote KSort.var μ (.var x)) :
      M.denote KSort.var η (p.subst KSort.var θ) = M.denote KSort.var μ p := by
    cases p with
    | var x =>
      obtain ⟨t, found, same⟩ := values x (by simp [Pat.freeVars, Pat.fold])
      simp only [Pat.subst, found, Option.getD_some]
      exact same
    | lit _ | bot _ => rfl
    | top _ | dv _ _ => simp only [Pat.subst, Model.denote, KSort.subst_id]
    | app h ps =>
      have flats := ((Pat.every_app_iff _ h ps).mp plain).2
      rw [Pat.freeVars_app] at values
      have ih := denote_plugArgs θ ps flats fun q hq x hx =>
        values x (List.mem_flatten.mpr ⟨q.freeVars, List.mem_map.mpr ⟨q, hq, rfl⟩, hx⟩)
      simp only [Pat.subst, Model.denote, Head.subst_id, ih]
    | un _ _ p | test _ _ _ p =>
      simp only [Context.flat, Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.true_and] at plain
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      have ih := denote_plug θ p plain values
      simp only [Pat.subst, Model.denote, KSort.subst_id, ih]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [Context.flat, Pat.every, Pat.fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.true_and, Bool.and_eq_true] at plain
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at values
      have first := denote_plug θ p plain.1 fun x hx => values x (List.mem_append_left _ hx)
      have second := denote_plug θ q plain.2 fun x hx => values x (List.mem_append_right _ hx)
      simp only [Pat.subst, Model.denote, KSort.subst_id, first, second]
    | bind _ _ _ _ => simp [Context.flat, Pat.every, Pat.fold] at plain

  theorem denote_plugArgs (θ : Var → Option Pat) (ps : List Pat)
      (plain : ∀ p ∈ ps, Context.flat p = true)
      (values : ∀ p ∈ ps, ∀ x ∈ p.freeVars, ∃ t, θ x = some t ∧
        M.denote KSort.var η t = M.denote KSort.var μ (.var x)) :
      M.denoteArgs KSort.var η (Pat.substList KSort.var θ ps) = M.denoteArgs KSort.var μ ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have first := denote_plug θ p (plain p (.head _)) (values p (.head _))
      have rest := denote_plugArgs θ ps (fun q hq => plain q (.tail _ hq))
        (fun q hq => values q (.tail _ hq))
      simp only [Pat.substList, Model.denoteArgs, first, rest]
end

namespace Contribution
open Guards Normalize Builtin.CheckedCall

variable {ctx : Context} {w : Frame} {s : KSort} {p q : Pat}

theorem realizeBindings (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var)
    (env : Bindings) (vs : List Var)
    (ok : ctx.valueBindings env vs = true) :
    ∃ ν : Valuation M, ν.Sorted ctx.sig KSort.var ∧ ∀ x ∈ vs, ∃ t, env.lookup x = some t ∧
      M.denote KSort.var η t = M.denote KSort.var ν (.var x) := by
  classical
  unfold Context.valueBindings at ok
  have pick : ∀ x : Var, ∃ z, (ctx.sig.sortOK [] (x.ty.subst KSort.var) = true →
      M.carrier (x.ty.subst KSort.var) z) ∧ (x ∈ vs → x.isSet = false ∧
        ∃ t, env.lookup x = some t ∧ M.denotes η t = fun y => y = z) := by
    intro x
    by_cases mem : x ∈ vs
    · obtain ⟨t, h, checks⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp ok x mem)
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at checks
      obtain ⟨⟨⟨elem, one⟩, ty⟩, nodes⟩ := checks
      obtain ⟨z, same⟩ := b.single η sorted t nodes one
      exact ⟨z, fun _ => (b.sorted sorted ⟨ty, nodes⟩).inside z ((same z).mpr rfl),
        fun _ => ⟨elem, t, h, funext (fun y => propext (same y))⟩⟩
    · exact ⟨η.elem x, fun ty => (sorted x ty).1, fun h => (mem h).elim⟩
  let ν : Valuation M := ⟨fun x => Classical.choose (pick x), η.sets⟩
  refine ⟨ν, fun x h => ⟨(Classical.choose_spec (pick x)).1 h, (sorted x h).2⟩, ?_⟩
  intro x mem
  obtain ⟨elem, t, h, eq⟩ := (Classical.choose_spec (pick x)).2 mem
  exact ⟨t, h, by simp only [Model.denote, elem, Bool.false_eq_true, ↓reduceIte]; exact eq⟩

theorem excludesPair (b : Basis ctx w.M) (law : w.Lawful) (sig : w.sig = ctx.sig)
    {ρ : Valuation w.M} (sorted : ρ.Sorted ctx.sig KSort.var)
    (hit : ctx.sig.axioms.any (ctx.excludesPair p q) = true) :
    ¬ SameRegion (w.M.denotes ρ p) (w.M.denotes ρ q) := by
  obtain ⟨f, mem, test⟩ := List.any_eq_true.mp hit
  unfold Context.excludesPair at test
  split at test
  next t u v a d body =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at test
    obtain ⟨⟨⟨⟨⟨⟨rfl, params⟩, ty⟩, fa⟩, fd⟩, found⟩, fact⟩ := test
    obtain ⟨env, _, checks⟩ := (Option.any_eq_true _ _).mp found
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    obtain ⟨⟨ok, rfl⟩, rfl⟩ := checks
    obtain ⟨ν, hν, vals⟩ := realizeBindings b sorted env _ ok
    rw [← sig] at mem fact ty hν
    obtain ⟨z, hz⟩ := law.text.sorted.nonempty _ ty
    have h := law.text.fact f mem fact _ (by rw [body]; rfl)
      KSort.var (by simp [GroundEnv, params]) ν hν z (by rwa [KSort.subst_id])
    simp only [body, Model.denote, Model.unary, Model.compareRegion, KSort.subst_id] at h
    rw [Model.denotes, Model.denotes,
      denote_plug _ _ fa (fun x hx => vals x (List.mem_append_left _ hx)),
      denote_plug _ _ fd (fun x hx => vals x (List.mem_append_right _ hx))]
    exact fun eq => h.2 ⟨hz, eq⟩
  · contradiction

theorem resolveGuard (b : Basis ctx w.M) (law : w.Lawful) (sig : w.sig = ctx.sig) :
    Preserves ctx.sig w.M ctx.resolveGuard := by
  intro t p hp
  unfold Context.resolveGuard
  split
  next u a v x y =>
    split
    next found =>
      have eq : u = t := Option.some.inj hp.1
      subst u
      refine ⟨(Part.top (vs := []) (b.sort _ _ hp)).checked, ?_, ?_⟩
      · simp [Pat.freeVars, Pat.fold]
      intro ρ hρ
      funext z
      apply propext
      simp only [Model.denotes, Model.denote, Model.unary, Model.compareRegion]
      refine ⟨And.left, fun hz => ⟨hz, fun eq => ?_⟩⟩
      rcases Bool.or_eq_true_iff.mp found with direct | rev
      · exact excludesPair b law sig hρ direct eq.2
      · exact excludesPair b law sig hρ rev (fun u => (eq.2 u).symm)
    · exact .refl hp
  · exact .refl hp

end Contribution
end KoreLean.Exec
