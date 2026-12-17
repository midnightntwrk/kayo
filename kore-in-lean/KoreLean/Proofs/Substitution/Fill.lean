import KoreLean.Proofs.Substitution.Bindings
import KoreLean.Proofs.Monotone.Denotation
import KoreLean.Proofs.Match.Tree
import KoreLean.Schemas.Family
import KoreLean.Schemas.Fill

namespace KoreLean.Schemas

structure Within (M : Model) (σ : SortEnv) (r : Rule) (i : Instance)
    (η ρ : Valuation M) : Prop where
  rhs : Included (M.denote σ η r.rhs) (M.denotes ρ i.rhs)
  blocker : Included (M.denote σ η (beforeEnsures r.post r.rhs)) (M.denotes ρ i.blocker)

/-- A row answers for its source rule at the assignments it fits. -/
structure Realizes (w : Frame) (i : Instance) : Prop where
  recover : ∀ (ρ : Valuation w.M) (x : w.M.Val), ρ.Sorted w.sig KSort.var →
    w.M.denotes ρ i.lhs x →
    ∃ η : Valuation w.M, w.MatchAt i.sort i.source i.env η x ∧
      Observes w.M i.env i.source i η ρ
  emit : ∀ (σ : SortEnv) (η : Valuation w.M) (x : w.M.Val), i.Fits σ →
    w.MatchAt i.sort i.source σ η x →
    ∃ ρ : Valuation w.M, ρ.Sorted w.sig KSort.var ∧ w.M.denotes ρ i.lhs x ∧
      Within w.M σ i.source i η ρ

variable {w : Frame} {sig : Signature} {M : Model} {i j : Instance} {x : Var} {up : Bool}
  {ρ : Valuation M} {p : Pat}

theorem Member.realizes {t : KSort} {req : Request} (m : Member w.sig t i)
    (valid : P1.Answerable req) (scope : w.sig = req.signature) : Realizes w i := by
  have ty := m.sort
  subst ty
  have same := m.env
  refine ⟨?_, ?_⟩
  · intro ρ x sorted hit
    rw [same]
    exact m.recover sorted hit
  · intro σ η x fits matched
    unfold Instance.Fits at fits
    rw [same] at fits
    obtain ⟨ρ, sorted, hit, obs⟩ := m.emit valid scope matched fits
    refine ⟨ρ, sorted, hit, ?_, ?_⟩
    · rw [obs.rhs]
      exact fun _ h => h
    · rw [obs.blocker]
      exact fun _ h => h

def raised (ρ : Valuation M) (x : Var) (up : Bool) : Valuation M :=
  ρ.putSet x (M.denotes ρ (hole x up))

theorem hole_fixed (ρ η : Valuation M) (x : Var) (up : Bool) :
    M.denote KSort.var ρ (hole x up) = M.denote KSort.var η (hole x up) := by
  cases up <;> rfl

theorem raised_terms (ρ : Valuation M) (set : x.isSet = true) :
    ρ.WithTerms (raised ρ x up) (plugging x up) := by
  intro y
  unfold Valuation.ReplacesAt
  by_cases same : y = x
  · subst y
    have found : plugging x up x = some (hole x up) := ite_eq_left rfl
    rw [found]
    intro ξ
    rw [SortEnv.thenSubst_id, hole_fixed ξ ρ]
    simp [Model.denote, set, raised, Valuation.putSet, Model.denotes]
  · have found : plugging x up y = none := ite_eq_right same
    rw [found, SortEnv.thenSubst_id, Var.subst_id]
    exact (Model.denote_var_putSet_other KSort.var ρ same _).symm

theorem plug_denotes (ρ : Valuation M) (set : x.isSet = true) (kind : p.binderKinds = true) :
    M.denotes ρ (plug x up p) = M.denotes (raised ρ x up) p :=
  (raised_terms ρ set).denotes kind

theorem raised_sorted (sorted : ρ.Sorted sig KSort.var) :
    (raised ρ x up).Sorted sig KSort.var := by
  intro y ok
  have old := sorted y ok
  refine ⟨old.1, ?_⟩
  by_cases same : y = x
  · subst y
    have value : (raised ρ x up).sets x = M.denotes ρ (hole x up) := by
      simp [raised, Valuation.putSet]
    rw [value]
    cases up
    · exact fun _ h => h.elim
    · exact fun _ h => h
  · have value : (raised ρ x up).sets y = ρ.sets y := by
      simp [raised, Valuation.putSet, same]
    rw [value]
    exact old.2

theorem raised_ordered (sorted : ρ.Sorted sig KSort.var) (ty : sig.sortOK [] x.ty = true) :
    Valuation.Ordered x up ρ (raised ρ x up) := by
  have value : (raised ρ x up).sets x = M.denotes ρ (hole x up) := by
    simp [raised, Valuation.putSet]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro y ne
    simp [raised, Valuation.putSet, ne]
  · intro pos
    subst pos
    rw [value]
    exact (sorted x (by rw [KSort.subst_id]; exact ty)).2
  · intro neg
    subst neg
    rw [value]
    exact fun _ h => h.elim

theorem plug_includes (sorted : ρ.Sorted sig KSort.var) (ty : sig.sortOK [] x.ty = true)
    (set : x.isSet = true) (kind : p.binderKinds = true)
    (ok : (p.polarity x).permits up = true) :
    Included (M.denotes ρ p) (M.denotes ρ (plug x up p)) := by
  rw [plug_denotes ρ set kind]
  exact Model.included_of_polarity KSort.var x up ρ _ p (raised_ordered sorted ty) ok

theorem Realizes.plug (real : Realizes w i) (left : i.lhs.binderKinds = true)
    (right : i.rhs.binderKinds = true) (pre : i.blocker.binderKinds = true)
    (ty : w.sig.sortOK [] x.ty = true) (set : x.isSet = true)
    (ok : i.permits x up = true) : Realizes w (i.plug x up) := by
  simp only [Instance.permits, Bool.and_eq_true] at ok
  refine ⟨?_, ?_⟩
  · intro ρ z sorted hit
    change w.M.denotes ρ (Schemas.plug x up i.lhs) z at hit
    rw [plug_denotes ρ set left] at hit
    obtain ⟨η, matched, obs⟩ := real.recover _ z (raised_sorted sorted) hit
    exact ⟨η, matched, obs.lhs.trans (plug_denotes ρ set left).symm,
      obs.rhs.trans (plug_denotes ρ set right).symm,
      obs.blocker.trans (plug_denotes ρ set pre).symm⟩
  · intro σ η z fits matched
    obtain ⟨ρ, sorted, hit, inside⟩ := real.emit σ η z fits matched
    exact ⟨ρ, sorted, plug_includes sorted ty set left ok.1.1 z hit,
      fun y hy => plug_includes sorted ty set right ok.1.2 y (inside.rhs y hy),
      fun y hy => plug_includes sorted ty set pre ok.2 y (inside.blocker y hy)⟩

def Typed (sig : Signature) (i : Instance) : Prop :=
  Exec.Guards.Checked sig [] i.sort i.lhs ∧ Exec.Guards.Checked sig [] i.sort i.rhs ∧ Exec.Guards.Checked sig [] i.sort i.blocker

theorem hole_checked (ty : sig.sortOK [] x.ty = true) : Exec.Guards.Checked sig [] x.ty (hole x up) := by
  cases up <;>
    simp [hole, Exec.Guards.Checked, Signature.result?, Pat.annotatedSort?, Pat.every, Pat.fold, P1.nodeOK,
      Pat.localSorts, ty]

theorem plugging_typed (ty : sig.sortOK [] x.ty = true) :
    Exec.TypedTerms sig (plugging x up) := by
  intro y q hit
  unfold plugging at hit
  split at hit
  next same =>
    cases hit
    subst y
    exact hole_checked ty
  · contradiction

theorem Typed.free (typed : Typed sig i) (free : x ∈ i.freeVars) :
    sig.sortOK [] x.ty = true := by
  simp only [Instance.freeVars, List.mem_append] at free
  rcases free with (h | h) | h
  · exact P1.sortOK_of_free typed.1.2 x h
  · exact P1.sortOK_of_free typed.2.1.2 x h
  · exact P1.sortOK_of_free typed.2.2.2 x h

theorem Typed.plug (typed : Typed sig i) (ty : sig.sortOK [] x.ty = true) :
    Typed sig (i.plug x up) :=
  ⟨(plugging_typed ty).substitute typed.1, (plugging_typed ty).substitute typed.2.1,
    (plugging_typed ty).substitute typed.2.2⟩

theorem Fills.typed (h : Fills i j) (typed : Typed sig i) : Typed sig j := by
  induction h with
  | same => exact typed
  | step x up free set ok rest ih => exact ih (typed.plug (typed.free free))

theorem Fills.realizes (h : Fills i j) (typed : Typed w.sig i) (real : Realizes w i) :
    Realizes w j := by
  induction h with
  | same => exact real
  | step x up free set ok rest ih =>
    have ty := typed.free free
    exact ih (typed.plug ty) (real.plug (P1.binderKinds_of_nodes typed.1.2)
      (P1.binderKinds_of_nodes typed.2.1.2) (P1.binderKinds_of_nodes typed.2.2.2) ty set ok)

end KoreLean.Schemas
