import KoreLean.Proofs.Generated.TokenDecision
import KoreLean.Registry.Witness

/-! Exact consequences of t440 for static, unopposed signatures without
    sort hooks or marked constructors. Necessity is witnessed by models
    of the whole input, including all its rewrite rules. -/

namespace KoreLean.TokenModel

open Builtin
open TermModel (Term)

structure Profile (x : Request) : Prop where
  valid : P1.Answerable x
  legal : Registry.Valid Registry.parameters x.readings
  clear : unopposed x.signature = true
  static : GeneratedModel.staticRules x.signature = true
  hooks : noSortHooks x.signature = true
  constructors : SingletonModel.noConstructors x.signature = true

def single (rs : Readings) : Prop :=
  selected rs Text.tokenPoint = some "distinct-elements" ∨
  selected rs Text.tokenPoint = some "every-string-one-element"

def separate (rs : Readings) : Prop :=
  selected rs Text.tokenPoint = some "distinct-elements" ∨
  selected rs Text.tokenPoint = some "distinct-texts"

variable {x : Request} {c : Choice} {s : KSort} {rs : Readings}

theorem Profile.checked (h : Profile x) : model? Registry.parameters x = some true := by
  have pass : supports Registry.parameters x = true :=
    decide_eq_true_iff.mpr ⟨h.hooks, h.clear, h.static, (P1.refusal_none _).mpr h.valid,
      .inl h.constructors⟩
  have sat := Registry.satisfiable_iff.mpr h.legal.has_assignment
  simp [model?, pass, sat]

/-- A completion that adds neither law when t440 is absent.
    The witness is independent of registry order and default policy. -/
private theorem minimal (h : Registry.Valid Registry.parameters rs) :
    ∃ c, ExtendsReadings c rs ∧ Registry.Admissible Registry.parameters c ∧
      (Text.oneToken c → single rs) ∧
      ((c Text.tokenPoint.key = "distinct-texts" ∨ c Text.tokenPoint.key = "distinct-elements") →
        separate rs) := by
  obtain ⟨c, ext, allowed⟩ := h.has_assignment
  cases choice : selected rs Text.tokenPoint with
  | some r =>
    have fixed := ext.of_selected choice
    exact ⟨c, ext, allowed, by simp [Text.oneToken, single, fixed, choice],
      by simp [separate, fixed, choice, or_comm]⟩
  | none =>
    have legal : Registry.Allowed Registry.parameters Text.tokenPoint.key "unconstrained" :=
      Registry.allows_iff.mp (by decide +kernel)
    let d : Choice := fun key => if key = Text.tokenPoint.key then "unconstrained" else c key
    refine ⟨d, ?_, ?_, ?_, ?_⟩
    · intro k v mem
      have ne : k ≠ Text.tokenPoint.key := by
        rintro rfl
        have bad : some v = none := (h.lookup.mpr mem).symm.trans choice
        contradiction
      exact (ite_eq_right ne).trans (ext k v mem)
    · intro p hp
      by_cases eq : p.point.key = Text.tokenPoint.key
      · obtain ⟨q, hq, key, alt⟩ := legal
        have same := Registry.by_key Registry.distinct_keys hq hp (key.trans eq.symm)
        subst q
        simpa only [d, ite_eq_left eq] using alt
      · simpa only [d, ite_eq_right eq] using allowed p hp
    · intro mode
      have bad : ¬Text.oneToken d := by simp [Text.oneToken, d]
      contradiction
    · simp [d]

private def empty : Literals := fun _ _ _ => False
private def together : Literals := fun _ _ z => Term.extra = z
private def double : Literals := fun s t z =>
  Term.token s t = z ∨ Term.node ⟨t, [s]⟩ [] = z

private theorem empty_ok (h : ¬Text.oneToken c) : Interpretation c empty :=
  ⟨fun one => False.elim (h one), fun _ _ _ _ _ a => False.elim a⟩

private theorem together_ok
    (h : ¬(c Text.tokenPoint.key = "distinct-texts" ∨ c Text.tokenPoint.key = "distinct-elements")) :
    Interpretation c together :=
  ⟨fun _ _ _ => ⟨Term.extra, fun _ => Iff.rfl⟩, fun sep => False.elim (h sep)⟩

private theorem double_ok (h : ¬Text.oneToken c) : Interpretation c double where
  element := fun one => False.elim (h one)
  apart := by
    rintro _ s t u z (rfl | rfl) (eq | eq) <;> cases eq <;> rfl

abbrev standard (priority : Choice → Formula → Option Nat) :=
  Backend.runtime.registryStandard Registry.parameters priority

variable (priority : Choice → Formula → Option Nat)

private theorem Profile.frame (h : Profile x) (ext : ExtendsReadings c x.readings)
    (ok : Registry.Admissible Registry.parameters c) {v : Literals} (model : Interpretation c v) :
    (base (standard priority) x.signature c v).maximal.Realizes (standard priority) x := by
  refine realizes priority h.valid.1 h.clear h.static
    (noSortHooks_sound (h.valid.1.requestPresents x) h.hooks) ?_ ext ok model
  rintro f ⟨d, decl, marked⟩
  have off := List.all_eq_true.mp h.constructors d decl.1
  simp [marked] at off

private theorem laws {w : Frame} (hw : w.Realizes (standard priority) x) :
    Text.TokenLaws x.signature w.choice w.M := by
  have b : Backend.runtime.Supports (standard priority) := fun _ _ _ h => h
  exact Backend.runtime_sound.hookless (b.laws hw)

private theorem element {w : Frame} (hw : w.Realizes (standard priority) x)
    (mark : Text.hookless x.signature s = true) (one : single x.readings) (t : String) :
    Inhabits (w.M.token s t) ∧ AtMostOne (w.M.token s t) := by
  have mode : Text.oneToken w.choice :=
    one.imp (fun eq => hw.2.2.1.of_selected eq) (fun eq => hw.2.2.1.of_selected eq)
  obtain ⟨ops⟩ := (laws priority hw).token mode s mark
  exact ⟨⟨_, (ops.literal t _).mpr rfl⟩,
    fun a b ha hb => ((ops.literal t a).mp ha).symm.trans ((ops.literal t b).mp hb)⟩

/-- For each spelling, an empty interpretation and a two-valued one
    both satisfy all rewrite obligations when the lower bound is absent.
    Thus the upper and lower bounds have the same exact input test. -/
theorem Profile.cardinality (h : Profile x) (mark : Text.hookless x.signature s = true)
    (t : String) :
    ((∀ w : Frame, w.Realizes (standard priority) x → Inhabits (w.M.token s t)) ↔
      single x.readings) ∧
    ((∀ w : Frame, w.Realizes (standard priority) x → AtMostOne (w.M.token s t)) ↔
      single x.readings) := by
  obtain ⟨c, ext, allowed, one, _⟩ := minimal h.legal
  refine ⟨⟨?_, fun mode _ hw => (element priority hw mark mode t).1⟩,
    ⟨?_, fun mode _ hw => (element priority hw mark mode t).2⟩⟩
  · intro all
    refine Classical.byContradiction fun miss => ?_
    obtain ⟨_, bad⟩ := all _ (h.frame priority ext allowed (empty_ok (mt one miss)))
    exact bad
  · intro all
    refine Classical.byContradiction fun miss => ?_
    have unique := all _ (h.frame priority ext allowed (double_ok (mt one miss)))
    have eq : Term.token s t = Term.node ⟨t, [s]⟩ [] :=
      unique _ _ (.inl rfl) (.inr rfl)
    contradiction

theorem Profile.disjoint (h : Profile x) (mark : Text.hookless x.signature s = true)
    {t u : String} (ne : t ≠ u) :
    (∀ w : Frame, w.Realizes (standard priority) x → ∀ z,
      w.M.token s t z → ¬w.M.token s u z) ↔ separate x.readings := by
  constructor
  · intro all
    refine Classical.byContradiction fun miss => ?_
    obtain ⟨c, ext, allowed, _, sep⟩ := minimal h.legal
    exact all _ (h.frame priority ext allowed (together_ok (mt sep miss))) Term.extra rfl rfl
  · intro mode w hw z ht hu
    apply ne
    exact (laws priority hw).apart
      (Or.symm (mode.imp (fun eq => hw.2.2.1.of_selected eq) (fun eq => hw.2.2.1.of_selected eq)))
      s mark t u z ht hu

/-- Even distinct-elements does not require a surjection onto the sort. -/
theorem Profile.extra (h : Profile x) (s : KSort) :
    ∃ w : Frame, w.Realizes (standard priority) x ∧
      ∃ z, w.M.carrier s z ∧ ∀ t, ¬w.M.token s t z := by
  obtain ⟨c, ext, allowed⟩ := h.legal.has_assignment
  refine ⟨_, h.frame priority ext allowed (fresh_ok c), Term.extra, trivial, ?_⟩
  intro t eq
  change Term.token s t = Term.extra at eq
  contradiction

/-- One frame witnesses both bounds and separation simultaneously,
    even when they do not follow in every frame. -/
theorem Profile.faithful (h : Profile x) :
    ∃ w : Frame, w.Realizes (standard priority) x ∧
      (∀ s t, Inhabits (w.M.token s t)) ∧
      ∀ s t u z, w.M.token s t z → w.M.token s u z → t = u := by
  obtain ⟨c, ext, allowed⟩ := h.legal.has_assignment
  exact ⟨_, h.frame priority ext allowed (fresh_ok c), fun s t => ⟨Term.token s t, rfl⟩,
    fun _ _ _ _ l r => (Term.token.inj (Eq.trans l (Eq.symm r))).2⟩

/-- In the absence of separation even a constant token assignment
    realizes the text, with one common value across all sorts. -/
theorem Profile.common (h : Profile x) (weak : ¬separate x.readings) :
    ∃ w : Frame, w.Realizes (standard priority) x ∧
      ∃ z, ∀ s t, w.M.token s t z := by
  obtain ⟨c, ext, allowed, _, sep⟩ := minimal h.legal
  exact ⟨_, h.frame priority ext allowed (together_ok (mt sep weak)), Term.extra,
    fun _ _ => rfl⟩

end KoreLean.TokenModel
