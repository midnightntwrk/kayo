import KoreLean.Rulings.Gaps
import KoreLean.Rulings.Values
import KoreLean.Proofs.Diagnostic.Search
import KoreLean.Proofs.Results
import KoreLean.Boundary
import KoreLean.Proofs.Alternatives

namespace KoreLean.Rulings

open Exec

abbrev Judgments := Request → List Point → List Pat → Prop

inductive Applicable
    (b : Backend) (std : Standard)
    (x : Request) : String → Prop where

  | search
      (id : String)
      (valid : P1.Answerable x)
      (clear : Exec.inconsistent? x.signature = none)
      (issued :
        Exec.Issued (b.host x) x (.unsupported id)) :
      Applicable b std x id

  | gap
      (fs : List Pat) (id : String)
      (writes : Writable x fs)
      (exact : P2 std x fs)
      (site : Gaps.GapEvidence (b.host x) x fs id) :
      Applicable b std x id

  | inadmissible
      (bad : Registry.accepts Registry.parameters x.readings = false) :
      Applicable b std x "unsupported:readings-inadmissible"

  | silent
      (valid : P1.Answerable x)
      (clear : Exec.inconsistent? x.signature = none)
      (issued :
        Exec.Issued (b.host x) x (.unsupported "unsupported:unbuilt"))
      (site : Exec.silent (Exec.Context.make x (b.host x)) x = true) :
      Applicable b std x "unsupported:eq-silent"

  | collection
      (fs : List Pat)
      (writes : Writable x fs)
      (exact : P2 std x fs)
      (absent : fs.contains x.start = false)
      (many :
        2 ≤ (Unwritten.sorts x.signature
          ((Builtin.Equality.reader (Backend.cache x)).accept
            x.signature x.readings) fs).length) :
      Applicable b std x "unsupported:coll-unwritten"

/-- Every field used to justify an observation is fixed independently of
    the returned result. Reached points are necessarily run-specific. The
    caller supplies operational derivations separately for completeness. -/
def catalogueFor (b : Backend) (std : Standard) (rules : Judgments) : Catalogue where
  standard := std
  valid := P1.Spec.Admissible
  reason := P1.Spec.Reason
  ticket := fun x id => Registry.Ticket id ∧ Applicable b std x id
  cites := Cites
  reached := fun x p => Diagnostic.Registered p ∧ Diagnostic.Reached (b.host x) x p
  stated := Stated
  missingRole := MissingRole
  boundary := Boundary.inside
  derives := rules

variable {b : Backend} {std : Standard} {rules : Judgments} {x : Request} {e : End}

/-- At t356, even one ground unit instance excludes the diagnostic,
    independently of how many other hooks its declaration carries. -/
theorem unit_excludes_unwritable {s : KSort} (writer : UnitWriter x.signature s "LIST.unit") :
    ¬ (catalogueFor b std rules).Holds x (.unwritable s offRange) := by
  rintro ⟨_,(⟨k,entry,_,missing⟩|⟨bad,_⟩),_⟩
  case inr => contradiction
  rcases entry with (⟨bad,_⟩|⟨bad,_⟩)|⟨_,rfl⟩
  · contradiction
  · contradiction
  · exact missing writer

theorem citation {f : Formula} (h : inconsistent? x.signature = some f) :
    Cites x emptyId := by
  unfold inconsistent? at h
  exact .inl ⟨rfl, f, bottomCheck_sound (List.mem_of_find?_eq_some h) (List.find?_some h)⟩

theorem diagnostic_holds (valid : P1.Answerable x) (clear : inconsistent? x.signature = none)
    (issued : Issued (b.host x) x e) :
    (catalogueFor b std rules).Holds x (diagnostic e).answer := by
  cases Diagnostic.classify valid clear issued with
  | ticket member => exact ⟨member, .search _ valid clear issued⟩
  | query p key visit absent =>
    intro id hid
    have eq : id = p.entry := List.mem_singleton.mp hid
    exact ⟨p, eq.symm, ⟨key, visit⟩, absent⟩

theorem t1 (b : Backend) (std : Standard) (rules : Judgments) :
    Obligations.T1 (catalogueFor b std rules) b.evaluate :=
  b.t1 (catalogueFor b std rules)

private theorem pointwise (h : b.Sound) (laws : b.Supports std) (rules : Judgments)
    (x : Request) (hx : (catalogueFor b std rules).valid x) :
    ∀ a, Answers (evaluator b.host) x a → (catalogueFor b std rules).Holds x a := by
  have valid := (P1.Spec.answerable_iff x).mpr hx
  exact holds_at (k := catalogueFor b std rules) (host := b.host)
    valid (h.prepared laws valid) (fun _ => citation)
    (fun _ found => ⟨fun id listed => .inr (.inr (.inl ((refute?_found found).2 id listed))),
      refute_sound h laws valid found⟩)
    (fun clear _ => diagnostic_holds valid clear)

/-- No hypotheses on steps, citations, graph search, diagnostics or
    derivations. This theorem applies even to an empty class of models.
    Existence belongs to P3. -/
theorem t3 (h : b.Sound) (laws : b.Supports std) (rules : Judgments) :
    Obligations.T3 (catalogueFor b std rules) b.evaluate := by
  exact pointwise h laws rules

/-- The ends read from exact finals keep the obligation of the finals
    they are read from. -/
theorem t3_judged (h : b.Sound) (laws : b.Supports std) (rules : Judgments) {detect : Detector}
    (sound : Detector.Sound (catalogueFor b std rules) detect) :
    Obligations.T3 (catalogueFor b std rules) (judge detect b.host) := by
  intro x hx
  exact judged (sound x hx) (pointwise h laws rules x hx)

private theorem all_answers (k : Catalogue) (eval : Evaluator)
    (invalid : Obligations.T1 k eval) (valid : Obligations.T3 k eval)
    (unique : ∀ a d, Answers eval x a → Answers eval x d → a = d)
    (seen : Answers eval x e) : k.Holds x e := by
  by_cases hx : k.valid x
  · exact valid x hx e seen
  · obtain ⟨id, refused⟩ := (invalid x).1.mpr hx
    rw [unique _ _ seen refused]
    exact ⟨hx, (invalid x).2 id refused⟩

/-- The obligations also compose for invalid requests. Only the refusal
    branch can be observed there, and its reason must be the first failure. -/
theorem holds (h : b.Sound) (laws : b.Supports std) (rules : Judgments)
    (seen : Answers b.evaluate x e) : (catalogueFor b std rules).Holds x e :=
  all_answers _ b.evaluate (t1 b std rules) (t3 h laws rules)
    (fun _ _ => Backend.unique (b := b)) seen

end KoreLean.Rulings
