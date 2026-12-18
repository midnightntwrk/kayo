import KoreLean.Theory.CellStandard
import KoreLean.Proofs.CellErratum
import KoreLean.Proofs.Parser.Source

namespace KoreLean.CellErratum.Source

open Parser.Disjunction (formula)

theorem FromText.source {text root start : String} {rs : Readings} {x : Input}
    (h : FromText text root start rs x) :
    Parser.SourceRequest text root start rs x.request ∧ P1.Answerable x.request ∧
      Parser.Surface.Checked text start x.request :=
  Parser.surfaceRequest_source h.normal

/-- A single declarative token stream underlies both trees. The written
    callback still has a parser premise. Only the normalized tree uses
    the complete independent token grammar here. -/
theorem FromText.same_tokens {text root start : String} {rs : Readings} {x : Input}
    (h : FromText text root start rs x) :
    ∃ ts, Parser.Tokenizes text ts ∧ Parser.DefinitionSyntax ts x.request.definition ∧
      Parser.parseTokens (Parser.definitionBody (Parser.readPatWith Parser.Disjunction.build)) ts =
        .ok x.written := by
  obtain ⟨ts, tok, body⟩ := h.source.1.2.2.2.2.1
  have parsed := h.written
  unfold Parser.Disjunction.definition Parser.definitionWith Parser.parseAll at parsed
  rw [(Parser.lex_iff text ts).mpr tok] at parsed
  exact ⟨ts, tok, body, parsed⟩

namespace Views

theorem omitted_unordered {sig : Signature} {f : Formula} (h : kept sig f = false) :
    EquationOrder.lhs? f.body = none := by
  obtain ⟨e, hit⟩ := (omitted_iff sig f).mp h
  have root : possible f.body = true := by
    unfold inspect Plan.inspect at hit
    split at hit
    · assumption
    · cases hit
  cases shape : f.body with
  | bin op _ _ _ =>
    rw [shape] at root
    cases op <;> try rfl
    rename_i q
    cases q <;> first | rfl | contradiction
  | _ => rfl

/-- The asserted formulas, with t446 read on the source tree and
    semantic obligations on the corresponding normalized body. -/
def Assertions (v : Views) (base : Standard) (c : Choice) (u : Formula → Nat) (M : Model) : Prop :=
  ∀ f ∈ v.written.axioms, asserted (formula f) = true → keptBy v.rawPlan f = true →
    EquationOrder.Holds v.normal c (EquationOrder.rank (base.unresolvedPriority c) u c)
      M (formula f)

variable {v : Views} {base : Standard} {c : Choice} {u : Formula → Nat} {M : Model}

theorem Aligned.assertions (aligned : v.Aligned)
    (text : ModelsText (v.standard base) v.normal c u M) :
    v.Assertions base c u M := by
  obtain ⟨old, more⟩ := (v.text_iff base c u M).mp text
  intro f mem active written
  cases h : kept v.normal (formula f) with
  | true => exact old.sentences _ (aligned.normal mem) active h
  | false =>
    have added : v.restored f = true := by rw [restored, h, written] <;> rfl
    exact EquationOrder.of_satisfies (more f mem active added)

theorem Assertions.restored (all : v.Assertions base c u M) : v.Restored M := by
  intro f mem active restored
  simp only [Views.restored, Bool.and_eq_true, Bool.not_eq_true'] at restored
  exact (all f mem active restored.1).other (omitted_unordered restored.2)

/-- Exact characterization independent of the normalized exclusion
    decision. The repaired text requires precisely the written instances
    in addition to ordinary declaration, alias, hook and policy laws. -/
theorem Aligned.modelsText_iff (aligned : v.Aligned) :
    ModelsText (v.standard base) v.normal c u M ↔
      M.Sorted v.normal ∧ v.Assertions base c u M ∧
      (∀ d l r, Sentence.aliasDecl d l r ∈ v.normal.sentences → M.Defines v.normal d l r) ∧
      AttributeLaws v.normal c M ∧ Units.Holds v.normal M ∧ M.InjectionLaws v.normal ∧
      base.hooks v.normal c M ∧ base.conventions v.normal c M := by
  constructor
  · intro text
    exact ⟨text.sorted, aligned.assertions text, text.aliases, text.attributes, text.units,
      text.injections, text.builtin, text.extra.1⟩
  · rintro ⟨sorted, all, aliases, attrs, units, injections, hooks, extra⟩
    refine ⟨sorted, ?_, aliases, attrs, units, injections, hooks, ⟨extra, fun _ => all.restored⟩⟩
    intro f mem active keep
    obtain ⟨g, original, eq⟩ := aligned.original mem
    subst f
    exact all g original active (aligned.compatible g original keep)

theorem kept_of_retainedBy {p : Plan} {f : Formula} (yes : retainedBy p f = true) :
    keptBy p f = true := by
  unfold retainedBy at yes
  unfold keptBy
  cases outcome : p.inspect f with
  | error _ => rfl
  | ok result =>
    rw [outcome] at yes
    cases result <;> first | rfl | contradiction

/-- Executable list of exactly the obligations an existing model must
    additionally satisfy. Repetitions remain visible in source order. -/
def additions (v : Views) : List Formula :=
  (v.written.axioms.filter fun f => asserted (formula f) && v.restored f).map formula

theorem restored_iff (v : Views) (M : Model) :
    v.Restored M ↔ ∀ f ∈ v.additions, M.Satisfies v.normal f := by
  constructor
  · intro restored f mem
    obtain ⟨source, listed, eq⟩ := List.mem_map.mp mem
    obtain ⟨member, ok⟩ := List.mem_filter.mp listed
    obtain ⟨active, added⟩ := Bool.and_eq_true_iff.mp ok
    subst f
    exact restored source member active added
  · intro satisfy f member active added
    exact satisfy _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr
      ⟨member, Bool.and_eq_true_iff.mpr ⟨active, added⟩⟩, rfl⟩)

end Views

theorem Input.p3_no_additions (x : Input) (base : Standard)
    (empty : x.views.additions = []) :
    P3 (x.standard base) x.request ↔ P3 base x.request := by
  rw [x.p3_iff]
  constructor
  · rintro ⟨M, old, _⟩
    exact ⟨M, old⟩
  · rintro ⟨M, old⟩
    refine ⟨M, old, (Views.restored_iff _ _).mpr ?_⟩
    rw [empty]
    intro _ mem
    contradiction

end KoreLean.CellErratum.Source
