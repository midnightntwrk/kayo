import KoreLean.BoundaryInjections
import KoreLean.BoundaryEvaluations

/-! A trivalent reading of the compiler's static obligations, following the
    multi-module boundary at stage1-kore-in-k-freeze. The caller supplies a root.
    A ground start and facts learned only during execution remain separate.

    This port uses the binary KoreLean syntax after parsing associative sugar.
    An alias with same-name same-kind formal variables at distinct sorts is unjudged.
    It reports source sites and affected symbols, without the Rust counters
    for each default convention. -/

namespace KoreLean.Boundary

def Evidence.issues (e : Evidence) : List Reason :=
  e.text.issues ++ e.readings.flatMap Reading.issues ++ e.readings.flatMap e.equationIssues ++
    e.constructorIssues ++ e.noJunkIssues ++ e.subsortIssues ++ e.evaluatedIssues

private def ordered (scope : List String) (issues : List Reason) : List Reason :=
  let rank := fun i : Reason => (scope.idxOf i.site.moduleName, i.site.sentence.getD 0)
  issues.mergeSort fun i j =>
    let (m,n) := rank i
    let (p,q) := rank j
    decide (m < p ∨ (m = p ∧ n ≤ q))

def explainWith (policy : Policy) (d : Definition) (root : String) : Report :=
  let e := Evidence.collect policy (readText d root)
  ⟨e.text.scope, ordered e.text.scope e.issues, e.repairs, e.relation.pairs.length⟩

def explain : Definition → String → Report := explainWith compilerDefaults

def verdict (d : Definition) (root : String) : Verdict := (explain d root).verdict

/-- T4's positive premise. Use the report to distinguish an unknown
    classification from evidence that the text lies outside the boundary. -/
def inside (d : Definition) (root : String) : Bool :=
  match verdict d root with
  | .inside => true
  | _ => false

theorem inside_iff (d : Definition) (root : String) :
    inside d root = true ↔ verdict d root = .inside := by
  unfold inside
  cases verdict d root <;> simp

def Clear (e : Evidence) : Prop :=
  e.text.issues = [] ∧
  (∀ a ∈ e.readings, a.issues = []) ∧
  (∀ a ∈ e.readings, e.equationIssues a = []) ∧
  e.constructorIssues = [] ∧ e.noJunkIssues = [] ∧ e.subsortIssues = [] ∧ e.evaluatedIssues = []

private theorem ordered_nil (scope : List String) (issues : List Reason) :
    ordered scope issues = [] ↔ issues = [] := by
  constructor
  · intro h
    have len := congrArg List.length h
    unfold ordered at len
    rw [List.length_mergeSort] at len
    exact List.eq_nil_of_length_eq_zero len
  · intro h
    subst issues
    simp [ordered]

theorem explain_clear (policy : Policy) (d : Definition) (root : String) :
    (explainWith policy d root).verdict = .inside ↔
      Clear (Evidence.collect policy (readText d root)) := by
  rw [Report.inside_iff]
  simp only [explainWith, ordered_nil, Evidence.issues, Clear, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff, and_assoc]

theorem inside_clear (d : Definition) (root : String) :
    inside d root = true ↔ Clear (Evidence.collect compilerDefaults (readText d root)) :=
  (inside_iff d root).trans (explain_clear compilerDefaults d root)

instance (d : Definition) (root : String) :
    Decidable (Clear (Evidence.collect compilerDefaults (readText d root))) :=
  decidable_of_iff (inside d root = true) (inside_clear d root)

end KoreLean.Boundary
