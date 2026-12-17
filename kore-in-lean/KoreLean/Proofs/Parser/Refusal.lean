import KoreLean.Proofs.Parser.LiteralFault
import KoreLean.Proofs.Parser.SurfaceComplete

namespace KoreLean.Parser.Surface

def AllChains (d : Definition) : Prop :=
  P1.Across d fun sig s =>
    ∀ p ∈ P1.patterns s, ∀ c ∈ chains p, ValidChain sig s.params c

theorem supported_all (d : Definition) : (uses d).all supported = true ↔ AllChains d := by
  rw [AllChains, ← checkDefinition_across_iff, checkDefinition_iff]
  simp only [List.all_eq_true, supported_iff]

/-- For an invalid written instance, an earlier duplicate, binding, import
    or name fault outranks later chain and arity faults. -/
theorem checkDefinition_refused_iff (d : Definition) (id : String) :
    checkDefinition d = some (.refused id) ↔
    ¬ AllChains d ∧ P1.First (definitionChecks d (uses d)) id := by
  rw [← supported_all, ← P1.firstFailure_some]
  simp only [checkDefinition]
  cases (uses d).all supported <;>
    cases P1.firstFailure (definitionChecks d (uses d)) <;> simp [silent]

theorem checkDefinition_silent_iff (d : Definition) :
    checkDefinition d = some silent ↔
    ¬ AllChains d ∧ P1.Passes (definitionChecks d (uses d)) := by
  rw [← supported_all, ← P1.firstFailure_none]
  simp only [checkDefinition]
  cases (uses d).all supported <;>
    cases P1.firstFailure (definitionChecks d (uses d)) <;> simp [silent]

/-- Check the partial sort pass only at a nonbinary head. In a
    supported case ordinary P1 decides validity on the desugared start. -/
def InvalidWrittenStart (sig : Signature) (p : Pat) : Prop :=
  (∃ c ∈ chains p, hasFold sig c = false ∨ instanceOK sig [] c = false) ∨
  (∃ c ∈ chains p, binary sig c = false) ∧ PartialSort.startOK sig p = false

theorem checkStart_refused_iff (sig : Signature) (p : Pat) (id : String) :
    checkStart sig p = some (.refused id) ↔
    InvalidWrittenStart sig p ∧ id = "kk:t463-start-not-valid-pattern" := by
  have miss : (chains p).all (fun c => hasFold sig c && instanceOK sig [] c) = false ↔
      ∃ c ∈ chains p, hasFold sig c = false ∨ instanceOK sig [] c = false := by
    simp only [List.all_eq_false, Bool.and_eq_false_iff, Bool.not_eq_true]
  have unknown : (chains p).all (binary sig) = false ↔
      ∃ c ∈ chains p, binary sig c = false := by
    simp only [List.all_eq_false, Bool.not_eq_true]
  rw [InvalidWrittenStart, ← miss, ← unknown]
  simp only [checkStart]
  cases (chains p).all (fun c => hasFold sig c && instanceOK sig [] c) <;>
    cases (chains p).all (binary sig) <;> cases PartialSort.startOK sig p <;>
    simp [silent, eq_comm]

/-- Order of checks before the start is read. An alias argument may
    have become a variable by erasing a singleton associative wrapper. -/
def headerChecks (written d : Definition) (root : String) : List P1.Check :=
  let sig := Signature.ofModule d root
  P1.definitionChecks d ++
    [⟨"kk:t419-alias-sentence", written.modules.all fun m => m.sentences.all aliasArgs⟩,
     ⟨"kk:t462-requested-module-absent", d.modules.any fun m => m.name == root⟩,
     ⟨"kk:t751-string-literal-pattern", (sig.axioms.filter P1.theoryBody).all fun f => (sig.result? f.body).isSome⟩]

private theorem first_append (a b : List P1.Check) :
    P1.firstFailure (a ++ b) =
      match P1.firstFailure a with
      | some id => some id
      | none => P1.firstFailure b := by
  induction a with
  | nil => rfl
  | cons c cs ih =>
    cases pass : c.ok <;> simp only [List.cons_append, P1.firstFailure, pass, ite_true,
      Bool.false_eq_true, ite_false, ih] <;> rfl

theorem beforeStart_eq (written d : Definition) (root : String) :
    beforeStart written d root = P1.firstFailure (headerChecks written d root) := by
  simp only [headerChecks, first_append, beforeStart]
  cases P1.firstFailure (P1.definitionChecks d) with
  | some _ => rfl
  | none =>
    cases written.modules.all (fun m => m.sentences.all aliasArgs) <;>
      simp only [P1.firstFailure] <;> rfl

theorem beforeStart_refused_iff (written d : Definition) (root id : String) :
    beforeStart written d root = some id ↔ P1.First (headerChecks written d root) id := by
  rw [beforeStart_eq, P1.firstFailure_some]

theorem beforeStart_none_iff (written d : Definition) (root : String) :
    beforeStart written d root = none ↔ P1.Passes (headerChecks written d root) := by
  rw [beforeStart_eq, P1.firstFailure_none]

theorem finish_refused_iff (x : Request) (id : String) :
    finish x = .refused id ↔ P1.First (P1.requestChecks x) id := by
  rw [finish, ← P1.firstFailure_some]
  cases P1.firstFailure (P1.requestChecks x) <;> simp

end KoreLean.Parser.Surface
