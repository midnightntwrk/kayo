import KoreLean.Proofs.Diagnostic.Ends
import KoreLean.Proofs.CollectionModel
import KoreLean.Proofs.Alternatives
import KoreLean.Proofs.Boolean
import KoreLean.Proofs.CellSource
import KoreLean.Registry.Snapshot

/-! Model existence for the source-preserving standard. A negative
    decision here says nothing about whether operational evaluation
    reaches the contradiction. Absence of a result is inconclusive. -/

namespace KoreLean.ModelCheck
open CellErratum.Source

abbrev base := Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)

inductive Finding where
  | realized
  | inconsistentProfile
  | emptyAxiom (f : Formula)
  | clash (why : Exec.Conflict.Witness)
  deriving Repr, Inhabited

def Finding.positive : Finding → Bool
  | .realized => true
  | _ => false

abbrev Verdict (i : Input) := {f : Finding // f.positive = true ↔ P3 (i.standard base) i.request}

private def negative (i : Input) (f : Finding) (flag : f.positive = false)
    (no : ¬ P3 (i.standard base) i.request) : Verdict i :=
  ⟨f, ⟨fun yes => False.elim (Bool.false_ne_true (flag.symm.trans yes)),
     fun h => False.elim (no h)⟩⟩

/-- Positive decisions require that no extra source assertions were
    restored. Every negative construction transports to stronger laws. -/
def assess (i : Input) : Option (Verdict i) :=
  match empty : Exec.inconsistent? i.request.signature with
  | some f => some (negative i (.emptyAxiom f) rfl (Exec.inconsistent_sound empty))
  | none =>
    match checked : Backend.runtimeModel? Registry.parameters i.request with
    | some true =>
      if h : i.views.additions = [] then
        some ⟨.realized, (Backend.runtimeModel?_sound (fun _ _ => none) checked).2.trans
          (i.p3_no_additions base h).symm⟩
      else none
    | some false =>
      some (negative i .inconsistentProfile rfl (Input.no_model (x := i) (base := base) (fun model =>
        Bool.false_ne_true ((Backend.runtimeModel?_sound (fun _ _ => none) checked).2.mpr model))))
    | none =>
      match seen : Exec.Conflict.audit (Backend.runtime.host i.request) i.request
          (Exec.Refute.queries i.request) with
      | none => none
      | some why =>
        have laws : Backend.runtime.Supports (i.standard base) := fun _ _ _ h => h
        some (negative i (.clash why) rfl
          (Exec.Conflict.audit_sound Backend.runtime_sound laws seen).2)

structure Report (text root initial : String) (rs : Readings) where
  input : Input
  source : FromText text root initial rs input
  decision : Option (Verdict input)

def read (text root initial : String) (rs : Readings := []) :
    Except String (Report text root initial rs) :=
  match loaded : CellErratum.Source.read text root initial rs with
  | .error message => .error message
  | .ok i => .ok ⟨i, from_text loaded, assess i⟩

variable {text root initial : String} {rs : Readings}

theorem Report.checked (r : Report text root initial rs) :
    Parser.SourceRequest text root initial rs r.input.request ∧
    P1.Spec.Admissible r.input.request ∧ Parser.Surface.Checked text initial r.input.request := by
  obtain ⟨source, valid, surface⟩ := r.source.source
  exact ⟨source, (P1.Spec.answerable_iff _).mp valid, surface⟩

theorem Report.sound (r : Report text root initial rs) {f : Finding}
    (result : r.decision.map Subtype.val = some f) :
    f.positive = true ↔ P3 (r.input.standard base) r.input.request := by
  obtain ⟨v, _, eq⟩ := Option.map_eq_some_iff.mp result
  subst f
  exact v.property

end KoreLean.ModelCheck
