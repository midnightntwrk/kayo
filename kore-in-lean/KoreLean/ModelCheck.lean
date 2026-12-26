import KoreLean.Rulings.ConditionalProof
import KoreLean.Proofs.Alternatives
import KoreLean.Proofs.Boolean
import KoreLean.Proofs.CellSource
import KoreLean.Registry.Snapshot

/-! Model existence for the source-preserving standard. A negative
    decision here says nothing about whether operational evaluation
    reaches the contradiction. Absence of a result is inconclusive. -/

namespace KoreLean.ModelCheck
open CellErratum.Source

abbrev base := baseP (fun _ _ => none)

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

open Rulings Exec Exec.Normalize Exec.Guards

theorem conditional_noModel (p : Choice → Formula → Option Nat) {x : Request}
    (valid : P1.Answerable x) {es}
    (ok : Conditional.citations (Context.make x (Backend.runtime.host x)) = some es) :
    ¬ P3 (Structural.deployed p) x := by
  have support : Backend.runtime.Supports (Structural.deployed p) :=
    Backend.supports_standard Backend.runtime (Registry.Admissible Registry.parameters)
      (fun _ _ _ => True) p
  rintro ⟨M,c,u,ext,lawful⟩
  let w : Frame := ⟨Structural.deployed p,x.signature,c,M,u⟩
  have hw : w.Realizes (Structural.deployed p) x := ⟨rfl,rfl,ext,lawful⟩
  have b := Backend.runtime_sound.basis support valid w hw
  obtain ⟨s,_,known⟩ := valid.start_sort
  obtain ⟨z,_⟩ := b.model.nonempty s known
  obtain ⟨ρ,sorted⟩ := valuation_exists b.model KSort.var z
  have extra : Structural.Laws x.signature c M := lawful.text.extra.2
  have facts := Separation.facts valid ext lawful.text b (separates valid hw b.tokens)
    (indexes (host := Backend.runtime.host x) valid hw) sorted
    (fun _ typed check => Context.injective_sound (host := Backend.runtime.host x) valid hw typed check)
    extra.separation
  exact Conditional.impossible facts extra.conditional lawful.text.attributes ext ok

inductive DeploymentDecision (std : Standard) (x : Request) where
  | realized (proof : P3 std x)
  | impossible (proof : ¬ P3 std x)

def DeploymentDecision.positive {std : Standard} {x : Request} :
    DeploymentDecision std x → Bool
  | .realized _ => true
  | .impossible _ => false

theorem DeploymentDecision.sound {std : Standard} {x : Request} (d : DeploymentDecision std x) :
    d.positive = true ↔ P3 std x := by
  cases d with
  | realized proof => exact ⟨fun _ => proof, fun _ => rfl⟩
  | impossible proof => exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (proof h)⟩

def assessDeployed (p : Choice → Formula → Option Nat) (x : Request) :
    Option (DeploymentDecision (Structural.deployed p) x) :=
  match empty : Exec.inconsistent? x.signature with
  | some _ => some (.impossible (Exec.inconsistent_sound empty))
  | none =>
    match seen : Backend.runtimeModel? Registry.parameters x with
    | none => none
    | some false =>
      some (.impossible fun h => Bool.false_ne_true
        ((Backend.runtimeModel?_sound p seen).2.mpr (forgetStructural h)))
    | some true =>
      have result := Backend.runtimeModel?_sound p seen
      match hit : Conditional.citations (Exec.Context.make x (Backend.runtime.host x)) with
      | some _ => some (.impossible (conditional_noModel p result.1 hit))
      | none =>
        if ok : primitiveSupported x then
          some (.realized (liftP3 p (primitive_deployable ok (result.2.mp rfl))))
        else none

structure DeployedReport (p : Choice → Formula → Option Nat)
    (text root initial : String) (rs : Readings) where
  written : Request
  request : Request
  parsed : Parser.RuleAliases.read text root initial rs = .ok (.accepted written request)
  decision : Option (DeploymentDecision (Structural.deployed p) request)

def readDeployed (p : Choice → Formula → Option Nat)
    (text root initial : String) (rs : Readings := []) :
    Except String (DeployedReport p text root initial rs) :=
  match parsed : Parser.RuleAliases.read text root initial rs with
  | .error msg => .error msg
  | .ok (.accepted written x) => .ok ⟨written,x,parsed,assessDeployed p x⟩
  | .ok (.halted ..) => .error "no interpreted request"
  | .ok (.refused id) => .error id
  | .ok (.unsupported why) => .error why

end KoreLean.ModelCheck
