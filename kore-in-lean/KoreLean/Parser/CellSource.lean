import KoreLean.Parser.Surface
import KoreLean.Theory.CellSource

namespace KoreLean.CellErratum.Source

/-- Keep the ordinary request intact. Only the t446 comparison reads
    the second tree. Source and normalized roots cannot be selected
    independently. -/
structure Input where
  request : Request
  written : Definition

def Input.views (x : Input) : Views :=
  ⟨x.request.signature, Signature.ofModule x.written x.request.root⟩

def Input.check (x : Input) : Except String Input :=
  if x.views.verify then .ok x
  else .error "unresolved alignment between written and normalized cell axioms"

/-- The regular surface checks and the disjunction view parse the same
    bytes. A refusal or unsupported construct never enters the model API. -/
def read (text root start : String) (rs : Readings := []) : Except String Input := do
  match ← Parser.surfaceRequest text root start rs with
  | .refused entry => throw s!"refused {entry}"
  | .unsupported why => throw why
  | .accepted request =>
    let written ← Parser.Disjunction.definition text
    Input.check ⟨request, written⟩

open Parser.Disjunction (formula)

/-- Executable list of exactly the obligations an existing model must
    additionally satisfy. Repetitions remain visible in source order. -/
def Views.additions (v : Views) : List Formula :=
  (v.written.axioms.filter fun f => asserted (formula f) && v.restored f).map formula

private def Views.additionsFast (v : Views) : List Formula :=
  let norm := plan v.normal
  let raw := { norm with aliases := (plan v.written).aliases }
  v.written.axioms.filterMap fun f =>
    let normalized := formula f
    if asserted normalized && Views.keptBy raw f && !Views.keptBy norm normalized then
      some normalized
    else none

@[csimp] private theorem Views.additions_eq_fast : @Views.additions = @Views.additionsFast := by
  funext v
  simp only [Views.additions, Views.additionsFast, Views.restored, Views.rawPlan,
    Bool.and_assoc, ← List.filterMap_eq_map', List.filterMap_filter]
  rfl

structure FromText (text root start : String) (rs : Readings) (x : Input) : Prop where
  normal : Parser.surfaceRequest text root start rs = .ok (.accepted x.request)
  written : Parser.Disjunction.definition text = .ok x.written
  aligned : x.views.Aligned

theorem Input.checked {x y : Input} (ok : x.check = .ok y) :
    x = y ∧ y.views.Aligned := by
  unfold check at ok
  split at ok
  · rename_i pass
    have eq := Except.ok.inj ok
    subst y
    exact ⟨rfl, Views.align pass⟩
  · contradiction

theorem from_text {text root start : String} {rs : Readings} {x : Input}
    (ok : read text root start rs = .ok x) : FromText text root start rs x := by
  unfold read at ok
  cases ordinary : Parser.surfaceRequest text root start rs with
  | error _ => rw [ordinary] at ok; contradiction
  | ok result =>
    rw [ordinary] at ok
    cases result with
    | refused _ | unsupported _ => contradiction
    | accepted r =>
      change (do
        let w ← Parser.Disjunction.definition text
        Input.check ⟨r, w⟩) = .ok x at ok
      cases raw : Parser.Disjunction.definition text with
      | error _ => rw [raw] at ok; contradiction
      | ok w =>
        rw [raw] at ok
        have success : (Input.mk r w).check = .ok x := ok
        obtain ⟨eq, aligned⟩ := Input.checked success
        subst x
        exact ⟨ordinary, raw, aligned⟩

end KoreLean.CellErratum.Source
