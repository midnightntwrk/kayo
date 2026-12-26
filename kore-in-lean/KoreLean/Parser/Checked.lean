import KoreLean.Parser.RuleAliases
import KoreLean.Parser.PriorityProjection
import KoreLean.Proofs.Parser.Surface

namespace KoreLean.Parser.RuleAliases

deriving instance DecidableEq for SortDecl, Sentence, KModule, Definition, Request


private def validated (text : String) (x : Request) : Reading := Id.run do
  let input := theoryInput text x
  unless protectedRules input do return .halted x ticket
  let some z := eliminate? input | return .halted x ticket
  unless contained z do return .halted x ticket
  let some y := expandRules? z | return .halted x ticket
  unless surviving y do return .halted x ticket
  if y ≠ x then
    if let some id := P1.refusal y then return .halted x (.refused id)
  if Builtin.Outside.unread x || Builtin.Outside.unread y then return .halted x Builtin.Outside.ticket
  return .accepted x y

private def fromSurface (text : String) (result : Except String SurfaceResult) : Except String Reading :=
  match result with
  | .ok (.accepted x) => .ok (validated text x)
  | .ok (.refused id) => .ok (.refused id)
  | .ok (.unsupported why) => .ok (.unsupported why)
  | .error e => .error e

def readChecked (text root start : String) (r : Readings) : Except String Reading :=
  fromSurface text (surfaceRequest text root start r)

@[csimp] theorem read_eq_checked : @read = @readChecked := by
  funext text root start r
  unfold read readChecked fromSurface
  cases h : surfaceRequest text root start r with
  | error => rfl
  | ok result =>
    cases result with
    | refused | unsupported => rfl
    | accepted x =>
      have valid := (P1.refusal_none x).mpr (surfaceRequest_accepted h).2.1
      simp only [elaborate, elaborateModule, validated, Id.run, pure]
      cases protectedRules (theoryInput text x) with
      | false => rfl
      | true =>
        cases eliminate? (theoryInput text x) with
        | none => rfl
        | some z =>
          cases c : contained z with
          | false => simp [c]
          | true =>
            simp only [c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases expandRules? z with
            | none => rfl
            | some y =>
              cases sy : surviving y with
              | false => simp [sy]
              | true =>
                simp only [sy, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                by_cases same : y = x
                · subst y
                  simp [valid, apply_ite Except.ok]
                · rw [ite_eq_left same]
                  cases P1.refusal y <;> simp [apply_ite Except.ok]

theorem accepted_valid {text root start : String} {r : Readings} {written x : Request}
    (ok : read text root start r = .ok (.accepted written x)) : P1.refusal x = none := by
  unfold read at ok
  split at ok <;> try solve | cases ok
  split at ok <;> try solve | cases ok
  next y run =>
    split at ok <;> try solve | cases ok
    cases Except.ok.inj ok
    unfold elaborate elaborateModule at run
    repeat' first | contradiction | split at run
    cases Except.ok.inj run
    assumption

private def surfaceFrom (input : Except String (Surface.Views Definition))
    (root start : String) (r : Readings) :
    Except String SurfaceResult := do
  let defs ← input
  if let some stop := Surface.checkDefinition defs.written then return stop.result
  let d ← defs.normalized
  if let some entry := Surface.beforeStart defs.written d root then return .refused entry
  let starts ← Surface.startViews start
  if let some stop := Surface.checkStart (Signature.ofModule d root) starts.written then
    return stop.result
  let p ← starts.normalized
  return Surface.finish ⟨d, root, p, r, [], .auto⟩

private def checkedFrom (input : Except String (Surface.Views Definition))
    (text root start : String) (r : Readings) : Except String Reading :=
  fromSurface text <| match surfaceFrom input root start r with
    | .ok result => .ok result
    | .error reason =>
      match literalFailure .useLiteralEntry text start reason with
      | some bad => .ok (.refused bad.entry)
      | none => .error reason

def readPrepared {text : String} {test : Definition → Bool}
    (src : PriorityProjection.Source text test)
    (root start : String) (r : Readings) : Except String Reading :=
  checkedFrom src.views text root start r

theorem readPrepared_eq {text : String} {test : Definition → Bool}
    (src : PriorityProjection.Source text test)
    (root start : String) (r : Readings) :
    readPrepared src root start r = read text root start r := by
  rw [read_eq_checked, readPrepared, src.views_eq]
  rfl

end KoreLean.Parser.RuleAliases
