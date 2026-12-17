import KoreLean.Parser.RuleAliases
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

def readChecked (text root start : String) (r : Readings) : Except String Reading :=
  match surfaceRequest text root start r with
  | .ok (.accepted x) => .ok (validated text x)
  | .ok (.refused id) => .ok (.refused id)
  | .ok (.unsupported why) => .ok (.unsupported why)
  | .error e => .error e

@[csimp] theorem read_eq_checked : @read = @readChecked := by
  funext text root start r
  unfold read readChecked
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

end KoreLean.Parser.RuleAliases
