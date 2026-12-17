import KoreLean.Interpreter
import KoreLean.Parser.Surface

namespace KoreLean.Exec

/-- The written input may contain obligations which disappear on
    desugaring. Keep an unsupported surface construct outside End when
    the catalogue provides no ticket for it. -/
def runSourceWith (hostFor : Request → Builtin.Host) (text root start : String)
    (rs : Readings) (budget : Nat) : Except String (Option Report) :=
  match Parser.surfaceRequest text root start rs with
  | .error err | .ok (.unsupported err) => .error err
  | .ok (.refused id) => .ok (some ⟨.refused id, .diagnostic⟩)
  | .ok (.accepted x) => .ok (runValid (hostFor x) x budget)

/-- Re-read the same text for surface refusals. A normalized syntax tree
    on its own cannot justify the rejection of an erased application. -/
def verifySourceWith (hostFor : Request → Builtin.Host) (text root start : String)
    (rs : Readings) (report : Report) : Bool :=
  match Parser.surfaceRequest text root start rs with
  | .ok (.accepted x) => verify (hostFor x) x report
  | .ok (.refused id) =>
    match report.answer, report.evidence with
    | .refused seen, .diagnostic => id == seen
    | _, _ => false
  | _ => false

def runSource (text root start : String) (rs : Readings) (budget : Nat)
    (host : Builtin.Host := Builtin.defaultHost) : Except String (Option Report) :=
  runSourceWith (fun _ => host) text root start rs budget

def verifySource (text root start : String) (rs : Readings) (report : Report)
    (host : Builtin.Host := Builtin.defaultHost) : Bool :=
  verifySourceWith (fun _ => host) text root start rs report

end KoreLean.Exec
