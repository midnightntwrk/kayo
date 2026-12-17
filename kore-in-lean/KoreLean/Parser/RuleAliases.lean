import KoreLean.Semantics.Aliases
import KoreLean.Parser.Surface
import KoreLean.End
import KoreLean.Builtins.Outside
import KoreLean.Builtins.MInt.Width

namespace KoreLean.Parser.RuleAliases

export KoreLean.Alias (constant forwards elementFormals hasConnective forcesEmpty forcesEmptyArgs multiplicity additive apply? all expand depth resolve initial writesRewrite aliases acyclic hot diagonal sentencePatterns elementUse diagonalPatterns diagonalUses pointwise mentions macros declarationOK isolated contained bears valueArgument valueNode valueStep values rule? startBears preserve removable protectedRules expandSentence macroTable eliminate? candidate expandRules?)

def ticket : End := .unsupported "unsupported:alias"

def surviving (y : Request) : Bool :=
  let ss := y.signature.sentences
  let rules := hot ss
  acyclic ss && ss.all (declarationOK ss y rules (macros ss y rules))

def elaborateModule (x : Request) : Except End Request :=
  match eliminate? x with
  | none => .error ticket
  | some z =>
    if !contained z then .error ticket else
    match expandRules? z with
    | none => .error ticket
    | some y =>
      if !surviving y then .error ticket else
      match P1.refusal y with
      | some id => .error (.refused id)
      | none => .ok y

def elaborate (x : Request) : Except End Request :=
  if protectedRules x then elaborateModule x else .error ticket

def singletons (text : String) (_ : Unit) : Option (List String) := do
  let views ← (Surface.definitionViews text).toOption
  return (Surface.uses views.written).filterMap fun u =>
    if u.chain.operands.length == 1 then some u.chain.head.name else none

def theoryInput (text : String) := Alias.active (singletons text)

inductive Reading where
  | accepted (written request : Request)
  | halted (written : Request) (answer : End)
  | refused (entry : String)
  | unsupported (reason : String)

def read (text root start : String) (r : Readings) : Except String Reading :=
  match surfaceRequest text root start r with
  | .ok (.accepted x) =>
    match elaborate (theoryInput text x) with
    | .ok y =>
      if Builtin.Outside.unread x || Builtin.Outside.unread y then
        .ok (.halted x Builtin.Outside.ticket)
      else .ok (.accepted x y)
    | .error e => .ok (.halted x e)
  | .ok (.refused id) => .ok (.refused id)
  | .ok (.unsupported why) => .ok (.unsupported why)
  | .error e => .error e

/-- Re-read the text for an end issued by the elaboration itself. -/
def replay (text root start : String) (r : Readings) (e : End) : Bool :=
  match read text root start r with
  | .ok (.halted _ seen) => seen == e
  | _ => false

end KoreLean.Parser.RuleAliases
