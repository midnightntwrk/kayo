import KoreLean.SelfHost.Fidelity.Written.Definition

namespace KoreLean.SelfHost.Written.Fidelity

open KoreLean.SelfHost.Fidelity (AppFor Codec DefinitionFor unBinding unId unroll)

def body (p : Pat) : Pat :=
  match part p with
  | .pat result => result
  | _ => default

def lhs (p : Pat) : Pat :=
  match part p with
  | .app h ps => .app h ps
  | _ => default

theorem body_pattern (p : Pat) (ok : Good p) : body (Written.pattern p) = p := by
  unfold Good at ok
  rw [body, ok]

theorem lhs_application (p : Pat) (ok : AppFor Good p) :
    lhs (applicationWith Written.pattern p) = p := by
  cases p with
  | app h ps => rw [lhs, applicationWith, part_app h ps ok]
  | _ => exact False.elim ok

def codec : Codec :=
  ⟨Written.pattern, body, lhs, Good, body_pattern, lhs_application⟩

private def project : Pat → Written.Input
  | .app _ [m] =>
    match (unroll m).map unBinding with
    | [d,p,n,h] => ⟨codec.unDefinition d, unId n, body p, body h⟩
    | _ => ⟨default, "", default, default⟩
  | _ => ⟨default, "", default, default⟩

/-- This is the source grammar boundary before any native reduction.
    The whole input tree must be reproduced by the projected input. -/
def recover (p : Pat) : Option Written.Input :=
  let i := project p
  if Written.encode i == p then some i else none

variable {text root start ids : String} {rs : Readings} {i j : Written.Input} {p : Pat}

theorem recovered (ok : recover p = some i) : Written.encode i = p := by
  simp only [recover] at ok
  split at ok
  next hit =>
    rw [← Option.some.inj ok]
    exact eq_of_beq hit
  next => contradiction

private theorem project_encode (text : DefinitionFor Good i.definition)
    (subject : Good i.start) (choices : Good i.hypotheses) : project (Written.encode i) = i := by
  have decls : codec.unDefinition (definitionWith Written.pattern i.definition) = i.definition :=
    codec.unDefinition_definition i.definition text
  change Written.Input.mk (codec.unDefinition (definitionWith Written.pattern i.definition))
    i.root (body (Written.pattern i.start)) (body (Written.pattern i.hypotheses)) = i
  rw [decls, body_pattern _ subject, body_pattern _ choices]

/-- Recovers all four grammar trees, including the spelling of each
    string literal and the operand list of every retained wrapper.
    Whitespace, comments and the inner evaluator's reading table are
    outside Written.Input. No premise about P1 or the registry is used. -/
theorem recover_read (ok : Written.read text root start ids rs = .ok i) :
    recover (Written.encode i) = some i := by
  obtain ⟨_,_,d,p,h,_,_⟩ := (Written.read_iff _ _ _ _ _ _).mp ok
  have inv := project_encode (i := i) (Gives.definition d) (Gives.verbatim p) (Gives.verbatim h)
  simp only [recover, inv, beq_self_eq_true, ite_true]

theorem recover_iff (ok : Written.read text root start ids rs = .ok i) :
    recover p = some i ↔ Written.encode i = p := by
  refine ⟨recovered, ?_⟩
  intro eq
  rw [← eq, recover_read ok]

theorem read_injective {text' root' start' ids' : String} {rs' : Readings}
    (a : Written.read text root start ids rs = .ok i)
    (b : Written.read text' root' start' ids' rs' = .ok j)
    (same : Written.encode i = Written.encode j) : i = j :=
  Option.some.inj (((recover_read a).symm.trans (congrArg recover same)).trans (recover_read b))

end KoreLean.SelfHost.Written.Fidelity
