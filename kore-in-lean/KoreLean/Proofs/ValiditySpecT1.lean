import KoreLean.Proofs.ValiditySpec
import KoreLean.Proofs.Answers

namespace KoreLean

/-- Instantiate only the P1 fields. Other catalogue projections keep their
    supplied interpretations. -/
def Catalogue.withSourceValidity (k : Catalogue) : Catalogue :=
  {k with valid := P1.Spec.Admissible, reason := P1.Spec.Reason}

namespace Exec

theorem refused_iff_reason {host : Exec.HostCompiler} {x : Request} {id : String} :
    Answers (evaluator host) x (.refused id) ↔ P1.Spec.Reason x id :=
  refused_iff.trans (P1.Spec.refusal_some_iff x id)

/-- T1 for the source judgments. A different catalogue must establish
    that its validity and reasons agree with those judgments. -/
theorem t1_source (k : Catalogue) (host : Exec.HostCompiler) :
    Obligations.T1 k.withSourceValidity (evaluator host) :=
  t1 _ host (fun x => (P1.Spec.answerable_iff x).symm)
    (fun x id => (P1.Spec.refusal_some_iff x id).mp)

end Exec
end KoreLean
