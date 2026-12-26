import KoreLean.Theory.Attributes
import KoreLean.Builtins.ScalarProof.Call
import KoreLean.Proofs.Scope

namespace KoreLean.Presentation
open Builtin
variable {sig : Signature}

theorem hook_excluded (pr : ∃ V, sig.Presents V) (on : active sig = true)
    {n k : String} {d : SortDecl} (found : sig.sorts[n]? = some d) (key : hookName? d.attrs = some k) : False := by
  obtain ⟨_,pr⟩ := pr
  have mem := ((pr.sort _ _).mp found).1
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp on).2 _ ((pr.text _).mpr mem)
  have empty : hookStrings d.attrs = [] := by
    simpa [hookForm] using (Bool.and_eq_true_iff.mp ok).1
  rw [hookName?,empty] at key
  contradiction

theorem domain_excluded (pr : ∃ V, sig.Presents V) (on : active sig = true)
    {s k} (dom : domainName? sig s = some k) : False := by
  match s with
  | .app n [] =>
    rw [domainName?] at dom
    obtain ⟨_,found,rest⟩ := CheckedCall.bind_some dom
    obtain ⟨_,key⟩ := CheckedCall.guard_some rest
    exact hook_excluded pr on found key
  | .app _ (_::_) | .var _ => contradiction

end KoreLean.Presentation
