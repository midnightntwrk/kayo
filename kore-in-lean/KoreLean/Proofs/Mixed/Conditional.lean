import KoreLean.Rulings.Conditional

namespace KoreLean.MixedModel
open Builtin Rulings

def safeBranch (d : SymbolDecl) : Bool :=
  match d.args with
  | [_,l,r] => decide (l = d.result ∧ r = d.result)
  | _ => true

def conditionalSafe (sig : Signature) (rs : Readings) : Bool :=
  rs.any (fun kv => kv.1 == Collections.declaredSort.key &&
    kv.2 != "hook-carries" && kv.2 != "dedup") ||
  sig.declarations.all fun d => hookName? d.attrs != some "KEQUAL.ite" || safeBranch d

theorem conditional_safe {sig : Signature} {rs : Readings} {c : Choice} {M : Model}
    (ext : ExtendsReadings c rs) (ok : conditionalSafe sig rs = true) :
    Conditional.Laws sig c M := by
  intro reading _ d h b l r s decl hook _ _ pick _ _ _ _ _ _ _ _ _
  rcases Bool.or_eq_true_iff.mp ok with disabled | all
  · obtain ⟨⟨key,value⟩,mem,off⟩ := List.any_eq_true.mp disabled
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at off
    obtain ⟨⟨rfl,carry⟩,dedup⟩ := off
    rw [ext _ _ mem] at reading
    exact False.elim (reading.elim carry dedup)
  · have same := List.all_eq_true.mp all d decl.1
    simp only [hook, bne_self_eq_false, Bool.false_or] at same
    have args := congrArg Operation.args decl.2.2.2
    have result := congrArg Operation.result decl.2.2.2
    cases shape : d.args with
    | nil => simp [SymbolDecl.operation,shape] at args
    | cons u us =>
      match us with
      | [v,w] =>
        simp [SymbolDecl.operation,shape] at args result
        simp [safeBranch,shape] at same
        rw [args.2.1,args.2.2,result,same.1,same.2]
        simp
      | [] | [_] | _::_::_::_ => simp [SymbolDecl.operation,shape] at args

end KoreLean.MixedModel
