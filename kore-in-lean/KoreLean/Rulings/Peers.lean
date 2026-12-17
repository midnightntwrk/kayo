import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.Peers
open Exec

def clause (s : KSort) (h : Head) (p : Pat) (x : Var) (v : Pat) :=
  Pat.bin .imp s (.bin .conj s (.top s) (.bin .conj s (.cmp .mem s s (.var x) p) (.top s)))
    (.cmp .eq s s (.app h [.var x]) (.bin .conj s v (.top s)))

def member (ctx : Context) (s : KSort) (h : Head) (p : Pat) (avoid : Option Pat) (f : Formula) :=
  let body := f.body.instantiate (fun _ => s)
  match body with
  | .bin .imp _ _ (.cmp .eq _ _ (.app _ [.var x]) (.bin .conj _ v _)) =>
    decide (asserted f = true ∧ CellErratum.kept ctx.sig f = true ∧
      P1.patternOK ctx.sig f.params f.body = true ∧
      (ctx.sig.result? f.body).any (fun (t : KSort) => t.subst (fun _ => s) == s) = true ∧
      x.isSet = false ∧ x.ty = s ∧ body = clause s h p x v ∧
      v.closed = true ∧ Refute.vertex ctx s v = true ∧
      avoid.all (fun q => ctx.apart v q) = true)
  | _ => false

def check (ctx : Context) (s : KSort) (h : Head) (p : Pat) (avoid : Option Pat) :=
  let family := ctx.sig.axioms.filter (Refute.sameFamily h.name)
  decide (ctx.sig.sortOK [] s = true ∧ Refute.vertex ctx s p = true ∧ p.closed = true ∧
    Refute.checkedAt ctx s (.app h [p]) = true ∧
    avoid.all (Refute.checkedAt ctx s) = true ∧ family ≠ [] ∧
    family.all (member ctx s h p avoid) = true)

def reduce (ctx : Context) : Pat → Option Pat
  | .bin .conj _ a@(.app h [p]) (.un .neg s q) =>
    if check ctx s h p (some q) then some a else none
  | .bin .conj _ a (.test .ceil s t (.app h [p])) =>
    if s = t ∧ Refute.checkedAt ctx s a = true ∧ check ctx s h p none = true
    then some a else none
  | _ => none

end KoreLean.Rulings.Peers
