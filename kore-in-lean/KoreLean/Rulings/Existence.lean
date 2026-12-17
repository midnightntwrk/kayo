import KoreLean.Rulings.OneElement
import KoreLean.Proofs.WrittenCover

namespace KoreLean.Rulings.Existence
open Exec

/-- Instantiate an F1 sentence at the actual sort arguments of the
    symbol. The predicate sort can be any checked ground sort. -/
def instanceAt (sig : Signature) (op : Operation) (f : Formula) : Bool :=
  let σ := KSort.inst f.params (op.result :: op.head.sorts)
  match f.body with
  | .bind .ex t v (.cmp .eq s u (.var _) (.app g ps)) =>
    match OneElement.variables? ps with
    | some vs =>
      factAxiom sig f && f.params.all (fun n => sig.sortOK [] (σ n)) &&
        sig.sortOK [] (t.subst σ) && !v.isSet && vs.all (fun x => !x.isSet) &&
        decide (v :: vs).Nodup &&
        f.body == .bind .ex t v (.cmp .eq s u (.var v) (.app g (vs.map Pat.var))) &&
        decide (Written.operation σ g vs v.ty = op)
    | none => false
  | _ => false

def schema (ctx : Context) (h : Head) :=
  !h.sorts.isEmpty && (ctx.sig.profile? h).any fun (ts,s) =>
    ctx.sig.axioms.any (instanceAt ctx.sig ⟨h,ts,s⟩)

def live (ctx : Context) : Nat → Pat → Bool
  | 0,p => ctx.inhabited p
  | n+1,p => ctx.inhabited p || match p with
    | .app h ps => (ctx.total h || schema ctx h) && ps.all (live ctx n)
    | _ => false

def drop (ctx : Context) : Pat → Option Pat
  | .bin .conj _ p (.test .ceil _ s q) =>
    if ctx.sig.result? p == some s && p.every (P1.nodeOK ctx.sig []) &&
      q.every (P1.nodeOK ctx.sig []) && live ctx q.nodeCount q then some p else none
  | _ => none

end KoreLean.Rulings.Existence
