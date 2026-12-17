import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.DefinedArgs
open Exec Builtin

def conditions (sig : Signature) (s : KSort) (p : Pat) : List Pat → Pat
  | [] => p
  | a::as => .bin .conj s (conditions sig s p as) (.test .ceil ((sig.result? a).getD s) s a)

/-- Expose separate definedness conditions for a tuple of partial float
    calls consumed by a total constructor. Keep each written literal. -/
def reduce (ctx : Context) : Pat → Option Pat
  | .bin .conj s p (.test .ceil _ t call@(.app h args)) =>
    if s = t ∧ Refute.vertex ctx s p = true ∧ ctx.total h = true ∧
        call.every (P1.nodeOK ctx.sig []) = true ∧ 1 < args.length ∧
        args.all (fun a => !ctx.inhabited a && (ctx.sig.result? a).any
          (fun u => domainName? ctx.sig u == some "FLOAT.Float")) = true
    then some (conditions ctx.sig s p args) else none
  | _ => none

end KoreLean.Rulings.DefinedArgs
