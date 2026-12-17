import KoreLean.Rulings.Collapse

namespace KoreLean.Rulings.VacantCast
open Exec Builtin

def variableAt (s : KSort) : Var := ⟨"Y",s,false⟩

def blocks (ctx : Context) (a c : KSort) (d : SymbolDecl) :=
  let b := d.result
  let h : Head := ⟨d.name,[]⟩
  let v := Pat.var (variableAt b)
  decide (a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ uniqueInjection ctx.sig = true ∧
    ctx.strictlyBelow a b = true ∧ ctx.strictlyBelow b c = true ∧
    Collapse.profile ctx (injection a b).head [a] b = true ∧
    Collapse.profile ctx h [b,b] b = true ∧ ctx.total h = true ∧
    ctx.separated (injection a b).head h = true ∧ Algebra.marked ctx.sig b h "idem" = true ∧
    ctx.sig.result? v = some b ∧ P1.patternOK ctx.sig [] v = true)

def check (ctx : Context) : Pat → Bool
  | .app ⟨"inj",[a,c]⟩ [p] =>
    ctx.sig.result? p == some a && p.every (P1.nodeOK ctx.sig []) &&
    ctx.sig.declarations.any fun d => bare d.attrs "idem" && blocks ctx a c d
  | _ => false

def detect (host : Host) (x : Request) : Option End :=
  if check (Context.make x host) x.start && writable x [] then some (.finals []) else none

end KoreLean.Rulings.VacantCast
