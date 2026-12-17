import KoreLean.Rulings.ListFrame
import KoreLean.Rulings.Descent
import KoreLean.Rulings.Family
import KoreLean.Rulings.DefinedArgs
import KoreLean.Rulings.Factor
import KoreLean.Rulings.Observed
import KoreLean.Rulings.AliasGuard
import KoreLean.Rulings.SetCut
import KoreLean.Rulings.Pointwise
import KoreLean.Rulings.Exclusion
import KoreLean.Rulings.Peers
import KoreLean.Rulings.Cut
import KoreLean.Rulings.Existence
import KoreLean.Rulings.Residual

namespace KoreLean.Rulings.Finals
open Exec Builtin

/-- These reductions use information outside the ordinary normalizer.
    Only inspect completed finals when the text declares a relevant production. -/
def candidate (sig : Signature) :=
  sig.axioms.any (fun f => hasAttr f.attrs "priority" || (f.body matches .bin .disj ..)) ||
  sig.axioms.any (fun f => hasOverload f.conventions) || Context.quantified sig || sig.rules.length == 2 || sig.rules.isEmpty ||
  sig.declarations.any fun d =>
    hasHook d.attrs "LIST.make" || (hasHook d.attrs "INT.mul" && sig.rules.length ≥ 2) ||
    (hookName? d.attrs).any fun key =>
      (key.startsWith "FLOAT." && sig.rules.length ≥ 2) ||
      (key.startsWith "MINT." && !d.params.isEmpty)

def basic (ctx : Context) : List Pat → Option Pat
  | [p] => Collapse.inside ctx p <|> Existence.drop ctx p <|> Cut.range ctx p <|>
      Peers.reduce ctx p <|> Pointwise.reduce ctx p <|> AliasGuard.reduce ctx p <|>
      Observed.cancel ctx p <|> DefinedArgs.reduce ctx p <|> HookImages.drop ctx p
  | [p,q] => Residual.pair ctx p q <|> Residual.pair ctx q p <|>
      Residual.positive ctx p q <|> Residual.positive ctx q p <|> Cut.transfer ctx p q <|>
      Exclusion.reduce ctx p q <|> Factor.reduce ctx p q <|> Descent.reduce ctx p q
  | fs => Cut.cover ctx fs

def reduce (ctx : Context) (fs : List Pat) :=
  (basic ctx fs <|> SetCut.reduce ctx fs) <|> Family.reduce ctx fs

def detect (host : Host) (x : Request) (fs : List Pat) : Option End := do
  if Observed.erase (Context.make x host) fs || CyclicCast.erase (Context.make x host) fs ||
      HookImages.erase (Context.make x host) fs then return .finals []
  guard (candidate x.signature)
  if let some out := ListFrame.reduce (Context.make x host) fs then
    guard (writable x out)
    return .finals out
  let out ← reduce (Context.make x host) fs
  guard (writable x [out])
  return .finals [out]

end KoreLean.Rulings.Finals
