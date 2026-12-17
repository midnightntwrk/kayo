import KoreLean.Interpreter.Refute

namespace KoreLean.Rulings.Apartness
open Exec

/-- Prefer a proof independent of the subsort convention. Written
    injectivity is available even when several injections are marked. -/
def independent (ctx : Context) : Context :=
  {ctx with info := {ctx.info with uniqueCast := false}}

def through (ctx : Context) (h : Head) : List Entry :=
  if ctx.info.injections.contains h then []
  else if ctx.directInjection h && !(independent ctx).injective h then [.coherence]
  else if ctx.freeConstructor h || ctx.uncoveredMember h ||
      ctx.rigidMono h then []
  else if ctx.injectiveMark h then
    ((ctx.info.plain[h.name]?).map Entry.injectivity).toList
  else []

/- Follow the successful branch of Context.apart, descending through
    just the first distinguishing argument in the chosen derivation. -/
mutual
  def reason (ctx : Context) : Pat → Pat → List Entry
    | .dv s _, .dv .. =>
      if (Builtin.domainName? ctx.sig s).isSome then [.hookAttribute] else []
    | .app h ps, .app g qs =>
      if ctx.separated h g then
        if (independent ctx).separated h g then [] else [.coherence]
      else through ctx h ++ argument ctx ps qs
    | .bin .conj _ p q, b => if ctx.apart p b then reason ctx p b else reason ctx q b
    | .bind .ex _ _ p, b => reason ctx p b
    | _,_ => []

  def argument (ctx : Context) : List Pat → List Pat → List Entry
    | p :: ps, q :: qs => if ctx.apart p q then reason ctx p q else argument ctx ps qs
    | _,_ => []
end

def explain (ctx : Context) (p q : Pat) : Option (List Entry) :=
  if ctx.apart p q then some (reason ctx p q)
  else if ctx.apart q p then some (reason ctx q p)
  else none

def evidence (ctx : Context) (p q : Pat) : Option (List Entry) := do
  guard (Conflict.disjoint ctx p q)
  explain (independent ctx) p q <|> (if uniqueInjection ctx.sig then explain ctx p q else none)

theorem sound {ctx : Context} {p q : Pat} (ok : (evidence ctx p q).isSome = true) :
    Conflict.disjoint ctx p q = true := by
  apply Classical.byContradiction
  intro h
  simp [evidence,guard,h] at ok
  contradiction

end KoreLean.Rulings.Apartness
