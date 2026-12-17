import KoreLean.Interpreter.Normalize
import KoreLean.Builtins.Collections.Meet.Solve

namespace KoreLean.Exec

open Builtin.Collections.Meet (Goal Solution)

namespace Context

mutual
  /-- Retain forced assignments even when the full match fails. The
      substituted domain must still be tested, including repeated variables. -/
  def forced (ctx : Context) (env : Bindings) : Pat → Pat → Bindings
    | .var x, q => (ctx.bindTree env (.var x) q).getD env
    | .app h ps, .app g qs =>
      if h == g && ctx.injective h then ctx.forcedArgs env ps qs else env
    | .bin .conj _ p q, src => ctx.forced (ctx.forced env p src) q src
    | _, _ => env

  def forcedArgs (ctx : Context) (env : Bindings) : List Pat → List Pat → Bindings
    | p :: ps, q :: qs => ctx.forcedArgs (ctx.forced env p q) ps qs
    | _, _ => env
end

def applyBindings (ctx : Context) (env : Bindings) (p : Pat) : Pat :=
  ctx.normalize (p.subst KSort.var (fun x => env.lookup x))

end Context

/-- The variable has the value of the closed term. -/
def equation (s : KSort) (b : Var × Pat) : Pat :=
  .test .ceil b.1.ty s (.bin .conj b.1.ty (.var b.1) b.2)

def equated (s : KSort) (env : Bindings) (body : Pat) : Pat :=
  env.foldr (fun b rest => .bin .conj s (equation s b) rest) body

/-- A finite disjunction of solved forms. -/
def solved (s : KSort) : List (Bindings × Pat) → Pat
  | [] => .bot s
  | c :: rest => .bin .disj s (equated s c.1 c.2) (solved s rest)

def unequated : Pat → Bindings × Pat
  | .bin .conj _ (.test .ceil _ _ (.bin .conj _ (.var x) v)) rest =>
    let (env, body) := unequated rest
    ((x, v) :: env, body)
  | p => ([], p)

def unsolvedList : Pat → Option (List (Bindings × Pat))
  | .bot _ => some []
  | .bin .disj _ a rest => (unsolvedList rest).map fun more => unequated a :: more
  | _ => none

/-- Accept only the exact written form. -/
def unsolved (s : KSort) (p : Pat) : Option (List (Bindings × Pat)) :=
  match unsolvedList p with
  | some cases => if solved s cases == p then some cases else none
  | none => none

mutual
  def matchOpen (env : Bindings) : Pat → Pat → Option Bindings
    | .var x, v =>
      match env.lookup x with
      | some old => if old == v then some env else none
      | none => some ((x,v) :: env)
    | .app f xs, .app g ys => if f == g then matchOpenArgs env xs ys else none
    | _, _ => none

  def matchOpenArgs (env : Bindings) : List Pat → List Pat → Option Bindings
    | [], [] => some env
    | p :: ps, q :: qs =>
      match matchOpen env p q with
      | some mid => matchOpenArgs mid ps qs
      | none => none
    | _, _ => none
end

end KoreLean.Exec
