import KoreLean.SelfHost.Written
import KoreLean.Interpreter.Normalize

namespace KoreLean.SelfHost
open Exec

/-- An unknown configuration key prevents the generic equation matcher
from binding an element variable to the raw configuration map. This is
about this particular matching strategy, not the denotation of the map. -/
theorem unknown_key (ctx : Context) (a b c d : Pat)
    (unknown : ctx.knownToken (ty "KConfigVar") "$DEF" = false) :
    ctx.singleton (configMap a b c d) = false := by
  simp only [configMap,List.foldr,binding,call,inj,Context.singleton,Context.literalsKnown,Pat.every,Pat.fold,Pat.foldList,
    List.all_cons,List.all_nil,id_eq,unknown,Bool.false_and,Bool.and_false,Bool.or_false]

theorem initial_binding (ctx : Context) (a b c d : Pat) (v : Var)
    (unknown : ctx.knownToken (ty "KConfigVar") "$DEF" = false) :
    matchEquationArgs ctx.singleton [] [.var v] [configMap a b c d] = none := by
  simp [matchEquationArgs,matchEquation,unknown_key ctx a b c d unknown,guard]

theorem initial_match (ctx : Context) (a b c d : Pat) (eqn : Equation) (v : Var)
    (args : (ctx.tidy eqn).args = [.var v])
    (unknown : ctx.knownToken (ty "KConfigVar") "$DEF" = false) :
    ctx.matchCall (ctx.tidy eqn) [configMap a b c d] = none := by
  simp [Context.matchCall,args,initial_binding ctx a b c d v unknown]

end KoreLean.SelfHost
