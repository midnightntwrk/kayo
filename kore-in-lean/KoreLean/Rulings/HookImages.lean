import KoreLean.Builtins.World
import KoreLean.Rulings.Carrier
import KoreLean.Rulings.Stationary

namespace KoreLean.Rulings.HookImages
open Builtin Collections Exec

def unparse : Point := ⟨"unparsekore-results","kk:t741-kreflection-unparsekore"⟩

/-- t741 only supplies existence. No particular serialization is chosen.
    At a foreign scalar domain the empty set is outside the result
    carrier under t207(7). Neither rule applies under rest. -/
structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  print : c unparse.key = "any-member" → ∀ s, domainName? sig s = some strings.hook →
    ∀ h, Named sig h [World.k] s "KREFLECTION.printKORE" →
      ∀ i, M.carrier World.k i → Inhabits (M.rel h [i])
  unit : c declaredSort.key = "hook-carries" → ∀ s k, domainName? sig s = some k →
    k ∈ [booleans.hook,strings.hook] → ∀ h, Named sig h [] s "SET.unit" →
      ∀ z, ¬ M.rel h [] z

theorem absent {sig c M}
    (off : ∀ {s k}, domainName? sig s = some k → k ∈ [booleans.hook,strings.hook] → False) :
    Laws sig c M :=
  ⟨fun _ _ d => False.elim (off d (by simp)),fun _ _ _ d m => False.elim (off d m)⟩

theorem unnamed {sig c M}
    (off : ∀ d ∈ sig.declarations, ∀ k, hookName? d.attrs = some k →
      k ∈ ["KREFLECTION.printKORE","SET.unit"] → False) : Laws sig c M :=
  ⟨fun _ _ _ _ ⟨_,decl,key⟩ => False.elim (off _ decl.1 _ key (by simp)),
   fun _ _ _ _ _ _ ⟨_,decl,key⟩ => False.elim (off _ decl.1 _ key (by simp))⟩

def drop (ctx : Context) : Pat → Option Pat
  | .bin .conj s p (.test .ceil t u (.app h [q])) =>
    if s = u ∧ Refute.vertex ctx s p = true ∧ Refute.vertex ctx World.k q = true ∧
      selected ctx.readings unparse = some "any-member" ∧
      domainName? ctx.sig t = some strings.hook ∧ named ctx.sig h [World.k] t "KREFLECTION.printKORE" = true
    then some p else none
  | _ => none

def foreign (ctx : Context) (h : Head) :=
  ctx.sig.declarations.any fun d =>
    (domainName? ctx.sig d.result).any (fun k => [booleans.hook,strings.hook].contains k) &&
    named ctx.sig h [] d.result "SET.unit"

/-- Only descend through pointwise applications. -/
def empty (ctx : Context) : Nat → Pat → Bool
  | n+1,.app h ps => if ps.isEmpty then foreign ctx h else ps.any (empty ctx n)
  | _,_ => false

def erase (ctx : Context) : List Pat → Bool
  | [p] => selected ctx.readings declaredSort == some "hook-carries" &&
    ctx.sig.declarations.any (fun d => hasHook d.attrs "SET.unit") && empty ctx 12 p
  | _ => false

end KoreLean.Rulings.HookImages
