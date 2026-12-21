import KoreLean.Rulings.VacantCast
import KoreLean.Rulings.Finals
import KoreLean.Rulings.HeldImage
import KoreLean.Rulings.SetImage
import KoreLean.Builtins.World
import KoreLean.Rulings.ProjectionDomain
import KoreLean.Rulings.ListImages
import KoreLean.Rulings.Algebra
import KoreLean.Rulings.Conditional
import KoreLean.Rulings.Gaps
import KoreLean.Rulings.Generation
import KoreLean.Rulings.Membership
import KoreLean.Rulings.Exhaustion
import KoreLean.Rulings.SharedValue
import KoreLean.Rulings.SinglePoint

namespace KoreLean.Rulings.Structural
open Exec

structure Laws (sig : Signature) (c : Choice) (M : Model) : Prop where
  images : HookImages.Laws sig c M
  family : Family.Laws sig c M
  cycle : CyclicCast.Laws sig M
  terms : UnaryTerms.Laws sig c M
  localCover : Collapse.LocalCover sig c M
  lookup : Collapse.Lookup sig M
  partialMake : PartialMake sig c M
  generation : Generation.Laws sig c M
  separation : Separation.Laws sig c M
  algebra : Algebra.Laws sig M
  conditional : Conditional.Laws sig c M

def standard (base : Standard) : Standard :=
  { base with conventions := fun sig c M => base.conventions sig c M ∧ Laws sig c M }

open Builtin Builtin.Collections

def totalMake (ctx : Context) :=
  selected ctx.readings Collections.offRange == some "no-value" && ctx.sig.declarations.any fun d =>
    match d.args with
    | [t,_] =>
      hookName? d.attrs == some "LIST.make" && bare d.attrs "total" && bare d.attrs "function" &&
      Separation.opOK ctx.sig d ⟨⟨d.name,[]⟩,[t,item],d.result⟩ &&
      domainName? ctx.sig t == some integers.hook && domainName? ctx.sig d.result == some Kind.list.hook &&
      libraryElement ctx.sig .list d.result && ctx.sig.sortOK [] item
    | _ => false

def totalWorld (ctx : Context) : Bool :=
  World.extension ctx.readings && World.domain ctx.sig &&
    ctx.sig.declarations.any fun d =>
      let h : Head := ⟨d.name,[]⟩
      World.worldKeys.any fun key =>
        hookName? d.attrs == some key && bare d.attrs "total" && bare d.attrs "function" &&
        World.functionHead ctx.sig h && Separation.opOK ctx.sig d ⟨h,d.args,d.result⟩ &&
        d.args.all (ctx.sig.sortOK []) && World.off ctx.sig key d.args d.result

def citations (ctx : Context) : Option (List Entry) :=
  if totalWorld ctx then some [.hookResult] else
  if totalMake ctx then some [.partialList,.totalFunction] else
  match Generation.citations ctx with
  | some es => some es
  | none => match Separation.citations ctx with
    | some es => some es
    | none => match Algebra.citations ctx with
      | some es => some es
      | none => Conditional.citations ctx

/-- The whole-text readings that also consult the request's own terms. -/
def named (host : Builtin.Host) (x : Request) : Option (List Entry) :=
  citations (Context.make x host) <|> Membership.citations host x <|>
    Exhaustion.citations host x <|> SharedValue.citations host x <|>
    SinglePoint.citations host x <|> Separation.packedCitations host x <|>
    ListImages.citations (Context.make x host) <|> ProjectionDomain.citations (Context.make x host)

def detect (host : Builtin.Host) (x : Request) : Option End := do
  let es ← named host x
  return .noModel (← Refute.citing (Context.make x host) es)

def priorClash (host : Builtin.Host) (x : Request) : Option End := do
  guard (x.signature.declarations.any fun d =>
    bare d.attrs "total" && (hasHook d.attrs "LIST.make" || World.worldKeys.any (hasHook d.attrs)))
  let ctx := Context.make x host
  guard (totalMake ctx || totalWorld ctx)
  detect host x

/-- A positive reduction cannot take precedence over a known clash.
    Defer to ordinary search for its original refutation and citation. -/
def earlyFinal (compile : HostCompiler) (x : Request) : Option End := do
  let host := compile x
  let answer ← VacantCast.detect host x <|> Stationary.detect host x <|> SetImage.detect host x <|> SetImage.sliced host x <|> HeldImage.detect host x
  guard ((P1.refusal x).isNone && (gate x).isNone &&
    (inconsistent? x.signature).isNone && (refute? compile x).isNone &&
    (!unopposed x.signature || (audit? compile x).isNone) && (detect host x).isNone)
  return answer

def beforeSearch (compile : HostCompiler) (x : Request) : Option End :=
  if (P1.refusal x).isNone then priorClash (compile x) x <|> earlyFinal compile x else none

theorem beforeSearch_invalid {x : Request} {id : String} (host : HostCompiler)
    (invalid : P1.refusal x = some id) : beforeSearch host x = none := by
  simp [beforeSearch,invalid]

def replay (host : Builtin.Host) (x : Request) (e : End) :=
  (P1.refusal x).isNone && (detect host x == some e ||
    ((gate x).isNone && (VacantCast.detect host x == some e || (Stationary.detect host x == some e ||
      (SetImage.detect host x == some e || (SetImage.sliced host x == some e || HeldImage.detect host x == some e))))))

def detector (text : Gaps.GapSource) (cache : Builtin.Equality.Cache) (host : Builtin.Host) : Detector :=
  fun x fs => detect host x <|> Finals.detect host x fs <|> Gaps.runtimeDetector text cache host x fs

end KoreLean.Rulings.Structural
