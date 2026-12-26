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

private def priorShape (sig : Signature) : Bool :=
  sig.declarations.any fun d =>
    bare d.attrs "total" && (hasHook d.attrs "LIST.make" || World.worldKeys.any (hasHook d.attrs))

def priorClash (host : Builtin.Host) (x : Request) : Option End := do
  guard (priorShape x.signature)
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

private def vacantShape : Pat → Bool
  | .app ⟨"inj", [_, _]⟩ [_] => true
  | _ => false

private def earlyShape (sig : Signature) (start : Pat) : Bool :=
  vacantShape start || match sig.rules with
  | [] => sig.declarations.any fun d => hasHook d.attrs "BYTES.lengthMInt"
  | [_] | [_, _] => true
  | _ => false

private def earlyAnswer (ctx : Context) (x : Request) : Option End :=
  (if VacantCast.check ctx x.start && writable x [] then some (.finals []) else none) <|>
  (if Stationary.check ctx x.start && writable x [x.start] then some (.finals [x.start]) else none) <|>
  SetImage.detect ctx.host x <|> SetImage.sliced ctx.host x <|> HeldImage.detect ctx.host x

private theorem earlyAnswer_none (host : Host) (x : Request)
    (shape : earlyShape x.signature x.start = false) :
    earlyAnswer (Context.make x host) x = none := by
  have vacant : VacantCast.check (Context.make x host) x.start = false := by
    have noCast := (Bool.or_eq_false_iff.mp shape).1
    unfold VacantCast.check
    split <;> simp_all [vacantShape]
  unfold earlyShape at shape
  have rules := (Bool.or_eq_false_iff.mp shape).2
  have sig : (Context.make x host).sig = x.signature := rfl
  have readyHost : (Context.make x host).host = host := rfl
  cases hs : x.signature.rules with
  | nil =>
    simp only [hs] at rules
    simp [earlyAnswer, vacant, Stationary.check, sig, readyHost, hs, rules,
      SetImage.detect, SetImage.pair?, SetImage.sliced, SetImage.slice?, HeldImage.detect,
      HeldImage.binary, HeldImage.dropped, HeldImage.drop?]
  | cons r rs =>
    cases rs with
    | nil => simp [hs] at rules
    | cons s rs =>
      cases rs with
      | nil => simp [hs] at rules
      | cons t rs =>
        simp [earlyAnswer, vacant, Stationary.check, sig, readyHost, hs,
          SetImage.detect, SetImage.pair?, SetImage.sliced, SetImage.slice?, HeldImage.detect,
          HeldImage.binary, HeldImage.dropped, HeldImage.drop?]
        split <;> try rfl
        split <;> try rfl
        split <;> simp [HeldImage.solve, hs]

private def prepare (sig : Signature) (host : Host) (x : Request) : Context :=
  ⟨sig, x.readings, host, { facts sig x.readings with
    evalMode := x.evalMode, unsettled := MInt.unsettled x }⟩

private def detectPrepared (ctx : Context) (x : Request) : Option End := do
  let es ← citations ctx <|> Membership.citations ctx.host x <|>
    Exhaustion.citations ctx.host x <|> SharedValue.citations ctx.host x <|>
    SinglePoint.citations ctx.host x <|> Separation.packedCitations ctx.host x <|>
    ListImages.citations ctx <|> ProjectionDomain.citations ctx
  return .noModel (← Refute.citing ctx es)

private def priorPrepared (shape : Bool) (ctx : Context) (x : Request) : Option End := do
  guard shape
  guard (totalMake ctx || totalWorld ctx)
  detectPrepared ctx x

private def earlyPrepared (compile : HostCompiler) (ctx : Context) (x : Request) : Option End := do
  let answer ← earlyAnswer ctx x
  guard ((gate x).isNone && (inconsistent? ctx.sig).isNone &&
    (auditWith compile x ctx).isNone && (detectPrepared ctx x).isNone)
  return answer

private theorem earlyPrepared_eq (compile : HostCompiler) (x : Request)
    (valid : (P1.refusal x).isNone = true) :
    earlyPrepared compile (Context.make x (compile x)) x = earlyFinal compile x := by
  have hd : detectPrepared (Context.make x (compile x)) x = detect (compile x) x := rfl
  have ha : auditWith compile x (Context.make x (compile x)) = audit? compile x := rfl
  have hs : (Context.make x (compile x)).sig = x.signature := rfl
  simp only [earlyPrepared, earlyFinal, hd, ha, hs, refute?, valid, Bool.true_and]
  change (earlyAnswer (Context.make x (compile x)) x >>= _) =
    (earlyAnswer (Context.make x (compile x)) x >>= _)
  cases unopposed x.signature <;> simp

private def beforeSearchFast (compile : HostCompiler) (x : Request) : Option End :=
  if (P1.refusal x).isNone then
    let sig := x.signature
    let prior := priorShape sig
    let early := earlyShape sig x.start
    if prior || early then
      let ctx := prepare sig (compile x) x
      priorPrepared prior ctx x <|> (if early then earlyPrepared compile ctx x else none)
    else none
  else none

@[csimp] private theorem beforeSearch_eq_fast : beforeSearch = beforeSearchFast := by
  funext compile x
  have hp : priorPrepared (priorShape x.signature) (Context.make x (compile x)) x =
      priorClash (compile x) x := rfl
  have hc : prepare x.signature (compile x) x = Context.make x (compile x) := rfl
  by_cases valid : (P1.refusal x).isNone = true
  · cases early : earlyShape x.signature x.start with
    | false =>
      have noneEarly : earlyPrepared compile (Context.make x (compile x)) x = none := by
        simp [earlyPrepared, earlyAnswer_none (compile x) x early]
      cases prior : priorShape x.signature <;>
        simp [beforeSearch, beforeSearchFast, valid, early, prior, hc, ← hp,
          ← earlyPrepared_eq compile x valid, noneEarly, priorPrepared, guard]
    | true =>
      simp [beforeSearch, beforeSearchFast, valid, early, hc, hp, earlyPrepared_eq compile x valid]
  · simp [beforeSearch, beforeSearchFast, valid]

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
