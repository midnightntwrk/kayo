import KoreLean.Backend.Runtime
import KoreLean.Parser.Checked
import KoreLean.Rulings.CollectionClash
import KoreLean.Parser.Verbatim
import KoreLean.Registry

namespace KoreLean.Rulings.Gaps

open Builtin

def marked (f : Formula) : Bool :=
  !simplificationAttr f.attrs && (bare f.attrs "owise" || hasAttr f.attrs "priority")

def offForm (f : Formula) : Bool :=
  marked f && match f.body with
  | .bin .rewrites .. =>
    !f.body.every fun
      | .app ⟨"\\or", _⟩ _ | .bin .imp _ (.top _) _ => false
      | .app ⟨"\\and", _⟩ ps => !ps.any fun
        | .un .neg _ (.bot _) => true
        | _ => false
      | _ => true
  | p => !p.every (!isRule ·)

def priority (text : String) (x : Request) : Bool :=
  x.signature.axioms.any marked && text.contains "\\rewrites" &&
    match Parser.Verbatim.definition text with
    | .error _ => false
    | .ok d => (Signature.ofModule d x.root).axioms.any offForm

def hook (sig : Signature) (h : Head) : Option String :=
  sig.symbols[h.name]?.bind fun d => hookName? d.attrs

def width (x : Request) (s : KSort) : Bool :=
  match s with
  | .app m [.app n []] =>
    (x.signature.sorts[m]?).any (fun d => hookName? d.attrs == some "MINT.MInt") &&
    (x.signature.sorts[n]?).any (fun d => MInt.silent n && (MInt.natMarks d).isEmpty) &&
    (MInt.census x.signature s).eraseDups.length > 1
  | _ => false

def unread (sig : Signature) (rs : Readings) (op : String) (args : List Pat) : Bool :=
  match op, args with
  | "FLOAT.pow", [.dv s t, .dv u v] =>
    s == u && domainName? sig s == some "FLOAT.Float" && (BinaryFloat.parse? rs t).any fun a =>
      (BinaryFloat.parse? rs v).any fun b =>
        BinaryFloat.formatOf a == BinaryFloat.formatOf b &&
        (BinaryFloat.number? a.value).any (· < 0) &&
        (BinaryFloat.number? b.value).any (fun q => q.den != 1)
  | "FLOAT.exp", [.dv s t] =>
    domainName? sig s == some "FLOAT.Float" && (BinaryFloat.parse? rs t).any fun a =>
      a.precision > 1024 && (BinaryFloat.number? a.value).any (· != 0)
  | _, _ => false

inductive GapKind where
  | priorityOffForm
  | floatPointUnread
  | mintWidth
  | bytesEnum
  deriving Inhabited, Repr, BEq, DecidableEq

def GapKind.ticket : GapKind → String
  | .priorityOffForm => "unsupported:priority-off-form"
  | .floatPointUnread => "unsupported:float-point-unread"
  | .mintWidth => "unsupported:mint-width"
  | .bytesEnum => "unsupported:bytes-enum"

structure GapHit where
  kind : GapKind
  application : Option Pat
  deriving Inhabited, Repr, BEq

def gap? (x : Request) (ctx : Exec.Context) : Pat → Option GapKind
  | .app h args => do
    let op ← hook ctx.sig h
    if unread ctx.sig x.readings op args then return .floatPointUnread
    if op == "LIST.getMInt" && ctx.resultBound (.app h args) then none
    else if h.sorts.isEmpty && (op.startsWith "MINT." || op.endsWith "MInt") then
      if args.any (fun p => (ctx.sig.result? p).any (width x)) then
        return .mintWidth
    if op == "BYTES.int2bytes" then
      let [_,_,p@(.app e [])] := args | none
      let d ← ctx.sig.symbols[e.name]?
      guard (bare d.attrs "function" && !ctx.inhabited p)
      return .bytesEnum
    none
  | _ => none

def registered (id : String) : Option End :=
  if Registry.tickets.contains id then some (.unsupported id) else none

theorem registered_ticket {id : String} {e : End} (ok : registered id = some e) :
    e = .unsupported id ∧ Registry.Ticket id := by
  unfold registered at ok
  split at ok
  next yes => exact ⟨(Option.some.inj ok).symm, (Registry.ticket_iff _).mp yes⟩
  next => contradiction

structure GapSource where
  text : String
  initial : String
  deriving Inhabited, Repr

def sourceMatches (src : GapSource) (x : Request) : Bool :=
  match Parser.RuleAliases.read
      src.text x.root src.initial x.readings with
  | .ok (.accepted _ y) =>
    decide ({ y with evalMode := x.evalMode } = x)
  | _ => false

inductive GapEvidence
    (host : Builtin.Host)
    (x : Request) (fs : List Pat) :
    String → Prop where

  | priority
      (src : GapSource)
      (same : sourceMatches src x = true)
      (found : Gaps.priority src.text x = true) :
      GapEvidence host x fs "unsupported:priority-off-form"

  | application
      (p : Pat) (k : GapKind)
      (mem : p ∈ fs.flatMap Exec.Conflict.applications)
      (found :
        gap? x (Exec.Context.make x host) p = some k) :
      GapEvidence host x fs k.ticket

def findGap
    (src : GapSource) (host : Builtin.Host)
    (x : Request) (fs : List Pat) : Option GapHit :=
  if priority src.text x && sourceMatches src x then
    some ⟨.priorityOffForm, none⟩
  else
    let ctx := Exec.Context.make x host
    (fs.flatMap Exec.Conflict.applications).findSome? fun p =>
      (gap? x ctx p).map fun k => ⟨k, some p⟩

def detect
    (src : GapSource) (host : Builtin.Host)
    (fallback : Exec.Detector) : Exec.Detector :=
  fun x fs =>
    match findGap src host x fs with
    | some hit => registered hit.kind.ticket
    | none => fallback x fs

theorem findGap_sound
    {src : GapSource} {host : Builtin.Host}
    {x : Request} {fs : List Pat} {hit : GapHit}
    (h : findGap src host x fs = some hit) :
    GapEvidence host x fs hit.kind.ticket := by
  unfold findGap at h
  split at h
  next yes =>
    cases Option.some.inj h
    obtain ⟨found, same⟩ := Bool.and_eq_true_iff.mp yes
    exact .priority src same found
  next =>
    obtain ⟨p, mem, hit⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨k, found, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact .application p k mem found

def runtimeDetector (text : GapSource) (cache : Equality.Cache) (host : Host) : Exec.Detector :=
  detect text host fun x fs =>
    CollectionClash.detect cache host x <|> Backend.detectWith cache host x fs

open Parser

structure Prepared (src : GapSource) (x : Request) where
  priorityHit : Thunk Bool
  priority_eq : priorityHit.get = (priority src.text x && sourceMatches src x)

def project (root : String) (d : Definition) : Bool :=
  (Signature.formulas ((d.scope root).flatMap KModule.sentences)).any offForm

theorem project_eq (root : String) (d : Definition) :
    project root d = (Signature.ofModule d root).axioms.any offForm := by
  rw [Signature.ofModule, Signature.axioms, Signature.sentences_ofSentences]
  rfl

def prepare {text root : String} (source : PriorityProjection.Source text (project root))
    (initial : String) (rs : Readings) (mode : EvalMode) {written y : Request}
    (ok : RuleAliases.read text root initial rs = .ok (.accepted written y)) :
    Prepared ⟨text,initial⟩ { y with evalMode := mode } :=
  let x := { y with evalMode := mode }
  let src : GapSource := ⟨text,initial⟩
  let hit := fun _ : Unit =>
    if x.root = root ∧ x.readings = rs then
      match source.bit with
      | some b => x.signature.axioms.any marked && text.contains "\\rewrites" && b
      | none => priority text x
    else priority text x && sourceMatches src x
  ⟨.mk hit, by
    change hit () = (priority text x && sourceMatches src x)
    unfold hit
    split
    next h =>
      have same : sourceMatches src x = true := by
        unfold sourceMatches
        rw [h.1, h.2]
        simp [src, ok, x]
      rw [same, Bool.and_true]
      cases hb : source.bit with
      | none => rfl
      | some b =>
        obtain ⟨d, parsed, rfl⟩ := source.bit_eq b hb
        rw [priority, parsed, h.1, project_eq]
    next => rfl⟩

private def collection (ctx : Exec.Context) (cache : Equality.Cache) (x : Request) :
    Option End := do
  guard (Entry.collectionValues.bears ctx.sig)
  let es ← CollectionClash.citations ctx cache x
  let ids ← Exec.Refute.citing ctx es
  return .noModel ids

def detectPrepared {src : GapSource} {x : Request} (p : Prepared src x)
    (ctx : Exec.Context) (cache : Equality.Cache) (fs : List Pat) : Option End :=
  if p.priorityHit.get then registered GapKind.priorityOffForm.ticket
  else
    match (fs.flatMap Exec.Conflict.applications).findSome? (gap? x ctx) with
    | some k => registered k.ticket
    | none => collection ctx cache x <|>
      Unwritten.detect x ((Equality.reader cache).accept ctx.sig x.readings) ctx.inhabited fs

theorem detectPrepared_eq {src : GapSource} {x : Request} (p : Prepared src x)
    (host : Host) (cache : Equality.Cache) (fs : List Pat) :
    detectPrepared p (Exec.Context.make x host) cache fs = runtimeDetector src cache host x fs := by
  unfold detectPrepared runtimeDetector detect findGap
  rw [p.priority_eq]
  split
  · rfl
  · generalize fs.flatMap Exec.Conflict.applications = ps
    induction ps with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.findSome?_cons]
      cases gap? x (Exec.Context.make x host) q with
      | none => exact ih
      | some => rfl

end KoreLean.Rulings.Gaps
