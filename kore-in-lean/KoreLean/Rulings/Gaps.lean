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

def gap? (x : Request) (ctx : Exec.Context) : Pat → Option String
  | .app h args => do
    let op ← hook ctx.sig h
    if unread ctx.sig x.readings op args then return "unsupported:float-point-unread"
    if op == "LIST.getMInt" && ctx.resultBound (.app h args) then none
    else if h.sorts.isEmpty && (op.startsWith "MINT." || op.endsWith "MInt") then
      if args.any (fun p => (ctx.sig.result? p).any (width x)) then
        return "unsupported:mint-width"
    if op == "BYTES.int2bytes" then
      let [_,_,p@(.app e [])] := args | none
      let d ← ctx.sig.symbols[e.name]?
      guard (bare d.attrs "function" && !ctx.inhabited p)
      return "unsupported:bytes-enum"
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

def detect (text : String) (host : Host) (fallback : Exec.Detector) : Exec.Detector := fun x fs =>
  if priority text x then registered "unsupported:priority-off-form"
  else
    let ctx := Exec.Context.make x host
    ((fs.flatMap Exec.Conflict.applications).findSome? (gap? x ctx)).bind registered <|>
      fallback x fs

def runtimeDetector (text : String) (cache : Equality.Cache) (host : Host) : Exec.Detector :=
  detect text host fun x fs =>
    CollectionClash.detect cache host x <|> Backend.detectWith cache host x fs

end KoreLean.Rulings.Gaps
