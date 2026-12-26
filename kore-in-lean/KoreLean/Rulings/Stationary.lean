import KoreLean.Builtins.Buffer
import KoreLean.Builtins.RangeMap.Support
import KoreLean.Interpreter.Normalize.Values
import KoreLean.Proofs.FreeVars

namespace KoreLean.Rulings.Stationary
open Builtin Exec

def ranges (ctx : Context) : RangeMap.Runtime :=
  ⟨ctx.sig,ctx.readings,RangeMap.keySort ctx.sig,RangeMap.reader.accept ctx.sig ctx.readings,
    RangeMap.reader.compare ctx.sig ctx.readings⟩

def buffersApart (sig : Signature) (s : KSort) (p q : Pat) : Bool :=
  if sig.sortOK [] s ∧ domainName? sig s = some buffers.hook then
    match Buffer.read sig s p.nodeCount p, Buffer.read sig s q.nodeCount q with
    | some a, some b => a.2 != b.2
    | _, _ => false
  else false

/-- Read the projection sentence inside a conjunction with top.
    Rebuild the entire formula to verify the arguments and their order. -/
def wrapped (ctx : Context) (h : Head) (p q : Pat) (f : Formula) : Bool :=
  match f.body with
  | .bin .conj s _ (.bin .imp _ (.bin .conj _ (.app _ [.var x]) (.app _ [.var y])) _) =>
    let t := x.ty
    decide (x ≠ y ∧ x.isSet = false ∧ y.isSet = false ∧ x.ty = y.ty) &&
      ctx.sig.profile? h == some ([t],s) && h.sorts.all (ctx.sig.sortOK []) &&
      ctx.sig.result? p == some t && ctx.sig.result? q == some t && ctx.apart p q &&
      ctx.statedAt s (.bin .conj s (.top s) (.bin .imp s (.bin .conj s
        (.app h [.var x]) (.app h [.var y])) (.app h [.bin .conj t (.var x) (.var y)])))
  | _ => false

def excludes (ctx : Context) : Pat → Pat → Bool
  | .app h [p,q], .app g [.var a,.var b] =>
    h == g && ctx.injective h && a == b && !a.isSet &&
      (buffersApart ctx.sig a.ty p q || ((ranges ctx).apartKeys p q || (ranges ctx).apartBindings p q))
  | .app h [p], .app g [q] =>
    h == g && q.closed && q.binderKinds &&
      ((ctx.injective h && (ranges ctx).apartKeys p q) || ctx.sig.axioms.any (wrapped ctx h p q))
  | _,_ => false

/-- A partial length observation that does not fit the selected width
    must retain its definedness. Keep its original writing at rest. -/
def overflow (ctx : Context) : Pat → Bool
  | .app h [p] => Id.run do
    let some c := call? ctx.sig h [p] | return false
    if c.key != "BYTES.lengthMInt" || ctx.total h then return false
    let some w := ctx.wordWidth? c.op.result | return false
    let .dv s text := ctx.simplify p | return false
    let some bytes := Bytes.decode text | return false
    return domainName? ctx.sig s == some Bytes.domain.hook && bytes.size.log2 ≥ w && bytes.size > 0
  | _ => false

def check (ctx : Context) (start : Pat) : Bool :=
  match ctx.sig.rules with
  | [] => (ctx.sig.declarations.any fun d => hasHook d.attrs "BYTES.lengthMInt") &&
      !start.every (fun p => !overflow ctx p)
  | [r] => excludes ctx start r.lhs && start.every (P1.nodeOK ctx.sig []) &&
      r.lhs.every (P1.nodeOK ctx.sig [])
  | _ => false

def detect (host : Host) (x : Request) : Option End :=
  if check (Context.make x host) x.start && writable x [x.start] then some (.finals [x.start])
  else none

end KoreLean.Rulings.Stationary
