import KoreLean.Rulings.Generation

/-! Written sentences of a left inverse's shape that nothing anchors.
    A free variable of an axiom is read at every element, so a side fixed
    while that variable ranges over a sort leaves the sort one element. -/

namespace KoreLean.Rulings.OneElement
open Exec Exec.Refute

/-- A written sentence read as it stands, at one checked sort instance. -/
def read (ctx : Context) (s : KSort) (f : Formula) :=
  (ctx.sig.axioms.any fun g => decide (g = f)) && asserted f && CellErratum.retained ctx.sig f &&
    EquationOrder.direct ctx.readings (EquationOrder.families ctx.sig) f &&
    P1.patternOK ctx.sig f.params f.body && ctx.sig.sortOK [] s &&
    (ctx.sig.result? f.body).any fun t => t.subst (fun _ => s) == s

/-- The entries of the conventions a check is lost without. A family
    member stands apart by t407, whatever t396 reads. -/
def resting (host : Builtin.Host) (x : Request) (check : Context → Bool) : List Entry :=
  let found := Convention.all.filter fun c =>
    c.entry.bears x.signature && !check (Context.make (c.without x) host)
  let kept := if found.contains .overloadApart then found.filter (· != .constructorApart) else found
  kept.map Convention.entry

/-- The variables an application writes as its arguments. -/
def variables? : List Pat → Option (List Var)
  | [] => some []
  | .var v :: ps => (variables? ps).map (v :: ·)
  | _ => none

def premise (r : KSort) (x : Var) (c : Pat) : Pat :=
  .bin .conj r (.top r) (.bin .conj r (.cmp .mem x.ty r (.var x) c) (.top r))

def law (r t : KSort) (x : Var) (c side : Pat) (key : Var) : Pat :=
  .bin .imp r (premise r x c) (.cmp .eq t r side (.bin .conj t (.var key) (.top t)))

/-- The premise's term is one closed term whatever the key is, and the
    side does not mention the key: the side is every element of the sort. -/
def unanchored (ctx : Context) (s : KSort) (f : Formula) : Bool :=
  match f.body.instantiate (fun _ => s) with
  | .bin .imp _ (.bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var x) c) (.top _)))
      (.cmp .eq _ _ side (.bin .conj _ (.var key) (.top _))) =>
    f.body.instantiate (fun _ => s) == law s s x c side key && read ctx s f &&
      elemVar s key && !x.isSet && x != key && checkedAt ctx x.ty c &&
      (ctx.normalize c).closed && vertex ctx x.ty (ctx.normalize c) &&
      !side.freeVars.contains key && P1.patternOK ctx.sig [] side
  | _ => false

/-- The premise puts the key in an injective symbol's term at each element
    of the sort, and the side is closed: the symbol has one value there. -/
def keyed (ctx : Context) (s : KSort) (f : Formula) : Bool :=
  match f.body.instantiate (fun _ => s) with
  | .bin .imp _ (.bin .conj _ (.top _) (.bin .conj _ (.cmp .mem _ _ (.var z) (.app g [.var y])) (.top _)))
      (.cmp .eq _ _ side (.bin .conj _ (.var _) (.top _))) =>
    f.body.instantiate (fun _ => s) == law s z.ty z (.app g [.var y]) side z && read ctx s f &&
      elemVar s y && !z.isSet && z != y &&
      ctx.sig.profile? g == some ([s],z.ty) && g.sorts.all (ctx.sig.sortOK []) && ctx.injective g &&
      (ctx.info.injections.contains g || ctx.directInjection g) &&
      checkedAt ctx z.ty (.app g [.var y]) && ctx.inhabited (.app g [.var y]) &&
      side.closed && P1.patternOK ctx.sig [] side
  | _ => false

def collapses (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => unanchored ctx s f || keyed ctx s f

end KoreLean.Rulings.OneElement
