import KoreLean.Interpreter.Consistency
import KoreLean.Interpreter.Alternatives

namespace KoreLean.Exec.Refute

open Builtin

structure Cycle where
  sort : KSort
  first : Pat
  path : List Pat
  deriving Inhabited, Repr, DecidableEq

def vertex (ctx : Context) (s : KSort) (p : Pat) :=
  ctx.sig.result? p == some s && P1.patternOK ctx.sig [] p && ctx.inhabited p

/-- A family of identical equations states its common body regardless of
    missing priority numbers. Select a least-ranked copy in each model. -/
def sameFamily (name : String) (g : Formula) :=
  (EquationOrder.lhs? g.body).any (fun l => l.head.name == name)

def duplicate (sig : Signature) (f : Formula) :=
  (EquationOrder.lhs? f.body).any fun lhs =>
    sig.axioms.all fun g => !sameFamily lhs.head.name g ||
      (g.body == f.body && g.params == f.params && asserted g && CellErratum.retained sig g)

def assertion (sig : Signature) (f : Formula) :=
  factAxiom sig f || duplicate sig f

/-- Use a written assertion at a single, explicitly checked sort instance. -/
def stated (ctx : Context) (s : KSort) (p : Pat) : Bool :=
  ctx.sig.sortOK [] s && ctx.sig.axioms.any fun f =>
    assertion ctx.sig f && P1.patternOK ctx.sig f.params f.body &&
      (ctx.sig.result? f.body).any (fun t => (t.subst fun _ => s) == s) &&
      f.body.instantiate (fun _ => s) == p

def names (ctx : Context) (s : KSort) (a b : Pat) :=
  ctx.normalize a == b || stated ctx s (.cmp .eq s s a b)

/-- A written disjunction of complements can close an odd walk, even
    when the text uses different names for its endpoints. -/
def closing (ctx : Context) (s : KSort) (p last : Pat) : Bool :=
  Conflict.disjoint ctx p last || ctx.sig.axioms.any fun f =>
    match f.body with
    | .bin .disj _ (.un .neg _ a) (.un .neg _ b) =>
      vertex ctx s a && vertex ctx s b && names ctx s a p && names ctx s b last &&
      stated ctx s (.bin .disj s (.un .neg s a) (.un .neg s b))
    | _ => false

def odd (ctx : Context) (s : KSort) (last p : Pat) : List Pat → Bool
  | [] => closing ctx s p last
  | a :: b :: tail => vertex ctx s a && vertex ctx s b &&
    Conflict.disjoint ctx p a && Conflict.disjoint ctx a b && odd ctx s last b tail
  | [_] => false

def elemVar (s : KSort) (v : Var) := v.ty == s && !v.isSet

def value (ctx : Context) (s : KSort) (p : Pat) :=
  vertex ctx s p && ctx.singleton p

def pair (s : KSort) (x y : Var) (op : CompareOp) : Pat :=
  .bind .all s x (.bind .all s y (.cmp op s s (.var x) (.var y)))

def equalTo (s : KSort) (x : Var) (op : CompareOp) (a : Pat) : Pat :=
  .bind .all s x (.cmp op s s (.var x) a)

inductive Limit where
  | pair (x y : Var) (op : CompareOp)
  | term (x : Var) (op : CompareOp) (a : Head)
  | cover (a : Head)
  deriving DecidableEq, Repr, Inhabited

def triple (s : KSort) (x y z : Var) : Pat :=
  .bind .all s x (.bind .all s y (.bind .all s z
    (.bin .disj s (.cmp .eq s s (.var x) (.var y))
      (.bin .disj s (.cmp .eq s s (.var y) (.var z)) (.cmp .eq s s (.var x) (.var z))))))

def triplet : Pat → Option (Var × Var × Var)
  | .bind .all _ x (.bind .all _ y (.bind .all _ z _)) => some (x,y,z)
  | _ => none

def writtenTwo (ctx : Context) (s : KSort) :=
  ctx.sig.axioms.any fun f => (triplet f.body).any fun (x,y,z) =>
    elemVar s x && elemVar s y && elemVar s z && x != y && x != z && y != z &&
    stated ctx s (triple s x y z)

def two (ctx : Context) (s : KSort) :=
  domainName? ctx.sig s == some booleans.hook || ctx.wordWidth? s == some 1 ||
    writtenTwo ctx s

def Cycle.check (ctx : Context) (c : Cycle) :=
  two ctx c.sort && vertex ctx c.sort c.first && odd ctx c.sort c.first c.first c.path

def path? (ctx : Context) (s : KSort) (last : Pat) (pool : List Pat) (p : Pat) : Nat → Option (List Pat)
  | 0 => if closing ctx s p last then some [] else none
  | n + 1 => pool.findSome? fun a => do
    guard (Conflict.disjoint ctx p a)
    pool.findSome? fun b => do
      guard (Conflict.disjoint ctx a b)
      return a :: b :: (← path? ctx s last pool b n)

private def distinctSortsAux : List KSort → Std.HashSet KSort → List KSort → List KSort
  | [], _, acc => acc.reverse
  | s :: ss, seen, acc =>
    if seen.contains s then distinctSortsAux ss seen acc
    else distinctSortsAux ss (seen.insert s) (s :: acc)

private theorem distinctSortsAux_eq (ss : List KSort) (seen : Std.HashSet KSort)
    (acc : List KSort) (members : ∀ s, seen.contains s = acc.contains s) :
    distinctSortsAux ss seen acc = List.eraseDupsBy.loop (· == ·) ss acc := by
  induction ss generalizing seen acc with
  | nil => rfl
  | cons s ss ih =>
    rw [distinctSortsAux, List.eraseDupsBy.loop, List.any_beq, members]
    cases acc.contains s
    · apply ih
      intro t
      rw [Std.HashSet.contains_insert, List.contains_cons, members, BEq.comm]
    · exact ih seen acc members

private def distinctSorts (ss : List KSort) : List KSort := ss.eraseDups

private def distinctSortsFast (ss : List KSort) : List KSort := distinctSortsAux ss {} []

@[csimp] private theorem distinctSorts_eq_fast : @distinctSorts = @distinctSortsFast := by
  funext ss
  exact (distinctSortsAux_eq ss _ [] (fun _ => by simp)).symm

def cycle? (ctx : Context) (atoms : List Pat) : Option Cycle :=
  let sorts := distinctSorts (atoms.filterMap ctx.sig.result?)
  sorts.findSome? fun s => do
    guard (two ctx s)
    let unary := ctx.sig.declarations.filterMap fun d =>
      if d.args == [s] && d.result == s && d.params.isEmpty && bare d.attrs "constructor"
      then some (Head.mk d.name []) else none
    let extra := unary.flatMap fun h =>
      ["true","false"].map fun t => Pat.app h [.dv s t]
    let pool := (atoms ++ extra).filter (vertex ctx s)
    guard (pool.length ≤ 16)
    [1,2].findSome? fun n => pool.findSome? fun p =>
      (path? ctx s p pool p n).map fun path => ⟨s,p,path⟩

def Limit.check (ctx : Context) (s : KSort) : Limit → Bool
  | .pair x y op => elemVar s x && elemVar s y && x != y && stated ctx s (Refute.pair s x y op)
  | .term x op a => elemVar s x && value ctx s (.app a []) &&
    stated ctx s (equalTo s x op (.app a []))
  | .cover a => value ctx s (.app a []) &&
    stated ctx s (.bin .disj s (.app a []) (.bot s))

def limit? : Pat → Option Limit
  | .bind .all _ x (.bind .all _ y (.cmp op ..)) => some (.pair x y op)
  | .bind .all _ x (.cmp op _ _ _ (.app a [])) => some (.term x op a)
  | .bin .disj _ (.app a []) (.bot _) => some (.cover a)
  | _ => none

def needsTwo (s : KSort) (x y : Var) : Pat :=
  .bind .ex s x (.bind .ex s y (.un .neg s (.cmp .eq s s (.var x) (.var y))))

inductive Excess where
  | notAll (v : Var) (op : CompareOp) (a : Head)
  | apart (x y : Var)
  | denied (x y : Var) (op : CompareOp)
  | inverse (v : Var) (f : Head) (p a b : Pat)
  deriving DecidableEq, Repr, Inhabited

def Excess.check (ctx : Context) (s : KSort) : Excess → Bool
  | .notAll v op a => elemVar s v && value ctx s (.app a []) &&
    stated ctx s (.un .neg s (equalTo s v op (.app a [])))
  | .apart x y => elemVar s x && elemVar s y && stated ctx s (needsTwo s x y)
  | .denied x y op => elemVar s x && elemVar s y && stated ctx s (.un .neg s (Refute.pair s x y op))
  | .inverse v f p a b =>
    !v.isSet && vertex ctx v.ty a && vertex ctx v.ty b && Conflict.disjoint ctx a b &&
    P1.patternOK ctx.sig [] p && ctx.sig.result? p == some s &&
    stated ctx v.ty (.cmp .eq v.ty v.ty (.app f [p]) (.var v))

structure Collapse where
  sort : KSort
  bound : Limit
  excess : Excess
  deriving DecidableEq, Repr, Inhabited

def Collapse.check (ctx : Context) (w : Collapse) :=
  w.bound.check ctx w.sort && w.excess.check ctx w.sort

def collapse? (ctx : Context) (atoms : List Pat) : Option Collapse :=
  ctx.sig.axioms.findSome? fun law => do
    let (s,excess) ← match law.body with
      | .un .neg s (.bind .all _ v (.cmp op _ _ _ (.app a []))) =>
        some (s,Excess.notAll v op a)
      | .un .neg s (.bind .all _ v (.bind .all _ w (.cmp op ..))) =>
        some (s,Excess.denied v w op)
      | .bind .ex s v (.bind .ex _ w (.un .neg _ (.cmp .eq ..))) =>
        some (s,Excess.apart v w)
      | .cmp .eq _ _ (.app f [p@(.app _ _)]) (.var v) => do
        let s ← ctx.sig.result? p
        let pool := atoms.filter (vertex ctx v.ty)
        guard (pool.length ≤ 24)
        let (a,b) ← pool.findSome? fun a => (pool.find? (Conflict.disjoint ctx a)).map (a,·)
        some (s,Excess.inverse v f p a b)
      | _ => none
    guard (excess.check ctx s)
    let bound ← (ctx.sig.axioms.filterMap fun f => limit? f.body).find? (Limit.check ctx s)
    return ⟨s,bound,excess⟩

/-- Separation survives a common normal form, or a singleton bound on
    the entire carrier. Normalization can supply the missing existence. -/
structure Coincidence where
  sort : KSort
  left : Pat
  right : Pat
  bound : Option Limit
  deriving Inhabited, Repr, DecidableEq

def living (ctx : Context) (s : KSort) (p : Pat) :=
  ctx.sig.result? p == some s && P1.patternOK ctx.sig [] p &&
    (ctx.inhabited p || ctx.inhabited (ctx.normalize p))

/-- A binary application at independent variables can be separated from a
    particular closed term even when their heads alone are not separated. -/
def writtenDisjoint (ctx : Context) (s : KSort) (p q : Pat) :=
  match p with
  | .app h [a,b] => ctx.sig.axioms.any fun f => match f.body with
    | .un .neg _ (.bin .conj _ (.app _ [.var x,.var y]) _) =>
      decide (x ≠ y ∧ x.isSet = false ∧ y.isSet = false ∧ q.closed = true ∧
        ctx.lawTyped x.ty a = true ∧ ctx.lawTyped y.ty b = true ∧
        ctx.statedAt s (.un .neg s (.bin .conj s (.app h [.var x,.var y]) q)) = true)
    | _ => false
  | _ => false

def Coincidence.check (ctx : Context) (w : Coincidence) :=
  (Conflict.disjoint ctx w.left w.right || writtenDisjoint ctx w.sort w.left w.right) &&
    living ctx w.sort w.left && living ctx w.sort w.right &&
    match w.bound with
    | none => ctx.normalize w.left == ctx.normalize w.right
    | some l => l.check ctx w.sort

private def coincidencePool (ps : List Pat) : Option (List Pat) := do
  let pool := ps.eraseDups.filter Pat.closed
  guard (pool.length ≤ 96)
  return pool

private def collectClosed : List Pat → List Pat → Nat → Option (List Pat)
  | [], acc, _ => some acc.reverse
  | p :: ps, acc, room =>
    if p.closed && !acc.contains p then
      match room with
      | 0 => none
      | n + 1 => collectClosed ps (p :: acc) n
    else collectClosed ps acc room

private theorem filterDistinct (ps acc : List Pat) :
    (List.eraseDupsBy.loop (· == ·) ps acc).filter Pat.closed =
      List.eraseDupsBy.loop (· == ·) (ps.filter Pat.closed) (acc.filter Pat.closed) := by
  induction ps generalizing acc with
  | nil => simp [List.eraseDupsBy.loop, List.filter_reverse]
  | cons p ps ih =>
    by_cases closed : p.closed = true
    · have members : (acc.filter Pat.closed).contains p = acc.contains p := by
        rw [Bool.eq_iff_iff]
        simp only [List.contains_iff_mem, List.mem_filter, closed, and_true]
      simp only [List.eraseDupsBy.loop, List.any_beq, List.filter_cons, closed, ite_true, members]
      cases acc.contains p <;> simp [ih, closed]
    · simp only [List.eraseDupsBy.loop, List.any_beq, List.filter_cons, closed]
      cases acc.contains p <;> simp [ih, closed]

private theorem distinctLength (ps acc : List Pat) :
    acc.length ≤ (List.eraseDupsBy.loop (· == ·) ps acc).length := by
  induction ps generalizing acc with
  | nil => simp [List.eraseDupsBy.loop]
  | cons p ps ih =>
    simp only [List.eraseDupsBy.loop, List.any_beq]
    cases acc.contains p
    · exact Nat.le_trans (Nat.le_succ _) (ih (p :: acc))
    · exact ih acc

private theorem collectClosed_eq (ps acc : List Pat) (room : Nat) :
    collectClosed ps acc room =
      let full := List.eraseDupsBy.loop (· == ·) (ps.filter Pat.closed) acc
      if full.length ≤ acc.length + room then some full else none := by
  induction ps generalizing acc room with
  | nil => simp [collectClosed, List.eraseDupsBy.loop]
  | cons p ps ih =>
    cases closed : p.closed
    · simpa [collectClosed, closed] using ih acc room
    · cases duplicate : acc.contains p
      · simp only [collectClosed, closed, duplicate, Bool.not_false, Bool.and_self, ite_true,
          List.filter_cons, List.eraseDupsBy.loop, List.any_beq]
        cases room with
        | zero =>
          have lower := distinctLength (ps.filter Pat.closed) (p :: acc)
          simp only [List.length_cons] at lower
          rw [ite_eq_right (by omega)]
        | succ n => simpa only [List.length_cons, Nat.succ_add, Nat.add_succ] using ih (p :: acc) n
      · simpa only [collectClosed, closed, duplicate, Bool.not_true, Bool.and_false,
          Bool.false_eq_true, ite_false, List.filter_cons, ite_true, List.eraseDupsBy.loop,
          List.any_beq] using ih acc room

private def coincidencePoolFast (ps : List Pat) : Option (List Pat) := collectClosed ps [] 96

@[csimp] private theorem coincidencePool_eq_fast : @coincidencePool = @coincidencePoolFast := by
  funext ps
  rw [coincidencePoolFast, collectClosed_eq]
  unfold coincidencePool List.eraseDups List.eraseDupsBy
  rw [filterDistinct]
  simp only [List.filter_nil, List.length_nil, Nat.zero_add]
  split <;> rename_i bound <;> simp [guard, bound]

def coincide? (ctx : Context) (qs : List Pat) (units : List Pat) : Option Coincidence := do
  let limits := ctx.sig.axioms.filterMap fun f => limit? f.body
  let possible := !units.isEmpty || !limits.isEmpty || ctx.sig.sentences.any (fun
    | .aliasDecl .. => true
    | .symbol d => hasUnit d.attrs
    | .ax f => bare f.attrs "assoc" || hasOverload f.conventions
    | _ => false)
  guard possible
  let pool ← coincidencePool (qs ++ units)
  let forms := pool.map fun p => (p,ctx.sig.result? p,ctx.normalize p)
  forms.findSome? fun (p,t,a) => do
    let s ← t
    let limit := limits.find? (Limit.check ctx s)
    forms.findSome? fun (q,u,b) => do
      guard (p != q && t == u && (limit.isSome || a == b))
      let w := Coincidence.mk s p q (if a == b then none else limit)
      guard (w.check ctx)
      return w

def checkedAt (ctx : Context) (s : KSort) (p : Pat) :=
  ctx.sig.result? p == some s && P1.patternOK ctx.sig [] p

/-- An injective binary constructor with two disjoint argument values
    cannot be covered by the diagonal and a separate alternative. -/
structure OffDiagonal where
  sort : KSort
  head : Head
  var : Var
  base : Pat
  deriving Inhabited, Repr, DecidableEq

namespace OffDiagonal

def inner (d : OffDiagonal) := Pat.app d.head [d.base,d.base]
def outer (d : OffDiagonal) := Pat.app d.head [d.base,d.inner]

def check (ctx : Context) (d : OffDiagonal) :=
  !d.var.isSet && d.var.ty == d.sort && ctx.injective d.head &&
    ctx.sig.profile? d.head == some ([d.sort,d.sort],d.sort) &&
    checkedAt ctx d.sort d.base && checkedAt ctx d.sort d.inner &&
    vertex ctx d.sort d.outer && Conflict.disjoint ctx d.base d.inner &&
    Conflict.disjoint ctx d.base d.outer &&
    stated ctx d.sort (.bin .disj d.sort d.base
      (.bind .ex d.sort d.var (.app d.head [.var d.var,.var d.var])))

def find? (ctx : Context) : Option OffDiagonal :=
  ctx.sig.axioms.findSome? fun f => do
    let .bin .disj s p (.bind .ex _ v (.app g [_,_])) := f.body | none
    let d := OffDiagonal.mk s g v p
    guard (d.check ctx)
    return d

end OffDiagonal

/-- An existential intersection with the left side of a written equation.
    The second argument can be any witness, including an unnamed value. -/
structure BoundImage where
  sort : KSort
  lhs : Head
  cast : Head
  arg : Head
  target : Head
  witness : Var
  x : Var
  y : Var
  rhs : Pat
  deriving Inhabited, Repr, DecidableEq

namespace BoundImage

def check (ctx : Context) (d : BoundImage) :=
  let s := d.sort
  let z := Pat.app d.target []
  let call := fun p q => Pat.app d.lhs [.app d.cast [p],q]
  decide (d.x.isSet = false ∧ d.y.isSet = false ∧ d.x ≠ d.y ∧ d.witness.isSet = false ∧
    d.witness.ty = d.y.ty ∧ checkedAt ctx d.x.ty (.app d.arg []) = true ∧
    checkedAt ctx s z = true ∧ checkedAt ctx s d.rhs = true ∧
    Conflict.disjoint ctx z d.rhs = true ∧
    stated ctx s (.bind .ex s d.witness
      (.cmp .mem s s z (call (.app d.arg []) (.var d.witness)))) = true ∧
    stated ctx s (.cmp .eq s s (call (.var d.x) (.var d.y)) d.rhs) = true)

def find? (ctx : Context) : Option BoundImage :=
  ctx.sig.axioms.findSome? fun f => do
    let .bind .ex _ v (.cmp .mem s _ (.app z []) (.app g [.app h [.app a []],_])) := f.body | none
    ctx.sig.axioms.findSome? fun k => do
      let .cmp .eq _ _ (.app _ [.app _ [.var x],.var y]) p := k.body | none
      let d := BoundImage.mk s g h a z v x y p
      guard (d.check ctx)
      return d

end BoundImage

/-- A competing equation cannot suppress an equation with an empty
    argument. The competition itself requires a common argument tuple. -/
structure DeadArgument where
  law : Formula
  sort : KSort
  input : KSort
  a : String
  b : String
  head : Head
  rest : Pat
  rhs : Pat
  deriving Inhabited, Repr, DecidableEq

namespace DeadArgument

def check (ctx : Context) (d : DeadArgument) :=
  let p := Pat.dv d.input d.a
  let r := Pat.dv d.input d.b
  let s := d.sort
  let arg := Pat.bin .conj d.input p r
  decide ((ctx.sig.axioms.any fun f => decide (f = d.law)) = true ∧ asserted d.law = true ∧
    CellErratum.retained ctx.sig d.law = true ∧ d.input.ground = true ∧
    checkedAt ctx d.input p = true ∧ checkedAt ctx d.input r = true ∧
    Conflict.disjoint ctx p r = true ∧
    ((EquationOrder.lhs? d.law.body).any (fun l => l.args.head? == some arg)) = true ∧
    P1.patternOK ctx.sig d.law.params d.law.body = true ∧ ctx.sig.sortOK [] s = true ∧
    (ctx.sig.result? d.law.body).any (fun t => (t.subst fun _ => s) == s) = true ∧
    (d.law.body.instantiate (fun _ => s) ==
      .bin .imp s (.top s) (.cmp .eq s s (.app d.head [arg,d.rest]) d.rhs)) = true ∧
    checkedAt ctx s d.rhs = true ∧ ctx.inhabited (ctx.normalize d.rhs) = true)

def find? (ctx : Context) : Option DeadArgument :=
  ctx.sig.axioms.findSome? fun f => do
    let .bin .imp _ _ (.cmp .eq s _ (.app g [.bin .conj t (.dv _ a) (.dv _ b),r]) p) := f.body | none
    let d := DeadArgument.mk f s t a b g r p
    guard (d.check ctx)
    return d

end DeadArgument

/-- A singleton cover makes the negative existential guard true. The
    outer universal must therefore hold at the named element. -/
structure Guarded where
  x : Var
  y : Var
  atom : Head
  cover : Head
  result : KSort
  left : Pat
  right : Pat
  deriving Repr, Inhabited, DecidableEq

namespace Guarded

def shape (d : Guarded) : Pat :=
  let s := d.x.ty
  let t := d.y.ty
  let all := Pat.un .neg s (.bind .ex s d.y
    (.un .neg s (.cmp .mem t s (.var d.y) (.app d.cover []))))
  .bind .all s d.x (.bin .imp s
    (.cmp .eq s s (.var d.x) (.bin .conj s (.app d.atom []) all))
    (.cmp .eq d.result s d.left d.right))

def check (ctx : Context) (d : Guarded) :=
  decide (d.x.isSet = false ∧ d.y.isSet = false ∧
    value ctx d.x.ty (.app d.atom []) = true ∧
    (Limit.cover d.cover).check ctx d.y.ty = true ∧
    stated ctx d.x.ty d.shape = true ∧ checkedAt ctx d.result d.left = true ∧
    checkedAt ctx d.result d.right = true ∧ Conflict.incompatible ctx d.left d.right = true)

def find? (ctx : Context) : Option Guarded :=
  ctx.sig.axioms.findSome? fun f => do
    let .bind .all _ x (.bin .imp _
      (.cmp .eq _ _ _ (.bin .conj _ (.app a [])
        (.un .neg _ (.bind .ex _ y (.un .neg _ (.cmp .mem _ _ _ (.app b [])))))))
      (.cmp .eq t _ l r)) := f.body | none
    let d := Guarded.mk x y a b t l r
    guard (d.check ctx)
    return d

end Guarded

def entire (s : KSort) : Pat → Bool
  | .top t => s == t
  | .bin .conj _ a b => entire s a && entire s b
  | _ => false

/-- An application to the whole sort must include its diagonal. -/
structure Diagonal where
  input : KSort
  out : KSort
  head : Head
  whole : Pat
  arg : Pat
  deriving Inhabited, Repr, DecidableEq

def Diagonal.check (ctx : Context) (d : Diagonal) :=
  let a := Pat.app d.head [d.arg,d.arg]
  let b := Pat.app d.head [d.whole,d.arg]
  entire d.input d.whole && checkedAt ctx d.input d.arg && checkedAt ctx d.out a &&
    checkedAt ctx d.out b && ctx.inhabited (ctx.normalize a) &&
    Conflict.disjoint ctx (ctx.normalize a) (ctx.normalize b)

def diagonal? (ctx : Context) (qs : List Pat) :=
  qs.findSome? fun
    | p@(.app h [top@(.bin .conj ..),a]) => do
      let s ← ctx.sig.result? a
      let t ← ctx.sig.result? p
      let d := Diagonal.mk s t h top a
      guard (d.check ctx)
      return d
    | _ => none

/-- Every witness of a unary application belongs to at least one
    generator of a written finite cover, even for an unruled token. -/
structure Fiber where
  input : KSort
  out : KSort
  head : Head
  arg : Pat
  cover : List Pat
  deriving Inhabited, Repr, DecidableEq

def Fiber.check (ctx : Context) (d : Fiber) :=
  let p := Pat.app d.head [d.arg]
  ctx.enumerate? d.input == some d.cover && checkedAt ctx d.input d.arg &&
    checkedAt ctx d.out p && ctx.inhabited (ctx.normalize p) &&
    d.cover.all fun a => checkedAt ctx d.out (.app d.head [a]) &&
      Conflict.disjoint ctx (ctx.normalize p) (ctx.normalize (.app d.head [a]))

def fiber? (ctx : Context) (qs : List Pat) :=
  qs.findSome? fun
    | p@(.app h [a@(.dv s _)]) => do
      let cover ← ctx.enumerate? s
      let t ← ctx.sig.result? p
      let d := Fiber.mk s t h a cover
      guard (d.check ctx)
      return d
    | _ => none

structure Division where
  decl : SymbolDecl
  head : Head
  sort : KSort
  width : Nat
  deriving Inhabited, Repr, DecidableEq

def Division.check (ctx : Context) (w : Division) :=
  decide (w.decl ∈ ctx.sig.declarations ∧ w.head.sorts.length = w.decl.params.length ∧
    w.head.sorts.all (ctx.sig.sortOK []) = true ∧
    w.decl.operation w.head.sorts = ⟨w.head,[w.sort,w.sort],w.sort⟩ ∧
    hookName? w.decl.attrs = some "MINT.udiv" ∧
    bare w.decl.attrs "function" = true ∧ bare w.decl.attrs "total" = true ∧
    ctx.wordWidth? w.sort = some w.width ∧
    (MInt.division.key,"no-value") ∈ ctx.readings)

def division? (ctx : Context) (qs : List Pat) : Option Division := do
  let ds := ctx.sig.declarations.filter fun d =>
    bare d.attrs "total" && hookName? d.attrs == some "MINT.udiv"
  guard (!ds.isEmpty)
  qs.findSome? fun
    | p@(.app h [_,_]) => do
      let decl ← ds.find? fun d => d.name == h.name
      let s ← ctx.sig.result? p
      let width ← ctx.wordWidth? s
      let w := Division.mk decl h s width
      guard (w.check ctx)
      return w
    | _ => none

structure Next where
  sort : KSort
  src : Pat
  dst : Pat
  deriving DecidableEq, Repr, Inhabited

def Next.blocked (ctx : Context) (w : Next) :=
  ctx.sig.rules.all fun r => match r.rhs with
    | .app ⟨n,[]⟩ [] => ctx.sig.result? (.app ⟨n,[]⟩ []) == some w.sort &&
      P1.patternOK ctx.sig [] (.app ⟨n,[]⟩ []) && Conflict.disjoint ctx w.dst (.app ⟨n,[]⟩ [])
    | _ => false

def Next.check (ctx : Context) (w : Next) :=
  vertex ctx w.sort w.src && ctx.sig.result? w.dst == some w.sort &&
    P1.patternOK ctx.sig [] w.dst &&
    stated ctx w.sort (.bin .imp w.sort w.src (.un .next w.sort w.dst)) &&
    (voidPattern (ctx.normalize w.dst) || w.blocked ctx)

def next? (ctx : Context) : Option Next :=
  ctx.sig.axioms.findSome? fun f => do
    let .bin .imp s a (.un .next _ b) := f.body | none
    let w := Next.mk s a b
    guard (w.check ctx)
    return w

structure EmptyArg where
  sort : KSort
  v : Var
  head : Head
  target : Head
  deriving DecidableEq, Repr, Inhabited

def EmptyArg.check (ctx : Context) (w : EmptyArg) :=
  w.v.isSet && vertex ctx w.sort (.app w.target []) &&
    stated ctx w.sort (.bin .imp w.sort (.top w.sort)
      (.cmp .eq w.sort w.sort (.app w.head [.var w.v])
        (.bin .conj w.sort (.app w.target []) (.top w.sort))))

def emptyArg? (ctx : Context) : Option EmptyArg :=
  ctx.sig.axioms.findSome? fun f => do
    let .bin .imp _ (.top _) (.cmp .eq s _ (.app h [.var v]) (.bin .conj _ (.app g []) _)) :=
      f.body | none
    guard v.isSet
    let w := EmptyArg.mk s v h g
    guard (w.check ctx)
    return w

/-- Distinct applications that an overload equation sends to a common value. -/
structure Collision where
  sort : KSort
  left : Pat
  right : Pat
  deriving DecidableEq, Repr, Inhabited

def Collision.check (ctx : Context) (w : Collision) :=
  vertex ctx w.sort w.left && vertex ctx w.sort w.right &&
    Conflict.disjoint ctx w.left w.right && ctx.normalize w.left == ctx.normalize w.right

def collision? (ctx : Context) (qs : List Pat) : Option Collision := do
  guard (!ctx.info.overloads.isEmpty)
  let pool := qs.filterMap fun
    | p@(.app h args) =>
      if args.any (fun
        | .app g [.dv s _] => ctx.directInjection g && domainName? ctx.sig s == some "INT.Int"
        | _ => false) && p.closed && ctx.inhabited p then some (h,p) else none
    | _ => none
  guard (pool.length ≤ 512)
  let forms := pool.map fun (h,p) => (h,p,ctx.normalize p)
  forms.findSome? fun (h,p,a) => do
    let s ← ctx.sig.result? p
    let (_,q,_) ← forms.find? fun (g,q,b) =>
      h == g && a == b && q != p && Conflict.disjoint ctx p q
    let w := Collision.mk s p q
    guard (w.check ctx)
    return w

/-- Test an existential over a sort covered by one singleton. The
    quantified formula can be required directly or denied in a premise. -/
structure Quantified where
  law : Formula
  sort : KSort
  binder : Var
  atom : Head
  body : Pat
  consequence : Option Pat
  deriving Inhabited, Repr, DecidableEq

namespace Quantified

def replace (q : Quantified) (v : Var) : Option Pat :=
  if v = q.binder then some (.app q.atom []) else none

def shape (q : Quantified) :=
  let p := Pat.bind .ex q.sort q.binder q.body
  match q.consequence with
  | none => Pat.bin .imp q.sort (.top q.sort) p
  | some d => Pat.bin .imp q.sort (.un .neg q.sort p) d

def empty (ctx : Context) (s : KSort) (p : Pat) :=
  P1.patternOK ctx.sig [] p && ctx.sig.result? p == some s && voidPattern (ctx.normalize p)

def check (ctx : Context) (q : Quantified) :=
  (ctx.sig.axioms.any fun f => decide (f = q.law)) &&
    asserted q.law && CellErratum.retained ctx.sig q.law &&
    EquationOrder.direct ctx.readings (EquationOrder.families ctx.sig) q.law &&
    P1.patternOK ctx.sig q.law.params q.law.body && ctx.sig.sortOK [] q.sort &&
    (ctx.sig.result? q.law.body).any (fun s => s.subst (fun _ => q.sort) == q.sort) &&
    q.law.body.instantiate (fun _ => q.sort) == q.shape &&
    !q.binder.isSet && P1.patternOK ctx.sig [] q.body &&
    (Limit.cover q.atom).check ctx q.binder.ty &&
    empty ctx q.sort (q.body.subst KSort.var q.replace) &&
    q.consequence.all (empty ctx q.sort)

private def parts? : Pat → Option (Var × Pat × Option Pat)
  | .bin .imp _ (.top _) (.bind .ex _ v p) => some (v,p,none)
  | .bin .imp _ (.un .neg _ (.bind .ex _ v p)) d => some (v,p,some d)
  | _ => none

private def quantifiedShape (p : Pat) := (parts? p).isSome

private theorem quantifiedShape_instantiate (σ : SortEnv) (p : Pat) :
    quantifiedShape (p.instantiate σ) = quantifiedShape p := by
  cases p with
  | bin op s l r =>
    cases op <;> try rfl
    cases l with
    | top =>
      cases r with
      | bind b => cases b <;> rfl
      | _ => rfl
    | un op _ a =>
      cases op <;> try rfl
      cases a with
      | bind b => cases b <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private def candidate (σ : SortEnv) (p : Pat) := parts? (p.instantiate σ)

private def candidateFast (σ : SortEnv) (p : Pat) :=
  if quantifiedShape p then parts? (p.instantiate σ) else none

@[csimp] private theorem candidate_eq : @candidate = @candidateFast := by
  funext σ p
  unfold candidate candidateFast
  rw [← quantifiedShape_instantiate σ p]
  unfold quantifiedShape
  cases parts? (p.instantiate σ) <;> rfl

def find? (ctx : Context) (s : KSort) : Option Quantified :=
  ctx.sig.axioms.findSome? fun f => do
    let (v,body,rhs) ← candidate (fun _ => s) f.body
    ctx.sig.axioms.findSome? fun law => do
      let .bin .disj _ (.app h []) (.bot _) := law.body | none
      let q := Quantified.mk f s v h body rhs
      guard (q.check ctx)
      return q

end Quantified

end KoreLean.Exec.Refute
