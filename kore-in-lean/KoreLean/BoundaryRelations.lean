import KoreLean.Validity
import KoreLean.Printer

/-! Static reading of the compiler boundary. The scope is selected by module.
    A check that cannot classify an axiom reports an explicit gap. -/

namespace KoreLean.Boundary

inductive Fact where
  | oneValue | oneWay | apart
  deriving Repr, BEq, Inhabited

inductive Clause where
  | unstatedFact (fact : Fact)
  | equatedConstructor | overloadVsNoConfusion | recursiveAliasApplied
  | aliasExpansionUnread | unreadAxiom (form : String)
  | factInUnreadAxiom (fact : Fact)
  | oneValueAtSomeInstances | lawOnConstructor | unitShapeOpen | variantBesideUnitLaw
  | overloadMemberFact (fact : Fact)
  | noJunkUnstated | noJunkOmitsConstructor
  | injectionNotUnique | subsortAxiomNotInjection | injectionOffRelation
  | subsortCycle | injectionsMeetUnruled | noJunkOmitsSubsort
  | evaluatedFactUnstated (fact : Fact)
  | manyValuedRightSide | mainModuleAbsent | importAbsent
  deriving Repr, BEq, Inhabited

def Clause.outside : Clause → Bool
  | .unstatedFact _ | .equatedConstructor | .overloadVsNoConfusion | .recursiveAliasApplied => true
  | _ => false

structure Site where
  moduleName : String
  sentence : Option Nat
  deriving Repr, BEq, Inhabited

structure Reason where
  site : Site
  clause : Clause
  symbols : List String := []
  deriving Repr, BEq, Inhabited

structure Repair where
  site : Site
  entry : String
  scopeEntry : Option String := none
  deriving Repr, BEq, Inhabited

inductive Verdict where
  | inside
  | outside (reasons : List Reason)
  | unjudged (reasons : List Reason)
  deriving Repr, BEq, Inhabited

structure Report where
  scope : List String
  issues : List Reason
  repairs : List Repair
  subsortPairs : Nat
  deriving Repr, Inhabited

def Report.verdict (r : Report) : Verdict :=
  match r.issues.filter (fun i => i.clause.outside) with
  | i :: rest => .outside (i :: rest)
  | [] => if r.issues.isEmpty then .inside else .unjudged r.issues

theorem Report.inside_iff (r : Report) : r.verdict = .inside ↔ r.issues = [] := by
  unfold verdict
  cases r.issues with
  | nil => simp
  | cons i rest =>
    cases (i :: rest).filter (fun j => j.clause.outside) <;> simp

structure Located (α : Type) where
  site : Site
  value : α
  deriving Inhabited, Repr

abbrev Decl := Located SymbolDecl
abbrev AxiomAt := Located Formula

/-- Only the scope contributes facts. Declaration shapes and hook names
    are indexed over the entire definition, as in the compiler checker. -/
structure Text where
  scope : List String
  declarations : List Decl
  axioms : List AxiomAt
  index : Std.HashMap String (Option SymbolDecl)
  symbols : List SymbolDecl
  sorts : List SortDecl
  aliases : List (String × (SymbolDecl × Pat × Pat))
  hooks : Std.HashSet String
  issues : List Reason

def Text.sole (t : Text) (n : String) : Option SymbolDecl := t.index.getD n none

def Text.hooked (t : Text) : KSort → Bool
  | .app n _ => t.hooks.contains n
  | _ => false

def Text.inScope (t : Text) (n : String) : Bool := t.declarations.any (·.value.name == n)

def Text.function (t : Text) (n : String) : Bool :=
  t.declarations.any fun a => a.value.name == n &&
    (a.value.hooked || hasAttr a.value.attrs "function")

def Text.marked (t : Text) (n key : String) : Bool :=
  t.declarations.any fun a => a.value.name == n && !a.value.hooked &&
    match key with
    | "hook" => hookForm a.value.attrs
    | "unit" => hasUnit a.value.attrs
    | "idem" => a.value.attrs.contains (.app ⟨"idem",[]⟩ [])
    | _ => hasAttr a.value.attrs key

def Text.anywhere (t : Text) (n : String) : Bool :=
  t.marked n "anywhere" && !t.function n

def Text.constructor (t : Text) (n : String) : Bool :=
  t.marked n "constructor" && !t.function n

def Text.injections (t : Text) : List Decl :=
  t.declarations.filter fun a => !a.value.hooked && hasAttr a.value.attrs "sortInjection"

def attributes (attrs : Attrs) (key : String) : List (Head × List Pat) :=
  attrs.filterMap fun
    | .app h ps => if h.name == key then some (h, ps) else none
    | _ => none

def excluded (d : SymbolDecl) : Bool :=
  d.hooked || hookForm d.attrs || ["function", "sortInjection", "macro", "macro-rec", "alias", "alias-rec"].any
    (hasAttr d.attrs)

def hasLaw (d : SymbolDecl) : Bool := ["assoc", "comm", "idem"].any fun k => d.attrs.contains (.app ⟨k,[]⟩ [])

private def reachable (table : Std.HashMap String KModule) (fuel : Nat)
    (seen : Std.HashSet String) (work : List String) : Std.HashSet String :=
  match fuel, work with
  | 0, _ | _, [] => seen
  | n + 1, x :: xs =>
    let next := ((table[x]?).map KModule.imports).getD []
    let fresh := next.eraseDups.filter fun y => table.contains y && !seen.contains y
    reachable table n (fresh.foldl (fun s y => s.insert y) seen) (fresh ++ xs)

/-- Use the proved scan for ordered definitions. For malformed order,
    follow each name at most once so missing imports still receive sites. -/
private def modules (d : Definition) (root : String) (table : Std.HashMap String KModule) :=
  if P1.importsOK [] d.modules && P1.unique (d.modules.map KModule.name) then d.scope root
  else
    let seen := reachable table d.modules.length (({} : Std.HashSet String).insert root) [root]
    d.modules.filter (fun m => seen.contains m.name)

def readText (d : Definition) (root : String) : Text := Id.run do
  let table := d.modules.foldl (fun (m : Std.HashMap String KModule) a => m.insert a.name a) {}
  let mut declarations : List Decl := []
  let mut axioms : List AxiomAt := []
  let mut symbols : List SymbolDecl := []
  let mut sorts : List SortDecl := []
  let mut aliases : List (String × (SymbolDecl × Pat × Pat)) := []
  let mut index : Std.HashMap String (Option SymbolDecl) := {}
  let mut hooks : Std.HashSet String := {}
  let mut issues : List Reason := []
  for m in d.modules do
    for s in m.sentences do
      match s with
      | .symbol a =>
        symbols := a :: symbols
        index := index.insert a.name (if index.contains a.name then none else some a)
      | .sortDecl a =>
        sorts := a :: sorts
        if a.hooked || hookForm a.attrs then hooks := hooks.insert a.name
      | .aliasDecl a lhs rhs => aliases := (a.name, a, lhs, rhs) :: aliases
      | _ => pure ()
  let selected := modules d root table
  if !table.contains root then issues := [⟨⟨root, none⟩, .mainModuleAbsent, []⟩]
  for m in selected do
    for (s, i) in m.sentences.zipIdx do
      let site : Site := ⟨m.name, some i⟩
      match s with
      | .symbol a => declarations := ⟨site, a⟩ :: declarations
      | .ax f => axioms := ⟨site, f⟩ :: axioms
      | .imports n _ =>
        if !table.contains n then issues := ⟨site, .importAbsent, [n]⟩ :: issues
      | _ => pure ()
  return ⟨selected.map KModule.name, declarations.reverse, axioms.reverse, index,
    symbols.reverse, sorts.reverse, aliases.reverse, hooks, issues.reverse⟩

end KoreLean.Boundary

namespace KoreLean.Boundary

def applications : Pat → List Head :=
  Pat.fold fun q xs =>
    match q with
    | .app h _ => h :: xs.flatten
    | _ => xs.flatten

def equations : Pat → List (Pat × Pat)
  | .bin .conj _ p q => equations p ++ equations q
  | .bin .imp _ _ q => equations q
  | .cmp .eq _ _ p q => [(p, q)]
  | _ => []

def stripTop : Pat → Pat
  | .bin .conj _ (.top _) p | .bin .conj _ p (.top _) => stripTop p
  | p => p

def head? (p : Pat) : Option String :=
  match stripTop p with
  | .app h _ => some h.name
  | _ => none

def bare (p : Pat) : Bool :=
  match stripTop p with
  | .var x => !x.isSet
  | _ => false

def allTop : Pat → Bool
  | .top _ => true
  | .bin .conj _ p q => allTop p && allTop q
  | _ => false

def elementArgs (ps : List Pat) : Option (List Var) :=
  ps.mapM fun
    | .var x => if x.isSet then none else some x
    | _ => none

def fresh (vs : List Var) : Bool := P1.unique (vs.map Var.name)

inductive Written where
  | one (name : String)
  | instanceOnly (head : Head)
  | apart (first second : String)
  | injective (name : String)
  deriving Inhabited, BEq, Repr

def everyInstance (ss : List KSort) : Bool :=
  ss.all (fun | .var _ => true | _ => false) && ss.eraseDups.length == ss.length

/-- A leading universal quantifier may bind only an argument of the application.
    A declaration with parameters is covered everywhere only at distinct
    sort variables in the head. -/
private def oneValue? (t : Text) (params : List String) (outer : List Var) : Pat → Option Written
  | .bind .all _ x p => oneValue? t params (x :: outer) p
  | .bind .ex _ v (.cmp .eq _ _ a b) => do
    let (x, h, args) ← match a, b with
      | .var x, .app h ps | .app h ps, .var x => some (x, h, ps)
      | _, _ => none
    guard (x == v && !v.isSet)
    let d ← t.sole h.name
    guard (d.params.length == h.sorts.length && h.sorts.all (P1.paramsOK params))
    let xs ← elementArgs args
    guard (fresh (v :: xs) && fresh outer && outer.all xs.contains)
    return if everyInstance h.sorts then .one h.name else .instanceOnly h
  | _ => none

private def paired : List Var → List Var → List Pat → Bool
  | [], [], [] => true
  | x :: xs, y :: ys, .bin .conj _ (.var a) (.var b) :: zs =>
    ((x == a && y == b) || (x == b && y == a)) && paired xs ys zs
  | _, _, _ => false

/-- F1, F2 and F3 check the variable positions, including reversed equalities
    and either order inside a component conjunction. -/
def fact? (t : Text) (f : Formula) : Option Written :=
  match f.body with
  | .un .neg _ (.bin .conj _ (.app a ps) (.app b qs)) => do
    let d ← t.sole a.name
    let e ← t.sole b.name
    guard (a.name != b.name && a.sorts.isEmpty && b.sorts.isEmpty &&
      d.params.isEmpty && e.params.isEmpty)
    let xs ← elementArgs (ps ++ qs)
    guard (fresh xs)
    return .apart a.name b.name
  | .bin .imp _ (.bin .conj _ (.app a ps) (.app b qs)) (.app c zs) => do
    let d ← t.sole a.name
    guard (a == b && b == c && d.params.length == a.sorts.length &&
      everyInstance a.sorts && a.sorts.all (P1.paramsOK f.params))
    let xs ← elementArgs ps
    let ys ← elementArgs qs
    guard (fresh (xs ++ ys) && paired xs ys zs)
    return .injective a.name
  | p => oneValue? t f.params [] p

inductive Generator where
  | symbol (name : String)
  | injection (sub : KSort)
  | vacuous
  deriving Inhabited, BEq, Repr

structure Cover where
  site : Site
  sort : KSort
  generators : List Generator
  deriving Inhabited, Repr

private def generator? (t : Text) (s : KSort) (bound : List String) : Pat → Option Generator
  | .bind .ex u x p =>
    if u == s && !x.isSet && !bound.contains x.name then generator? t s (x.name :: bound) p
    else none
  | .app h ps => do
    let xs ← elementArgs ps
    guard (fresh xs && xs.length == bound.length && xs.all (fun x => bound.contains x.name))
    let d ← t.sole h.name
    match h.sorts with
    | [] =>
      guard (d.params.isEmpty && d.result == s)
      return .symbol h.name
    | [a,b] =>
      guard (b == s && hasAttr d.attrs "sortInjection")
      return .injection a
    | _ => none
  | _ => none

private def generators? (t : Text) (s : KSort) : Pat → Option (List Generator)
  | .bot u => if u == s then some [] else none
  | .top u => if u == s then some [.vacuous] else none
  | .bin .disj u p q => do
    guard (u == s)
    return (← generators? t s p) ++ (← generators? t s q)
  | p => do return [← generator? t s [] p]

def cover? (t : Text) (a : AxiomAt) : Option Cover := do
  let .bin .disj s _ _ := a.value.body | none
  guard a.value.params.isEmpty
  let .app _ _ := s | none
  return ⟨a.site, s, ← generators? t s a.value.body⟩

def subsort? (a : AxiomAt) : Option (KSort × KSort) := do
  let (h, _) ← (attributes a.value.conventions "subsort").head?
  let [sub, sup] := h.sorts | none
  return (sub, sup)

def injectionValue (t : Text) (sub sup : KSort) : Pat → Bool
  | .bind .ex _ v (.cmp .eq _ _ (.var x) (.app h [.var y])) =>
    v.name == x.name && x.ty == sup && v.ty == sup && !y.isSet && y.ty == sub &&
      h.sorts == [sub, sup] && t.marked h.name "sortInjection"
  | _ => false

end KoreLean.Boundary

namespace KoreLean.Boundary

abbrev Edges (α : Type) := List (α × α)

/-- Each newly discovered target consumes a distinct edge. The source
    occurs in the result exactly when it is on a cycle. -/
private def walk {α : Type} [BEq α] (edges : Edges α) :
    Nat → List α → List α → List α
  | 0, seen, _ | _, seen, [] => seen
  | n + 1, seen, x :: xs =>
    let more := edges.filterMap fun (a,b) =>
      if a == x && !seen.contains b then some b else none
    let fresh := more.eraseDups
    walk edges n (fresh ++ seen) (fresh ++ xs)

def targets {α : Type} [BEq α] (edges : Edges α) (source : α) : List α :=
  walk edges (edges.length + 1) [] [source]

def component (edges : Edges String) (name : String) : List String :=
  (name :: targets (edges ++ edges.map Prod.swap) name).eraseDups

structure Subsorts where
  pairs : Edges KSort
  deriving Inhabited, Repr

namespace Subsorts

def read (t : Text) : Subsorts :=
  let direct := (t.axioms.filterMap subsort?).eraseDups
  let lower := direct.map Prod.swap
  let supers := (lower.map Prod.fst).eraseDups
  ⟨supers.flatMap fun s => (targets lower s).map (fun a => (a,s))⟩

def below (r : Subsorts) (s : KSort) : List KSort :=
  r.pairs.filterMap fun (a,b) => if b == s then some a else none

def holds (r : Subsorts) (a b : KSort) := r.pairs.contains (a,b)

def fits (r : Subsorts) (a b : KSort) := a == b || r.holds a b

def cycle (r : Subsorts) (a : KSort) := r.holds a a

inductive Meet where
  | known (sort : KSort)
  | empty
  | unresolved
  deriving Inhabited, Repr, BEq

def meet (r : Subsorts) (a b : KSort) : Meet :=
  if r.fits a b then .known a
  else if r.holds b a then .known b
  else if (r.below a).any (fun c => r.holds c b) then .unresolved
  else .empty

/-- t407 considers the result sort too. An empty component makes the
    tuples disjoint even if another component has an unresolved meet. -/
def meetClosed (r : Subsorts) (members : List SymbolDecl) : Bool :=
  let tuples := members.map fun m => m.result :: m.args
  tuples.zipIdx.all fun (p,i) =>
    (tuples.drop (i+1)).all fun q =>
      if p.length != q.length then false
      else if p == q then
        !tuples.any fun u => u != p && (p.zip u).all (fun (a,b) => r.fits a b)
      else
        let meets := (p.zip q).map fun (a,b) => r.meet a b
        meets.contains .empty || (!meets.contains .unresolved &&
          tuples.contains (meets.filterMap (fun | .known s => some s | _ => none)))

end Subsorts

inductive UnitShape where
  | absent
  | void
  | law (unit : String)
  | unresolved
  deriving Inhabited, Repr, BEq

def unitShape (t : Text) (r : Subsorts) (d : SymbolDecl) : UnitShape := Id.run do
  let units := d.attrs.filterMap unitForm
  if units.isEmpty then return .absent
  let named := units.filter t.index.contains
  if named.isEmpty then return .void
  if !d.params.isEmpty then return .unresolved
  if units.length == 1 && d.args == [d.result, d.result] then
    if let some n := units.head? then
      if let some e := t.sole n then
        if e.params.isEmpty && e.args.isEmpty && e.result == d.result then return .law n
  let ordered := d.args.zipIdx
  let possible := named.any fun n =>
    let unitSort : Option KSort := do
      let e ← t.sole n
      guard (e.params.isEmpty && e.args.isEmpty)
      some e.result
    ordered.any fun (a,i) => r.fits d.result a && ordered.any fun (b,j) =>
      i != j && (unitSort.map (fun s => r.fits s b)).getD true
  return if possible then .unresolved else .void

inductive Link where
  | equation | top | unread
  deriving Repr, Inhabited, BEq

structure Overload where
  site : Site
  left : String
  right : String
  kind : Link
  deriving Repr, Inhabited, BEq

private def coerceSort (sub sup : KSort) (p : Pat) : Pat :=
  if sub == sup then p else .app ⟨"inj", [sub, sup]⟩ [p]

/-- Recover the compiler's tuple of distinct variables directly from the
    right operand. This admits exactly injective renamings of that tuple. -/
private def overloadEquation (f g : SymbolDecl) (a : Formula) : Bool := Id.run do
  if !f.params.isEmpty || !g.params.isEmpty || a.params != ["R"] ||
      f.args.length != g.args.length then return false
  let .cmp .eq s (.var "R") lhs rhs := a.body | return false
  if s != f.result then return false
  let inner := if f.result == g.result then rhs else
    match rhs with
    | .app ⟨"inj", [sub, sup]⟩ [p] => if sub == g.result && sup == f.result then p else rhs
    | _ => rhs
  let .app h ps := inner | return false
  let some xs := elementArgs ps | return false
  if h != ⟨g.name, []⟩ || !fresh xs || xs.map Var.ty != g.args then return false
  let args := (xs.zip f.args).map fun (x, u) => coerceSort x.ty u (.var x)
  return lhs == .app ⟨f.name, []⟩ args && rhs == coerceSort g.result f.result inner

def overload? (t : Text) (a : AxiomAt) : Option Overload := do
  let attrs := attributes (a.value.conventions.filter (ovlForm · |>.isSome)) "symbol-overload"
  let (_, [.app f xs, .app g ys]) ← attrs.head? | none
  let kind : Link := Id.run do
    if attrs.length != 1 then return Link.unread
    let some left := t.sole f.name | return .unread
    let some right := t.sole g.name | return .unread
    if overloadEquation left right a.value then return .equation
    let .top _ := a.value.body | return .unread
    if f.name != g.name && f.sorts.isEmpty && g.sorts.isEmpty && xs.isEmpty && ys.isEmpty &&
        t.inScope f.name && t.inScope g.name && !excluded left && !excluded right &&
        left.result == right.result then return .top
    return .unread
  return ⟨a.site, f.name, g.name, kind⟩

end KoreLean.Boundary
