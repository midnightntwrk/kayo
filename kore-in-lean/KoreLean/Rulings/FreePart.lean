import KoreLean.Rulings.Values
import KoreLean.Registry

namespace KoreLean.Rulings

open Builtin Collections

/-- A direct wrapper, optionally with a numeric sibling, or two nested
    unary wrappers over an incomplete list library. Other unary heads can
    project the intermediate sort, including into a two-element domain. -/
structure FreePart where
  state : KSort
  mid : KSort
  list : KSort
  num : KSort
  flag : Option KSort
  start : String
  direct : Bool
  sibling : Option String
  outer : String
  inner : String
  make : String
  key : String
  elements : List String
  sizes : List String
  base : Option String
  second : Option String
  count : String
  literal : String
  attrs : Attrs

namespace FreePart

def app := Loose.app

def call (q : FreePart) := Pat.app ⟨q.make,[]⟩ [.dv q.num q.count,app q.key (.dv q.num q.literal)]
def wrap (q : FreePart) (p : Pat) : Pat :=
  match q.sibling with
  | some t => .app ⟨q.inner,[]⟩ [p,.dv q.num t]
  | none => if q.direct then app q.inner p else app q.outer (app q.inner p)
def rule (q : FreePart) : Rule :=
  ⟨[],q.state,Split.constant q.start,q.wrap q.call,q.attrs,none,none⟩

def small (q : FreePart) (s : KSort) :=
  q.flag.isSome && (q.flag == some s || s == q.mid)

def identity (q : FreePart) (n : String) :=
  n != q.inner && n != q.outer && !q.elements.contains n && !q.sizes.contains n

def plain (q : FreePart) (s : KSort) := s != q.state && s != q.mid && s != q.list

def narrow (q : FreePart) (n : String) (s t : KSort) : Bool :=
  !q.small t || (q.small s && q.identity n) || (n == q.inner && q.flag.isSome)

def law (q : FreePart) (sig : Signature) : Pat → Bool
  | .bind .ex s v (.cmp .eq _ t (.var w) (.app _ [])) => v == w && !v.isSet && s == t
  | .bind .ex s v (.cmp .eq _ t (.var w) (.app h [.var x])) =>
    v == w && !v.isSet && !x.isSet && x != v && v.ty.ground && x.ty.ground &&
      q.narrow h.name x.ty v.ty && s == t && sig.sortOK [] x.ty
  | .un .neg _ (.bin .conj _ (.app a []) (.app b [])) =>
    (q.second == some a.name) != (q.second == some b.name)
  | .un .neg _ (.bin .conj _ (.app a []) (.app b [_])) =>
    (q.second != some a.name && b.name == q.outer) ||
      (!q.flag.isSome && b.name == q.inner && (!q.direct || q.second != some a.name))
  | .bin .imp _ (.bin .conj _ (.app a [x]) (.app b [y])) (.app d [.bin .conj _ u v]) =>
    (q.identity a.name || (a.name == q.inner && !q.flag.isSome)) && b.name == a.name && d.name == a.name && x == u && y == v
  | .bin .disj _ (.bind .ex _ v (.app h [.var w]))
      (.bin .disj _ (.app a []) (.bin .disj _ (.app b []) (.bot _))) =>
    !q.flag.isSome && !v.isSet && v == w && h.name == q.inner &&
      q.second != some a.name && q.second == some b.name && !q.direct
  | .bin .disj _ (.bind .ex _ v (.app h [.var w])) (.bot _) =>
    !v.isSet && v == w && q.identity h.name && !q.small v.ty && v.ty.ground
  | .bin .disj _ (.app a []) (.bin .disj _ (.bind .ex _ v (.app h [.var w])) (.bot _)) =>
    !v.isSet && v == w && h.name == q.inner && q.direct && !q.flag.isSome && q.second != some a.name
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app g [.var x,.var y])) =>
    g.name == q.inner && v == w && !v.isSet && !x.isSet && !y.isSet && x != v && y != v && !q.flag.isSome
  | .un .neg _ (.bin .conj _ (.app a []) (.app h [_,_])) =>
    h.name == q.inner && q.second != some a.name
  | .bin .imp _ (.bin .conj _ (.app a [w,x]) (.app b [y,z]))
      (.app d [.bin .conj _ i j,.bin .conj _ u v]) =>
    a.name == q.inner && b.name == q.inner && d.name == q.inner &&
      w == i && x == u && y == j && z == v
  | .bin .disj _ (.app a []) (.bin .disj _
      (.bind .ex _ x (.bind .ex _ y (.app g [.var u,.var b]))) (.bot _)) =>
    !x.isSet && !y.isSet && x != y && u == x && b == y && g.name == q.inner &&
      q.second != some a.name && !q.flag.isSome
  | _ => false

set_option synthInstance.maxSize 4096
abbrev Allowed (q : FreePart) (d : SymbolDecl) : Prop :=
  lawForm d = false ∧ d.result.ground = true ∧ d.args.all KSort.ground = true ∧
  (hookName? d.attrs = none ∨
    (hookName? d.attrs = some "LIST.make" ∧ d.name = q.make) ∨
    (hookName? d.attrs = some "LIST.element" ∧ d.name ∈ q.elements) ∨
    (hookName? d.attrs = some "LIST.size" ∧ d.name ∈ q.sizes)) ∧
  (d.name = q.make → d.params = [] ∧ "LIST.make" ∈ hookStrings d.attrs ∧
    bare d.attrs "total" = false ∧ constructorTerm d = false ∧ bare d.attrs "functional" = false) ∧
  ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
    (d.name = q.inner ∧ (d.args.length = 1 ∨ d.args.length = 2 ∧ q.direct = true) ∧
      d.result = q.mid ∧ q.flag.isSome = false) ∨
    (d.args = [] ∧ d.result = q.mid ∧ q.base = some d.name) ∨
    (d.name = q.key ∧ d.args.length = 1 ∧ d.result = item)) ∧
  (q.small d.result = true → d.args = [] ∨
    (d.args.length = 1 ∧ q.narrow d.name (d.args.headD item) d.result = true)) ∧
  (d.result = q.state → q.direct = false → (d.name = q.outer ∧ d.args = [q.mid]) ∨ d.args = []) ∧
  (d.result = q.mid → (d.name = q.inner ∧ ((q.sibling = none ∧ d.args = [q.list]) ∨
    (q.direct = true ∧ q.sibling.isSome = true ∧ d.args = [q.list,q.num]))) ∨
    (d.args = [] ∧ ((q.flag.isSome = true ∨ q.direct = true) → q.second ≠ some d.name))) ∧
  (d.result = q.list → d.name = q.make ∨ (d.name ∈ q.elements ∧ d.args.length = 1) ∨
    (d.args = [] ∧ q.second = some d.name ∧ "LIST.unit" ∉ hookStrings d.attrs))

def profile (q : FreePart) (sig : Signature) : Sentence → Bool
  | .sortDecl d => decide (Text.hookless sig (.app d.name []) = false ∧
      (hookName? d.attrs = none ∨ (hookName? d.attrs = some "INT.Int" ∧ .app d.name [] = q.num) ∨
        (hookName? d.attrs = some "LIST.List" ∧ .app d.name [] = q.list) ∨
        (hookName? d.attrs = some "BOOL.Bool" ∧ some (.app d.name []) = q.flag)))
  | .symbol d => decide (q.Allowed d) && (!hookForm d.attrs || (hookStrings d.attrs).length == 1) &&
      (!bare d.attrs "constructor" || sig.declarations.all fun other =>
        other.result != d.result || stableConstructor other)
  | .aliasDecl .. => false
  | .ax f => decide (hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧
      (asserted f = true → q.law sig f.body = true))
  | _ => true

def checks (q : FreePart) (x : Request) (s : KSort) (entry : String) (v : Var) (p : Pat) : Bool :=
  decide (s = q.list ∧ v.ty = s ∧ v.isSet = false ∧ entry = Rulings.offRange ∧ p = q.wrap (.var v) ∧
    x.start = q.rule.lhs ∧ x.signature.rules = [q.rule] ∧
    x.signature.result? x.start = some q.state ∧ q.state.ground = true ∧
    x.signature.sentences.all (q.profile x.signature) = true ∧ unopposed x.signature = false ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings ∧
    Registry.accepts Registry.parameters x.readings = true ∧
    domainName? x.signature q.num = some integers.hook ∧
    domainName? x.signature q.list = some Kind.list.hook ∧
    named x.signature ⟨q.make,[]⟩ [q.num,item] q.list "LIST.make" = true ∧
    intToken? q.count = some 0 ∧ (intToken? q.literal).isSome = true ∧
    q.plain q.num = true ∧ q.flag.all q.plain = true ∧ q.plain item = true ∧
    (if q.direct then q.mid = q.state ∧ q.second ≠ q.base ∧ q.flag = none else q.mid ≠ q.state) ∧ q.list ≠ q.mid ∧ q.list ≠ q.state ∧
    q.small q.num = false ∧ q.small q.list = false ∧ q.small q.state = false ∧
    q.outer ≠ q.inner ∧ q.identity q.key = true ∧ q.second ≠ some q.start ∧
    q.elements.all (fun n => n != q.outer && n != q.inner) = true ∧
    q.sizes.all (fun n => identityExceptSize q n) = true ∧ q.inner ≠ q.make ∧
    q.sibling.all (fun t => q.direct && (intToken? t).isSome) = true)
where
  identityExceptSize (q : FreePart) (n : String) :=
    n != q.outer && n != q.inner && !q.elements.contains n

def candidate (x : Request) (s : KSort) : Option FreePart := do
  let [r] := x.signature.rules | none
  let .app a [] := r.lhs | none
  let (direct,outer,inner) := match r.rhs with
    | .app d [p@(.app _ [.app _ [_,_]])] => (false,d.name,p)
    | p => (true,"",p)
  let .app c args := inner | none
  let (body,sibling) ← match args with
    | [body] => some (body,none)
    | [body,.dv _ t] => some (body,some t)
    | _ => none
  let .app m [.dv n count,.app k [.dv _ val]] := body | none
  let t ← x.signature.result? inner
  let flag := x.signature.sentences.findSome? fun
    | .sortDecl f => if hookName? f.attrs == some "BOOL.Bool" then some (KSort.app f.name []) else none
    | _ => none
  let names := fun key => (x.signature.declarations.filter fun f =>
    hookName? f.attrs == some key).map SymbolDecl.name
  let bases := (x.signature.declarations.filter fun f => f.result == t && f.args.isEmpty).map SymbolDecl.name
  let second := if direct then (x.signature.declarations.find? fun f =>
    f.result == s && f.args.isEmpty).map SymbolDecl.name else bases[1]?
  return FreePart.mk r.ty t s n flag a.name direct sibling outer c.name m.name k.name
    (names "LIST.element") (names "LIST.size") bases.head? second count val r.attrs

def find? (x : Request) (s : KSort) (entry : String) (v : Var) (p call : Pat) : Option FreePart :=
  (candidate x s).filter fun q => q.checks x s entry v p && call == q.call

end FreePart
end KoreLean.Rulings
