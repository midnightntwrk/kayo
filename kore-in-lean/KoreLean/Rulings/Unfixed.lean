import KoreLean.Proofs.Primitive.Profile
import KoreLean.Rewriting
import KoreLean.Builtins.World

namespace KoreLean.Rulings

/-- SCHEMA.md §2.3 requires the part number in an undetermined end. -/
def splitId := "kk:t423-unstated-fact-conditional-end (7)"

structure Split where
  sort : KSort
  left : String
  right : String
  seed : String
  variableName : String
  attrs : Attrs
  shared : Bool
  extra : String
  deriving Repr, Inhabited, DecidableEq

namespace Split

def constant (n : String) : Pat := .app ⟨n,[]⟩ []

def var (q : Split) : Var := ⟨q.variableName,q.sort,true⟩

def side (q : Split) (n : String) (p : Pat) : Pat :=
  if q.shared then .app ⟨n,[]⟩ [p] else constant n

def rule (q : Split) : Rule :=
  ⟨[],q.sort,q.side q.left (.var q.var),q.side q.right (.var q.var),q.attrs,none,none⟩

def law (q : Split) : Pat → Bool
  | .bind .ex _ v (.cmp .eq _ _ p r) =>
    !v.isSet && ((p == .var v && r == constant q.seed) ||
      (r == .var v && p == constant q.seed))
  | .un .neg _ (.bin .conj _ (.bin .conj _ (.app a []) _) (.app b [])) =>
    decide (q.shared = false ∧ a.name ≠ q.left ∧ a.name ≠ q.right ∧ a.name ≠ q.extra ∧
      b.name ≠ q.left ∧ b.name ≠ q.right ∧ b.name = q.extra)
  | .un .neg _ (.bin .conj _ p r) =>
    !q.shared && p == constant q.left && r == constant q.right
  | .top _ => true
  | _ => false

def free (q : Split) (d : SymbolDecl) : Bool :=
  q.shared || d.name != q.right ||
    (!constructorTerm d && !hasAttr d.attrs "function" && !bare d.attrs "functional")

def plain (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (Builtin.hookName? d.attrs = none ∧
        d.hasDomainValues = false)
    | .symbol d => !Builtin.World.freeDecl d
    | _ => true

def checks (q : Split) (x : Request) : Bool :=
  let sig := x.signature
  decide (q.left ≠ q.right ∧ q.seed ≠ q.right ∧ (q.shared = true → q.seed ≠ q.left) ∧
    q.sort.ground = true ∧ x.start = q.side q.left (constant q.seed) ∧
    sig.result? x.start = some q.sort ∧ sig.rules = [q.rule] ∧
    Primitive.declarationShape .integer sig = true ∧ plain sig = true ∧
    sig.declarations.all q.free = true ∧
    (!q.shared || x.readings.lookup "rewrite-free-set-variable" == some "model-condition") = true ∧
    (sig.axioms.all fun f => !asserted f || q.law f.body) = true)

def find? (x : Request) : Option Split := do
  let [r] := x.signature.rules | none
  let extra := x.signature.axioms.findSome? fun f => match f.body with
    | .un .neg _ (.bin .conj _ (.bin .conj ..) (.app h [])) => some h.name
    | _ => none
  let q ← match x.start,r.lhs,r.rhs with
    | .app _ [.app z []], .app a [.var v], .app b [.var _] =>
      some (mk r.ty a.name b.name z.name v.name r.attrs true "")
    | .app _ [], .app a [], .app b [] =>
      some (mk r.ty a.name b.name a.name "" r.attrs false (extra.getD ""))
    | _,_,_ => none
  guard (q.checks x)
  return q

end Split
end KoreLean.Rulings

namespace KoreLean.Rulings

open Builtin

/-- An unconstrained token or widthless word conversion inside a single rule.
    The last binary operand is the addend or divisor. A slice has an additional
    offset before its width. Both completions must satisfy the other sentences. -/
structure Loose where
  sort : KSort
  input : KSort
  start : String
  wrap : String
  op : String
  token : String
  attrs : Attrs
  params : List KSort
  family : String
  word : Bool
  addend : Option (KSort × String)
  foreign : Bool
  partialOp : Bool
  offset : Option String
  deriving Inhabited, Repr

namespace Loose

def app (n : String) (p : Pat) := Pat.app ⟨n,[]⟩ [p]

def args (q : Loose) := Pat.dv q.input q.token ::
  (q.offset.toList.map (Pat.dv q.input) ++ q.addend.toList.map (fun (s,t) => Pat.dv s t))

def rule (q : Loose) : Rule :=
  ⟨[],q.sort,Split.constant q.start,app q.wrap (.app ⟨q.op,q.params⟩ q.args),q.attrs,none,none⟩

def integral (q : Loose) := q.word || q.addend.isSome

def law (q : Loose) : Pat → Bool
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app h [])) => v == w && !v.isSet && h.name != q.op
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app h [.var x])) =>
    v == w && !v.isSet && !x.isSet && x != v && (!(q.word || q.partialOp) || h.name != q.op)
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app h [.var x,.var y])) =>
    v == w && !v.isSet && !x.isSet && !y.isSet && x != v && y != v &&
      (!(q.word || q.partialOp) || h.name != q.op)
  | .un .neg _ (.bin .conj _ p (.app h [_])) =>
    p == Split.constant q.start && h.name == q.wrap
  | .bin .imp _ (.bin .conj _ (.app h [x]) (.app g [y])) (.app i [.bin .conj _ a b]) =>
    h.name == q.wrap && g.name == q.wrap && i.name == q.wrap && x == a && y == b
  | .bin .disj _ p (.bin .disj _ (.bind .ex _ v (.app h [.var w])) (.bot _)) =>
    p == Split.constant q.start && v == w && !v.isSet && h.name == q.wrap
  | .bin .imp _ (.top _) (.cmp .eq _ _ (.app f [_,_,.dv _ a]) (.app g [_,_,.dv _ b])) =>
    decide (q.partialOp = true ∧ f.name = q.op ∧ g.name = q.op ∧
      (intToken? a).any (· < 0) = true ∧ (intToken? b).any (· < 0) = true)
  | .bin .imp _ (.top _) (.cmp .eq _ _ (.app f [_,.dv _ a]) (.app g [_,.dv _ b])) =>
    decide (q.partialOp = true ∧ f.name = q.op ∧ g.name = q.op ∧
      intToken? a = some 0 ∧ intToken? b = some 0)
  | .bin .imp _ (.top _) (.cmp .eq _ _ (.app f [.app g [.var x,.dv _ a],.dv _ b]) (.var y)) =>
    decide (q.partialOp = true ∧ f.name = q.op ∧ g.name ≠ q.op ∧ g.name ≠ q.wrap ∧
      g.name ≠ q.start ∧ x = y ∧ x.isSet = false ∧ a = b ∧
      (intToken? a).any (· != 0) = true)
  | .bin .imp _ (.top _) (.cmp .eq _ _ (.app g []) (.bin .conj _ (.dv s t) (.top _))) =>
    decide (q.integral = true ∧ q.foreign = false ∧ q.partialOp = false ∧
      g.name ≠ q.op ∧ g.name ≠ q.wrap ∧ intToken? t = none ∧ s.ground = true ∧ s ≠ q.input ∧
      q.addend.map Prod.fst ≠ some s)
  | _ => false

def scalar (q : Loose) := if q.integral then "INT.Int" else "FLOAT.Float"

def unmarked (q : Loose) (sig : Signature) (d : SortDecl) :=
  decide ((hookName? d.attrs = none ∨ hookName? d.attrs = some q.scalar ∨
    (hookName? d.attrs = some "MINT.MInt" ∧ q.word = true ∧ d.params.length = 1 ∧ d.name = q.family)) ∧
    Text.hookless sig (.app d.name []) = false ∧ MInt.name? d.name = none ∧
    MInt.nat? d = none ∧ MInt.census sig (.app q.family [.app d.name []]) = [])

def profile (q : Loose) (sig : Signature) : Sentence → Bool
  | .sortDecl d => q.unmarked sig d
  | .symbol d => !lawForm d && decide (hasUnit d.attrs = false ∧
      ((hookName? d.attrs = none ∨
        (d.name = q.op ∧ (hookName? d.attrs = some "FLOAT.abs" ∨
          hookName? d.attrs = some "MINT.integer" ∨
          (hookName? d.attrs = some "INT.add" ∧ q.addend.isSome = true ∧ q.word = false ∧
           q.partialOp = false) ∨ ((hookName? d.attrs = some "INT.tdiv" ∨
            hookName? d.attrs = some "INT.bitRange") ∧ q.partialOp = true))) ∨
        (hookName? d.attrs = some "INT.mul" ∧ q.partialOp = true ∧
          d.name ≠ q.op ∧ d.name ≠ q.wrap ∧ d.name ≠ q.start))) ∧
      (q.partialOp = true → d.name = q.op → bare d.attrs "total" = false ∧
        constructorTerm d = false ∧ bare d.attrs "functional" = false) ∧
      (q.word = true → d.name = q.op → hasAttr d.attrs "function" = false ∧
        constructorTerm d = false ∧ bare d.attrs "functional" = false) ∧
      ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
        ((d.name = q.start ∧ d.args.length = 0) ∨ (d.name = q.wrap ∧ d.args.length = 1))))
  | .aliasDecl .. => false
  | .ax f => decide (hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧ (asserted f = true → q.law f.body = true))
  | _ => true

def outsideDomain : Point := ⟨"dv-outside-domain","kk:t815-dv-outside-domain"⟩

def inputs (q : Loose) (sig : Signature) : Bool :=
  match q.addend with
  | none => !q.foreign && domainName? sig q.input == some q.scalar &&
    (if q.word then (intToken? q.token).isSome else BinaryFloat.invalidSyntax q.token)
  | some (s,t) => !q.word && q.input.ground && s.ground &&
    (if q.foreign then (domainName? sig q.input).isNone else domainName? sig q.input == some "INT.Int") &&
    domainName? sig s == some "INT.Int" &&
    ((q.foreign || (intToken? q.token).isNone) || (intToken? t).isNone)

def checks (q : Loose) (x : Request) :=
  decide (MInt.compound x.signature = false ∧ q.wrap ≠ q.start ∧ q.op ≠ q.wrap ∧ q.op ≠ q.start ∧ q.sort.ground = true ∧
    x.start = Split.constant q.start ∧ x.signature.result? x.start = some q.sort ∧
    x.signature.rules = [q.rule] ∧ x.signature.sentences.all (q.profile x.signature) = true ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings ∧
    (outsideDomain.key,"no-sentence") ∈ x.readings ∧
    unopposed x.signature = false ∧ q.inputs x.signature = true ∧
    (q.integral = false → BinaryFloat.observesLiterals x.signature = false) ∧
    (q.offset.isSome = true → q.partialOp = true ∧ q.offset.bind intToken? = some 0 ∧
      (q.addend.bind fun p => intToken? p.2).any (· > 0) = true) ∧
    (q.partialOp = true → q.word = false ∧ q.foreign = false ∧ q.addend.isSome = true ∧
      intToken? q.token = none ∧ (q.addend.bind fun p => intToken? p.2).any (· != 0) = true))

def find? (x : Request) : Option Loose := do
  let [r] := x.signature.rules | none
  let .app a [] := r.lhs | none
  let .app b [.app c (.dv s t :: rest)] := r.rhs | none
  let addend := match rest with
    | [.dv u v] | [_,.dv u v] => some (u,v)
    | _ => none
  let offset := match rest with
    | [.dv _ w,_] => some w
    | _ => none
  let word := addend.isNone && domainName? x.signature s == some "INT.Int"
  let family := match x.signature.result? (.app c [.dv s t]) with
    | some (.app n _) => n
    | _ => ""
  let q := Loose.mk r.ty s a.name b.name c.name t r.attrs c.sorts family word addend
    (domainName? x.signature s).isNone
    ((Primitive.keyOf x.signature c).any (["INT.tdiv","INT.bitRange"].contains ·)) offset
  guard (q.checks x)
  return q

end Loose
end KoreLean.Rulings

namespace KoreLean.Rulings

open Builtin

/-- In the first three cases the input token lies outside the selected
    domain. In the last case the tokens are valid and the operation itself
    admits multiple outputs. -/
inductive Source where
  | flag (text : String)
  | unsigned (op : Head) (text : String)
  | mask (op : Head) (left right : String)
  | image (start left right : String)
  deriving Repr, Inhabited

structure Branch where
  sort : KSort
  input : KSort
  width : Nat
  family : String
  start : String
  wrap : Head
  source : Source
  attrs : Attrs
  extra : String
  deriving Repr, Inhabited

namespace Branch

def image (q : Branch) := q.source matches .image ..
def flag (q : Branch) := q.source matches .flag ..
def op (q : Branch) := match q.source with
  | .unsigned h _ | .mask h .. => h.name
  | _ => ""
def mask (q : Branch) := q.source matches .mask ..
def other (q : Branch) := if q.source matches .unsigned .. then 3 else 2

def initial (q : Branch) : Pat :=
  match q.source with
  | .image t .. => .app q.wrap [.dv q.input t]
  | _ => Split.constant q.start

def rule (q : Branch) : Rule :=
  let left := match q.source with
    | .image _ t _ => Pat.app q.wrap [.dv q.input t]
    | _ => Split.constant q.start
  let arg := match q.source with
    | .flag t | .image _ _ t => Pat.dv q.input t
    | .unsigned h t => .app h [.dv q.input t]
    | .mask h a b => .app h [.dv q.input a,.dv q.input b]
  ⟨[],q.sort,left,.app q.wrap [arg],q.attrs,none,none⟩

/-- A successful parse with a conflicting suffix is positive evidence.
    Failure to parse a large word is never a mismatch witness. -/
def mismatch (q : Branch) (t : String) :=
  (MInt.parts? t).any fun p => p.2 != q.width

def parsed (q : Branch) (t : String) (n : Nat) :=
  (MInt.parts? t).any fun p => p.2 == q.width && p.1 == (n : Int) && n < 2^q.width

def sourceOK (q : Branch) :=
  match q.source with
  | .flag t => q.width == 1 && t != "true" && t != "false"
  | .unsigned _ t => q.mismatch t
  | .mask _ a b => q.mismatch a && q.mismatch b
  | .image a b d => q.parsed a 0 && q.parsed b 0 &&
    (MInt.parts? d).any fun (p : Int × Nat) => p.2 == q.width && 0 < p.1 && p.1 < (2^q.width : Nat)

def law (q : Branch) (p : Pat) : Bool :=
  if q.image then false else
  match p with
  | .bind .ex s v (.cmp .eq _ t a b) =>
    s == t && !v.isSet && v.ty == q.sort &&
      (((a == .var v && b == Split.constant q.start) ||
        (b == .var v && a == Split.constant q.start)) ||
        (a == .var v && match b with
          | .app h [.var x] => h == q.wrap && !x.isSet && x != v
          | _ => false))
  | .un .neg _ (.bin .conj _ (.bin .conj _ (.app a []) _) (.app b [])) =>
    a.name != q.extra && a.name != q.wrap.name && b.name == q.extra
  | .un .neg _ (.bin .conj _ a (.app h [_])) =>
    a == Split.constant q.start && h == q.wrap
  | .bin .imp _ (.bin .conj _ (.app a [x]) (.app b [y])) (.app h [.bin .conj _ u v]) =>
    a == q.wrap && b == q.wrap && h == q.wrap && x == u && y == v
  | .bin .disj _ a (.bin .disj _ (.bind .ex _ v (.app h [.var x])) (.bot _)) =>
    a == Split.constant q.start && v == x && !x.isSet && x.ty.ground &&
      x.ty != q.input && h == q.wrap
  | _ => false

def sortCheck (q : Branch) (sig : Signature) (d : SortDecl) :=
  let s := KSort.app d.name []
  let w := KSort.app q.family [s]
  decide (Text.hookless sig s = false ∧
    (hookName? d.attrs = none ∨
     (hookName? d.attrs = some "INT.Int" ∧ s ≠ q.input) ∨
     (hookName? d.attrs = some "BOOL.Bool" ∧ s = q.input ∧ q.flag = true) ∨
     (hookName? d.attrs = some "MINT.MInt" ∧ d.name = q.family ∧
       d.params.length = 1 ∧ q.flag = false)) ∧
    (MInt.name? d.name = none ∨ (w = q.input ∧ MInt.name? d.name = some q.width)) ∧
    (MInt.silent d.name = true → MInt.census sig w = [] ∨
      (w = q.input ∧ MInt.one? (MInt.census sig w) = some q.width)))

def marks (q : Branch) (d : SymbolDecl) :=
  !lawForm d && decide (hasUnit d.attrs = false ∧
    (hookName? d.attrs = none ∨ (d.name = q.op ∧
      ((hookName? d.attrs = some "MINT.uvalue" ∧ q.mask = false) ∨
       (hookName? d.attrs = some "MINT.and" ∧ q.mask = true)))) ∧
    ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
      q.image = false ∧ ((d.name = q.start ∧ d.args.length = 0) ∨
        (d.name = q.wrap.name ∧ d.params = [] ∧ d.args.length = 1))) ∧
    (d.name = q.wrap.name → q.image = true →
      constructorTerm d = false ∧ hasAttr d.attrs "function" = false ∧
      bare d.attrs "functional" = false))

def profile (q : Branch) (sig : Signature) : Sentence → Bool
  | .sortDecl d => q.sortCheck sig d
  | .symbol d => q.marks d
  | .aliasDecl .. => false
  | .ax f => decide (hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧ (asserted f = true → q.law f.body = true))
  | _ => true

set_option synthInstance.maxSize 512 in
def checks (q : Branch) (x : Request) :=
  decide (MInt.compound x.signature = false ∧ q.wrap.name ≠ q.start ∧ q.op ≠ q.wrap.name ∧ q.op ≠ q.start ∧
    q.extra ≠ q.start ∧ q.extra ≠ q.op ∧ q.extra ≠ q.wrap.name ∧
    q.sort ≠ q.input ∧ q.sort.ground = true ∧ q.input.ground = true ∧
    q.wrap.sorts.all KSort.ground = true ∧ (q.image = false → q.wrap.sorts = []) ∧
    x.signature.result? (.app q.wrap []) = some q.sort ∧
    0 < q.width ∧ q.width ≤ 4096 ∧ q.sourceOK = true ∧
    x.start = q.initial ∧ x.signature.result? x.start = some q.sort ∧
    x.signature.rules = [q.rule] ∧ x.signature.sentences.all (q.profile x.signature) = true ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings ∧
    (Loose.outsideDomain.key,"no-sentence") ∈ x.readings ∧
    (MInt.widthPoint.key,"by-name") ∈ x.readings ∧
    unopposed x.signature = false ∧
    (q.flag = true → domainName? x.signature q.input = some "BOOL.Bool") ∧
    (q.flag = false → MInt.agreedWidth? (MInt.unsettled x) x.signature x.readings q.input = some q.width) ∧
    (q.mask = false → (x.signature.symbols[q.op]?).all (fun d =>
      d.result.ground && d.result != q.input) = true))

def find? (x : Request) : Option Branch := do
  let [r] := x.signature.rules | none
  let .app h [arg] := r.rhs | none
  let (s,start,src) ← match x.start,r.lhs,arg with
    | .app _ [.dv _ a], .app _ [.dv _ b], .dv s d => some (s,"_",Source.image a b d)
    | _, .app g [], .dv s t => some (s,g.name,Source.flag t)
    | _, .app g [], .app f [.dv s t] => some (s,g.name,Source.unsigned f t)
    | _, .app g [], .app f [.dv s a,.dv _ b] => some (s,g.name,Source.mask f a b)
    | _,_,_ => none
  let .app n _ := s | none
  let extra := x.signature.axioms.findSome? fun f => match f.body with
    | .un .neg _ (.bin .conj _ (.bin .conj ..) (.app g [])) => some g.name
    | _ => none
  let w := (MInt.agreedWidth? (MInt.unsettled x) x.signature x.readings s).getD 1
  let q := Branch.mk r.ty s w n start h src r.attrs (extra.getD "_extra")
  guard (q.checks x)
  return q

end Branch
end KoreLean.Rulings

namespace KoreLean.Rulings

/-- An unconstrained unary operation on named arguments. The left side
    may itself be an application of the same operation. -/
structure Unfixed where
  sort : KSort
  a : String
  b : String
  head : Head
  direct : Bool
  attrs : Attrs
  edge : KSort × KSort
  deriving Inhabited, Repr

namespace Unfixed

def initial (q : Unfixed) :=
  if q.direct then Split.constant q.a else Pat.app q.head [Split.constant q.a]

def rule (q : Unfixed) : Rule :=
  ⟨[],q.sort,q.initial,.app q.head [Split.constant q.b],q.attrs,none,none⟩

def law (q : Unfixed) : Pat → Bool
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app h [])) =>
    !v.isSet && w == v && h.name != q.head.name
  | .un .neg _ (.bin .conj _ a b) =>
    a == Split.constant q.a && (b == Split.constant q.b ||
      (q.direct && match b with
        | .app h [_] => h == q.head
        | _ => false))
  | _ => false

def profile (q : Unfixed) : Sentence → Bool
  | .symbol d => !lawForm d && decide (hasUnit d.attrs = false ∧ bare d.attrs "constructor" = false ∧
      (bare d.attrs "injective" = true → injectiveSite d = false ∧
        ((d.name = q.head.name ∧ d.args.length = 1) ∨
          (bare d.attrs "anywhere" = false ∧ bare d.attrs "function" = false)))) && decide (d.name = q.head.name →
        hasAttr d.attrs "function" = false ∧ constructorTerm d = false ∧
        bare d.attrs "functional" = false)
  | .aliasDecl .. => false
  | .ax f => decide ((asserted f = true → q.law f.body = true) ∧
      hasOverload f.conventions = false ∧
      (subPairs f).all (fun p => p == q.edge && p.1.ground && p.2.ground &&
        (injection p.1 p.2).head != q.head) = true)
  | _ => true

/-- t401 (1). No scoped or ordinary production ends at the upper sort of a proper edge. -/
def apart (q : Unfixed) (sig : Signature) : Bool :=
  q.edge.1 == q.edge.2 || sig.declarations.all fun d =>
    (!castScope (OverloadPolicy.edges sig) d && !(d.params.isEmpty && constructorTerm d)) ||
      (d.operation []).result != q.edge.2

def checks (q : Unfixed) (x : Request) :=
  decide (q.a ≠ q.b ∧ q.head.name ≠ q.a ∧ q.head.name ≠ q.b ∧
    q.a ≠ "inj" ∧ q.b ≠ "inj" ∧ q.sort.ground = true ∧
    q.head.sorts.all KSort.ground = true ∧ x.start = q.initial ∧
    x.signature.result? x.start = some q.sort ∧ x.signature.rules = [q.rule] ∧
    Split.plain x.signature = true ∧ x.signature.sentences.all q.profile = true ∧
    unopposed x.signature = false ∧
    (Point.injectivity.key,"injectivity-unless-equated") ∈ x.readings ∧
    q.apart x.signature = true)

def find? (x : Request) : Option Unfixed := do
  let [r] := x.signature.rules | none
  let .app h [.app b []] := r.rhs | none
  let (a,direct) ← match r.lhs with
    | .app a [] => some (a,true)
    | .app _ [.app a []] => some (a,false)
    | _ => none
  let edge := (x.signature.axioms.flatMap subPairs).headD (r.ty,r.ty)
  let q := Unfixed.mk r.ty a.name b.name h direct r.attrs edge
  guard (q.checks x)
  return q

end Unfixed
end KoreLean.Rulings
