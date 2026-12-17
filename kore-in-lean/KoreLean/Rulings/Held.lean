import KoreLean.Rulings.Unfixed
import KoreLean.Builtins.Collections.Roles

namespace KoreLean.Rulings
open Builtin

structure Held where
  sort : KSort
  input : KSort
  seed : String
  wrap : String
  make : String
  item : String
  count : String
  value : String
  loose : String
  attrs : Attrs
  deriving Repr, Inhabited

namespace Held

def rule (q : Held) : Rule :=
  ⟨[],q.sort,Split.constant q.seed,.app ⟨q.wrap,[]⟩ [
    .app ⟨q.make,[]⟩ [.dv q.input q.count,Loose.app q.item (.dv q.input q.value)],
    .dv q.input q.loose],q.attrs,none,none⟩

def law (q : Held) : Pat → Bool
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app _ [])) => v == w && !v.isSet
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app _ [.var x])) =>
    v == w && !v.isSet && !x.isSet && x != v
  | .bind .ex _ v (.cmp .eq _ _ (.var w) (.app g [.var x,.var y])) =>
    g.name == q.wrap && v == w && !v.isSet && !x.isSet && !y.isSet && x != v && y != v
  | .un .neg _ (.bin .conj _ (.app _ []) (.app h [_,_])) => h.name == q.wrap
  | .bin .imp _ (.bin .conj _ (.app a [x]) (.app b [y])) (.app d [.bin .conj _ u v]) =>
    a.name == q.item && b.name == q.item && d.name == q.item && x == u && y == v
  | .bin .imp _ (.bin .conj _ (.app a [w,x]) (.app b [y,z]))
      (.app d [.bin .conj _ i j,.bin .conj _ u v]) =>
    a.name == q.wrap && b.name == q.wrap && d.name == q.wrap &&
      w == i && x == u && y == j && z == v
  | .bin .disj _ (.bind .ex _ x (.app g [.var a])) (.bot _) =>
    !x.isSet && a == x && g.name == q.item
  | .bin .disj _ (.app _ []) (.bin .disj _
      (.bind .ex _ x (.bind .ex _ y (.app g [.var a,.var b]))) (.bot _)) =>
    !x.isSet && !y.isSet && x != y && a == x && b == y && g.name == q.wrap
  | _ => false

abbrev Allowed (q : Held) (d : SymbolDecl) : Prop :=
    lawForm d = false ∧
    (hookName? d.attrs = none ∨
      (hookName? d.attrs = some "LIST.make" ∧ d.name ≠ q.wrap) ∨
      (hookName? d.attrs = some "LIST.element" ∧ d.name ≠ q.item)) ∧
    ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) →
      d.params = [] ∧ ((d.name = q.seed ∧ d.args = [] ∧ d.result = q.sort) ∨
      (d.name = q.wrap ∧ d.args.length = 2 ∧ d.result = q.sort) ∨
      (d.name = q.item ∧ d.args.length = 1 ∧ d.result = Collections.item))) ∧
    (d.name = q.make → bare d.attrs "total" = false ∧ constructorTerm d = false ∧
      bare d.attrs "functional" = false ∧ bare d.attrs "injective" = false ∧
      bare d.attrs "constructor" = false) ∧
    (d.name = q.seed ∨ d.name = q.wrap ∨ d.name = q.item ∨
      (d.name = q.make ∧ hookName? d.attrs = some "LIST.make") ∨
      hookName? d.attrs = some "LIST.element") ∧
    (hookName? d.attrs = some "LIST.make" → d.name = q.make) ∧
    (hookStrings d.attrs).length ≤ 1

def marks (q : Held) (d : SymbolDecl) := decide (q.Allowed d)

def profile (q : Held) (sig : Signature) : Sentence → Bool
  | .sortDecl d => decide (Text.hookless sig (.app d.name []) = false ∧
      (hookName? d.attrs = none ∨ hookName? d.attrs = some "INT.Int" ∨
       hookName? d.attrs = some "LIST.List"))
  | .symbol d => q.marks d
  | .aliasDecl .. => false
  | .ax f => decide (hasAttr f.conventions "subsort" = false ∧ hasOverload f.conventions = false ∧
      (asserted f = true → q.law f.body = true))
  | _ => true

/-- The sibling is an actual library list. Require the element role and the
    full make profile, independently of the spellings of both symbols. -/
def library (q : Held) (sig : Signature) : Bool := Id.run do
  let some (_,s) := sig.profile? ⟨q.make,[]⟩ | return false
  return domainName? sig s == some "LIST.List" && Collections.libraryElement sig .list s &&
    Collections.named sig ⟨q.make,[]⟩ [q.input,Collections.item] s "LIST.make" &&
    sig.profile? ⟨q.wrap,[]⟩ == some ([s,q.input],q.sort) &&
    sig.profile? ⟨q.item,[]⟩ == some ([q.input],Collections.item)

def checks (q : Held) (x : Request) :=
  decide (q.sort.ground = true ∧ q.sort ≠ Collections.item ∧ q.make ≠ q.wrap ∧
    q.input.ground = true ∧ domainName? x.signature q.input = some "INT.Int" ∧
    intToken? q.loose = none ∧ intToken? q.count = some 0 ∧ (intToken? q.value).isSome = true ∧
    x.start = q.rule.lhs ∧ x.signature.result? x.start = some q.sort ∧
    x.signature.rules = [q.rule] ∧ x.signature.sentences.all (q.profile x.signature) = true ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings ∧
    (Loose.outsideDomain.key,"no-sentence") ∈ x.readings ∧ q.library x.signature = true ∧
    (Collections.offRange.key,"no-value") ∈ x.readings ∧ unopposed x.signature = false)

def find? (x : Request) : Option Held := do
  let [r] := x.signature.rules | none
  let .app a [] := r.lhs | none
  let .app b [.app m [.dv _ n,.app k [.dv _ v]],.dv s t] := r.rhs | none
  let q := Held.mk r.ty s a.name b.name m.name k.name n v t r.attrs
  guard (q.checks x)
  return q

end Held
end KoreLean.Rulings
