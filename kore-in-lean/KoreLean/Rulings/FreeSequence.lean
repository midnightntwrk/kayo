import KoreLean.Rulings.Values
import KoreLean.Registry

namespace KoreLean.Rulings
open Builtin Collections

/-- A single step wraps the result of FFI.free. The optional subsort
    sentence relates the input to KItem. Additional partial functions can
    be interpreted by empty relations when the written facts allow it. -/
structure FreeSequence where
  state : KSort
  input : KSort
  start : String
  wrap : String
  free : String
  arg : String
  attrs : Attrs

namespace FreeSequence

def call (q : FreeSequence) := Loose.app q.free (Split.constant q.arg)
def rule (q : FreeSequence) : Rule :=
  ⟨[],q.state,Split.constant q.start,Loose.app q.wrap q.call,q.attrs,none,none⟩

def constructors (q : FreeSequence) : List Operation :=
  [⟨⟨q.start,[]⟩,[],q.state⟩,⟨⟨q.arg,[]⟩,[],q.input⟩,⟨⟨q.wrap,[]⟩,[World.k],q.state⟩]

def mark (sig : Signature) (f : Operation) :=
  sig.declarations.any fun d => d.params.isEmpty && decide (f = d.operation []) && stableConstructor d

def law (q : FreeSequence) : Pat → Bool
  | .bind .ex s v (.cmp .eq _ t (.var w) (.app h [])) =>
    v == w && !v.isSet && s == t && (h.name == q.start || h.name == q.arg)
  | .bind .ex s v (.cmp .eq _ t (.var w) (.app h [.var u])) =>
    v == w && !v.isSet && s == t && !u.isSet && u != v &&
      ((h.name == q.wrap && v.ty == q.state) || h == (injection q.input item).head)
  | .un .neg _ (.bin .conj _ (.app a []) (.app b [_])) =>
    a.name == q.start && b.name == q.wrap
  | .bin .imp _ (.bin .conj _ (.app a [.var x]) (.app b [.var y]))
      (.app d [.bin .conj _ (.var u) (.var v)]) =>
    a.name == q.wrap && b == a && d == a && x == u && y == v &&
      !x.isSet && !y.isSet && x.ty == World.k && y.ty == World.k
  | .bin .disj s (.app a []) (.bot _) => a.name == q.arg && s == q.input
  | .bin .disj _ (.app a []) (.bin .disj _ (.bind .ex _ v (.app h [.var w])) (.bot _)) =>
    a.name == q.start && h.name == q.wrap && !v.isSet && v == w
  | _ => false

set_option synthInstance.maxSize 4096

abbrev Allowed (q : FreeSequence) (d : SymbolDecl) : Prop :=
  lawForm d = false ∧ bare d.attrs "anywhere" = false ∧
  (hookName? d.attrs = none ∨ (hookName? d.attrs = some "FFI.free" ∧ d.name = q.free ∧
    d.params = [] ∧ d.result = World.k)) ∧
  (d.name = q.wrap → d.result = q.state) ∧
  ((bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true ∨
    d.name = q.wrap ∨ d.name = q.start ∨ d.name = q.arg ∨ bare d.attrs "total" = true ∨
    bare d.attrs "functional" = true ∨ constructorTerm d = true) →
    d.params = [] ∧ q.constructors.any (fun f => decide (d.operation [] = f)) = true) ∧
  (d.name = q.free → d.params = []) ∧
  (d.name = "inj" → (d.operation [q.input,item]).result = item)

def profile (q : FreeSequence) : Sentence → Bool
  | .sortDecl d => decide (hookName? d.attrs = none ∧ d.hasDomainValues = false)
  | .symbol d => decide (q.Allowed d)
  | .aliasDecl .. => false
  | .ax f => decide (hasOverload f.conventions = false ∧
      (subPairs f).all (fun p => p == (q.input,item) && q.input != item) = true ∧
      (asserted f = true → q.law f.body = true))
  | _ => true

def checks (q : FreeSequence) (x : Request) (s : KSort) (entry : String) (v : Var) (p call : Pat) :=
  decide (s = World.k ∧ v.ty = s ∧ entry = ffiFree ∧ p = Loose.app q.wrap (.var v) ∧ call = q.call ∧
    x.start = q.rule.lhs ∧ x.signature.rules = [q.rule] ∧
    x.signature.result? x.start = some q.state ∧ q.state.ground = true ∧ q.input.ground = true ∧
    q.state ≠ item ∧ q.state ≠ World.k ∧ q.state ≠ q.input ∧ q.input ≠ World.k ∧
    q.wrap ≠ q.start ∧ q.wrap ≠ q.arg ∧ q.wrap ≠ q.free ∧ q.wrap ≠ "inj" ∧
    q.start ≠ q.arg ∧ q.arg ≠ q.free ∧ q.start ≠ q.free ∧ q.free ≠ "inj" ∧
    x.signature.sentences.all q.profile = true ∧ q.constructors.all (mark x.signature) = true ∧
    unopposed x.signature = false ∧ (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings ∧
    Registry.accepts Registry.parameters x.readings = true ∧ x.signature.sortOK [] World.k = true ∧
    named x.signature ⟨q.free,[]⟩ [q.input] World.k "FFI.free" = true ∧
    World.functionHead x.signature ⟨q.free,[]⟩ = true ∧ World.writer x.signature = false)

def candidate (x : Request) : Option FreeSequence := do
  let [r] := x.signature.rules | none
  let .app a [] := r.lhs | none
  let .app b [.app f [arg@(.app g [])]] := r.rhs | none
  let t ← x.signature.result? arg
  return ⟨r.ty,t,a.name,b.name,f.name,g.name,r.attrs⟩

def find? (x : Request) (s : KSort) (entry : String) (v : Var) (p call : Pat) :=
  (candidate x).filter fun q => q.checks x s entry v p call

end FreeSequence
end KoreLean.Rulings
