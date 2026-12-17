import KoreLean.Semantics
import KoreLean.Validity

namespace KoreLean

/-- A symbol at one ground instance of its declaration. -/
structure Operation where
  head : Head
  args : List KSort
  result : KSort
  deriving Repr, Inhabited, BEq, DecidableEq

def SymbolDecl.operation (d : SymbolDecl) (ts : List KSort) : Operation :=
  let σ := KSort.inst d.params ts
  ⟨⟨d.name, ts⟩, d.args.map (KSort.subst σ), d.result.subst σ⟩

def Declared (sig : Signature) (d : SymbolDecl) (f : Operation) : Prop :=
  d ∈ sig.declarations ∧ f.head.sorts.length = d.params.length ∧
  f.head.sorts.all (sig.sortOK []) = true ∧ f = d.operation f.head.sorts

namespace Model

variable (M : Model)

def Total (f : Operation) : Prop :=
  ∀ xs, M.TypedArgs f.args xs → Inhabits (M.rel f.head xs)

def SingleValued (f : Operation) : Prop :=
  ∀ xs, M.TypedArgs f.args xs → ∀ y z, M.rel f.head xs y → M.rel f.head xs z → y = z

def Functional (f : Operation) : Prop := M.Total f ∧ M.SingleValued f

def Injective (f : Operation) : Prop :=
  ∀ xs ys, M.TypedArgs f.args xs → M.TypedArgs f.args ys →
  ∀ z, M.rel f.head xs z → M.rel f.head ys z → xs = ys

def Produces (f : Operation) (z : M.Val) : Prop :=
  ∃ xs, M.TypedArgs f.args xs ∧ M.rel f.head xs z

def Disjoint (f g : Operation) : Prop :=
  ∀ z, M.Produces f z → M.Produces g z → False

def NoJunk (s : KSort) (generators : Operation → Prop) (base : Region M.Val) : Prop :=
  ∀ z, M.carrier s z → base z ∨ ∃ f, generators f ∧ f.result = s ∧ M.Produces f z

/-- Least closure distinguishes finite construction from a one-layer cover. -/
def Generated (generators : Operation → Prop) (base : KSort → Region M.Val)
    (s : KSort) (z : M.Val) : Prop :=
  ∀ P : KSort → Region M.Val, (∀ t, Included (base t) (P t)) →
    (∀ f, generators f → ∀ xs, M.TypedArgs f.args xs →
     (∀ pair ∈ f.args.zip xs, P pair.1 pair.2) → Included (M.rel f.head xs) (P f.result)) →
    P s z

theorem empty_cover (s : KSort) (h : M.NoJunk s (fun _ => False) (fun _ => False))
    (hne : Inhabits (M.carrier s)) : False := by
  obtain ⟨z, hz⟩ := hne
  rcases h z hz with hfalse | ⟨_, hfalse, _⟩
  · exact hfalse
  · exact hfalse

theorem functional_unique {f : Operation} (hf : M.Functional f)
    {xs : List M.Val} (ht : M.TypedArgs f.args xs) :
    ∃ y, M.rel f.head xs y ∧ ∀ z, M.rel f.head xs z → z = y := by
  obtain ⟨y, hy⟩ := hf.1 xs ht
  exact ⟨y, hy, fun z hz => hf.2 xs ht z y hz hy⟩

end Model
end KoreLean

namespace KoreLean

def SubsortEdge (sig : Signature) (a b : KSort) : Prop :=
  ∃ f ∈ sig.axioms, ∃ s t, Pat.app ⟨"subsort", [s, t]⟩ [] ∈ f.conventions ∧
    ∃ σ, GroundEnv sig f.params σ ∧ a = s.subst σ ∧ b = t.subst σ

inductive Below (sig : Signature) : KSort → KSort → Prop where
  | edge {a b} : SubsortEdge sig a b → Below sig a b
  | trans {a b c} : Below sig a b → Below sig b c → Below sig a c

def LeSort (sig : Signature) (a b : KSort) : Prop := a = b ∨ Below sig a b

def Meet (sig : Signature) (a b c : KSort) : Prop :=
  LeSort sig c a ∧ LeSort sig c b ∧
  ∀ t, LeSort sig t a → LeSort sig t b → LeSort sig t c

def injection (a b : KSort) : Operation := ⟨⟨"inj", [a, b]⟩, [a], b⟩

def bare (attrs : Attrs) (key : String) : Bool :=
  attrs.contains (.app ⟨key, []⟩ [])

/-- t400 §3 selects by negative marks, including unmarked constructors. -/
def constructorTerm (d : SymbolDecl) : Bool :=
  !d.hooked && d.result != .app "SortK" [] && !hasAttr d.attrs "function" &&
    !["sortInjection", "anywhere", "macro", "macro-rec", "alias'Kywd'", "alias-rec"].any
      (bare d.attrs)

def lawForm (d : SymbolDecl) : Bool :=
  ["assoc", "comm", "idem"].any (bare d.attrs) || hasUnit d.attrs ||
    hasAttr d.attrs "overload" || hasOverload d.attrs

abbrev hasLaw := lawForm

def overloadPairs (f : Formula) := f.conventions.filterMap ovlForm

theorem overloadPairs_inert {f : Formula} {p : Pat} (h : ovlForm p = none)
    (inert : simplificationAttr [p] = false) :
    overloadPairs {f with attrs := p :: f.attrs} = overloadPairs f := by
  simp [simplificationAttr] at inert
  simp [overloadPairs, Formula.conventions, simplificationAttr, inert]
  split <;> simp [h]

def OverloadEdge (sig : Signature) (small big : String) : Prop :=
  ∃ f ∈ sig.axioms, (small,big) ∈ overloadPairs f

/-- A sufficient fragment of the t396 default. Membership in an overload
    family is a whole-theory question in either direction. Withhold the
    fact for every algebraic mark in its declared form, even an ill-sorted
    one. Unrelated equations and aliases do not erase a declaration's law. -/
def OrdinaryConstructor (sig : Signature) (f : Operation) : Prop :=
  (∃ d, Declared sig d f ∧ bare d.attrs "constructor" = true ∧ lawForm d = false) ∧
  ∀ other, ¬ OverloadEdge sig f.head.name other ∧ ¬ OverloadEdge sig other f.head.name

/-- t841 (4). Which of several marked symbols the subsort conventions
    are about is unstated, so they hold where one symbol carries the mark. -/
def uniqueInjection (sig : Signature) : Bool :=
  (sig.declarations.filter (fun d => bare d.attrs "sortInjection")).map SymbolDecl.name == ["inj"]

def indexedUniqueInjection (sig : Signature) := sig.catalog.val.singleCast

@[csimp] theorem uniqueInjection_eq_indexed : @uniqueInjection = @indexedUniqueInjection := by
  funext sig
  unfold indexedUniqueInjection
  rw [sig.catalog.property]
  rfl

/-- The scalar key reader can use the compiler's actual one-value sentence
    without acquiring the interpreter's declaration and reading indexes. -/
def writtenCast (sig : Signature) (a b : KSort) : Bool :=
  sig.axioms.any fun f =>
    match f.params, f.body with
    | [r], .bind .ex (.var t) x (.cmp .eq s (.var u) (.var v) (.app h [.var y])) =>
      !simplificationAttr f.attrs && r == t && r == u && x == v && !x.isSet &&
      !y.isSet && x != y && x.ty == b && y.ty == a && s == b &&
      h == (injection a b).head && a.ground && b.ground
    | _, _ => false

namespace Model

def Cast (M : Model) (a b : KSort) (x y : M.Val) : Prop :=
  (a = b ∧ x = y) ∨ (a ≠ b ∧ M.rel (injection a b).head [x] y)

structure InjectionLaws (M : Model) (sig : Signature) : Prop where
  written : ∀ a b, Below sig a b → writtenCast sig a b = true → M.Functional (injection a b)
  mono : ∀ a b, Below sig a b → uniqueInjection sig = true → M.Injective (injection a b)
  triangle : ∀ a b c, Below sig a b → Below sig b c → uniqueInjection sig = true → a ≠ b → b ≠ c → a ≠ c →
    ∀ x z, M.carrier a x → (M.rel (injection a c).head [x] z ↔
      ∃ y, M.rel (injection a b).head [x] y ∧ M.rel (injection b c).head [y] z)
  /-- t401(1). Only a strict one-way cast and a nonalgebraic,
      nonoverloaded constructor production qualify here. -/
  apartCtor : ∀ a b, Below sig a b → uniqueInjection sig = true → ¬ LeSort sig b a →
    ∀ f : Operation, f.result = b → OrdinaryConstructor sig f →
      (∃ d, Declared sig d f ∧ constructorTerm d = true) → M.Disjoint (injection a b) f
  overlap : ∀ a b c, Below sig a c → Below sig b c → uniqueInjection sig = true → ∀ x y z,
    M.carrier a x → M.carrier b y → M.Cast a c x z → M.Cast b c y z →
    ∃ t w, LeSort sig t a ∧ LeSort sig t b ∧ M.carrier t w ∧ M.Cast t a w x ∧ M.Cast t b w y

/-- Pointwise coercions, including identity positions. -/
def CastArgs (M : Model) : List KSort → List KSort → List M.Val → List M.Val → Prop
  | [], [], [], [] => True
  | a :: as', b :: bs, x :: xs, y :: ys => M.Cast a b x y ∧ M.CastArgs as' bs xs ys
  | _, _, _, _ => False

def Overload (M : Model) (small large : Operation) : Prop :=
  ∀ xs ys, M.TypedArgs small.args xs → M.TypedArgs large.args ys →
    M.CastArgs small.args large.args xs ys → ∀ z,
      M.rel large.head ys z ↔
      ∃ w, M.rel small.head xs w ∧ M.Cast small.result large.result w z

theorem no_common_source {M : Model} {sig : Signature} (law : M.InjectionLaws sig) (unique : uniqueInjection sig = true)
    {a b c : KSort} (ha : Below sig a c) (hb : Below sig b c)
    (apart : ∀ t, LeSort sig t a → LeSort sig t b → False)
    {x y z : M.Val} (hx : M.carrier a x) (hy : M.carrier b y)
    (h₁ : M.Cast a c x z) (h₂ : M.Cast b c y z) : False := by
  obtain ⟨t, _, ta, tb, _⟩ := law.overlap a b c ha hb unique x y z hx hy h₁ h₂
  exact apart t ta tb

end Model
end KoreLean

namespace KoreLean

def Point.anywhereApart : Point := ⟨"kore-anywhere-apart", "kk:t818-kore-anywhere-apart"⟩
def Point.cycleInjection : Point :=
  ⟨"constructor-cycle-through-injection", "kk:t711-ctor-cycle-through-inj"⟩

namespace Anywhere

def strip : Pat → Pat
  | .bin .conj _ (.top _) p | .bin .conj _ p (.top _) => strip p
  | p => p

def premise : Pat → Option (Var × Pat)
  | .cmp .mem _ _ (.var x) v | .cmp .mem _ _ v (.var x) => some (x,v)
  | _ => none

def sides (p : Pat) : Option (Var × Pat × Pat × Pat) := do
  let .bin .imp _ condition body := strip p | none
  let (x,v) ← premise (strip condition)
  guard (!x.isSet)
  let .cmp .eq _ _ l r := strip body | none
  return (x,v,strip l,strip r)

def namedValue (sig : Signature) (p : Pat) : Bool :=
  match p with
  | .app _ [] => sig.axioms.any fun f => !simplificationAttr f.attrs && match f.body with
    | .bind .ex _ x (.cmp .eq _ _ (.var y) v) => x == y && !x.isSet && v == p
    | _ => false
  | _ => false

def identity (sig : Signature) (n : String) (f : Formula) : Bool :=
  match sides f.body with
  | some (x,v,.app h [a],.app g [b]) =>
    h.name == n && g == h && namedValue sig v &&
      ((a == .var x && b == v) || (b == .var x && a == v))
  | _ => false

/-- A declaration mark alone contributes no generator (t490). A written
    anywhere equation can admit additional terms even without that mark.
    A cover with an anywhere disjunct must likewise be kept intact. -/
def completeAt (sig : Signature) (s : KSort) :=
  sig.declarations.all fun d => bare d.attrs "constructor" || (d.params.isEmpty && d.result != s) ||
    sig.axioms.all fun f =>
      let relevant := hasAttr f.attrs "anywhere" || (bare d.attrs "anywhere" && match f.body with
        | .bin .disj .. => true
        | _ => false)
      !relevant || f.body.every fun
        | .app h _ => h.name != d.name
        | _ => true

/-- Restrict congruence to ground, well-sorted applications built from
    the anywhere symbol and the constructor vocabulary of its sort. -/
def groundArgs (sig : Signature) (h : Head) (ps : List Pat) :=
  P1.patternOK sig [] (.app h ps) && ps.all fun p => p.every fun
    | .app g _ => g == h || sig.declarations.any fun d =>
      g == ⟨d.name,[]⟩ && bare d.attrs "constructor" && !hasAttr d.attrs "function"
    | _ => false

/-- In this unary fragment every generating equation becomes reflexive
    after substitution of the singleton in its membership premise. -/
def trivialClass (sig : Signature) (d : SymbolDecl) :=
  bare d.attrs "anywhere" && !bare d.attrs "constructor" && !hasAttr d.attrs "function" &&
  d.params.isEmpty && d.args == [d.result] && !hookForm d.attrs && !lawForm d &&
  sig.declarations.all (fun e => e.params.isEmpty && !lawForm e &&
    !bare e.attrs "sortInjection" && !hookForm e.attrs &&
    (e.result != d.result || e == d || (bare e.attrs "constructor" &&
      !hasAttr e.attrs "function" && e.args.isEmpty && namedValue sig (.app ⟨e.name,[]⟩ [])))) &&
  sig.axioms.all (fun f => !hasOverload f.conventions && !hasAttr f.conventions "subsort") &&
  let eqs := sig.axioms.filter fun f => hasAttr f.attrs "anywhere"
  !eqs.isEmpty && eqs.all fun f => bare f.attrs "anywhere" && !simplificationAttr f.attrs &&
    identity sig d.name f

def link (n outside : String) (f : Formula) : Bool :=
  match sides f.body with
  | some (x,_,.app a ps,.app b qs) =>
    (a.name == n && ps == [.var x] && qs.isEmpty && b.name != outside) ||
    (b.name == n && qs == [.var x] && ps.isEmpty && a.name != outside)
  | _ => false

/-- A bounded root class consisting of a keyed unary application and
    constants. Only conclusion roots contribute edges. -/
def apart (sig : Signature) (n outside : String) : Bool :=
  n != outside && sig.declarations.any (fun d =>
    d.name == n && bare d.attrs "anywhere" && !bare d.attrs "constructor") &&
  sig.declarations.any (fun d => d.name == outside && bare d.attrs "constructor") &&
  sig.declarations.all (fun d =>
    !lawForm d && d.params.isEmpty && !hookForm d.attrs &&
    (!(d.name == n || d.name == outside || d.args.isEmpty) ||
      (!hasAttr d.attrs "function" && !bare d.attrs "sortInjection"))) &&
  sig.axioms.all (fun f => !hasOverload f.conventions) &&
  let eqs := sig.axioms.filter fun f => bare f.attrs "anywhere" && !simplificationAttr f.attrs
  !eqs.isEmpty && eqs.all (link n outside)

end Anywhere
end KoreLean
