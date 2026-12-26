import KoreLean.Rulings.WordRule
import KoreLean.Builtins.World
import KoreLean.Rulings.Held
import KoreLean.Rulings.Unfixed
import KoreLean.Rulings.Empty
import KoreLean.Rulings.Citations
import KoreLean.Builtins.Collections.Roles

namespace KoreLean.Rulings

open Builtin Builtin.Collections

/-- Two specific uses of the missing-writer ruling. The empty collection
    requires the unit hook. A sort attribute naming a symbol is insufficient.
    A polymorphic declaration with an instance at the required sort counts. -/
def Difference (entry : String) (k : Kind) : Prop :=
  (entry = "kk:t501-map-difference-removeall" ∧ k = .map) ∨
  (entry = "kk:t503-set-difference-intersection" ∧ k = .set)

def offRange := "kk:t356-list-off-range (1)"

/-- The entries that state a collection's empty value where its sort
    declares no unit. -/
def Unstated (entry : String) (k : Kind) : Prop :=
  Difference entry k ∨ (entry = offRange ∧ k = .list)

def Unwritten.writesUnit (s : KSort) (d : SymbolDecl) : Bool :=
  hasHook d.attrs "LIST.unit" && d.args.isEmpty &&
    match d.result with
    | .var n => d.params.contains n
    | t => t == s

def WritesUnit (sig : Signature) (s : KSort) (key : String) (h : Head) : Prop :=
  ∃ d, Declared sig d ⟨h,[],s⟩ ∧ key ∈ Builtin.hookStrings d.attrs

def UnitWriter (sig : Signature) (s : KSort) (key : String) : Prop :=
  ∃ h, WritesUnit sig s key h

def MissingUnit (sig : Signature) (s : KSort) (entry : String) : Prop :=
  ∃ k, Unstated entry k ∧ domainName? sig s = some k.hook ∧
    ¬ UnitWriter sig s (k.tag ++ ".unit")

/-- The one value every declared LIST.make gives at length zero,
    whatever the item. -/
def MadeEmpty (sig : Signature) (M : Model) (s : KSort) (z : M.Val) : Prop :=
  ∀ h n, Named sig h [n,item] s "LIST.make" → domainName? sig n = some integers.hook →
    ∀ (ri : Representation integers M n) a, M.carrier item a →
      ∀ y, M.rel h [ri.encode 0,a] y ↔ z = y

/-- Even without a unit or concatenation symbol, the length of a list made
    with a nonnegative count is observable without writing its elements. -/
def MadeLength (sig : Signature) (M : Model) (s : KSort) : Prop :=
  ∀ h n, Named sig h [n,item] s "LIST.make" → domainName? sig n = some integers.hook →
    ∀ (ri : Representation integers M n) (k : Int), 0 ≤ k → ∀ a, M.carrier item a →
    ∃ l, M.carrier s l ∧ (∀ y, M.rel h [ri.encode k,a] y ↔ l = y) ∧
      ∀ g t, Named sig g [s] t "LIST.size" → domainName? sig t = some integers.hook →
        ∀ (ro : Representation integers M t) y, M.rel g [l] y ↔ ro.encode k = y

def PartialMake (sig : Signature) (c : Choice) (M : Model) : Prop :=
  c Collections.offRange.key = "no-value" →
  ∀ h t s, Named sig h [t,item] s "LIST.make" → domainName? sig t = some integers.hook →
    domainName? sig s = some Kind.list.hook → libraryElement sig .list s = true →
    ∀ n : Int, n < 0 → ∃ a, M.carrier t a ∧ M.token t (toString n) a ∧
      ∀ b, M.carrier item b → ∀ z, ¬ M.rel h [a,b] z

/-- t356 (1). All declared ways to produce an empty list agree. -/
def ListLaw (sig : Signature) (M : Model) : Prop :=
  ∀ s, domainName? sig s = some Kind.list.hook →
    libraryElement sig .list s = true →
    ∃ z, M.carrier s z ∧ MadeEmpty sig M s z ∧ MadeLength sig M s ∧
      ∀ h, WritesUnit sig s "LIST.unit" h → ∀ y, M.rel h [] y ↔ z = y

/-- Characterize the empty value in an incomplete library by the diagonal
    of its difference graph. All declared implementations and all arguments
    must agree. This quantification never needs a symbol for the unit. -/
def EmptyCollection (entry : String) (s : KSort) (value : String) (w : Frame) :
    Region w.M.Val := fun z =>
  value = "empty" ∧ w.M.carrier s z ∧
  ∃ k, Difference entry k ∧ domainName? w.sig s = some k.hook ∧
    (∃ h, Named w.sig h [s,s] s (k.tag ++ ".difference")) ∧
    ∀ h, Named w.sig h [s,s] s (k.tag ++ ".difference") →
      ∀ a, w.M.carrier s a → ∀ y, w.M.rel h [a,a] y ↔ z = y

/-- The empty list of a sort with no unit, by the graph of LIST.make. -/
def EmptyList (entry : String) (s : KSort) (value : String) (w : Frame) :
    Region w.M.Val := fun z =>
  value = "empty" ∧ entry = offRange ∧ w.M.carrier s z ∧
  domainName? w.sig s = some Kind.list.hook ∧
    (∃ h n, Named w.sig h [n,item] s "LIST.make" ∧ domainName? w.sig n = some integers.hook) ∧
    MadeEmpty w.sig w.M s z

def ffiFree := "kk:t778-ffi-hooks-ffitype"

def MissingRole (sig : Signature) (s : KSort) (entry : String) : Prop :=
  MissingUnit sig s entry ∨ (entry = ffiFree ∧ s = World.k ∧ World.writer sig = false ∧
    ∃ h t, Named sig h [t] World.k "FFI.free" ∧ h.sorts = [] ∧ World.functionHead sig h = true)

def EmptySequence (entry : String) (s : KSort) (value : String) (w : Frame) :
    Region w.M.Val := fun z =>
  value = "empty" ∧ entry = ffiFree ∧ s = World.k ∧ w.M.carrier s z ∧
    (∃ h t, Named w.sig h [t] s "FFI.free" ∧ h.sorts = [] ∧ World.functionHead w.sig h = true) ∧
    World.Frees w.sig w.choice w.M z

def Stated (entry : String) (s : KSort) (value : String) (w : Frame) : Region w.M.Val :=
  fun z => EmptyCollection entry s value w z ∨ EmptyList entry s value w z ∨
    EmptySequence entry s value w z

theorem Difference.unique {entry : String} {a b : Kind} (ha : Difference entry a)
    (hb : Difference entry b) : a = b := by
  have ne : "kk:t501-map-difference-removeall" ≠ "kk:t503-set-difference-intersection" := by decide
  rcases ha with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases hb with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · rfl
  · exact False.elim (ne (h.symm.trans g))
  · exact False.elim (ne (g.symm.trans h))
  · rfl

theorem EmptyCollection.unique {entry value : String} {s : KSort} {w : Frame} {a b : w.M.Val}
    (ha : EmptyCollection entry s value w a) (hb : EmptyCollection entry s value w b) : a = b := by
  obtain ⟨_, typed, k, ka, _, ⟨h,decl⟩, eqA⟩ := ha
  obtain ⟨_, _, l, lb, _, _, eqB⟩ := hb
  have same := ka.unique lb
  subst l
  exact (eqA h decl a typed b).mp ((eqB h decl a typed b).mpr rfl)

def Cites (x : Request) (id : String) : Prop :=
  (id = emptyId ∧ ∃ f, EmptyAxiom x.signature f) ∨ (∃ s, MissingRole x.signature s id) ∨
    (Bears x id ∨ (id = splitId ∧
      ((∃ q : Split, q.checks x = true) ∨ (∃ q : Loose, q.checks x = true) ∨
        (∃ q : Branch, q.checks x = true) ∨ (∃ q : Unfixed, q.checks x = true) ∨
        (∃ q : Held, q.checks x = true) ∨ (∃ q : WordRule, q.checks x = true))))

end KoreLean.Rulings
