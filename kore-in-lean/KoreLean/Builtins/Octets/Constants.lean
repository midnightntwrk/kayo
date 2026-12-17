import KoreLean.Builtins.Octets.Words
import KoreLean.Builtins.RangeMap.Ranges
import KoreLean.Theory

namespace KoreLean.Builtin.Octets

/-- Both arguments are ordinary nullary constructors at the sort the hooked
    symbol declares. No sort name is read (t405). They are not represented
    by strings or by positional Boolean flags. -/
def Order.label : Order → String
  | .little => "littleEndianBytes"
  | .big => "bigEndianBytes"

def Sign.label : Sign → String
  | .signed => "signedBytes"
  | .unsigned => "unsignedBytes"

open RangeMap (recognition keywordMarks)

def Marked (c : Choice) (d : SymbolDecl) (label : String) : Prop :=
  let idMark := d.name = "Lbl" ++ label
  let kwMark := keywordMarks d = [label]
  (idMark ∧ kwMark) ∨ (c recognition.key = "by-id" ∧ idMark) ∨
    (c recognition.key = "by-kywd" ∧ kwMark)

def Constant (sig : Signature) (c : Choice) (s : KSort) (h : Head) (label : String) : Prop :=
  ∃ d, Declared sig d ⟨h,[],s⟩ ∧ bare d.attrs "constructor" = true ∧ Marked c d label

/-- t790. Where both marks denote the same production no reading is
    required. A foreign constructor is left open, including at t495. -/
def marked (rs : Readings) (d : SymbolDecl) (label : String) : Bool :=
  let idMark := d.name == "Lbl" ++ label
  let kwMark := keywordMarks d == [label]
  (idMark && kwMark) ||
    ((rs.contains (recognition.key,"by-id") && idMark) ||
     (rs.contains (recognition.key,"by-kywd") && kwMark))

def isConstant (sig : Signature) (rs : Readings) (s : KSort) (h : Head) (label : String) : Bool :=
  sig.declarations.any fun d => decide (h.name = d.name ∧ d.params = [] ∧ h.sorts = [] ∧
    (⟨h,[],s⟩ : Operation) = d.operation [] ∧ bare d.attrs "constructor" = true ∧
    marked rs d label = true)

variable {sig : Signature} {rs : Readings} {c : Choice} {s : KSort}
  {h : Head} {label : String}

theorem marked_sound {d : SymbolDecl} (ext : ExtendsReadings c rs)
    (ok : marked rs d label = true) : Marked c d label := by
  simp only [marked,Bool.or_eq_true_iff,Bool.and_eq_true_iff,List.contains_iff_mem,
    beq_iff_eq] at ok
  rcases ok with both | ⟨sel,id⟩ | ⟨sel,kw⟩
  · exact Or.inl both
  · exact Or.inr (Or.inl ⟨ext _ _ sel,id⟩)
  · exact Or.inr (Or.inr ⟨ext _ _ sel,kw⟩)

theorem constant_sound (ext : ExtendsReadings c rs)
    (ok : isConstant sig rs s h label = true) : Constant sig c s h label := by
  unfold isConstant at ok
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp ok
  obtain ⟨_,params,mono,op,ctor,yes⟩ := of_decide_eq_true test
  refine ⟨d,⟨mem,?_,?_,?_⟩,ctor,marked_sound ext yes⟩
  · change h.sorts.length = d.params.length
    simp only [mono, params, List.length_nil]
  · change h.sorts.all (sig.sortOK []) = true
    rw [mono] <;> rfl
  · change (⟨h,[],s⟩ : Operation) = d.operation h.sorts
    rw [mono]
    exact op

def order? (sig : Signature) (rs : Readings) (s : KSort) (h : Head) : Option Order :=
  [Order.little,.big].find? fun o => isConstant sig rs s h o.label

def sign? (sig : Signature) (rs : Readings) (s : KSort) (h : Head) : Option Sign :=
  [Sign.signed,.unsigned].find? fun v => isConstant sig rs s h v.label

theorem order_sound {o : Order} (ext : ExtendsReadings c rs)
    (ok : order? sig rs s h = some o) : Constant sig c s h o.label :=
  by
    unfold order? at ok
    have found := List.find?_some ok
    exact constant_sound ext found

theorem sign_sound {v : Sign} (ext : ExtendsReadings c rs)
    (ok : sign? sig rs s h = some v) : Constant sig c s h v.label :=
  by
    unfold sign? at ok
    have found := List.find?_some ok
    exact constant_sound ext found

def addedValue : Point :=
  ⟨"bytes-conversion-added-enum-constructor","kk:t495-bytes-foreign-enum-value"⟩

def writtenSingleton (sig : Signature) (h : Head) (s : KSort) : Bool :=
  sig.axioms.any fun f => factAxiom sig f && match f.body with
    | .bind .ex _ x (.cmp .eq a _ (.var y) (.app g [])) =>
      !x.isSet && x == y && x.ty == s && a == s && g == h
    | _ => false

def Enumerated (sig : Signature) (c : Choice) (s : KSort) (h : Head) : Prop :=
  ∃ d, Declared sig d ⟨h,[],s⟩ ∧
    ((constructorTerm d = true ∧ c Point.cardinality.key = "one-value") ∨
     (bare d.attrs "functional" = true ∧ c Point.functional.key = "functional-axiom") ∨
     writtenSingleton sig h s = true)

def isEnumerated (sig : Signature) (rs : Readings) (s : KSort) (h : Head) : Bool :=
  sig.declarations.any fun d => decide (h.name = d.name ∧ d.params = [] ∧ h.sorts = [] ∧
    (⟨h,[],s⟩ : Operation) = d.operation [] ∧
    ((constructorTerm d = true ∧ (Point.cardinality.key,"one-value") ∈ rs) ∨
     (bare d.attrs "functional" = true ∧ (Point.functional.key,"functional-axiom") ∈ rs) ∨
     writtenSingleton sig h s = true))

theorem enumerated_sound (ext : ExtendsReadings c rs)
    (ok : isEnumerated sig rs s h = true) : Enumerated sig c s h := by
  unfold isEnumerated at ok
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp ok
  obtain ⟨_,params,mono,op,one⟩ := of_decide_eq_true test
  refine ⟨d,⟨mem,?_,?_,?_⟩,?_⟩
  · change h.sorts.length = d.params.length
    simp only [mono, params, List.length_nil]
  · change h.sorts.all (sig.sortOK []) = true
    rw [mono] <;> rfl
  · change (⟨h,[],s⟩ : Operation) = d.operation h.sorts
    rw [mono]
    exact op
  · rcases one with ⟨ctor,sel⟩ | ⟨fn,sel⟩ | fact
    · exact .inl ⟨ctor,ext _ _ sel⟩
    · exact .inr (.inl ⟨fn,ext _ _ sel⟩)
    · exact .inr (.inr fact)

/-- t495 described. A marked constant is its own value, and any other
    constructor of the sort is treated as one of the listed values. -/
def Treated {α : Type} (sig : Signature) (c : Choice) (s : KSort) (h : Head)
    (label : α → String) (all os : List α) : Prop :=
  Enumerated sig c s h ∧ ((∃ o, Constant sig c s h (label o) ∧ os = [o]) ∨
    (c addedValue.key = "described" ∧ os = all))

def treat? {α : Type} (sig : Signature) (rs : Readings) (s : KSort) (h : Head)
    (found : Option α) (all : List α) : Option (List α) :=
  if isEnumerated sig rs s h then
    match found with
    | some o => some [o]
    | none => if (addedValue.key,"described") ∈ rs then some all else none
  else none

theorem treat_sound {α : Type} {label : α → String} {found : Option α} {all os : List α}
    (ext : ExtendsReadings c rs)
    (marked : ∀ o, found = some o → Constant sig c s h (label o))
    (ok : treat? sig rs s h found all = some os) : Treated sig c s h label all os := by
  unfold treat? at ok
  split at ok <;> try contradiction
  refine ⟨enumerated_sound ext (by assumption),?_⟩
  cases found with
  | some o => exact .inl ⟨o, marked o rfl, (Option.some.inj ok).symm⟩
  | none =>
    simp only at ok
    split at ok
    next yes =>
      exact .inr ⟨ext _ _ yes, (Option.some.inj ok).symm⟩
    next => contradiction

def orders? (sig : Signature) (rs : Readings) (s : KSort) (h : Head) : Option (List Order) :=
  treat? sig rs s h (order? sig rs s h) [.little,.big]

def signs? (sig : Signature) (rs : Readings) (s : KSort) (h : Head) : Option (List Sign) :=
  treat? sig rs s h (sign? sig rs s h) [.signed,.unsigned]

theorem orders_sound {os : List Order} (ext : ExtendsReadings c rs)
    (ok : orders? sig rs s h = some os) : Treated sig c s h Order.label [.little,.big] os :=
  treat_sound ext (fun _ found => order_sound ext found) ok

theorem signs_sound {vs : List Sign} (ext : ExtendsReadings c rs)
    (ok : signs? sig rs s h = some vs) : Treated sig c s h Sign.label [.signed,.unsigned] vs :=
  treat_sound ext (fun _ found => sign_sound ext found) ok

end KoreLean.Builtin.Octets
