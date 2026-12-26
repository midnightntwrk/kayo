import KoreLean.Builtins.ScalarProof.Tokens
import KoreLean.Validity

/-! MINT.MInt is unary. The library profiles are checked at a single
    instance of the signature (t405, t454). A sort whose name writes no
    width takes the one suffix of the literals written at it (t800 (3a)).
    The census is keyed by the width argument, shared by every sort
    hooked MINT.MInt (kore-mint.k mintLitAdd). It reads the text and
    the start as written, and each alias right side at the sort
    arguments reached from active axioms and the start. A compound
    width argument has no name or nat reading. No conflicting or unbounded
    census yields a width. The rule image may retain a disputed partial
    lookup without computing its index or asserting definedness.
    The generic resolver needs t829's marks-width reading. -/

namespace KoreLean.Builtin.MInt

open CheckedCall

def widthPoint : Point := ⟨"mint-kore-width", "kk:t800-mint-kore-width"⟩
def conflict : Point :=
  ⟨"mint-literal-suffix-against-marks", "kk:t829-mint-literal-suffix-against-marks"⟩
def outOfRange : Point := ⟨"mint-literal-out-of-range", "kk:t427-mint-literal-width"⟩
def division : Point := ⟨"mint-division-by-zero", "kk:t441-mint-division-by-zero"⟩

def positive? (text : String) : Option Nat := do
  let n ← text.toNat?
  guard (n > 0 ∧ text = toString n)
  return n

def name? (n : String) : Option Nat := do
  let digits ← n.dropPrefix? "Sort"
  positive? digits.copy

def nat? (d : SortDecl) : Option Nat :=
  match d.attrs.filterMap (fun p => match p with
    | .app ⟨"nat", []⟩ [.lit t] => some t
    | _ => none) with
  | [t] => positive? t
  | _ => none

/-- t427 (2), t810. Width suffixes admit leading zeros and both cases
    of the marker. The integer part uses the same grammar as INT.Int. -/
def parts? (t : String) : Option (Int × Nat) := do
  let [a,b] := (t.toList.splitOnP (fun c => c == 'p' || c == 'P')).map String.ofList | none
  guard (!b.contains '_')
  return (← intToken? a, ← b.toNat?)

/-- t800 (8). A name spelled Sort and then digits writes a width or is
    the unruled spelling. Only other names leave the width to the literals. -/
def silent (n : String) : Bool :=
  match n.dropPrefix? "Sort" with
  | none => true
  | some digits => digits.copy.isEmpty || !digits.copy.all Char.isDigit

def natMarks (d : SortDecl) : List Pat :=
  d.attrs.filter fun p => match p with
    | .app ⟨"nat", _⟩ _ => true
    | _ => false

abbrev written := Signature.writtenBodies

def active (sig : Signature) : List Pat :=
  sig.axioms.filterMap fun f => if simplificationAttr f.attrs then none else some f.body

def wordFamily (sig : Signature) (m : String) : Bool :=
  sig.sorts[m]?.any fun d => hookName? d.attrs == some "MINT.MInt"

/-- A string that is no literal adds no entry (t815, t427 (2)). The
    entry of a literal is written under its width argument. -/
def suffixes (sig : Signature) (x : KSort) : Pat → List Nat := Pat.fold fun p xs =>
  match p with
  | .dv (.app m [y]) text =>
    if y = x ∧ wordFamily sig m = true then ((parts? text).map Prod.snd).toList else []
  | .dv .. => []
  | _ => xs.flatten

def rows (sig : Signature) : List (SymbolDecl × Pat × Pat) :=
  sig.sentences.filterMap fun
    | .aliasDecl d lhs rhs => some (d,lhs,rhs)
    | _ => none

/-- A right side writing a literal at a sort that only an application fixes. -/
def parametric (p : Pat) : Bool :=
  !p.every fun
    | .dv t text => t.ground || (parts? text).isNone
    | _ => true

/-- An unused formal removes its argument from the expansion. -/
def drops : Sentence → Bool
  | .aliasDecl _ (.app _ xs) rhs => xs.any fun
    | .var v => !rhs.freeVars.contains v
    | _ => true
  | .aliasDecl .. => true
  | _ => false

def heads (names : List String) : Pat → List Head := Pat.fold fun p xs =>
  match p with
  | .app h _ => if names.contains h.name then h :: xs.flatten else xs.flatten
  | _ => xs.flatten

def gather {α β : Type} (f : α → Option (List β)) : List α → Option (List β)
  | [] => some []
  | a :: rest => do
    let here ← f a
    let later ← gather f rest
    return here ++ later

/-- The right sides one application reaches, each at the sort arguments
    of its own application. None reports exhausted fuel. -/
def reached (table : List (SymbolDecl × Pat × Pat)) (names : List String) : Nat → Head → Option (List Pat)
  | 0, h => if names.contains h.name then none else some []
  | n+1, h =>
    if !names.contains h.name then some [] else
    match table.find? (fun row => row.1.name == h.name) with
    | none => some []
    | some (d,lhs,rhs) =>
      if drops (.aliasDecl d lhs rhs) then none
      else if d.params.length = h.sorts.length then
        let body := rhs.instantiate (KSort.inst d.params h.sorts)
        (gather (reached table names n) (heads names body).eraseDups).map (body :: ·)
      else some []

theorem reached_irrelevant {table : List (SymbolDecl × Pat × Pat)} {names : List String}
    {h : Head} (irrelevant : h.name ∉ names) (fuel : Nat) :
    reached table names fuel h = some [] := by
  cases fuel <;> simp [reached,irrelevant]

/-- Patterns the expansion of the roots adds to the written ones. Only a
    parametric right side adds a literal the written census lacks. Where
    such a right side meets an alias dropping an argument, the reached
    set may exceed the expansion, and no instance set is given. -/
def instances (sig : Signature) (roots : List Pat) : Option (List Pat) :=
  let table := rows sig
  if !table.any (fun row => parametric row.2.2) then some []
  else
    let names := P1.aliasClosure sig.sentences (fun _ => parametric) table.length
    gather (reached table names (table.length + 1)) (roots.flatMap (heads names)).eraseDups

/-- An instance set that is not given writes the suffix zero, which is
    no width and agrees with no other suffix. -/
def read (sig : Signature) (writtenPatterns roots : List Pat) (s : KSort) : List Nat :=
  match s with
  | .app _ [x] =>
    match instances sig roots with
    | some extra => (writtenPatterns ++ extra).flatMap (suffixes sig x)
    | none => [0]
  | _ => []

/-- The saved head is the original start. Only the elaborated active
    roots can instantiate a sort variable in a written literal. -/
def textCensus (sig : Signature) (s : KSort) :=
  let roots := active sig
  match sig.writtenCensus with
  | [] => read sig (written sig) roots s
  | _ :: ps => read sig (ps ++ roots) roots s

def startCensus (sig : Signature) (start : Pat) (s : KSort) :=
  read sig (start :: sig.writtenCensus.head?.toList) [start] s

def census (sig : Signature) (s : KSort) : List Nat :=
  let marks := sig.writtenStart.toList.flatMap (fun p => startCensus sig p s) ++ textCensus sig s
  if sig.writtenCensus.isEmpty then marks else marks.eraseDups.mergeSort (· ≥ ·)

def sources (sig : Signature) : List Pat :=
  let starts := sig.writtenStart.toList
  let roots := starts ++ active sig
  let patterns := if sig.writtenCensus.isEmpty then starts ++ written sig else sig.writtenCensus ++ roots
  patterns ++ (instances sig roots).getD []

def compound (sig : Signature) :=
  (sources sig).any fun p => !p.every fun
    | .dv (.app _ [.app _ (_::_)]) t => (parts? t).isNone
    | _ => true

/-- Literals of two suffixes at one sort leave its width unruled (t454 (4)). -/
def Literals (sig : Signature) (s : KSort) (w : Nat) : Prop :=
  w ∈ census sig s ∧ ∀ v ∈ census sig s, v = w

def one? : List Nat → Option Nat
  | [] => none
  | w :: rest => if rest.all (fun v => v = w) then some w else none

def literals? (sig : Signature) (s : KSort) : Option Nat := one? (census sig s)

theorem one_iff {ns : List Nat} {w : Nat} :
    one? ns = some w ↔ w ∈ ns ∧ ∀ v ∈ ns, v = w := by
  cases ns with
  | nil => simp [one?]
  | cons a as =>
    constructor
    · intro ok
      simp [one?] at ok
      obtain ⟨tail,rfl⟩ := ok
      exact ⟨.head _,List.forall_mem_cons.mpr ⟨rfl,tail⟩⟩
    · rintro ⟨_,all⟩
      obtain ⟨rfl,tail⟩ := List.forall_mem_cons.mp all
      simpa [one?] using tail

theorem literals_sound {sig : Signature} {s : KSort} {w : Nat}
    (ok : literals? sig s = some w) : Literals sig s w :=
  one_iff.mp ok

def Mark (c : Choice) (byName byNat : Option Nat) (w : Nat) : Prop :=
  (byName = some w ∧ byNat = some w) ∨
  (c widthPoint.key = "by-name" ∧ byName = some w) ∨
  (c widthPoint.key = "by-nat" ∧ byNat = some w)

def resolve (rs : Readings) (byName byNat : Option Nat) : Option Nat :=
  if byName = byNat then byName
  else if (widthPoint.key,"by-name") ∈ rs then byName
  else if (widthPoint.key,"by-nat") ∈ rs then byNat
  else none

theorem resolve_sound {rs : Readings} {choice : Choice} {a b : Option Nat} {w : Nat}
    (ext : ExtendsReadings choice rs) (ok : resolve rs a b = some w) : Mark choice a b w := by
  unfold resolve at ok
  split at ok
  next eq => exact Or.inl ⟨ok, eq ▸ ok⟩
  next =>
    split at ok
    next sel => exact Or.inr (Or.inl ⟨ext _ _ sel, ok⟩)
    next =>
      split at ok
      next sel => exact Or.inr (Or.inr ⟨ext _ _ sel, ok⟩)
      next => contradiction

/-- The sort's own marks are read first. Under by-name the key nat plays
    no part, and without that key the marks write no width under any reading.
    A width argument with sort arguments has neither mark (kore-mint.k
    resultWidth), whatever its head is called. -/
def Marked (sig : Signature) (c : Choice) (s : KSort) (n : String) (ts : List KSort)
    (x : SortDecl) (w : Nat) : Prop :=
  (ts = [] ∧ Mark c (name? n) (nat? x) w) ∨
  ((ts ≠ [] ∨ (silent n = true ∧ (c widthPoint.key = "by-name" ∨ natMarks x = []))) ∧
    Literals sig s w)

theorem Marked.nullary {sig : Signature} {c : Choice} {s : KSort} {n : String} {x : SortDecl}
    {w : Nat} (h : Marked sig c s n [] x w) :
    Mark c (name? n) (nat? x) w ∨
    (silent n = true ∧ (c widthPoint.key = "by-name" ∨ natMarks x = []) ∧ Literals sig s w) :=
  h.elim (fun m => .inl m.2) (fun m => .inr ⟨(m.1.resolve_left (fun ne => ne rfl)).1,
    (m.1.resolve_left (fun ne => ne rfl)).2,m.2⟩)

def markedWith (literals : Option Nat) (rs : Readings) (n : String) (ts : List KSort)
    (x : SortDecl) : Option Nat :=
  if ts = [] then
    match resolve rs (name? n) (nat? x) with
    | some w => some w
    | none =>
      if silent n = true ∧ ((widthPoint.key,"by-name") ∈ rs ∨ natMarks x = []) then literals
      else none
  else literals

def marked (sig : Signature) (rs : Readings) (s : KSort) (n : String) (ts : List KSort)
    (x : SortDecl) : Option Nat :=
  markedWith (literals? sig s) rs n ts x

theorem marked_sound {sig : Signature} {rs : Readings} {choice : Choice} {s : KSort} {n : String}
    {ts : List KSort} {x : SortDecl} {w : Nat} (ext : ExtendsReadings choice rs)
    (ok : marked sig rs s n ts x = some w) : Marked sig choice s n ts x w := by
  unfold marked markedWith at ok
  split at ok
  next empty =>
    split at ok
    next v found =>
      rw [← Option.some.inj ok]
      exact Or.inl ⟨empty,resolve_sound ext found⟩
    next =>
      split at ok
      next guards =>
        exact Or.inr ⟨.inr ⟨guards.1, guards.2.imp_left (fun sel => ext _ _ sel)⟩, literals_sound ok⟩
      next => contradiction
  next full => exact Or.inr ⟨.inl full, literals_sound ok⟩

def Width (sig : Signature) (choice : Choice) (s : KSort) (w : Nat) : Prop :=
  0 < w ∧ choice conflict.key = "marks-width" ∧
  ∃ m n d ts, s = .app m [.app n ts] ∧ sig.sorts[m]? = some d ∧
    d.params.length = 1 ∧ hookName? d.attrs = some "MINT.MInt" ∧
    s.ground = true ∧ ∃ x, sig.sorts[n]? = some x ∧ x.params.length = ts.length ∧
      (ts = [] ∨ compound sig = true) ∧ Marked sig choice s n ts x w

/-- Allocation bound for operations that materialize a word. -/
def maxWidth : Nat := 65536

def widthWith? (literals : KSort → Option Nat) (sig : Signature) (rs : Readings) (s : KSort) :
    Option Nat :=
  match s with
  | s@(.app m [.app n ts]) => do
    guard ((conflict.key,"marks-width") ∈ rs)
    let d ← sig.sorts[m]?
    guard (d.params.length = 1 ∧ hookName? d.attrs = some "MINT.MInt")
    let x ← sig.sorts[n]?
    guard (s.ground = true ∧ x.params.length = ts.length ∧ (ts = [] ∨ compound sig = true))
    let w ← markedWith (literals s) rs n ts x
    guard (0 < w)
    return w
  | _ => none

def semanticWidth? (sig : Signature) (rs : Readings) (s : KSort) : Option Nat :=
  widthWith? (literals? sig) sig rs s

theorem semanticWidth_sound {sig : Signature} {choice : Choice} {rs : Readings} {s : KSort} {w : Nat}
    (ext : ExtendsReadings choice rs) (ok : semanticWidth? sig rs s = some w) : Width sig choice s w := by
  unfold semanticWidth? widthWith? at ok
  split at ok
  next m n ts =>
    obtain ⟨mode, rest⟩ := guard_some ok
    obtain ⟨d, hd, rest⟩ := bind_some rest
    obtain ⟨⟨params, hook⟩, rest⟩ := guard_some rest
    obtain ⟨x, hx, rest⟩ := bind_some rest
    obtain ⟨⟨ground,arity,shape⟩, rest⟩ := guard_some rest
    obtain ⟨k, found, rest⟩ := bind_some rest
    obtain ⟨pos, value⟩ := guard_some rest
    have eq : k = w := Option.some.inj value
    subst k
    exact ⟨pos, ext _ _ mode, m, n, d, ts, rfl, hd, params, hook, ground, x, hx, arity, shape, marked_sound ext found⟩
  next => contradiction

def executableWidth? (sig : Signature) (rs : Readings) (s : KSort) : Option Nat :=
  (semanticWidth? sig rs s).filter (· ≤ maxWidth)

abbrev width? := executableWidth?

theorem width_sound {sig : Signature} {choice : Choice} {rs : Readings} {s : KSort} {w : Nat}
    (ext : ExtendsReadings choice rs) (ok : executableWidth? sig rs s = some w) : Width sig choice s w :=
  semanticWidth_sound ext (Option.filter_eq_some_iff.mp ok).1

theorem width_bounded {sig : Signature} {rs : Readings} {s : KSort} {w : Nat}
    (ok : executableWidth? sig rs s = some w) : w ≤ maxWidth :=
  of_decide_eq_true (Option.filter_eq_some_iff.mp ok).2

/-- The width the request writes at a sort. The suffixes of the written
    start join those of the text, before any alias in the start is expanded. -/
def requestWidth? (start : Pat) (sig : Signature) (rs : Readings) (s : KSort) : Option Nat :=
  (widthWith? (fun t => one? (startCensus sig start t ++ textCensus sig t)) sig rs s).filter (· ≤ maxWidth)

def literalKeys (sig : Signature) : Pat → List KSort := Pat.fold fun p xs =>
  match p with
  | .dv (.app m [x]) text => if wordFamily sig m && (parts? text).isSome then [x] else []
  | .dv .. => []
  | _ => xs.flatten

def families (sig : Signature) : List String :=
  sig.sentences.filterMap fun
    | .sortDecl d => if hookName? d.attrs == some "MINT.MInt" then some d.name else none
    | _ => none

/-- The sorts whose reading the start changes. A sort marked by its name
    or by nat is read from the marks under both censuses (t829), and a
    sort with no start literal has the text's census. A start literal
    marks its width argument at every word sort. -/
def unsettled (x : Request) : List KSort :=
  let sig := x.signature
  let starts := x.start :: sig.writtenCensus.head?.toList ++ (instances sig [x.start]).getD []
  match (starts.flatMap (literalKeys sig)).eraseDups with
  | [] => []
  | keys =>
    ((families sig).flatMap fun m => keys.map fun k => KSort.app m [k]).filter fun s =>
      let previous := (widthWith? (fun t => one? (textCensus sig t)) sig x.readings s).filter (· ≤ maxWidth)
      previous.isSome && previous != requestWidth? x.start sig x.readings s

/-- Use a text width only where the written start preserves it. -/
def agreedWidth? (unsettledSorts : List KSort) (sig : Signature) (rs : Readings) (s : KSort) :
    Option Nat :=
  if unsettledSorts.contains s then none else width? sig rs s

theorem agreedWidth_sound {sorts : List KSort} {sig : Signature} {choice : Choice}
    {rs : Readings} {s : KSort} {w : Nat} (ext : ExtendsReadings choice rs)
    (ok : agreedWidth? sorts sig rs s = some w) : Width sig choice s w := by
  unfold agreedWidth? at ok
  split at ok
  · contradiction
  · exact width_sound ext ok

def within (s t : KSort) : Bool :=
  (t.fold (fun n => (KSort.var n, KSort.var n == s))
    (fun n xs =>
      let u := KSort.app n (xs.map Prod.fst)
      (u, u == s || xs.any Prod.snd))).2

/-- A call reads a sort in its profile, its sort arguments or its operands. -/
def mentions (sorts : List KSort) (c : Call) : Bool :=
  sorts.any fun s =>
    (c.op.result :: c.op.args ++ c.op.head.sorts).any (within s) ||
      c.args.any fun p => !p.every fun q => !q.localSorts.any (within s)

end KoreLean.Builtin.MInt
