import KoreLean.Builtins.Json.Syntax
import KoreLean.Builtins.Interface
import KoreLean.Interpreter.Rounds

/-! The arguments at which the rulings state JSON2String's value. Every
    test errs toward leaving a term unruled, so a symbol or subsort the
    reader does not recognize never widens what is answered. -/

namespace KoreLean.Builtin.Json

def edges (sig : Signature) : List (KSort × KSort) :=
  sig.axioms.flatMap fun f => f.conventions.filterMap fun
    | .app ⟨"subsort", [a, b]⟩ [] => some (a, b)
    | _ => none

def reach (es : List (KSort × KSort)) : Nat → List KSort → List KSort
  | 0, seen => seen
  | n + 1, seen =>
    reach es n (seen ++ (es.filter fun e => seen.contains e.1 && !seen.contains e.2).map (·.2))

/-- Strictly below in the closure of the written subsort pairs. -/
def below (es : List (KSort × KSort)) (a b : KSort) : Bool :=
  (reach es es.length ((es.filter (·.1 == a)).map (·.2))).contains b

def textDomain (sig : Signature) (a : KSort) : Bool := domainName? sig a == some strings.hook

def scalarDomain (sig : Signature) (a : KSort) : Bool :=
  [strings.hook, integers.hook, "FLOAT.Float", booleans.hook].any
    (domainName? sig a == some ·)

/-- A declaration every reading takes for a constructor production. -/
def constructs (sig : Signature) (name : String) (a : KSort) : Bool :=
  match sig.symbols[name]? with
  | some d => !d.hooked && d.result == a && a != .app "SortK" [] && !marks.any (hasAttr d.attrs)
  | none => false

/-- kk:t803 (1), (2). A sort of the text's own with a constructor of
    its own, not above the JSON sort. -/
def ownSort (sig : Signature) (es : List (KSort × KSort)) (a : KSort) : Bool :=
  !below es jsonSort a && sig.sentences.any fun
    | .symbol d => constructs sig d.name a
    | _ => false

/-- kk:t803 (6). A subsort into a JSON sort that no ruling reads. -/
def looseSubsort (sig : Signature) : Bool :=
  let es := edges sig
  es.any fun e =>
    !(e.1.ground && e.2.ground) || below es e.1 listSort ||
      (below es e.1 keySort && !textDomain sig e.1) ||
      (e.2 == jsonSort && !scalarDomain sig e.1 && !ownSort sig es e.1)

/-- Whether kk:t803's question arises in the text at all. -/
def inherits (sig : Signature) : Bool :=
  let es := edges sig
  es.any fun e => below es e.1 jsonSort && !scalarDomain sig e.1

def injects (sig : Signature) : Bool :=
  match sig.symbols["inj"]? with
  | some d =>
    bare d.attrs "sortInjection" &&
      match d.params, d.args, d.result with
      | [x, y], [.var u], .var v => x == u && y == v && x != y
      | _, _, _ => false
  | none => false

structure Scope where
  sig : Signature
  reading : Reading
  edges : List (KSort × KSort)

namespace Scope

def kind (t : Scope) (h : Head) : Option Production :=
  if h.sorts = [] then (t.sig.symbols[h.name]?).bind (production? t.reading) else none

def cast (t : Scope) (h : Head) (a b : KSort) : Bool :=
  h.name == "inj" && h.sorts == [a, b] && injects t.sig && below t.edges a b

/-- kk:t475 terms, then kk:t795's class, then kk:t834's, then the
    terms no ruling reads. A whole takes the last class of its parts. -/
inductive Class where
  | written
  | foreign
  | loose
  | unruled
  deriving DecidableEq

def Class.rank : Class → Nat
  | .written => 0
  | .foreign => 1
  | .loose => 2
  | .unruled => 3

def Class.join (a b : Class) : Class := if a.rank ≤ b.rank then b else a

def literal (t : Scope) (a : KSort) (text : String) : Class :=
  match domainName? t.sig a with
  | some name =>
    if name = strings.hook ∨ (name = integers.hook ∧ (intToken? text).isSome) ∨
        (name = booleans.hook ∧ (text = "true" ∨ text = "false")) then .written
    else .unruled
  | none => .unruled

def key (t : Scope) : Pat → Class
  | .app g [.dv d _] =>
    match g.sorts with
    | [a, b] =>
      if t.cast g a b && b == keySort && d == a && textDomain t.sig a then .written
      else .unruled
    | _ => .unruled
  | _ => .unruled

mutual

def value (t : Scope) : Nat → Pat → Class
  | fuel + 1, .app g ps =>
    match g.sorts, ps with
    | [], [] => if t.kind g = some .null then .written else .unruled
    | [], [m] =>
      match t.kind g with
      | some .object => items t fuel true m
      | some .array => items t fuel false m
      | _ => .unruled
    | [a, b], [.dv d text] =>
      if t.cast g a b && b == jsonSort && d == a then t.literal a text else .unruled
    | [a, b], [.app f _] =>
      if t.cast g a b && b == jsonSort && f.sorts == [] && unhooked t.sig a &&
          constructs t.sig f.name a && !below t.edges jsonSort a then .foreign
      else .unruled
    | _, _ => .unruled
  | _, _ => .unruled

def items (t : Scope) : Nat → Bool → Pat → Class
  | fuel + 1, object, .app g ps =>
    match t.kind g, ps with
    | some .nil, [] => .written
    | some .cons, [x, xs] =>
      Class.join (if object then member t fuel x else value t fuel x) (items t fuel object xs)
    | _, _ => .unruled
  | _, _, _ => .unruled

/-- kk:t834. An item that is no entry puts the object in its class. -/
def member (t : Scope) : Nat → Pat → Class
  | fuel + 1, .app g [k, v] =>
    if t.kind g = some .entry then Class.join (t.key k) (value t fuel v)
    else Class.join .loose (value t fuel (.app g [k, v]))
  | fuel + 1, x => Class.join .loose (value t fuel x)
  | 0, _ => .unruled

end

/-- kk:t795 (6). An entry standing alone is no kind of JSON value. -/
def top (t : Scope) (p : Pat) : Class :=
  match p with
  | .app g [k, v] =>
    if t.kind g = some .entry then
      Class.join .foreign (Class.join (t.key k) (t.value (2 * p.nodeCount) v))
    else t.value (2 * p.nodeCount) p
  | _ => t.value (2 * p.nodeCount) p

def ruled (t : Scope) (p : Pat) : Bool :=
  match t.top p with
  | .written => true
  | .foreign => t.reading.foreign
  | .loose => t.reading.foreign && t.reading.loose
  | .unruled => false

end Scope

/-- What JSON2String requires of the text before its argument is read.
    kk:t803's text is unextended only under its own-sort reading. -/
def unextended (sig : Signature) (f : Reading) (h : Head) : Bool :=
  library sig f h && !looseSubsort sig && (f.ownSorts || !inherits sig)

def stated (sig : Signature) (f : Reading) (p : Pat) : Bool :=
  Scope.ruled ⟨sig, f, edges sig⟩ p

end KoreLean.Builtin.Json
