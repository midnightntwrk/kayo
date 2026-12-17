import KoreLean.Signature

namespace KoreLean

namespace Point

def numeral : Point := ⟨"priority-not-a-numeral", "kk:t409-priority-not-numeral"⟩
def multiple : Point := ⟨"rule-with-two-priorities", "kk:t410-two-priority-attributes"⟩
def rewriteOwise : Point :=
  ⟨"rule-owise-beside-priority", "kk:t424-rewrite-owise-beside-another-priority"⟩
def equationOwise : Point :=
  ⟨"equation-owise-beside-priority", "kk:t425-eq-owise-beside-another-priority"⟩

end Point

namespace Priority

inductive Family where
  | rewrite | equation
  deriving DecidableEq, Inhabited

def Family.owise : Family → Point
  | .rewrite => Point.rewriteOwise
  | .equation => Point.equationOwise

abbrev Consult := Point → Option String

def total (c : Choice) : Consult := fun p => some (c p.key)

def digits (t : String) : Option Int :=
  if t.contains '_' then none else t.toNat?.map Int.ofNat

def signed (t : String) : Option Int :=
  if t.contains '_' then none
  else if let some tail := t.dropPrefix? '+' then tail.toNat?.map Int.ofNat
  else t.toInt?

def mark (parse : String → Option Int) : Pat → Option Int
  | .app ⟨"priority", []⟩ [.lit t] => parse t
  | _ => none

def marks (a : Attrs) : List Pat :=
  a.filter fun
    | .app h _ => h.name == "priority"
    | _ => false

def ask (q : Consult) (p : Point) (cont : String → Option Int) : Option Int :=
  (q p).bind cont

/-- Distinguish one distinct number beside owise from several distinct
    numbers. In the latter case 200 joins the t410 candidates. Negative
    numbers in a conflict are outside the nonnegative t410 ruling. -/
def choose (q : Consult) (family : Family) (owise : Bool) : List Int → Option Int
  | [] => some (if owise then 200 else 50)
  | [n] =>
    if owise && n != 200 then
      ask q family.owise fun
        | "least-candidate" => some (min n 200)
        | "priority-attribute" => some n
        | "priority-owise" => some 200
        | _ => none
    else some n
  | a :: b :: rest =>
    let ns := a :: b :: rest
    if ns.any (· < 0) then none
    else
      let candidates := if owise then 200 :: ns else ns
      ask q Point.multiple fun
        | "priority-smaller" => candidates.min?
        | "priority-larger" => candidates.max?
        | _ => none

def resolve (q : Consult) (family : Family) (a : Attrs) : Option Int :=
  let ps := marks a
  let ow := hasAttr a "owise"
  match ps.mapM (mark digits) with
  | some ns => choose q family ow ns.eraseDups
  | none =>
    ask q Point.numeral fun v =>
      if v = "unread-is-50" then
        let ns := if ow then ps.filterMap (mark digits)
          else ps.map (fun p => (mark digits p).getD 50)
        choose q family ow ns.eraseDups
      else if v = "nonnegative-numeral-else-unstated" then
        match ps.mapM (mark signed) with
        | some ns => if ns.any (· < 0) then none else choose q family ow ns.eraseDups
        | none => none
      else if v = "as-integer" then
        match ps.mapM (mark signed) with
        | some ns => choose q family ow ns.eraseDups
        | none => none
      else none

/-- Explicit opt-in for the instance policies. The t409 policy leaves a
    negative or unparseable number unspecified. t424 and t425 choose the
    lesser of the attribute and 200 for this particular use. -/
def decided (family : Family) (a : Attrs) : Option Int :=
  let ow := hasAttr a "owise"
  match (marks a).mapM (mark signed) with
  | none => none
  | some ns =>
    if ns.any (· < 0) then none
    else
      let useAttribute := ns.all (· ≤ 200)
      let q : Consult := fun p =>
        if p == Point.multiple then some "priority-smaller"
        else if p == family.owise then some (if useAttribute then "priority-attribute" else "priority-owise")
        else none
      choose q family ow ns.eraseDups

end Priority

/-- The fast path and its independent judgment need a priority that is
    the same under every interpretation, even for an empty assignment. -/
def priority? (attrs : Attrs) : Option Int :=
  Priority.resolve (fun _ => none) .rewrite attrs

end KoreLean
