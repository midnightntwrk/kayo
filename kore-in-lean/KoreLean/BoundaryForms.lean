import KoreLean.BoundaryRelations

namespace KoreLean.Boundary

def connective : Pat → String
  | .lit _ => "string"
  | .var _ => "variable"
  | .app .. => "application"
  | .top _ => "top"
  | .bot _ => "bottom"
  | .un .neg .. => "not"
  | .un .next .. => "next"
  | .bin .conj .. => "and"
  | .bin .disj .. => "or"
  | .bin .imp .. => "implies"
  | .bin .iff .. => "iff"
  | .bin .rewrites .. => "rewrites"
  | .bind .ex .. => "exists"
  | .bind .all .. => "forall"
  | .bind .mu .. => "mu"
  | .bind .nu .. => "nu"
  | .test .ceil .. => "ceil"
  | .test .floor .. => "floor"
  | .cmp .eq .. => "equals"
  | .cmp .mem .. => "in"
  | .dv .. => "dv"

def unreadForm (p : Pat) : String :=
  match (equations p).head? with
  | some (lhs, _) => connective p ++ ">equals(" ++ connective lhs ++ ")"
  | none => connective p

private structure Form where
  predicate : Bool := false
  single : Bool := false
  test : Option (Bool × Pat) := none
  alternatives : List (Bool × Pat) := []

private def boolTest (value tested : Pat) (one : Bool) : Option (Bool × Pat) := do
  let .dv (.app "SortBool" []) text := value | none
  guard (one && (text == "true" || text == "false"))
  return (text == "true", tested)

private def combine (p : Pat) (cs : List Form) : Form :=
  match p, cs with
  | .var x, _ => {single := !x.isSet}
  | .lit _, _ | .dv .., _ => {single := true}
  | .app .., _ => {single := cs.all Form.single}
  | .bot _, _ => {predicate := true, single := true}
  | .top _, _ | .test .., _ | .cmp .mem .., _ => {predicate := true}
  | .cmp .eq _ _ p q, [a,b] =>
    {predicate := true, test := boolTest p q b.single <|> boolTest q p a.single}
  | .un .neg .., [a] | .bind .ex .., [a] | .bind .all .., [a] => {predicate := a.predicate}
  | .bin .imp .., [a,b] | .bin .iff .., [a,b] => {predicate := a.predicate && b.predicate}
  | .bin .conj .., [a,b] =>
    let (cond, term) := if a.predicate then (a, b) else (b, a)
    { predicate := a.predicate && b.predicate
      single := (!a.predicate && a.single) || (!b.predicate && b.single)
      alternatives := if term.single then cond.test.toList else [] }
  | .bin .disj .., [a,b] =>
    let one := match a.alternatives, b.alternatives with
      | [(x,p)], [(y,q)] => x != y && p == q
      | _, _ => false
    {predicate := a.predicate && b.predicate, single := one}
  | _, _ => {}

def oneValued (p : Pat) := (p.fold combine).single

private def term (allowed : String → Bool) : Pat → Bool :=
  Pat.fold fun p cs =>
    match p, cs with
    | .var x, _ => !x.isSet
    | .dv .., _ => true
    | .app h _, _ => h.sorts.isEmpty && allowed h.name && cs.all id
    | .bin .conj _ (.top _) _, [_, b] => b
    | .bin .conj _ _ (.top _), [a, _] => a
    | _, _ => false

private def premise (allowed : String → Bool) : Pat → Bool
  | .top _ => true
  | .bin .conj _ p q => premise allowed p && premise allowed q
  | .cmp .mem _ _ (.var x) q => !x.isSet && term allowed q
  | _ => false

private def conclusion (allowed : String → Bool) : Pat → Bool
  | .top _ => true
  | .bin .conj _ p q => conclusion allowed p && conclusion allowed q
  | .cmp .eq _ _ p q => term allowed p && term allowed q
  | _ => false

def congruenceRuled (allowed : String → Bool) : Pat → Bool
  | .bin .imp _ p q => premise allowed p && conclusion allowed q
  | p => conclusion allowed p

end KoreLean.Boundary
