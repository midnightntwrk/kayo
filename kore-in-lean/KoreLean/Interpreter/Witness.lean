import KoreLean.Syntax

namespace KoreLean.Exec.Witness

/-- A shared element with the variable forces its value. Prefer a closed
    witness so that substitution cannot capture a variable in the body. -/
def pair? (x : Var) (p q : Pat) : Option Pat :=
  if p == .var x && q.closed then some q
  else if q == .var x && p.closed then some p
  else none

def common? (x : Var) : Pat → Option Pat
  | .bin .conj _ p q => pair? x p q
  | _ => none

/-- Inspect only positions required for truth. A match under a negation
    or a disjunction would give no such guarantee. Do not cross a binder
    for the same variable. -/
def forced? (x : Var) : Pat → Option Pat
  | .cmp _ _ _ p q => pair? x p q
  | .test .ceil _ _ p => common? x p
  | .bin .conj _ p q =>
    match forced? x p with
    | none => forced? x q
    | some v => some v
  | .bind .ex _ y p => if y == x then none else forced? x p
  | _ => none

mutual
  /-- An element shared by the pattern and the value fixes each argument
      of an injective head. The value found at the variable is closed. -/
  def through? (inj : Head → Bool) (x : Var) : Pat → Pat → Option Pat
    | .var y, v => if y == x && v.closed then some v else none
    | .bin .conj _ a b, v =>
      match through? inj x a v with
      | none => through? inj x b v
      | some w => some w
    | .app f ps, .app g vs =>
      if f == g && inj f then throughArgs? inj x ps vs else none
    | _, _ => none

  def throughArgs? (inj : Head → Bool) (x : Var) : List Pat → List Pat → Option Pat
    | p :: ps, v :: vs =>
      match through? inj x p v with
      | none => throughArgs? inj x ps vs
      | some w => some w
    | _, _ => none
end

def meet? (inj : Head → Bool) (x : Var) (p q : Pat) : Option Pat :=
  match through? inj x p q with
  | none => through? inj x q p
  | some v => some v

/-- Only a membership or a defined conjunction supplies a common element.
    An equality also holds between two patterns that denote nothing. -/
def injected? (inj : Head → Bool) (x : Var) : Pat → Option Pat
  | .cmp .mem _ _ p q => meet? inj x p q
  | .test .ceil _ _ (.bin .conj _ p q) => meet? inj x p q
  | .bin .conj _ p q =>
    match injected? inj x p with
    | none => injected? inj x q
    | some v => some v
  | .bind .ex _ y p => if y == x then none else injected? inj x p
  | _ => none

def assign (x : Var) (value : Pat) (y : Var) : Option Pat :=
  if y == x then some value else none

end KoreLean.Exec.Witness
