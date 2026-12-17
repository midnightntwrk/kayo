import KoreLean.Validity

/-! t414(5) requires definite faults to take precedence over silent
    cases. At a nonbinary associative head t691(3a) gives no expansion.
    We can still check its written arguments, siblings, and enclosing
    applications. This pass produces diagnostics only. An unknown result
    never enters the syntax of a checked request or a model. -/

namespace KoreLean.Parser.Surface

inductive PartialSort where
  | invalid
  | unknown
  | known (ty : KSort)

namespace PartialSort

def possible : PartialSort → Bool
  | .invalid => false
  | _ => true

def fits (s : KSort) : PartialSort → Bool
  | .invalid => false
  | .unknown => true
  | .known t => t == s

def require (ok : Bool) (s : KSort) : PartialSort := if ok then .known s else .invalid

def pair (a b s : KSort) (x y : PartialSort) : PartialSort :=
  require (x.fits a && y.fits b) s

def foldRight (op : PartialSort → PartialSort → PartialSort) : List PartialSort → PartialSort
  | [] => .invalid
  | x :: xs => if xs.isEmpty then x else op x (foldRight op xs)

/-- The nonbinary case has no specified argument profile for a fold.
    An invalid operand is still a definite fault in its own right. -/
def associative (left : Bool) (ts : List KSort) (s : KSort)
    (args : List PartialSort) : PartialSort :=
  match ts with
  | [a,b] =>
    match args with
    | [] => .invalid
    | x :: xs =>
      if left then xs.foldl (pair a b s) x else foldRight (pair a b s) (x :: xs)
  | _ => if args.all possible then .unknown else .invalid

def application (sig : Signature) (h : Head) (direction : Option Bool)
    (args : List PartialSort) : PartialSort :=
  match sig.profile? h with
  | none => .invalid
  | some (ts, s) =>
    match direction with
    | none =>
      require (args.length == ts.length && (args.zip ts).all (fun p => p.1.fits p.2)) s
    | some left => associative left ts s args

/-- The inherited argument identifies precisely the application inside
    an associative wrapper. All of its children are ordinary patterns. -/
def node (sig : Signature) (params : List String) (p : Pat)
    (cs : List (Option Bool → PartialSort)) (direction : Option Bool) : PartialSort :=
  if !(p.localSorts.all (sig.sortOK params)) then .invalid
  else
    match p, cs with
    | .app ⟨"\\left-assoc", []⟩ _, [child] => child (some true)
    | .app ⟨"\\right-assoc", []⟩ _, [child] => child (some false)
    | .app h _, args => application sig h direction (args.map fun c => c none)
    | .lit _, _ => .unknown
    | .var v, _ => .known v.ty
    | .top s, _ | .bot s, _ | .dv s _, _ => .known s
    | .un _ s _, [x] => require ((x none).fits s) s
    | .bin _ s _ _, [x,y] => pair s s s (x none) (y none)
    | .test _ a s _, [x] => require ((x none).fits a) s
    | .cmp _ a s _ _, [x,y] => pair a a s (x none) (y none)
    | .bind op s v _, [x] =>
      require (v.isSet == op.fixed && (!op.fixed || v.ty == s) && (x none).fits s) s
    | _, _ => .invalid

def infer (sig : Signature) (params : List String) (p : Pat) : PartialSort :=
  p.fold (node sig params) none

def patternsOK (sig : Signature) (s : Sentence) : Bool :=
  (P1.patterns s).all fun p => (infer sig s.params p).possible

def aliasOK (sig : Signature) (s : Sentence) : Bool :=
  P1.aliasOKWith (fun r t => (infer sig s.params r).fits t) s

def startOK (sig : Signature) (p : Pat) : Bool :=
  P1.bindingOK [] p && (infer sig [] p).possible

end PartialSort
end KoreLean.Parser.Surface
