import KoreLean.Rulings.Unfixed

namespace KoreLean.Rulings
open Builtin

structure WordRule where
  family : String
  name : String
  width : Nat
  param : String
  initial : String
  left : String
  right : String
  deriving Inhabited, Repr

namespace WordRule

def input (q : WordRule) := KSort.app q.family [.app q.name []]
def generic (q : WordRule) := KSort.app q.family [.var q.param]
def rule (q : WordRule) : Rule :=
  ⟨[q.param],q.generic,.dv q.generic q.left,.dv q.generic q.right,[],none,none⟩

def profile (q : WordRule) (sig : Signature) : Sentence → Bool
  | .sortDecl d => decide (Text.hookless sig (.app d.name []) = false ∧
      ((d.name = q.family ∧ d.params.length = 1 ∧ hookName? d.attrs = some "MINT.MInt") ∨
       (d.name = q.name ∧ d.params = [] ∧ hookName? d.attrs = none ∧ MInt.nat? d = none)))
  | .ax f => !asserted f && !hasAttr f.conventions "subsort" && !hasOverload f.conventions
  | _ => false

def outside (q : WordRule) (t : String) :=
  (MInt.parts? t).any fun p => p.2 != q.width

def checks (q : WordRule) (x : Request) :=
  decide (x.start = .dv q.input q.initial ∧ x.signature.result? x.start = some q.input ∧
    x.signature.rules = [q.rule] ∧ x.signature.sentences.all (q.profile x.signature) = true ∧
    x.signature.sortOK [] (.app q.name []) = true ∧ x.signature.declarations = [] ∧
    MInt.compound x.signature = false ∧ MInt.name? q.name = some q.width ∧
    MInt.silent q.name = false ∧ 2 ≤ q.width ∧ q.width ≤ 4096 ∧
    q.initial ≠ q.right ∧ q.left ≠ q.right ∧
    q.outside q.initial = true ∧ q.outside q.left = true ∧ q.outside q.right = true ∧
    (MInt.widthPoint.key,"by-name") ∈ x.readings ∧
    (MInt.conflict.key,"marks-width") ∈ x.readings ∧ (Loose.outsideDomain.key,"no-sentence") ∈ x.readings)

def find? (x : Request) : Option WordRule := do
  let .dv (.app m [.app n []]) t := x.start | none
  let [r] := x.signature.rules | none
  let [v] := r.params | none
  let .dv _ a := r.lhs | none
  let .dv _ b := r.rhs | none
  let q : WordRule := ⟨m,n,← MInt.name? n,v,t,a,b⟩
  guard (q.checks x)
  return q

end WordRule
end KoreLean.Rulings
