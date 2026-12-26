import KoreLean.Rulings.Carrier
import KoreLean.Rulings.Stationary

namespace KoreLean.Rulings.Residual
open Builtin BinaryFloat Exec

def incompatible (x : FPNumber) : Data → Bool
  | .spread (.anyNaN f) => decide (¬ (x.value = .nan ∧ formatOf x = f))
  | .fp y => !zeroValue x.value &&
    (y == zero (formatOf y) true || y == zero (formatOf y) false)
  | _ => false

def different (ctx : Context) (p : Pat) (s : KSort) (t : String) : Bool :=
  ctx.sig.result? p == some s && ctx.sig.sortOK [] s &&
  domainName? ctx.sig s == some "FLOAT.Float" && observesLiterals ctx.sig &&
  match operand ctx.sig ctx.readings p, parse? ctx.readings t with
  | some ds, some x => ds.all (incompatible x)
  | _,_ => false

def excludes (ctx : Context) : Pat → Pat → Bool
  | a@(.app h [p]), b@(.app g [.dv s t]) =>
    h == g && ctx.injective h && a.every (P1.nodeOK ctx.sig []) &&
      b.every (P1.nodeOK ctx.sig []) && different ctx p s t
  | _,_ => false

def pair (ctx : Context) : Pat → Pat → Option Pat
  | .bin .conj _ p (.un .neg s test),
    .bin .conj _ _ guardPat@(.test .ceil _ _ (.bin .conj _ a b)) =>
    if (test = guardPat ∨ (p = a ∧ test = b)) ∧ excludes ctx a b = true ∧
        ctx.sig.result? p = some s ∧ p.every (P1.nodeOK ctx.sig []) = true then
      some (p.bottomUp ctx.respell)
    else none
  | _,_ => none

/-- Candidate preimages from literal factors of written equations.
    Integer division here only proposes a witness. The proof requires
    normalization of the complete instance back to the subject. -/
def candidates (ctx : Context) : Pat → List Pat
  | .app _ [.app h [.dv s t]] => Id.run do
    let some n := intToken? t | return []
    if domainName? ctx.sig s != some integers.hook then return []
    return (ctx.literals s).filterMap fun
      | .dv r u => do
        guard (r = s)
        let k ← intToken? u
        guard (k ≠ 0 ∧ n % k = 0)
        return .app h [.dv s (toString (n / k))]
      | _ => none
  | _ => []

def preimage (ctx : Context) (s : KSort) (subject : Pat) (v : Var) (body : Pat) : Bool :=
  !v.isSet && body.binderKinds && Refute.checkedAt ctx s subject && ctx.inhabited subject &&
    (candidates ctx subject).any fun term =>
      let instancePat := body.subst KSort.var (Witness.assign v term)
      term.closed && Refute.checkedAt ctx v.ty term && ctx.singleton term &&
        Refute.checkedAt ctx s instancePat && ctx.normalize subject == ctx.normalize instancePat

def positive (ctx : Context) : Pat → Pat → Option Pat
  | .bin .conj _ p test@(.test .ceil a s (.bin .conj _ subject (.bind .ex _ v body))),
    .bin .conj _ _ (.un .neg r other) =>
    if s = r ∧ test = other ∧ Refute.checkedAt ctx s p = true ∧ preimage ctx a subject v body = true
    then some p else none
  | _,_ => none

end KoreLean.Rulings.Residual
