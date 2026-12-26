import KoreLean.Interpreter.Equations
import KoreLean.Interpreter.SizeTree

namespace KoreLean.Exec.Context

structure GroundAllowance where
  work : Nat
  output : Nat
  truncated : Bool := false
  deriving Inhabited, Repr

inductive GroundCut where
  | work
  | output
  | depth
  | blocked (work output : Nat)
  | rounds
  | conflict
  deriving Inhabited, Repr, BEq, DecidableEq

/-- A conflict is a property of the matching equations. Every other cut
    reports an allowance that ended. -/
def GroundCut.exhausted : GroundCut → Bool
  | .conflict => false
  | _ => true

abbrev GroundM (α : Type) :=
  StateT GroundAllowance (Except GroundCut) α

structure GroundLimits where
  cap : Nat
  depth : Nat
  rounds : Nat
  work : Nat
  output : Nat
  deriving Inhabited, Repr

@[inline] def spendWork (cost : Nat := 1) : GroundM Unit :=
  fun a =>
    if cost ≤ a.work then
      .ok ((), { a with work := a.work - cost })
    else
      .error .work

@[inline] def spendOutput (cost : Nat) : GroundM Unit :=
  fun a =>
    if cost ≤ a.output then
      .ok ((), { a with output := a.output - cost })
    else
      .error .output

def chargeTerm (cap : Nat) (p : Pat) : GroundM Unit :=
  fun a =>
    let limit := min cap a.output
    match p.consume limit with
    | none => .error .output
    | some left =>
      .ok ((), { a with output := a.output - (limit - left) })

def groundLimits (p : Pat) : GroundLimits :=
  let n := p.nodeCount
  let cap := n + 150000
  let rounds := 256
  let allowance := rounds * cap
  { cap := cap
    depth := min 5000 (1200 + n / 10)
    rounds := rounds
    work := allowance
    output := allowance }

mutual
  private theorem consume_add (p : Pat) (n : Nat) :
      p.consume (p.nodeCount + n) = some n := by
    cases p with
    | app h ps =>
      change Pat.consume _ (Pat.argsCount ps + 1 + n) = _
      rw [Nat.add_right_comm, Pat.consume, consumeArgs_add]
    | un _ _ q | test _ _ _ q | bind _ _ _ q =>
      change Pat.consume _ (q.nodeCount + 1 + n) = _
      rw [Nat.add_right_comm, Pat.consume, consume_add]
    | bin _ _ q r | cmp _ _ _ q r =>
      change Pat.consume _ (q.nodeCount + r.nodeCount + 1 + n) = _
      rw [Nat.add_right_comm _ 1, Nat.add_assoc _ _ n, Pat.consume,
        consume_add, Option.bind_some, consume_add]
    | _ => simp [Pat.nodeCount, Pat.fold, Nat.add_comm, Pat.consume]
  termination_by structural p

  private theorem consumeArgs_add (ps : List Pat) (n : Nat) :
      Pat.consumeArgs ps (Pat.argsCount ps + n) = some n := by
    cases ps with
    | nil => simp [Pat.argsCount, Pat.foldList, Pat.consumeArgs]
    | cons p ps =>
      change Pat.consumeArgs _ (p.nodeCount + Pat.argsCount ps + n) = _
      rw [Nat.add_assoc, Pat.consumeArgs, consume_add, Option.bind_some, consumeArgs_add]
  termination_by structural ps
end

private def consumeValue (cache : SizeTree.Lookup) (p : Pat) (n : Nat) : Option Nat :=
  match cache.val p with
  | some t => if t.nodes ≤ n then some (n - t.nodes) else none
  | none => p.consume n

private theorem consumeValue_eq (cache : SizeTree.Lookup) (p : Pat) (n : Nat) :
    consumeValue cache p n = p.consume n := by
  unfold consumeValue
  split
  next t hit =>
    have eq := cache.property _ _ hit
    rw [t.exactSize, eq]
    split
    next le =>
      have h := consume_add p (n - p.nodeCount)
      rw [Nat.add_sub_of_le le] at h
      exact h.symm
    next gt =>
      cases h : p.consume n with
      | none => rfl
      | some left =>
        have := Pat.consume_count _ _ _ h
        omega
  · rfl

mutual
  private def substCostWith (θ : Var → Option Pat) (p : Pat) (n : Nat) (cache : SizeTree.Lookup) : Option Nat :=
    match n with
    | 0 => none
    | k + 1 =>
      match p with
      | .var x => match θ x with
        | some q => consumeValue cache q (k + 1)
        | none => some k
      | .app _ ps => substArgsCostWith θ ps k cache
      | .un _ _ q | .test _ _ _ q => substCostWith θ q k cache
      | .bin _ _ q r | .cmp _ _ _ q r => (substCostWith θ q k cache).bind (fun left => substCostWith θ r left cache)
      | .bind _ _ x q => substCostWith (fun y => if x == y then none else θ y) q k cache
      | _ => some k
  termination_by structural p

  private def substArgsCostWith (θ : Var → Option Pat) (ps : List Pat) (n : Nat) (cache : SizeTree.Lookup) : Option Nat :=
    match ps with
    | [] => some n
    | p :: rest => (substCostWith θ p n cache).bind (fun left => substArgsCostWith θ rest left cache)
  termination_by structural ps
end

mutual
  private theorem substCostWith_eq (θ : Var → Option Pat) (p : Pat) (n : Nat) (cache : SizeTree.Lookup) :
      substCostWith θ p n cache = (p.subst KSort.var θ).consume n := by
    cases n with
    | zero => rw [substCostWith, Pat.consume]
    | succ n =>
      cases p <;> simp only [substCostWith, Pat.subst, Pat.consume]
      case var x =>
        cases θ x with
        | none => rfl
        | some q => exact consumeValue_eq cache q _
      all_goals first | rfl | exact substArgsCostWith_eq _ _ _ cache | exact substCostWith_eq _ _ _ cache |
        (rw [substCostWith_eq _ _ _ cache]; congr 1; funext k; exact substCostWith_eq _ _ _ cache)
  termination_by structural p

  private theorem substArgsCostWith_eq (θ : Var → Option Pat) (ps : List Pat) (n : Nat) (cache : SizeTree.Lookup) :
      substArgsCostWith θ ps n cache = Pat.consumeArgs (Pat.substList KSort.var θ ps) n := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      rw [substArgsCostWith, Pat.substList, Pat.consumeArgs, substCostWith_eq _ _ _ cache]
      congr 1
      funext k
      exact substArgsCostWith_eq _ _ _ cache
  termination_by structural ps
end

def substCost (θ : Var → Option Pat) (p : Pat) (n : Nat) (cache : List SizeTree := []) : Option Nat :=
  substCostWith θ p n (SizeTree.Lookup.linear cache)

def substArgsCost (θ : Var → Option Pat) (ps : List Pat) (n : Nat) (cache : List SizeTree := []) :
    Option Nat :=
  substArgsCostWith θ ps n (SizeTree.Lookup.linear cache)

theorem substCost_eq (θ : Var → Option Pat) (p : Pat) (n : Nat) (cache : List SizeTree := []) :
    substCost θ p n cache = (p.subst KSort.var θ).consume n :=
  substCostWith_eq θ p n (SizeTree.Lookup.linear cache)

theorem substArgsCost_eq (θ : Var → Option Pat) (ps : List Pat) (n : Nat) (cache : List SizeTree := []) :
    substArgsCost θ ps n cache = Pat.consumeArgs (Pat.substList KSort.var θ ps) n :=
  substArgsCostWith_eq θ ps n (SizeTree.Lookup.linear cache)

private def substCostIndexed (θ : Var → Option Pat) (p : Pat) (n : Nat) (cache : List SizeTree) :
    Option Nat :=
  substCostWith θ p n (SizeTree.Lookup.ofList cache)

private def substArgsCostIndexed (θ : Var → Option Pat) (ps : List Pat) (n : Nat) (cache : List SizeTree) :
    Option Nat :=
  substArgsCostWith θ ps n (SizeTree.Lookup.ofList cache)

@[csimp] private theorem substCost_eq_indexed : @substCost = @substCostIndexed := by
  funext θ p n cache
  rw [substCostIndexed, SizeTree.Lookup.ofList_eq]
  rfl

@[csimp] private theorem substArgsCost_eq_indexed : @substArgsCost = @substArgsCostIndexed := by
  funext θ ps n cache
  rw [substArgsCostIndexed, SizeTree.Lookup.ofList_eq]
  rfl

def fitsTemplate (cache : List SizeTree) (cap : Nat) (env : Bindings) (p : Pat) : Bool :=
  (substCost (fun x => env.lookup x) p cap cache).isSome

def fitsTemplateCached (cache : SizeTree.Lookup) (cap : Nat) (env : Bindings) (p : Pat) : Bool :=
  (substCostWith (fun x => env.lookup x) p cap cache).isSome

theorem fitsTemplateCached_eq (cache : List SizeTree) (cap : Nat) (env : Bindings) (p : Pat) :
    fitsTemplateCached (SizeTree.Lookup.ofList cache) cap env p = fitsTemplate cache cap env p := by
  rw [fitsTemplateCached, SizeTree.Lookup.ofList_eq]
  rfl

def instantiateChecked (cap : Nat) (env : Bindings) (p : Pat) : GroundM Pat :=
  fun a =>
    let θ := fun x => env.lookup x
    let limit := min cap a.output
    match substCost θ p limit with
    | none => .error .output
    | some left =>
      .ok (p.subst KSort.var θ, { a with output := a.output - (limit - left) })

/-- An incomplete probe cannot authorize a branch or an otherwise equation. -/
def probe (m : GroundM Pat) : GroundM Pat := fun a =>
  match m { a with truncated := false } with
  | .error e => .error e
  | .ok (p, b) =>
    if b.truncated then .error (.blocked b.work b.output)
    else .ok (p, { b with truncated := a.truncated })

/-- Suspend the enclosing decision with its unspent allowance.
    In particular, a blocked candidate cannot fall through to a later equation. -/
@[inline] def deferProbe (residual : Pat) (m : GroundM Pat) : GroundM Pat := fun a =>
  match m a with
  | .error (.blocked work output) => .ok (residual, ⟨work, output, true⟩)
  | result => result

def uniqueMatchM {α β : Type} (key : β → Pat) (rankOf : α → Option Int)
    (xs : List α) (f : α → GroundM (Option β)) : GroundM (Equation.Selection β) :=
  go xs none
where
  go : List α → Equation.Winning β → GroundM (Equation.Selection β)
    | [], acc => pure (Equation.finish acc)
    | x :: rest, acc => do
      spendWork 1
      if acc.any (fun a => rankOf x != a.2.1) then go rest acc
      else match ← f x with
        | none => go rest acc
        | some v =>
          if Equation.bottomHit? key v then return .Unique v
          else go rest (Equation.record key (rankOf x) v acc)

def emitGround (p : Pat) : GroundM Pat := do
  spendOutput 1
  return p

end KoreLean.Exec.Context
