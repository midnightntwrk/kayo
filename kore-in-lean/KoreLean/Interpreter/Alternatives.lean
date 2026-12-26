import KoreLean.Interpreter.Normalize
import KoreLean.Validity

/-! Negative P3 evidence. For a given application collect consequences
    from the model laws, the ordinary reducer, and each retained equation.
    A contradiction can live entirely in an equation the ordinary search
    would skip after its first success. -/

namespace KoreLean.Exec.Conflict

/-- Both forms below are *equalities* in any model. The audit is
    independent of the operational convention for choosing a residual. -/
inductive Witness where
  | incompatible (call a b : Pat)
  | multiple (call unionTerm : Pat)
  deriving Inhabited, Repr, DecidableEq

def one (ctx : Context) (h : Head) (ps : List Pat) (cap : Nat)
    (eqn : Equation) : Option Pat := do
  let check := ctx.checkGuard {} cap ({} : Limits).guardDepth
  let rhs ← ctx.reduceEquation? check cap h ps eqn
  return ctx.normalize (ctx.retain (.app h ps) rhs)

/-- Include the original application for its written one-value or
    definedness evidence. A hook may be undefined on the very same input. -/
def alternatives (ctx : Context) (h : Head) (ps : List Pat) : List Pat :=
  let raw := Pat.app h ps
  if !raw.closed && ctx.groundMode then [raw] else
  let cap := raw.nodeCount + ({} : Limits).extraNodes
  let peers := match ctx.info.equations[h.name]? with
    | none => []
    | some group => group.filterMap (one ctx h ps cap)
  raw :: ctx.normalize raw :: peers

def disjoint (ctx : Context) (a b : Pat) : Bool :=
  ctx.apart a b || ctx.apart b a

def incompatible (ctx : Context) (a b : Pat) : Bool :=
  disjoint ctx a b && (ctx.inhabited a || ctx.inhabited b)

def parts : Pat → List Pat
  | .bin .disj _ a b => parts a ++ parts b
  | p => [p]

def many (ctx : Context) (p : Pat) : Bool :=
  let live := (parts p).filter ctx.inhabited
  live.any fun a => live.any (disjoint ctx a)

def against (ctx : Context) (raw : Pat) (xs : List Pat) (a : Pat) : Option Witness :=
  if ctx.atMostOne raw && many ctx a then some (.multiple raw a)
  else (xs.find? (incompatible ctx a)).map (Witness.incompatible raw a)

/-- Only positive facts can establish a clash. Unknown calls, unresolved
    overlaps, growth cutoffs and resource exhaustion supply no premise. -/
def inspect (ctx : Context) (p : Pat) : Option Witness := do
  let .app h ps := p | none
  let some _ := ctx.sig.result? p | none
  guard (P1.patternOK ctx.sig [] p)
  let xs := alternatives ctx h ps
  xs.findSome? (against ctx p xs)

private def oneOpen (ctx : Context) (p : Pat) : Option Witness :=
  if ctx.apart p p && ctx.inhabited p then
    if ctx.atMostOne p then some (.multiple p p) else some (.incompatible p p p)
  else none

private theorem singleton_eq (ctx : Context) (h : Head) (ps : List Pat) :
    let p := Pat.app h ps
    [p].findSome? (against ctx p [p]) = oneOpen ctx p := by
  cases a : ctx.apart (.app h ps) (.app h ps) <;>
    cases b : ctx.inhabited (.app h ps) <;> cases c : ctx.atMostOne (.app h ps) <;>
    simp [against, many, parts, incompatible, disjoint, oneOpen, a, b, c]

private def inspectFast (ctx : Context) (p : Pat) : Option Witness :=
  if ctx.groundMode && !p.closed && !ctx.apart p p then none else inspect ctx p

@[csimp] theorem inspect_eq_fast : @inspect = @inspectFast := by
  funext ctx p
  unfold inspectFast
  split
  · next neg =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at neg
      cases p with
      | app h ps =>
        have one := singleton_eq ctx h ps
        simp only [oneOpen, neg.2, Bool.false_and, Bool.false_eq_true, ite_false] at one
        unfold inspect
        cases ctx.sig.result? (.app h ps) <;>
          cases ok : P1.patternOK ctx.sig [] (.app h ps) <;>
          simp [guard, alternatives, neg.1.1, neg.1.2, one]
      | _ => rfl
  · rfl

private def applicationNode (p : Pat) (children : List (List Pat)) : List Pat :=
  match p with
  | .app .. => p :: children.flatten
  | _ => children.flatten

def applications : Pat → List Pat := Pat.fold applicationNode

mutual
  private def collectApps (p : Pat) (acc : List Pat) : List Pat :=
    match p with
    | .app _ ps => collectArgs ps (p :: acc)
    | .un _ _ a | .bind _ _ _ a | .test _ _ _ a => collectApps a acc
    | .bin _ _ a b | .cmp _ _ _ a b => collectApps b (collectApps a acc)
    | _ => acc

  private def collectArgs (ps : List Pat) (acc : List Pat) : List Pat :=
    match ps with
    | [] => acc
    | p :: rest => collectArgs rest (collectApps p acc)
end

mutual
  private theorem collectApps_spec (p : Pat) (acc : List Pat) :
      collectApps p acc = (applications p).reverse ++ acc := by
    cases p <;> simp [collectApps, collectApps_spec, collectArgs_spec, applications, Pat.fold,
      applicationNode, List.reverse_append, List.append_assoc]

  private theorem collectArgs_spec (ps : List Pat) (acc : List Pat) :
      collectArgs ps acc = (Pat.foldList applicationNode ps).flatten.reverse ++ acc := by
    cases ps <;> simp [collectArgs, collectApps_spec, collectArgs_spec, applications, Pat.foldList,
      List.reverse_append, List.append_assoc]
end

private def applicationsFast (p : Pat) : List Pat := (collectApps p []).reverse

@[csimp] private theorem applications_eq_fast : applications = applicationsFast := by
  funext p
  simp [applicationsFast, collectApps_spec]

private abbrev AppBudget := Nat × List Pat

private def charge (cost : Nat) (apps : List Pat) (state : AppBudget) : Option AppBudget :=
  if cost ≤ state.1 then some (state.1 - cost, apps ++ state.2) else none

private theorem charge_add (a b : Nat) (as bs : List Pat) (state : AppBudget) :
    (charge a as state >>= charge b bs) = charge (a + b) (bs ++ as) state := by
  rcases state with ⟨fuel, acc⟩
  by_cases h : a ≤ fuel
  · by_cases h' : b ≤ fuel - a
    · have total : a + b ≤ fuel := by omega
      simp [charge, h, h', total, Nat.sub_sub, List.append_assoc]
    · have total : ¬ a + b ≤ fuel := by omega
      simp [charge, h, h', total]
  · have total : ¬ a + b ≤ fuel := by omega
    simp [charge, h, total]

mutual
  private def boundedApps (p : Pat) (depth : Nat) (state : AppBudget) : Option AppBudget :=
    match p with
    | .app _ ps => charge (depth + 1) [p] state >>= fun next => boundedArgs ps (depth + 1) next
    | .un _ _ a | .bind _ _ _ a | .test _ _ _ a =>
      charge depth [] state >>= fun next => boundedApps a depth next
    | .bin _ _ a b | .cmp _ _ _ a b =>
      (charge depth [] state >>= fun next => boundedApps a depth next) >>= fun next =>
        boundedApps b depth next
    | _ => charge depth [] state

  private def boundedArgs (ps : List Pat) (depth : Nat) (state : AppBudget) : Option AppBudget :=
    match ps with
    | [] => some state
    | p :: rest => boundedApps p depth state >>= fun next => boundedArgs rest depth next
end

private def appCost (apps : List Pat) : Nat := (apps.map Pat.nodeCount).sum

mutual
  private theorem boundedApps_spec (p : Pat) (depth : Nat) (state : AppBudget) :
      boundedApps p depth state =
        charge (appCost (applications p) + depth * p.nodeCount) (applications p).reverse state := by
    cases p <;>
      simp [boundedApps, boundedApps_spec, boundedArgs_spec, charge_add, applications, Pat.fold,
        Pat.nodeCount, applicationNode, appCost, List.reverse_append, Nat.mul_add, Nat.add_mul,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

  private theorem boundedArgs_spec (ps : List Pat) (depth : Nat) (state : AppBudget) :
      boundedArgs ps depth state =
        let apps := (Pat.foldList applicationNode ps).flatten
        charge (appCost apps + depth * (Pat.foldList (fun _ ns => ns.sum + 1) ps).sum)
          apps.reverse state := by
    cases ps with
    | nil => simp [boundedArgs, Pat.foldList, appCost, charge]
    | cons p ps =>
      simp [boundedArgs, boundedApps_spec, boundedArgs_spec, charge_add, applications,
        Pat.foldList, Pat.nodeCount, appCost, List.reverse_append, Nat.mul_add,
        Nat.add_assoc, Nat.add_left_comm]
end

/-- Charge each visited node once for every enclosing application, including itself. -/
def applicationsWithin (p : Pat) (fuel : Nat) : Option (Nat × List Pat) :=
  (boundedApps p 0 (fuel, [])).map fun (left, acc) => (left, acc.reverse)

theorem applicationsWithin_spec (p : Pat) (fuel : Nat) :
    applicationsWithin p fuel =
      if (applications p |>.map Pat.nodeCount).sum ≤ fuel then
        some (fuel - (applications p |>.map Pat.nodeCount).sum, applications p)
      else none := by
  simp [applicationsWithin, boundedApps_spec, charge, appCost]

/-- Explicit queries are permitted even when the expression never
    occurs in an execution. This checks model existence, not reachability. -/
def audit (host : Builtin.Host) (x : Request) (queries : List Pat) : Option Witness :=
  if (P1.refusal x).isNone then
    let ctx := Context.make x host
    queries.findSome? (inspect ctx)
  else none

def start (host : Builtin.Host) (x : Request) : Option Witness :=
  audit host x (applications x.start)

end KoreLean.Exec.Conflict
