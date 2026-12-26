import KoreLean.Interpreter.SizeTree

namespace KoreLean.Exec.Context.GuardPlan

abbrev Counts := List (Var × Nat)

private def bump (x : Var) : Counts → Counts
  | [] => [(x,1)]
  | (y,n) :: ys => if x == y then (y,n+1) :: ys else (y,n) :: bump x ys

def counts (xs : List Var) : Counts := xs.foldr bump []

structure Plan where
  nodes : Nat
  vars : List Var
  uses : Counts

def compile (p : Pat) : Plan :=
  let xs := p.freeVars
  ⟨p.nodeCount, xs, counts xs⟩

def weight (f : Var → Nat) (xs : Counts) :=
  (xs.map fun (x,n) => n * f x).sum

private theorem weight_bump (f : Var → Nat) (x : Var) (xs : Counts) :
    weight f (bump x xs) = f x + weight f xs := by
  induction xs with
  | nil => simp [bump, weight]
  | cons y ys ih =>
    rcases y with ⟨y,n⟩
    by_cases h : x = y
    · subst y
      simp [bump, weight, Nat.succ_mul, Nat.add_assoc, Nat.add_comm]
    · simp only [weight] at ih
      simp [weight, bump, h, ih, Nat.add_left_comm]

theorem weight_counts (f : Var → Nat) (xs : List Var) :
    weight f (counts xs) = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change weight f (bump x (counts xs)) = _
    rw [weight_bump, ih, List.map_cons, List.sum_cons]

def extra (θ : Var → Option Pat) (x : Var) : Nat :=
  (θ x).elim 0 (fun p => p.nodeCount - 1)

private theorem shadow (θ : Var → Option Pat) (x : Var) (xs : List Var) :
    (xs.map (extra (fun y => if x == y then none else θ y))).sum =
      ((xs.filter (· != x)).map (extra θ)).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [extra] at ih ⊢; exact ih
    · simp [h, Ne.symm h, extra] at ih ⊢; exact ih

private def argsVars (ps : List Pat) := (ps.map Pat.freeVars).flatten

private theorem app_vars (h : Head) (ps : List Pat) :
    (Pat.app h ps).freeVars = argsVars ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change p.freeVars ++ (Pat.app h ps).freeVars = p.freeVars ++ argsVars ps
    rw [ih]

mutual
  theorem expanded (θ : Var → Option Pat) (p : Pat) :
      (p.subst KSort.var θ).nodeCount = p.nodeCount + (p.freeVars.map (extra θ)).sum := by
    cases p with
    | var x =>
      cases h : θ x with
      | none => simp [Pat.subst, h, Pat.nodeCount, Pat.freeVars, Pat.fold, extra]
      | some q =>
        have pos : 0 < q.nodeCount := by cases q <;> simp [Pat.nodeCount, Pat.fold]
        simp [Pat.subst, h, Pat.nodeCount, Pat.freeVars, Pat.fold, extra] at *
        omega
    | app h ps =>
      rw [app_vars]
      change Pat.argsCount (Pat.substList KSort.var θ ps) + 1 =
        Pat.argsCount ps + 1 + ((argsVars ps).map (extra θ)).sum
      rw [expandedArgs, Nat.add_right_comm]
    | bind b s x q =>
      change (q.subst KSort.var (fun y => if x == y then none else θ y)).nodeCount + 1 =
        q.nodeCount + 1 + _
      rw [expanded, shadow, Nat.add_right_comm]
      simp [Pat.freeVars, Pat.fold]
    | un _ _ q | test _ _ _ q =>
      have ih := expanded θ q
      simp [Pat.subst, Pat.nodeCount, Pat.freeVars, Pat.fold] at ih ⊢
      omega
    | bin _ _ q r | cmp _ _ _ q r =>
      have a := expanded θ q
      have b := expanded θ r
      simp [Pat.subst, Pat.nodeCount, Pat.freeVars, Pat.fold] at a b ⊢
      omega
    | _ => rfl
  termination_by structural p

  private theorem expandedArgs (θ : Var → Option Pat) (ps : List Pat) :
      Pat.argsCount (Pat.substList KSort.var θ ps) =
        Pat.argsCount ps + ((argsVars ps).map (extra θ)).sum := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      change (p.subst KSort.var θ).nodeCount + Pat.argsCount (Pat.substList KSort.var θ ps) =
        p.nodeCount + Pat.argsCount ps + ((p.freeVars ++ argsVars ps).map (extra θ)).sum
      rw [expanded, expandedArgs, List.map_append, List.sum_append]
      omega
  termination_by structural ps
end

end KoreLean.Exec.Context.GuardPlan
