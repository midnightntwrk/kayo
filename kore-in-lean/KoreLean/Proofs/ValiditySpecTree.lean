import KoreLean.Proofs.ValiditySpecSort

namespace KoreLean.P1.Spec

def children : Pat → List Pat
  | .app _ ps => ps
  | .bind _ _ _ p | .un _ _ p | .test _ _ _ p => [p]
  | .bin _ _ p q | .cmp _ _ _ p q => [p, q]
  | _ => []

def enter (env : List Var) : Pat → List Var
  | .bind _ _ x _ => x :: env
  | _ => env

/-- Derive a judgment for every subpattern under its lexical binders. -/
inductive Under (rule : List Var → Pat → Prop) : List Var → Pat → Prop where
  | node {env p} : rule env p →
      (∀ q ∈ children p, Under rule (enter env p) q) → Under rule env p

def Everywhere (rule : Pat → Prop) (p : Pat) : Prop :=
  Under (fun _ => rule) [] p

private theorem folded {α : Type} (f : Pat → List α → α) (p : Pat) :
    p.fold f = f p ((children p).map (Pat.fold f)) := by
  have args : ∀ ps, Pat.foldList f ps = ps.map (Pat.fold f) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih => rw [Pat.foldList, List.map_cons, ih]
  cases p <;> simp only [Pat.fold, children, List.map_nil, List.map_cons, args]

section
variable {rule check : List Var → Pat → Prop}

private def Decomposes (check rule : List Var → Pat → Prop) : Prop :=
  ∀ env p, check env p ↔ rule env p ∧ ∀ q ∈ children p, check (enter env p) q

mutual
  private theorem derive (parts : Decomposes check rule) (p : Pat)
      (env : List Var) (ok : check env p) : Under rule env p := by
    obtain ⟨head, rest⟩ := (parts env p).mp ok
    refine .node head ?_
    cases p with
    | app _ ps => exact deriveArgs parts ps _ rest
    | bind _ _ _ p | un _ _ p | test _ _ _ p =>
      rw [children, List.forall_mem_singleton] at rest ⊢
      exact derive parts p _ rest
    | bin _ _ p q | cmp _ _ _ p q =>
      rw [children, List.forall_mem_cons, List.forall_mem_singleton] at rest ⊢
      exact ⟨derive parts p _ rest.1, derive parts q _ rest.2⟩
    | _ => simp [children]

  private theorem deriveArgs (parts : Decomposes check rule) (ps : List Pat)
      (env : List Var) (ok : ∀ q ∈ ps, check env q) : ∀ q ∈ ps, Under rule env q := by
    cases ps with
    | nil => simp
    | cons p ps =>
      rw [List.forall_mem_cons] at ok ⊢
      exact ⟨derive parts p env ok.1, deriveArgs parts ps env ok.2⟩
end

private theorem under_iff (parts : Decomposes check rule) (env : List Var) (p : Pat) :
    check env p ↔ Under rule env p := by
  refine ⟨derive parts p env, ?_⟩
  intro h
  induction h with
  | node head _ ih => exact (parts _ _).mpr ⟨head, ih⟩

end

theorem every_iff {f : Pat → Bool} {rule : Pat → Prop}
    (ok : ∀ q, f q = true ↔ rule q) (p : Pat) :
    p.every f = true ↔ Everywhere rule p := by
  refine under_iff (check := fun _ q => q.every f = true) (rule := fun _ => rule) ?_ [] p
  intro env q
  change q.every f = true ↔ _
  rw [Pat.every, folded]
  simp only [Bool.and_eq_true, ok, List.all_eq_true,
    List.forall_mem_map, id_eq]

/-- Only a binder of the same variable kind and name shadows an outer one. -/
def Nearest (env : List Var) (x y : Var) : Prop :=
  (x.name = y.name ∧ x.isSet = y.isSet) ∧ ∃ before after,
    env = before ++ y :: after ∧
    ∀ z ∈ before, ¬ (x.name = z.name ∧ x.isSet = z.isSet)

theorem nearest_iff (env : List Var) (x y : Var) :
    env.find? (Var.sameName x) = some y ↔ Nearest env x y := by
  rw [List.find?_eq_some_iff_append]
  simp only [Var.sameName, Nearest, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, beq_iff_eq]

def BindingRule (params : List String) (env : List Var) (p : Pat) : Prop :=
  (∀ s ∈ p.localSorts, Parameters params s) ∧
    match p with
    | .var x => ∀ y, Nearest env x y → y.ty = x.ty
    | _ => True

def BoundPattern (params : List String) (p : Pat) : Prop :=
  Under (BindingRule params) [] p

private def checkVar (env : List Var) (x : Var) : Bool :=
  match env.find? (Var.sameName x) with
  | some y => y.ty == x.ty
  | none => true

private theorem checkVar_iff (env : List Var) (x : Var) :
    checkVar env x = true ↔ ∀ y, Nearest env x y → y.ty = x.ty := by
  unfold checkVar
  constructor
  · intro h y nearest
    rw [(nearest_iff env x y).mpr nearest] at h
    exact eq_of_beq h
  · intro h
    cases found : env.find? (Var.sameName x) with
    | none => rfl
    | some y => exact beq_of_eq (h y ((nearest_iff env x y).mp found))

private def checkBinding (params : List String) (q : Pat)
    (cs : List (List Var → Bool)) (env : List Var) : Bool :=
  q.localSorts.all (paramsOK params) &&
    match q with
    | .var x => checkVar env x
    | .bind _ _ x _ => cs.all fun c => c (x :: env)
    | _ => cs.all fun c => c env

theorem bindingOK_iff (params : List String) (p : Pat) :
    bindingOK params p = true ↔ BoundPattern params p := by
  refine under_iff (check := fun env q => q.fold (checkBinding params) env = true)
    (rule := BindingRule params) ?_ [] p
  intro env q
  change q.fold (checkBinding params) env = true ↔ _
  rw [folded]
  cases q <;> simp only [checkBinding, BindingRule, children, enter, Bool.and_eq_true,
    List.all_eq_true, List.forall_mem_map, paramsOK_iff, checkVar_iff, List.not_mem_nil,
    List.map_nil, false_implies, forall_const, and_true]

end KoreLean.P1.Spec
