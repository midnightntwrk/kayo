import KoreLean.Proofs.ValiditySpecTyping

namespace KoreLean.P1.Spec

theorem sameName_iff_formalName (x y : Var) :
    x.sameName y = true ↔ formalName x = formalName y := by
  simp only [Var.sameName, Bool.and_eq_true, beq_iff_eq, formalName, Prod.mk.injEq, and_comm]

/-- Alias parameters have distinct names in the declared order.
    The body may refer freely only to those variables. -/
def Alias (V : Context) (d : SymbolDecl) (lhs rhs : Pat) : Prop :=
  ∃ vs : List Var, lhs = .app ⟨d.name, d.params.map KSort.var⟩ (vs.map Pat.var) ∧
    (vs.map formalName).Nodup ∧ vs.map Var.ty = d.args ∧ Result V rhs d.result ∧
    ∀ x ∈ rhs.freeVars, x ∈ vs

def AliasRule (V : Context) : Sentence → Prop
  | .aliasDecl d l r => Alias V d l r
  | _ => True

private theorem erase_bound {α : Type} [BEq α] (n : Nat) (vs : List α) (h : vs.length ≤ n) :
    vs.eraseDups.length ≤ vs.length := by
  induction n generalizing vs with
  | zero =>
    cases vs with
    | nil => exact Nat.le_refl _
    | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ n ih =>
    cases vs with
    | nil => exact Nat.le_refl _
    | cons v vs =>
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      have short := List.length_filter_le (fun w => !w == v) vs
      exact Nat.succ_le_succ (Nat.le_trans (ih _ (Nat.le_trans short (Nat.le_of_succ_le_succ h))) short)

theorem erase_iff {α : Type} [BEq α] [LawfulBEq α] (vs : List α) :
    vs.eraseDups.length = vs.length ↔ vs.Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons, Nat.succ.injEq, List.nodup_cons]
    let keep := fun w : α => !w == v
    constructor
    · intro eq
      have size : (vs.filter keep).length = vs.length :=
        Nat.le_antisymm (List.length_filter_le _ _)
          (by rw [← eq]; exact erase_bound _ _ (Nat.le_refl _))
      have all := List.length_filter_eq_length_iff.mp size
      have same := List.filter_eq_self.mpr all
      change (vs.filter keep).eraseDups.length = vs.length at eq
      rw [same] at eq
      refine ⟨?_, ih.mp eq⟩
      intro hv
      have self := all v hv
      simp [keep] at self
    · rintro ⟨fresh, nd⟩
      have same : vs.filter keep = vs := by
        apply List.filter_eq_self.mpr
        intro w hw
        have ne : w ≠ v := fun eq => fresh (eq ▸ hw)
        simp [keep, ne]
      change (vs.filter keep).eraseDups.length = vs.length
      rw [same]
      exact ih.mpr nd

private def project : Pat → Option Var
  | .var x => some x
  | _ => none

private theorem recover (ps : List Pat) (full : (ps.filterMap project).length = ps.length) :
    ps = (ps.filterMap project).map Pat.var := by
  have all : ∀ p ∈ ps, project p ≠ none := by
    intro p hp miss
    have lt := List.length_filterMap_lt_length_iff_exists.mpr ⟨p, hp, miss⟩
    rw [full] at lt
    exact Nat.lt_irrefl _ lt
  clear full
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forall_mem_cons] at all
    cases p with
    | var x =>
      rw [List.filterMap_cons_some (show project (.var x) = some x from rfl), List.map_cons]
      exact congrArg (List.cons (.var x)) (ih all.2)
    | _ => exact False.elim (all.1 rfl)

private theorem project_vars (vs : List Var) : (vs.map Pat.var).filterMap project = vs := by
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [List.map_cons, List.filterMap_cons_some (show project (.var x) = some x from rfl), ih]

private theorem app_iff {sig : Signature} {V : Context} (pr : sig.Presents V)
    (d : SymbolDecl) (h : Head) (ps : List Pat) (rhs : Pat) :
    aliasOK sig (.aliasDecl d (.app h ps) rhs) = true ↔
      h.name = d.name ∧ h.sorts = d.params.map KSort.var ∧
      (ps.filterMap project).length = ps.length ∧ ((ps.filterMap project).map formalName).Nodup ∧
      (ps.filterMap project).map Var.ty = d.args ∧ Result V rhs d.result ∧
      ∀ x ∈ rhs.freeVars, x ∈ ps.filterMap project := by
  rw [← erase_iff]
  simp only [aliasOK, aliasOKWith, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc, result_iff pr] <;> exact Iff.rfl

theorem aliasOK_iff {sig : Signature} {V : Context} (pr : sig.Presents V) (s : Sentence) :
    aliasOK sig s = true ↔ AliasRule V s := by
  cases s with
  | aliasDecl d lhs rhs =>
    change aliasOK sig (.aliasDecl d lhs rhs) = true ↔ Alias V d lhs rhs
    constructor
    · intro ok
      cases lhs with
      | app h ps =>
        obtain ⟨name, sorts, size, distinct, args, result, free⟩ := (app_iff pr d h ps rhs).mp ok
        refine ⟨ps.filterMap project, ?_, distinct, args, result, free⟩
        have head : h = ⟨d.name, d.params.map KSort.var⟩ := by
          change Head.mk h.name h.sorts = _
          rw [name, sorts]
        rw [head]
        exact congrArg (Pat.app _) (recover ps size)
      | _ => contradiction
    · rintro ⟨vs, rfl, nd, args, result, free⟩
      rw [app_iff pr, project_vars, List.length_map]
      exact ⟨rfl, rfl, rfl, nd, args, result, free⟩
  | _ => exact ⟨fun _ => trivial, fun _ => rfl⟩

end KoreLean.P1.Spec
