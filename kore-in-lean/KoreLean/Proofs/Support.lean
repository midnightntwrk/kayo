import KoreLean.Proofs.Closing
import KoreLean.Proofs.FreeVars
import KoreLean.Proofs.Sorting

/-! Derive the semantic premises of existential closure from the syntactic
    checks on the source, domain and RHS. -/

namespace KoreLean.Exec

variable {M : Model} {sig : Signature} {p : Pat} {s : KSort} {ρ : Valuation M}

theorem elementSupport_of_check (kind : p.binderKinds = true)
    (elems : p.freeVars.any Var.isSet = false) : ElementSupport M sig p := by
  intro η ν _ _ agree z
  have same : η.AgreeOn ν p.freeVars := by
    intro x hx
    have elem : x.isSet = false := Bool.eq_false_iff.mpr (List.any_eq_false.mp elems x hx)
    simpa [Valuation.SameAt, elem] using agree x hx
  unfold Model.denotes
  rw [Model.coincidence KSort.var η ν p kind same]

theorem closable_of_nodes (nodes : p.every (P1.nodeOK sig []) = true)
    (elems : p.freeVars.any Var.isSet = false) : Closable M sig p := by
  refine ⟨?_, elementSupport_of_check (P1.binderKinds_of_nodes nodes) elems⟩
  intro x hx
  rw [KSort.subst_id]
  exact P1.sortOK_of_free nodes x hx

theorem closable_of_patternOK (ok : P1.patternOK sig [] p = true)
    (elems : p.freeVars.any Var.isSet = false) : Closable M sig p := by
  simp only [P1.patternOK, Bool.and_eq_true] at ok
  exact closable_of_nodes ok.1.2 elems

theorem closed_source (ok : P1.patternOK sig [] p = true) (closed : p.closed = true)
    (η ν : Valuation M) : SameRegion (M.denotes η p) (M.denotes ν p) := by
  intro z
  unfold Model.denotes
  rw [Model.denote_closed KSort.var η ν (P1.binderKinds_of_patternOK ok) closed]

theorem mem_bindList_freeVars (s : KSort) (xs : List Var) (p : Pat) (x : Var) :
    x ∈ (bindList s xs p).freeVars ↔ x ∈ p.freeVars ∧ x ∉ xs := by
  induction xs with
  | nil => simp [bindList]
  | cons v xs ih =>
    change x ∈ (Pat.bind .ex s v (bindList s xs p)).freeVars ↔ _
    rw [Pat.freeVars_bind, List.mem_filter, ih, bne_iff_ne]
    constructor
    · rintro ⟨⟨mem, tail⟩, ne⟩
      exact ⟨mem, List.not_mem_cons_of_ne_of_not_mem ne tail⟩
    · rintro ⟨mem, out⟩
      exact ⟨⟨mem, fun h => out (.tail _ h)⟩, fun eq => out (List.mem_cons.mpr (.inl eq))⟩

theorem close_closed (s : KSort) (p : Pat) : (close s p).closed = true := by
  unfold Pat.closed
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨mem, out⟩ := (mem_bindList_freeVars s p.freeVars.eraseDups p x).mp hx
  exact out (List.mem_eraseDups.mpr mem)

theorem binderKinds_bindList (s : KSort) (xs : List Var) (kind : p.binderKinds = true)
    (elem : ∀ x ∈ xs, x.isSet = false) : (bindList s xs p).binderKinds = true := by
  induction xs with
  | nil => exact kind
  | cons x xs ih =>
    change (Pat.bind .ex s x (bindList s xs p)).binderKinds = true
    exact (Pat.binderKinds_bind _ _ _ _).mpr
      ⟨elem x (.head _), ih (fun y hy => elem y (.tail _ hy))⟩

/-- Syntactic closure alone cannot guarantee semantic independence if
    a free set variable was closed with an element binder. -/
theorem denote_close_independent (s : KSort) (kind : p.binderKinds = true)
    (elems : p.freeVars.any Var.isSet = false) (η ν : Valuation M) :
    M.denotes η (close s p) = M.denotes ν (close s p) := by
  refine Model.denote_closed KSort.var η ν ?_ (close_closed s p)
  apply binderKinds_bindList s p.freeVars.eraseDups kind
  intro x hx
  exact Bool.eq_false_iff.mpr (List.any_eq_false.mp elems x (List.mem_eraseDups.mp hx))

theorem residual_freeVars (s : KSort) (src domain rhs : Pat) :
    (residual s src domain rhs).freeVars =
      rhs.freeVars ++ (src.freeVars ++ domain.freeVars) := by
  simp only [residual, Pat.freeVars, Pat.fold, List.flatten_cons,
    List.flatten_nil, List.append_nil]

theorem residual_kinds {src domain rhs : Pat}
    (a : src.binderKinds = true) (b : domain.binderKinds = true) (c : rhs.binderKinds = true) :
    (residual s src domain rhs).binderKinds = true := by
  simp only [residual, Pat.binderKinds, Pat.every, Pat.fold, Pat.binderKind,
    List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.true_and, Bool.and_eq_true]
  exact ⟨c, a, b⟩

/-- The closed source contributes no free variables to the residual.
    The remaining free variables have sorted element witnesses.
    An element variable may occur in both the domain and the result. -/
theorem residual_closable {src domain rhs : Pat}
    (hs : P1.patternOK sig [] src = true) (closed : src.closed = true)
    (hd : P1.patternOK sig [] domain = true) (hr : P1.patternOK sig [] rhs = true)
    (elements : (domain.freeVars ++ rhs.freeVars).any Var.isSet = false) :
    Closable M sig (residual s src domain rhs) := by
  have empty : src.freeVars = [] := List.isEmpty_iff.mp closed
  have kd := P1.binderKinds_of_patternOK hd
  have kr := P1.binderKinds_of_patternOK hr
  have ks := P1.binderKinds_of_patternOK hs
  have allElems : (residual s src domain rhs).freeVars.any Var.isSet = false := by
    rw [residual_freeVars, empty, List.nil_append]
    apply List.any_eq_false.mpr
    intro x hx
    apply List.any_eq_false.mp elements x
    exact List.mem_append.mpr (List.mem_append.mp hx).symm
  refine ⟨?_, elementSupport_of_check (residual_kinds ks kd kr) allElems⟩
  intro x hx
  rw [residual_freeVars, empty, List.nil_append] at hx
  rw [KSort.subst_id]
  simp only [P1.patternOK, Bool.and_eq_true] at hd hr
  cases List.mem_append.mp hx with
  | inl h => exact P1.sortOK_of_free hr.1.2 x h
  | inr h => exact P1.sortOK_of_free hd.1.2 x h

theorem residual_image_of_checks {src domain rhs : Pat} {y : M.Val}
    (hm : M.Sorted sig) (hρ : ρ.Sorted sig KSort.var)
    (hs : P1.patternOK sig [] src = true) (closed : src.closed = true)
    (hd : P1.patternOK sig [] domain = true) (hr : P1.patternOK sig [] rhs = true)
    (out : sig.result? rhs = some s)
    (elements : (domain.freeVars ++ rhs.freeVars).any Var.isSet = false) :
    M.denotes ρ (close s (residual s src domain rhs)) y ↔
    ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes ν rhs y ∧
      ∃ z, M.denotes ρ src z ∧ M.denotes ν domain z := by
  refine residual_image hρ (residual_closable hs closed hd hr elements)
    (fun ν _ => closed_source hs closed ν ρ) ?_
  intro ν hν
  rw [KSort.subst_id]
  exact hm.of_patternOK hr out hν

end KoreLean.Exec
