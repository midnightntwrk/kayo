import KoreLean.Proofs.Conditions
import KoreLean.Interpreter.Normalize

namespace KoreLean.Exec.Sweep

open Guards

/-- Intermediate domains stay closed and sorted. In particular, the
    existential variables of one rule cannot constrain a later rule. -/
structure Domain (sig : Signature) (s : KSort) (p : Pat) : Prop where
  checked : Checked sig [] s p
  free : p.freeVars = []

namespace Domain

variable {sig : Signature} {s : KSort} {p q : Pat} {M : Model} {η : Valuation M}

theorem bot (ty : sig.sortOK [] s = true) : Domain sig s (.bot s) := by
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  simp [Pat.every, Pat.fold, P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty]

theorem top (ty : sig.sortOK [] s = true) : Domain sig s (.top s) := by
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  simp [Pat.every, Pat.fold, P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty]

theorem binary (op : Binary) (ty : sig.sortOK [] s = true)
    (a : Domain sig s p) (b : Domain sig s q) : Domain sig s (.bin op s p q) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have node : P1.nodeOK sig [] (.bin op s p q) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.checked.1, b.checked.1]
    change (P1.nodeOK sig [] (.bin op s p q) &&
      (p.every (P1.nodeOK sig []) && (q.every (P1.nodeOK sig []) && true))) = true
    rw [node, a.checked.2, b.checked.2] <;> rfl
  · change (p.freeVars ++ (q.freeVars ++ [])) = []
    rw [a.free, b.free] <;> rfl

theorem negate (ty : sig.sortOK [] s = true) (a : Domain sig s p) :
    Domain sig s (.un .neg s p) := by
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · have node : P1.nodeOK sig [] (.un .neg s p) = true := by
      simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.checked.1]
    change (P1.nodeOK sig [] (.un .neg s p) && (p.every (P1.nodeOK sig []) && true)) = true
    rw [node, a.checked.2] <;> rfl
  · change p.freeVars ++ [] = []
    rw [a.free] <;> rfl

theorem negated (ty : sig.sortOK [] s = true) (a : Domain sig s p) :
    Domain sig s (neg s p) := by
  cases p with
  | top _ => exact bot ty
  | bot _ => exact top ty
  | un op t p =>
    cases op with
    | next => exact negate ty a
    | neg =>
      have eq : t = s := Option.some.inj a.checked.1
      subst t
      have free : p.freeVars ++ [] = [] := a.free
      exact ⟨a.checked.unary, by simpa [neg] using free⟩
  | _ => exact negate ty a

theorem either (ty : sig.sortOK [] s = true) (a : Domain sig s p) (b : Domain sig s q) :
    Domain sig s (disjoin s p q) := by
  unfold disjoin
  split
  · exact top ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .disj ty a b

theorem both (ty : sig.sortOK [] s = true) (a : Domain sig s p) (b : Domain sig s q) :
    Domain sig s (conjoin s p q) := by
  unfold conjoin
  split
  · exact bot ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .conj ty a b

theorem sorted (a : Domain sig s p) (sorts : SoundSort sig [] s M KSort.var η) :
    SortedAt sig M KSort.var η s p := ⟨a.checked.1, sorts p a.checked⟩

theorem child (a : Domain sig s p) (sorts : SoundSort sig [] s M KSort.var η) :
    NegBody sig M KSort.var η s p := by
  rintro t body rfl
  have eq : t = s := Option.some.inj a.checked.1
  subst t
  exact ⟨a.checked.unary.1, sorts body a.checked.unary⟩

theorem base (a : Domain sig s p) : Domain sig s (splitConditions p).1 := by
  refine ⟨(split_spec p a.checked).base, ?_⟩
  suffices ∀ t : Pat, t.freeVars = [] → (splitConditions t).1.freeVars = [] from
    this p a.free
  exact split_free
where
  split_free (t : Pat) (free : t.freeVars = []) : (splitConditions t).1.freeVars = [] := by
    cases t with
    | bin op s l r =>
      cases op with
      | conj =>
        change l.freeVars ++ (r.freeVars ++ []) = [] at free
        have h := split_free l (List.append_eq_nil_iff.mp free).1
        rw [splitConditions]
        split
        · cases parts : splitConditions l with
          | mk b cs =>
            rw [parts] at h
            exact h
        · exact free
      | _ => exact free
    | _ => exact free

end Domain

namespace Typed

variable {sig : Signature} {s : KSort} {p q : Pat} {M : Model} {η : Valuation M}

theorem bot (ty : sig.sortOK [] s = true) : Checked sig [] s (.bot s) := (Domain.bot ty).checked

theorem top (ty : sig.sortOK [] s = true) : Checked sig [] s (.top s) := (Domain.top ty).checked

theorem binary (op : Binary) (ty : sig.sortOK [] s = true)
    (a : Checked sig [] s p) (b : Checked sig [] s q) : Checked sig [] s (.bin op s p q) := by
  refine ⟨rfl, ?_⟩
  have node : P1.nodeOK sig [] (.bin op s p q) = true := by
    simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.1, b.1]
  change (P1.nodeOK sig [] (.bin op s p q) &&
    (p.every (P1.nodeOK sig []) && (q.every (P1.nodeOK sig []) && true))) = true
  rw [node, a.2, b.2] <;> rfl

theorem negate (ty : sig.sortOK [] s = true) (a : Checked sig [] s p) :
    Checked sig [] s (.un .neg s p) := by
  refine ⟨rfl, ?_⟩
  have node : P1.nodeOK sig [] (.un .neg s p) = true := by
    simp [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, ty, a.1]
  change (P1.nodeOK sig [] (.un .neg s p) && (p.every (P1.nodeOK sig []) && true)) = true
  rw [node, a.2] <;> rfl

theorem negated (ty : sig.sortOK [] s = true) (a : Checked sig [] s p) :
    Checked sig [] s (neg s p) := by
  cases p with
  | top _ => exact bot ty
  | bot _ => exact top ty
  | un op t p =>
    cases op with
    | next => exact negate ty a
    | neg =>
      have eq : t = s := Option.some.inj a.1
      subst t
      exact a.unary
  | _ => exact negate ty a

theorem either (ty : sig.sortOK [] s = true) (a : Checked sig [] s p) (b : Checked sig [] s q) :
    Checked sig [] s (disjoin s p q) := by
  unfold disjoin
  split
  · exact top ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .disj ty a b

theorem both (ty : sig.sortOK [] s = true) (a : Checked sig [] s p) (b : Checked sig [] s q) :
    Checked sig [] s (conjoin s p q) := by
  unfold conjoin
  split
  · exact bot ty
  · split
    · exact b
    · split
      · exact a
      · exact binary .conj ty a b

theorem sorted (a : Checked sig [] s p) (sorts : SoundSort sig [] s M KSort.var η) :
    SortedAt sig M KSort.var η s p := ⟨a.1, sorts p a⟩

theorem child (a : Checked sig [] s p) (sorts : SoundSort sig [] s M KSort.var η) :
    NegBody sig M KSort.var η s p := by
  rintro t body rfl
  have eq : t = s := Option.some.inj a.1
  subst t
  exact ⟨a.unary.1, sorts body a.unary⟩

end Typed

/-- Source normalization is used only after the scope, closure and
    writable-fragment checks. The local rule proof separately treats
    normalization of open patterns. -/
def Normalizes (ctx : Context) (w : Frame) (s : KSort) (η : Valuation w.M) : Prop :=
  ∀ p, Domain w.sig s p → p.finalForm = true →
    Domain w.sig s (ctx.normalize p) ∧
    SameRegion (w.M.denotes η p) (w.M.denotes η (ctx.normalize p))

end KoreLean.Exec.Sweep
