import KoreLean.Proofs.Diamond
import KoreLean.Proofs.Sorting

/-! Coincidence for the free variables computed by the syntax layer.
Only a binder's variable kind matters here. Sort correctness, monotonicity
of fixed point bodies and nonempty carriers play no role. -/

namespace KoreLean

namespace Pat

private theorem folded_map {α : Type} (f : Pat → List α → α) (ps : List Pat) :
    foldList f ps = ps.map (fold f) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [foldList, List.map_cons, ih]

theorem every_app_iff (f : Pat → Bool) (h : Head) (ps : List Pat) :
    (app h ps).every f = true ↔
      f (app h ps) = true ∧ ∀ p ∈ ps, p.every f = true := by
  simp only [every, fold, folded_map, Bool.and_eq_true, List.all_eq_true,
    List.forall_mem_map, id_eq]

mutual
  theorem every_implies {f g : Pat → Bool} (h : ∀ p, f p = true → g p = true)
      (p : Pat) (hp : p.every f = true) : p.every g = true := by
    cases p with
    | app a ps =>
      obtain ⟨root, args⟩ := (every_app_iff f a ps).mp hp
      exact (every_app_iff g a ps).mpr ⟨h _ root, every_implies_args h ps args⟩
    | un _ _ p | test _ _ _ p | bind _ _ _ p =>
      simp only [every, fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hp ⊢
      exact ⟨h _ hp.1, every_implies h p hp.2⟩
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [every, fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hp ⊢
      exact ⟨h _ hp.1, every_implies h p hp.2.1, every_implies h q hp.2.2⟩
    | var _ | top _ | bot _ | dv _ _ | lit _ =>
      simp only [every, fold, List.all_nil, Bool.and_true] at hp ⊢
      exact h _ hp

  theorem every_implies_args {f g : Pat → Bool} (h : ∀ p, f p = true → g p = true)
      (ps : List Pat) (ok : ∀ p ∈ ps, p.every f = true) :
      ∀ p ∈ ps, p.every g = true := by
    cases ps with
    | nil => exact fun _ hp => False.elim (List.not_mem_nil hp)
    | cons p ps =>
      have hdOk := every_implies h p (ok p (.head _))
      have rest := every_implies_args h ps (fun q hq => ok q (.tail _ hq))
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact hdOk
      · exact rest q mem
end

def binderKind : Pat → Bool
  | .bind b _ x _ => x.isSet == b.fixed
  | _ => true

/-- This check excludes raw trees that bind a variable in the wrong
    component of the valuation, such as an existential over a set variable. -/
def binderKinds (p : Pat) : Bool := p.every binderKind

theorem binderKinds_bind (op : Binder) (s : KSort) (x : Var) (p : Pat) :
    (bind op s x p).binderKinds = true ↔ x.isSet = op.fixed ∧ p.binderKinds = true := by
  simp only [binderKinds, every, fold, binderKind, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, id_eq, beq_iff_eq]

theorem freeVars_bind (op : Binder) (s : KSort) (x : Var) (p : Pat) :
    (bind op s x p).freeVars = p.freeVars.filter (fun y => y != x) := by
  simp only [freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil]

theorem freeVars_app (h : Head) (ps : List Pat) :
    (app h ps).freeVars = (ps.map freeVars).flatten := by
  simp only [freeVars, fold, folded_map]

end Pat

theorem P1.binderKinds_of_nodes {sig : Signature} {params : List String} {p : Pat}
    (hp : p.every (P1.nodeOK sig params) = true) : p.binderKinds = true := by
  refine Pat.every_implies (g := Pat.binderKind) ?_ p hp
  intro q ok
  cases q with
  | bind op s x body =>
    simp only [P1.nodeOK, Bool.and_eq_true] at ok
    exact ok.2.1.1
  | _ => rfl

theorem P1.binderKinds_of_patternOK {sig : Signature} {params : List String} {p : Pat}
    (hp : P1.patternOK sig params p = true) : p.binderKinds = true := by
  simp only [P1.patternOK, Bool.and_eq_true] at hp
  exact P1.binderKinds_of_nodes hp.1.2

namespace Valuation

variable {M : Model} {ρ η : Valuation M} {x : Var} {xs : List Var}

/-- Only the component a variable actually reads is compared. -/
def SameAt (ρ η : Valuation M) (x : Var) : Prop :=
  if x.isSet then ρ.sets x = η.sets x else ρ.elem x = η.elem x

def AgreeOn (ρ η : Valuation M) (xs : List Var) : Prop :=
  ∀ x ∈ xs, ρ.SameAt η x

theorem AgreeOn.under_elem (h : ρ.AgreeOn η (xs.filter (fun y => y != x)))
    (hx : x.isSet = false) (v : M.Val) :
    (ρ.put x v).AgreeOn (η.put x v) xs := by
  intro y hy
  by_cases eq : y = x
  · subst y
    simp [SameAt, hx, put]
  · have old := h y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr eq⟩)
    simpa [SameAt, put, eq] using old

theorem AgreeOn.under_set (h : ρ.AgreeOn η (xs.filter (fun y => y != x)))
    (hx : x.isSet = true) (a : Region M.Val) :
    (ρ.putSet x a).AgreeOn (η.putSet x a) xs := by
  intro y hy
  by_cases eq : y = x
  · subst y
    simp [SameAt, hx, putSet]
  · have old := h y (List.mem_filter.mpr ⟨hy, bne_iff_ne.mpr eq⟩)
    simpa [SameAt, putSet, eq] using old

end Valuation

namespace Model

variable {M : Model}

mutual
  /-- Denotation only reads the free variables of a pattern.
      The fixed point cases equate the operators on every input set. -/
  theorem coincidence (σ : SortEnv) (ρ η : Valuation M) (p : Pat)
      (kind : p.binderKinds = true) (agree : ρ.AgreeOn η p.freeVars) :
      M.denote σ ρ p = M.denote σ η p := by
    cases p with
    | var x =>
      have same := agree x (by simp [Pat.freeVars, Pat.fold])
      cases hx : x.isSet <;> simp [Valuation.SameAt, hx] at same <;>
        simp [denote, hx, same]
    | lit _ | top _ | bot _ | dv _ _ => rfl
    | app h ps =>
      have kinds := ((Pat.every_app_iff Pat.binderKind h ps).mp kind).2
      rw [Pat.freeVars_app] at agree
      have args : ∀ q ∈ ps, ρ.AgreeOn η q.freeVars := by
        intro q hq x hx
        exact agree x (List.mem_flatten.mpr
          ⟨q.freeVars, List.mem_map.mpr ⟨q, hq, rfl⟩, hx⟩)
      simp only [denote, coincidence_args σ ρ η ps kinds args]
    | un _ _ p | test _ _ _ p =>
      simp only [Pat.binderKinds, Pat.every, Pat.fold, Pat.binderKind, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, Bool.true_and] at kind
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at agree
      have same := coincidence σ ρ η p kind agree
      simp only [denote, same]
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [Pat.binderKinds, Pat.every, Pat.fold, Pat.binderKind, List.all_cons,
        List.all_nil, id_eq, Bool.and_true, Bool.true_and, Bool.and_eq_true] at kind
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil,
        List.append_nil] at agree
      change ρ.AgreeOn η (p.freeVars ++ q.freeVars) at agree
      have left := coincidence σ ρ η p kind.1
        (fun x hx => agree x (List.mem_append_left _ hx))
      have right := coincidence σ ρ η q kind.2
        (fun x hx => agree x (List.mem_append_right _ hx))
      simp only [denote, left, right]
    | bind op s x p =>
      obtain ⟨hx, hp⟩ := (Pat.binderKinds_bind op s x p).mp kind
      rw [Pat.freeVars_bind] at agree
      cases op with
      | ex | all =>
        have atValue := fun v : M.Val =>
          coincidence σ (ρ.put x v) (η.put x v) p hp (agree.under_elem hx v)
        simp only [denote, quantify, atValue]
      | mu | nu =>
        have atSet := fun a : Region M.Val =>
          coincidence σ (ρ.putSet x a) (η.putSet x a) p hp (agree.under_set hx a)
        simp only [denote, quantify, atSet]

  theorem coincidence_args (σ : SortEnv) (ρ η : Valuation M) (ps : List Pat)
      (kind : ∀ p ∈ ps, p.binderKinds = true)
      (agree : ∀ p ∈ ps, ρ.AgreeOn η p.freeVars) :
      M.denoteArgs σ ρ ps = M.denoteArgs σ η ps := by
    cases ps with
    | nil => rfl
    | cons p ps =>
      have hdOk := coincidence σ ρ η p (kind p (.head _)) (agree p (.head _))
      have rest := coincidence_args σ ρ η ps
        (fun q hq => kind q (.tail _ hq)) (fun q hq => agree q (.tail _ hq))
      simp only [denoteArgs, hdOk, rest]
end

theorem denote_closed (σ : SortEnv) (ρ η : Valuation M) {p : Pat}
    (kind : p.binderKinds = true) (closed : p.closed = true) :
    M.denote σ ρ p = M.denote σ η p := by
  apply coincidence σ ρ η p kind
  intro x hx
  have empty : p.freeVars = [] := List.isEmpty_iff.mp closed
  rw [empty] at hx
  exact False.elim (List.not_mem_nil hx)

/-- Freshness also justifies eliminating a vacuous element binder once
    nonemptiness of its domain has been established. -/
theorem denote_put_of_fresh (σ : SortEnv) (ρ : Valuation M) {x : Var} {p : Pat}
    (kind : p.binderKinds = true) (fresh : x ∉ p.freeVars) (v : M.Val) :
    M.denote σ (ρ.put x v) p = M.denote σ ρ p := by
  apply coincidence σ _ _ p kind
  intro y hy
  have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
  simp [Valuation.SameAt, Valuation.put, ne]

theorem ignoresSet_of_fresh (σ : SortEnv) (ρ : Valuation M) {x : Var} {p : Pat}
    (kind : p.binderKinds = true) (fresh : x ∉ p.freeVars) : M.IgnoresSet σ ρ x p := by
  intro a
  apply coincidence σ _ _ p kind
  intro y hy
  have ne : y ≠ x := fun eq => fresh (eq ▸ hy)
  simp [Valuation.SameAt, Valuation.putSet, ne]

theorem vacuous_exists (σ : SortEnv) (ρ : Valuation M) (s : KSort) {x : Var} {p : Pat}
    (kind : p.binderKinds = true) (fresh : x ∉ p.freeVars)
    (hne : Inhabits (M.carrier (x.ty.subst σ))) :
    M.denote σ ρ (.bind .ex s x p) = M.denote σ ρ p := by
  funext y
  apply propext
  rw [denote, quantify]
  constructor
  · rintro ⟨v, _, hy⟩
    rw [denote_put_of_fresh σ ρ kind fresh v] at hy
    exact hy
  · intro hy
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, ?_⟩
    rw [denote_put_of_fresh σ ρ kind fresh v]
    exact hy

end Model

theorem P4.iff_diamond_fresh {std : Standard} {req : Request} {q : Pat} {x : Var}
    (setVar : x.isSet = true) (ty : req.signature.result? req.start = some (x.ty.subst KSort.var))
    (kind : q.binderKinds = true) (fresh : x ∉ q.freeVars)
    (typed : ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
      Included (w.M.denotes η req.start) (w.M.carrier (x.ty.subst KSort.var))) :
    P4 std req q ↔
      ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
        Included (w.M.denotes η req.start) (w.M.denotes η (Pat.diamond x q)) :=
  P4.iff_diamond setVar ty (fun _ _ η _ => Model.ignoresSet_of_fresh _ η kind fresh) typed

namespace Pat

mutual
  /-- Each reported free variable was encountered by the bottom-up pass. -/
  theorem every_free {f : Pat → Bool} (p : Pat) (hp : p.every f = true) :
      ∀ x ∈ p.freeVars, f (.var x) = true := by
    intro x hx
    cases p with
    | var v =>
      have eq : x = v := by simpa [freeVars, fold] using hx
      subst x
      simpa [every, fold] using hp
    | app a ps =>
      have args := ((every_app_iff f a ps).mp hp).2
      rw [freeVars_app] at hx
      obtain ⟨vs, hvs, hmem⟩ := List.mem_flatten.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hvs
      exact every_free_args ps args q hq x hmem
    | un _ _ p | test _ _ _ p =>
      simp only [every, fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hp
      simp only [freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil] at hx
      exact every_free p hp.2 x hx
    | bind b s v p =>
      simp only [every, fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hp
      rw [freeVars_bind] at hx
      exact every_free p hp.2 x (List.mem_filter.mp hx).1
    | bin _ _ p q | cmp _ _ _ p q =>
      simp only [every, fold, List.all_cons, List.all_nil, id_eq, Bool.and_true,
        Bool.and_eq_true] at hp
      simp only [freeVars, fold, List.flatten_cons, List.flatten_nil, List.append_nil] at hx
      cases List.mem_append.mp hx with
      | inl mem => exact every_free p hp.2.1 x mem
      | inr mem => exact every_free q hp.2.2 x mem
    | top _ | bot _ | dv _ _ | lit _ => simp [freeVars, fold] at hx

  theorem every_free_args {f : Pat → Bool} (ps : List Pat)
      (hp : ∀ p ∈ ps, p.every f = true) :
      ∀ p ∈ ps, ∀ x ∈ p.freeVars, f (.var x) = true := by
    cases ps with
    | nil => exact fun _ h => False.elim (List.not_mem_nil h)
    | cons p ps =>
      have headOk := every_free p (hp p (.head _))
      have tailOk := every_free_args ps (fun q hq => hp q (.tail _ hq))
      intro q hq
      rcases List.mem_cons.mp hq with rfl | mem
      · exact headOk
      · exact tailOk q mem
end

end Pat

theorem P1.sortOK_of_free {sig : Signature} {params : List String} {p : Pat}
    (hp : p.every (P1.nodeOK sig params) = true) (x : Var) (hx : x ∈ p.freeVars) :
    sig.sortOK params x.ty = true := by
  have checked := Pat.every_free p hp x hx
  simp only [P1.nodeOK, Bool.and_eq_true] at checked
  exact List.all_eq_true.mp checked.1 x.ty (.head _)

/-- P1 discharges source sorting and the target's binder condition.
    A fresh set variable turns P4 into denotational inclusion. -/
theorem P4.iff_diamond_of_checks {std : Standard} {req : Request} {q : Pat} {x : Var}
    (valid : P1.Answerable req) (out : req.signature.result? req.start = some x.ty)
    (target : P1.patternOK req.signature [] q = true)
    (setVar : x.isSet = true) (fresh : x ∉ q.freeVars) :
    P4 std req q ↔
      ∀ w : Frame, w.Realizes std req → ∀ η : Valuation w.M, η.Sorted w.sig KSort.var →
        Included (w.M.denotes η req.start) (w.M.denotes η (Pat.diamond x q)) := by
  have ty : req.signature.result? req.start = some (x.ty.subst KSort.var) := by
    rw [KSort.subst_id]
    exact out
  exact P4.iff_diamond_fresh setVar ty (P1.binderKinds_of_patternOK target) fresh
    (fun _ hw _ hη => hw.start_sorted valid ty hη)

end KoreLean
