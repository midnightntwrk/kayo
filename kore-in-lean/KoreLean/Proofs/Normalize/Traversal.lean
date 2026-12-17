import KoreLean.Proofs.Sweep.Expand
import KoreLean.Proofs.FreeVars
import KoreLean.Proofs.Monotone

namespace KoreLean.Exec.Normalize
open Guards

/-- Local replacement contract. Equality must hold for every sorted
    valuation, including the ones introduced under a binder. -/
structure Replaces (sig : Signature) (M : Model) (s : KSort) (p q : Pat) : Prop where
  checked : Checked sig [] s q
  support : ∀ x ∈ q.freeVars, x ∈ p.freeVars
  meaning : ∀ ρ : Valuation M, ρ.Sorted sig KSort.var → M.denotes ρ p = M.denotes ρ q

def Preserves (sig : Signature) (M : Model) (f : Pat → Pat) : Prop :=
  ∀ s p, Checked sig [] s p → Replaces sig M s p (f p)

variable {sig : Signature} {M : Model} {s t : KSort} {p q r : Pat}

theorem Replaces.refl (hp : Checked sig [] s p) : Replaces sig M s p p :=
  ⟨hp, fun _ h => h, fun _ _ => rfl⟩

theorem Replaces.trans (h : Replaces sig M s p q) (k : Replaces sig M s q r) :
    Replaces sig M s p r :=
  ⟨k.checked, fun x hx => h.support x (k.support x hx),
    fun ρ sorted => (h.meaning ρ sorted).trans (k.meaning ρ sorted)⟩

theorem Replaces.domain (h : Replaces sig M s p q) (hp : Sweep.Domain sig s p) :
    Sweep.Domain sig s q := by
  refine ⟨h.checked, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
  intro x hx
  have mem := h.support x hx
  rw [hp.free] at mem
  exact List.not_mem_nil mem

theorem retain {ctx : Context} (hp : Checked ctx.sig [] s p)
    (same : ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var → M.denotes ρ p = M.denotes ρ q) :
    Replaces ctx.sig M s p (ctx.retain p q) := by
  unfold Context.retain
  split
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok
    exact ⟨⟨ok.1.1.trans hp.1, ok.1.2⟩, ok.2, same⟩
  · exact .refl hp

theorem Preserves.thenDo {f g : Pat → Pat} (left : Preserves sig M f)
    (right : Preserves sig M g) : Preserves sig M (fun a => g (f a)) :=
  fun s a ha => (left s a ha).trans (right s _ (left s a ha).checked)

theorem Preserves.sources {ctx : Context} {w : Frame} {η : Valuation w.M}
    (h : Preserves w.sig w.M ctx.normalize) (sorted : η.Sorted w.sig KSort.var) :
    Sweep.Normalizes ctx w s η := by
  intro a ha _
  have rep := h s a ha.checked
  exact ⟨rep.domain ha, fun z => by rw [rep.meaning η sorted]⟩

private theorem clip {ρ : Valuation M} (sorted : ρ.Sorted sig KSort.var)
    (v : Var) (a : Region M.Val) :
    (ρ.putSet v (fun z => M.carrier (v.ty.subst KSort.var) z ∧ a z)).Sorted sig KSort.var := by
  intro y ty
  refine ⟨(sorted y ty).1, ?_⟩
  by_cases eq : y = v
  · subst y
    simp only [Valuation.putSet, beq_self_eq_true, ite_true]
    exact fun _ h => h.1
  · simpa [Valuation.putSet, eq] using (sorted y ty).2

theorem Replaces.binder (b : Binder) (v : Var)
    (old : Checked sig [] s (.bind b s v p)) (rep : Replaces sig M s p q) :
    Replaces sig M s (.bind b s v p) (.bind b s v q) := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · have root := P1.checked_node old.2
    have node : P1.nodeOK sig [] (.bind b s v q) = true := by
      simpa only [P1.nodeOK, Pat.localSorts, old.body.1, rep.checked.1] using root
    change (P1.nodeOK sig [] (.bind b s v q) && (q.every (P1.nodeOK sig []) && true)) = true
    rw [node, rep.checked.2] <;> rfl
  · intro x hx
    rw [Pat.freeVars_bind, List.mem_filter] at hx ⊢
    exact ⟨rep.support x hx.1, hx.2⟩
  · intro ρ sorted
    have fixed : M.fixedBody KSort.var ρ v p = M.fixedBody KSort.var ρ v q := by
      funext a z
      have eq := rep.meaning _ (clip sorted v a)
      unfold Model.denotes at eq
      simp only [Model.fixedBody, eq]
    cases b with
    | mu => exact congrArg Fix.least fixed
    | nu => exact congrArg Fix.greatest fixed
    | ex =>
      funext z
      apply propext
      change (∃ u, M.carrier (v.ty.subst KSort.var) u ∧ M.denotes (ρ.put v u) p z) ↔
        ∃ u, M.carrier (v.ty.subst KSort.var) u ∧ M.denotes (ρ.put v u) q z
      constructor
      · rintro ⟨u, hu, body⟩
        exact ⟨u, hu, by rw [← rep.meaning _ (sorted.put (x := v) hu)]; exact body⟩
      · rintro ⟨u, hu, body⟩
        exact ⟨u, hu, by rw [rep.meaning _ (sorted.put (x := v) hu)]; exact body⟩
    | all =>
      funext z
      apply propext
      change (M.carrier (s.subst KSort.var) z ∧ ∀ u, M.carrier (v.ty.subst KSort.var) u →
        M.denotes (ρ.put v u) p z) ↔
        M.carrier (s.subst KSort.var) z ∧ ∀ u, M.carrier (v.ty.subst KSort.var) u →
          M.denotes (ρ.put v u) q z
      constructor
      · rintro ⟨hz, body⟩
        refine ⟨hz, ?_⟩
        intro u hu
        rw [← rep.meaning _ (sorted.put (x := v) hu)]
        exact body u hu
      · rintro ⟨hz, body⟩
        refine ⟨hz, ?_⟩
        intro u hu
        rw [rep.meaning _ (sorted.put (x := v) hu)]
        exact body u hu

end KoreLean.Exec.Normalize

namespace KoreLean.Exec

namespace Guards.Checked

variable {sig : Signature} {s t : KSort} {p q : Pat}

theorem test {o : TestOp} (h : Checked sig [] s (.test o t s p)) :
    Checked sig [] t p := by
  have kids : (P1.nodeOK sig [] (.test o t s p) &&
      (p.every (P1.nodeOK sig []) && true)) = true := h.2
  simp only [Bool.and_eq_true, P1.nodeOK, beq_iff_eq] at kids
  exact ⟨kids.1.2, kids.2.1⟩

theorem compare {o : CompareOp} (h : Checked sig [] s (.cmp o t s p q)) :
    Checked sig [] t p ∧ Checked sig [] t q := by
  have kids : (P1.nodeOK sig [] (.cmp o t s p q) &&
      (p.every (P1.nodeOK sig []) && (q.every (P1.nodeOK sig []) && true))) = true := h.2
  simp only [Bool.and_eq_true, P1.nodeOK, beq_iff_eq] at kids
  exact ⟨⟨kids.1.2.1, kids.2.1⟩, ⟨kids.1.2.2, kids.2.2.1⟩⟩

end Guards.Checked

namespace Normalize.Replaces

open Guards

variable {sig : Signature} {M : Model} {s t : KSort} {p p' q q' : Pat}

theorem unary (o : Unary) (old : Checked sig [] s (.un o s p))
    (a : Replaces sig M s p p') : Replaces sig M s (.un o s p) (.un o s p') := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · have node : P1.nodeOK sig [] (.un o s p') = true := by
      simpa only [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, old.unary.1,
        a.checked.1] using P1.checked_node old.2
    change (P1.nodeOK sig [] (.un o s p') && (p'.every (P1.nodeOK sig []) && true)) = true
    rw [node, a.checked.2] <;> rfl
  · change ∀ x ∈ p'.freeVars ++ [], x ∈ p.freeVars ++ []
    simpa only [List.append_nil] using a.support
  · intro ρ hρ
    exact congrArg (M.unary (s.subst KSort.var) o) (a.meaning ρ hρ)

theorem test (o : TestOp) (old : Checked sig [] s (.test o t s p))
    (a : Replaces sig M t p p') : Replaces sig M s (.test o t s p) (.test o t s p') := by
  refine ⟨⟨rfl, ?_⟩, ?_, ?_⟩
  · have node : P1.nodeOK sig [] (.test o t s p') = true := by
      simpa only [P1.nodeOK, Pat.localSorts, old.test.1, a.checked.1] using P1.checked_node old.2
    change (P1.nodeOK sig [] (.test o t s p') && (p'.every (P1.nodeOK sig []) && true)) = true
    rw [node, a.checked.2] <;> rfl
  · change ∀ x ∈ p'.freeVars ++ [], x ∈ p.freeVars ++ []
    simpa only [List.append_nil] using a.support
  · intro ρ hρ
    exact congrArg (M.testRegion (t.subst KSort.var) (s.subst KSort.var) o) (a.meaning ρ hρ)

private theorem pair {l l' r r' : List Var}
    (a : ∀ x ∈ l', x ∈ l) (b : ∀ x ∈ r', x ∈ r) :
    ∀ x ∈ l' ++ (r' ++ []), x ∈ l ++ (r ++ []) := by
  simp only [List.append_nil, List.mem_append]
  exact fun x h => h.imp (a x) (b x)

theorem binary (o : Binary) (old : Checked sig [] s (.bin o s p q))
    (a : Replaces sig M s p p') (b : Replaces sig M s q q') :
    Replaces sig M s (.bin o s p q) (.bin o s p' q') := by
  refine ⟨⟨rfl, ?_⟩, pair a.support b.support, ?_⟩
  · have node : P1.nodeOK sig [] (.bin o s p' q') = true := by
      simpa only [P1.nodeOK, Pat.localSorts, Pat.annotatedSort?, old.binary.1.1, old.binary.2.1,
        a.checked.1, b.checked.1] using P1.checked_node old.2
    change (P1.nodeOK sig [] (.bin o s p' q') &&
      (p'.every (P1.nodeOK sig []) && (q'.every (P1.nodeOK sig []) && true))) = true
    rw [node, a.checked.2, b.checked.2] <;> rfl
  · intro ρ hρ
    have equal := congr (congrArg (M.binary (s.subst KSort.var) o) (a.meaning ρ hρ)) (b.meaning ρ hρ)
    exact equal

theorem compare (o : CompareOp) (old : Checked sig [] s (.cmp o t s p q))
    (a : Replaces sig M t p p') (b : Replaces sig M t q q') :
    Replaces sig M s (.cmp o t s p q) (.cmp o t s p' q') := by
  refine ⟨⟨rfl, ?_⟩, pair a.support b.support, ?_⟩
  · have node : P1.nodeOK sig [] (.cmp o t s p' q') = true := by
      simpa only [P1.nodeOK, Pat.localSorts, old.compare.1.1, old.compare.2.1,
        a.checked.1, b.checked.1] using P1.checked_node old.2
    change (P1.nodeOK sig [] (.cmp o t s p' q') &&
      (p'.every (P1.nodeOK sig []) && (q'.every (P1.nodeOK sig []) && true))) = true
    rw [node, a.checked.2, b.checked.2] <;> rfl
  · intro ρ hρ
    have equal := congr (congrArg (M.compareRegion (s.subst KSort.var) o) (a.meaning ρ hρ)) (b.meaning ρ hρ)
    exact equal

end Normalize.Replaces
end KoreLean.Exec

namespace KoreLean.Exec.Normalize

open Guards

structure ReplacedArgs (sig : Signature) (M : Model) (ts : List KSort)
    (ps qs : List Pat) : Prop where
  inputs : P1.argumentsOK sig qs ts = true
  checked : ∀ q ∈ qs, q.every (P1.nodeOK sig []) = true
  support : ∀ v ∈ (qs.map Pat.freeVars).flatten, v ∈ (ps.map Pat.freeVars).flatten
  meaning : ∀ ρ : Valuation M, ρ.Sorted sig KSort.var →
    M.denoteArgs KSort.var ρ ps = M.denoteArgs KSort.var ρ qs

variable {sig : Signature} {M : Model} {step : Pat → Pat} {s : KSort}
  {ts : List KSort} {ps qs : List Pat}

theorem ReplacedArgs.cons {p q : Pat} (a : Replaces sig M s p q)
    (b : ReplacedArgs sig M ts ps qs) :
    ReplacedArgs sig M (s :: ts) (p :: ps) (q :: qs) := by
  constructor
  · have rest := b.inputs
    simp only [P1.argumentsOK, Bool.and_eq_true, beq_iff_eq] at rest
    simp only [P1.argumentsOK, List.length_cons, rest.1, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq, a.checked.1]
    exact ⟨True.intro, True.intro, rest.2⟩
  · rw [List.forall_mem_cons]
    exact ⟨a.checked.2, b.checked⟩
  · simp only [List.map_cons, List.flatten_cons, List.mem_append]
    exact fun v h => h.imp (a.support v) (b.support v)
  · intro ρ sorted
    have eq := a.meaning ρ sorted
    unfold Model.denotes at eq
    rw [Model.denoteArgs, Model.denoteArgs, eq, b.meaning ρ sorted]

theorem ReplacedArgs.app (h : Head) (args : ReplacedArgs sig M ts ps qs)
    (profile : sig.profile? h = some (ts, s)) (sorts : h.sorts.all (sig.sortOK []) = true) :
    Replaces sig M s (.app h ps) (.app h qs) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Signature.result?, profile]
    rfl
  · apply (Pat.every_app_iff _ _ _).mpr
    exact ⟨by simp [P1.nodeOK, Pat.localSorts, sorts, profile, args.inputs], args.checked⟩
  · rw [Pat.freeVars_app, Pat.freeVars_app]
    exact args.support
  · intro ρ sorted
    simp only [Model.denotes, Model.denote, args.meaning ρ sorted]

private theorem bottom_app (f : Pat → Pat) (h : Head) (xs : List Pat) :
    (Pat.app h xs).bottomUp f = f (.app h (xs.map (Pat.bottomUp f))) := by
  have map : ∀ (g : Pat → List Pat → Pat) (ys : List Pat),
      Pat.foldList g ys = ys.map (Pat.fold g) := by
    intro g ys
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [Pat.foldList, ih, List.map_cons]
  unfold Pat.bottomUp
  rw [Pat.fold, map]

mutual
  /-- Any local step respecting sort, free variables and denotation is
      safe throughout the tree. No termination of object equations is
      needed to justify the single postorder pass. -/
  theorem traversal {s : KSort} (safe : Preserves sig M step) (p : Pat)
      (hp : Checked sig [] s p) : Replaces sig M s p (p.bottomUp step) := by
    cases p with
    | app h args =>
      obtain ⟨ts, profile, sorts, types, children⟩ := P1.checked_app hp.2 hp.1
      have sub := traversal_args safe args types children
      have app := sub.app h profile sorts
      rw [bottom_app]
      exact app.trans (safe _ _ app.checked)
    | bind b t v p =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have sub := (traversal safe p hp.body).binder b v hp
      exact sub.trans (safe _ _ sub.checked)
    | un op t p =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have sub := Replaces.unary op hp (traversal safe p hp.unary)
      exact sub.trans (safe _ _ sub.checked)
    | bin op t p q =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have sub := Replaces.binary op hp (traversal safe p hp.binary.1) (traversal safe q hp.binary.2)
      exact sub.trans (safe _ _ sub.checked)
    | test op a t p =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have sub := Replaces.test op hp (traversal safe p hp.test)
      exact sub.trans (safe _ _ sub.checked)
    | cmp op a t p q =>
      have eq : t = s := Option.some.inj hp.1
      subst t
      have sub := Replaces.compare op hp (traversal safe p hp.compare.1)
        (traversal safe q hp.compare.2)
      exact sub.trans (safe _ _ sub.checked)
    | var _ | dv _ _ | top _ | bot _ | lit _ => exact safe _ _ hp

  theorem traversal_args {ts : List KSort} (safe : Preserves sig M step) (ps : List Pat)
      (typed : P1.argumentsOK sig ps ts = true)
      (children : ∀ p ∈ ps, p.every (P1.nodeOK sig []) = true) :
      ReplacedArgs sig M ts ps (ps.map (Pat.bottomUp step)) := by
    cases ps with
    | nil =>
      exact ⟨typed, children, fun _ h => h, fun _ _ => rfl⟩
    | cons p ps =>
      cases ts with
      | nil => simp [P1.argumentsOK] at typed
      | cons t ts =>
        obtain ⟨head, rest⟩ := P1.checked_args_cons typed
        have first := traversal safe p (s := t) ⟨head, children _ (.head _)⟩
        exact ReplacedArgs.cons first (traversal_args safe ps rest (fun _ h => children _ (.tail _ h)))
end

theorem Preserves.bottomUp (safe : Preserves sig M step) :
    Preserves sig M (Pat.bottomUp step) :=
  fun _ p hp => traversal safe p hp

end KoreLean.Exec.Normalize
