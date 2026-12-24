import Spec.Theory
import Spec.TheoryEqns
import Spec.SignatureEqns
import Proofs.Fold
import Equiv.RoundTrip

open KayoSpec KoreLean KoreProofs

set_option linter.unusedSimpArgs false

namespace KoreEquiv

variable {σ τ α β : Type}

theorem run_bind_ok_iff (x : KayoProg σ τ Empty α) (k : α → KayoProg σ τ Empty β)
    (f : σ → Outcome τ) (b : β) :
    (x >>= k).run f = .ok b ↔ ∃ a, x.run f = .ok a ∧ (k a).run f = .ok b := by
  constructor
  · exact run_bind_ok x k f b
  · rintro ⟨a, ha, hb⟩
    rw [run_ok_bind x k f a ha, hb]

theorem run_pure_ok_iff (a b : α) (f : σ → Outcome τ) :
    (pure a : KayoProg σ τ Empty α).run f = .ok b ↔ a = b := by
  rw [KayoProg.run_pure]
  exact ⟨fun h => by cases h; rfl, fun h => by rw [h]⟩

inductive Pairwise₂ (r : α → β → Prop) : List α → List β → Prop where
  | nil : Pairwise₂ r [] []
  | cons {x : α} {y : β} {xs : List α} {ys : List β} :
    r x y → Pairwise₂ r xs ys → Pairwise₂ r (x :: xs) (y :: ys)

theorem run_map_forall₂ (g : α → KayoProg σ τ Empty β) (f : σ → Outcome τ) (xs : List α)
    (acc ys : List β)
    (h : (xs.foldlM (fun acc x => do let e ← g x; pure (acc ++ [e])) acc).run f = .ok ys) :
    ∃ zs, ys = acc ++ zs ∧ Pairwise₂ (fun x z => (g x).run f = .ok z) xs zs := by
  induction xs generalizing acc with
  | nil =>
    cases h
    exact ⟨[], (List.append_nil _).symm, .nil⟩
  | cons x xs ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := run_bind_ok _ _ _ _ h
    obtain ⟨z, hz, h3⟩ := run_bind_ok _ _ _ _ h1
    cases h3
    obtain ⟨zs, rfl, hzs⟩ := ih _ h2
    exact ⟨z :: zs, by rw [List.append_assoc]; rfl, .cons hz hzs⟩

theorem lookup_sort_sound (name : String) (fb : KoreSort) :
    ∀ (k : Nat) (qs : List String) (xs : List KoreSort) (r : KoreSort),
      __kayo_fn_lookup_sort_fuel k qs xs name fb = .ok r →
      toSort r = ((qs.zip (toSorts xs)).lookup name).getD (toSort fb) := by
  intro k
  induction k with
  | zero => intro qs xs r h; cases h
  | succ k ih =>
    intro qs xs r h
    rw [lookup_sort_succ] at h
    match qs, xs with
    | [], _ => cases h; rfl
    | _ :: _, [] => cases h; rfl
    | q :: qs, x :: xs =>
      simp only [__kayo_body_lookup_sort] at h
      by_cases hq : q = name
      · subst hq
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases h
        simp [toSorts]
      · have hne : (q == name) = false := by simpa using hq
        have hne' : (name == q) = false := by simpa using fun e => hq e.symm
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        rw [lookup_sort_request_run] at h
        rw [ih qs xs r h]
        simp [toSorts, List.lookup, hne']

theorem subst_sort_sound (ps : List String) (xs : List KoreSort) :
    ∀ (k : Nat) (s r : KoreSort), __kayo_fn_subst_sort_fuel k ps xs s = .ok r →
      toSort r = (toSort s).subst (KSort.inst ps (toSorts xs)) := by
  intro k
  induction k with
  | zero => intro s r h; cases h
  | succ k ih =>
    intro s r h
    rw [subst_sort_succ] at h
    cases s with
    | Var n =>
      simp only [__kayo_body_subst_sort, KayoProg.run_lift] at h
      rw [lookup_sort_sound n (.Var n) _ ps xs r h]
      rfl
    | App n ss =>
      simp only [__kayo_body_subst_sort, run_bind_ok_iff, run_pure_ok_iff, exists_eq_left'] at h
      obtain ⟨c, hc, rfl⟩ := h
      obtain ⟨zs, rfl, hzs⟩ := run_map_forall₂ (fun t => __kayo_req_subst_sort ps xs t) _ _ _ _ hc
      have : toSorts c = KSort.substList (KSort.inst ps (toSorts xs)) (toSorts ss) := by
        clear hc
        induction hzs with
        | nil => rfl
        | cons hz _ ihz =>
          rw [subst_sort_request_run] at hz
          simp only [toSorts, KSort.substList, ih _ _ hz, ihz]
      simp [toSort, KSort.subst, this]

/-- Covers runs that end within their fuel.
    A `.timeout` or `.refused` run of `subst_sort` relates to nothing. -/
theorem subst_sort_agrees {ps : List String} {xs : List KoreSort} {s r : KoreSort}
    (h : __kayo_fn_subst_sort ps xs s = .ok r) :
    toSort r = (toSort s).subst (KSort.inst ps (toSorts xs)) :=
  subst_sort_sound ps xs _ s r h

theorem toSorts_pairwise {r : KoreSort → KoreSort → Prop} {env : SortEnv}
    {ss zs : List KoreSort} (h : Pairwise₂ r ss zs)
    (hr : ∀ s z, r s z → toSort z = (toSort s).subst env) :
    toSorts zs = KSort.substList env (toSorts ss) := by
  induction h with
  | nil => rfl
  | cons hz _ ih => simp only [toSorts, KSort.substList, hr _ _ hz, ih]

theorem toPats_pairwise {r : KorePattern → KorePattern → Prop} {env : SortEnv}
    {ks zs : List KorePattern} (h : Pairwise₂ r ks zs)
    (hr : ∀ k z q, r k z → toPat k = some q → toPat z = some (q.instantiate env)) :
    ∀ qs, toPats ks = some qs → toPats zs = some (Pat.substList env (fun _ => none) qs) := by
  induction h with
  | nil => intro qs hqs; cases hqs; rfl
  | cons hz _ ih =>
    intro qs hqs
    obtain ⟨a, as', rfl, ha, has⟩ := toPats_cons_some hqs
    simp [toPats, hr _ _ _ hz ha, ih _ has, Pat.substList, Pat.instantiate]

theorem subst_sort_pat_sound (ps : List String) (xs : List KoreSort) :
    ∀ (k : Nat) (p r : KorePattern) (q : Pat), toPat p = some q →
      __kayo_fn_subst_sort_pat_fuel k ps xs p = .ok r →
      toPat r = some (q.instantiate (KSort.inst ps (toSorts xs))) := by
  intro k
  induction k with
  | zero => intro p r q _ h; cases h
  | succ k ih =>
    intro p r q hq h
    rw [subst_sort_pat_succ] at h
    match p, hq, h with
    | .StrLit t, hq, h => cases hq; cases h; rfl
    | .LeftAssoc _, hq, _ => cases hq
    | .RightAssoc _, hq, _ => cases hq
    | .ElemVar (.ElemVar n s), hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
      cases hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        subst_sort_agrees ha]
    | .SetVar (.SetVar n s), hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := h
      cases hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        subst_sort_agrees ha]
    | .Top s, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, rfl⟩ := h
      cases hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        subst_sort_agrees ha]
    | .Bottom s, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, rfl⟩ := h
      cases hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        subst_sort_agrees ha]
    | .Dv s t, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, rfl⟩ := h
      cases hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        subst_sort_agrees ha]
    | .Not s x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha]
    | .Next s x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha]
    | .Ceil s t x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha, subst_sort_agrees ha']
    | .Floor s t x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, a', ha', b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha, subst_sort_agrees ha']
    | .Exists s (.ElemVar n t) x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, _, ⟨a', ha', rfl⟩, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha, subst_sort_agrees ha']
    | .Forall s (.ElemVar n t) x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, _, ⟨a', ha', rfl⟩, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha, subst_sort_agrees ha']
    | .Mu (.SetVar n t) x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha]
    | .Nu (.SetVar n t) x, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := h
      simp only [toPat, Option.map_eq_some_iff] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq' hb, subst_sort_agrees ha]
    | .Implies s x y, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
      simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq₁ hb, ih _ _ _ hq₂ hc, subst_sort_agrees ha]
    | .Iff s x y, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
      simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq₁ hb, ih _ _ _ hq₂ hc, subst_sort_agrees ha]
    | .Rewrites s x y, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
      simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq₁ hb, ih _ _ _ hq₂ hc, subst_sort_agrees ha]
    | .Equals s t x y, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, a', ha', b, hb, c, hc, rfl⟩ := h
      simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq₁ hb, ih _ _ _ hq₂ hc, subst_sort_agrees ha, subst_sort_agrees ha']
    | .In s t x y, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, a', ha', b, hb, c, hc, rfl⟩ := h
      simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hq
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
      simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
        ih _ _ _ hq₁ hb, ih _ _ _ hq₂ hc, subst_sort_agrees ha, subst_sort_agrees ha']
    | .And s ys, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, d, hd, rfl⟩ := h
      obtain ⟨_, rfl, hds⟩ := run_map_forall₂ (fun x => __kayo_req_subst_sort_pat ps xs x) _ _ _ _ hd
      rw [toPat] at hq
      split at hq
      next q₁ q₂ hqs =>
        cases hq
        have hargs := toPats_pairwise hds (fun k z q hz hk =>
          ih _ _ _ hk (by simpa only [subst_sort_pat_request_run] using hz)) _ hqs
        simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
          hargs, subst_sort_agrees ha]
      next => cases hq
    | .Or s ys, hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨a, ha, d, hd, rfl⟩ := h
      obtain ⟨_, rfl, hds⟩ := run_map_forall₂ (fun x => __kayo_req_subst_sort_pat ps xs x) _ _ _ _ hd
      rw [toPat] at hq
      split at hq
      next q₁ q₂ hqs =>
        cases hq
        have hargs := toPats_pairwise hds (fun k z q hz hk =>
          ih _ _ _ hk (by simpa only [subst_sort_pat_request_run] using hz)) _ hqs
        simp [toPat, toPats, toElemVar, toSetVar, Var.subst, Pat.instantiate, Pat.subst, Pat.substList,
          hargs, subst_sort_agrees ha]
      next => cases hq
    | .App (.App f ss args), hq, h =>
      simp only [__kayo_body_subst_sort_pat, run_bind_ok_iff, run_pure_ok_iff,
        KayoProg.run_lift, subst_sort_pat_request_run, exists_eq_left'] at h
      obtain ⟨_, ⟨c, hc, d, hd, rfl⟩, rfl⟩ := h
      obtain ⟨_, rfl, hcs⟩ := run_map_forall₂
        (fun s => KayoBody.lift (__kayo_fn_subst_sort ps xs s)) _ _ _ _ hc
      obtain ⟨_, rfl, hds⟩ := run_map_forall₂ (fun x => __kayo_req_subst_sort_pat ps xs x) _ _ _ _ hd
      have hsorts := toSorts_pairwise hcs (fun s z hz =>
        subst_sort_agrees (by simpa only [KayoProg.run_lift] using hz))
      simp only [toPat, toApp, Option.map_eq_some_iff] at hq
      obtain ⟨qs, hqs, rfl⟩ := hq
      have hargs := toPats_pairwise hds (fun k z q hz hk =>
        ih _ _ _ hk (by simpa only [subst_sort_pat_request_run] using hz)) _ hqs
      simp [toPat, toApp, Pat.instantiate, Pat.subst, Head.subst, hargs, hsorts]

/-- Covers runs that end within their fuel.
    A `.timeout` or `.refused` run of `subst_sort_pat` relates to nothing. -/
theorem subst_sort_pat_agrees {ps : List String} {xs : List KoreSort} {p r : KorePattern}
    {q : Pat} (hq : RelPattern p q) (h : __kayo_fn_subst_sort_pat ps xs p = .ok r) :
    RelPattern r (q.instantiate (KSort.inst ps (toSorts xs))) :=
  subst_sort_pat_sound ps xs _ p r q hq h

/-- info: 'KoreEquiv.subst_sort_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subst_sort_agrees

/-- info: 'KoreEquiv.subst_sort_pat_agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subst_sort_pat_agrees

end KoreEquiv
