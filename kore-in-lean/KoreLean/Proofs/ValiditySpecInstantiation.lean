import KoreLean.Proofs.ValiditySpecWeakening

namespace KoreLean

theorem KSort.substList_map (σ : SortEnv) (ss : List KSort) :
    KSort.substList σ ss = ss.map (KSort.subst σ) := by
  induction ss with
  | nil => rfl
  | cons t ts ih => rw [KSort.substList, List.map_cons, ih]

/-- Lookup in a declaration environment commutes with substitution on its
    actual arguments. The length and membership hypotheses exclude fallback
    to a variable with the same spelling in another environment. -/
theorem KSort.inst_subst (σ : SortEnv) {ns : List String} {ss : List KSort} {x : String}
    (length : ns.length = ss.length) (member : x ∈ ns) :
    (KSort.inst ns ss x).subst σ = KSort.inst ns (KSort.substList σ ss) x := by
  induction ns generalizing ss with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons n ns ih =>
    cases ss with
    | nil => simp at length
    | cons s ss =>
      by_cases eq : x = n
      · subst x
        simp [KSort.inst, KSort.substList, List.zip_cons_cons]
      · have tail := ih (ss := ss) (Nat.succ.inj length) ((List.mem_cons.mp member).resolve_left eq)
        simpa [KSort.inst, KSort.substList, List.zip_cons_cons, List.lookup_cons,
          beq_eq_false_iff_ne.mpr eq] using tail

namespace P1.Spec

variable {V : Context} {params : List String} {s : KSort}

theorem WellSorted.parameters (ok : WellSorted V params s) : Parameters params s := by
  unfold WellSorted at ok
  unfold Parameters
  induction ok with
  | var h => exact .var h
  | app _ _ ih => exact .app trivial ih

theorem WellSorted.subst {σ : SortEnv} (ok : WellSorted V params s)
    (env : ∀ x ∈ params, WellSorted V [] (σ x)) : WellSorted V [] (s.subst σ) := by
  unfold WellSorted at ok env ⊢
  induction ok with
  | var h => exact env _ h
  | @app n ss head _ ih =>
    obtain ⟨d, source, name, arity⟩ := head
    rw [KSort.subst, KSort.substList_map]
    refine .app ⟨d, source, name, by rw [List.length_map, arity]⟩ ?_
    rw [List.forall_mem_map]
    exact ih

theorem Parameters.compose (ok : Parameters params s) {ss : List KSort}
    (length : params.length = ss.length) (σ : SortEnv) :
    (s.subst (KSort.inst params ss)).subst σ =
    s.subst (KSort.inst params (KSort.substList σ ss)) := by
  unfold Parameters at ok
  induction ok with
  | var h => exact KSort.inst_subst σ length h
  | @app n ts _ _ ih =>
    simp only [KSort.subst, KSort.substList_map, List.map_map]
    rw [← KSort.substList_map σ ss]
    exact congrArg (KSort.app n) (List.map_congr_left ih)

theorem compose_args {ts ss : List KSort} (ok : ∀ s ∈ ts, Parameters params s)
    (length : params.length = ss.length) (σ : SortEnv) :
    KSort.substList σ (KSort.substList (KSort.inst params ss) ts) =
    KSort.substList (KSort.inst params (KSort.substList σ ss)) ts := by
  simp only [KSort.substList_map, List.map_map]
  rw [← KSort.substList_map σ ss]
  exact List.map_congr_left fun t ht => (ok t ht).compose length σ

def ProfileBounds (V : Context) : Prop :=
  ∀ n d, Symbol V n d →
    Parameters d.params d.result ∧ ∀ t ∈ d.args, Parameters d.params t

theorem WellFormed.profileBounds {d : Definition} (valid : WellFormed d) (root : String) :
    ProfileBounds (d.Visible root) := by
  intro n decl visible
  rcases visible.1 with hs | ⟨l, r, hs⟩
  · exact ⟨(valid.declared_sort hs (s := decl.result) (.head _)).parameters,
      fun t ht => (valid.declared_sort hs (s := t) (.tail _ ht)).parameters⟩
  · exact ⟨(valid.declared_sort hs (s := decl.result) (.head _)).parameters,
      fun t ht => (valid.declared_sort hs (s := t) (.tail _ ht)).parameters⟩

theorem Profile.subst {h : Head} {ts : List KSort} (ok : Profile V h ts s)
    (bounds : ProfileBounds V) (σ : SortEnv) :
    Profile V (h.subst σ) (KSort.substList σ ts) (s.subst σ) := by
  obtain ⟨d, source, arity, rfl, rfl⟩ := ok
  obtain ⟨result, args⟩ := bounds _ _ source
  refine ⟨d, source, ?_, (compose_args args arity σ).symm, (result.compose arity σ).symm⟩
  change d.params.length = (KSort.substList σ h.sorts).length
  rw [KSort.substList_map, List.length_map, arity]

end P1.Spec
end KoreLean
