import KoreLean.Interpreter.Ground
import KoreLean.Proofs.SortIdentity

/-! Constructor trees have one value, independent of the choice of rule
    valuation and sort environment. This does not follow from a bare
    symbol name or from the syntax of an application. -/

namespace KoreLean.Exec.Ground

structure Basis (sig : Signature) (w : Frame) : Prop where
  sorted : w.M.Sorted sig
  laws : AttributeLaws sig w.choice w.M
  clear : unopposed sig = true
  count : w.choice Point.cardinality.key = "one-value"

variable {sig : Signature} {w : Frame} {s : KSort} {ts : List KSort}
  {h : Head} {ps : List Pat}

theorem decompose (ok : tree sig s (.app h ps) = true) :
    ∃ args, sig.profile? h = some (args, s) ∧ declared sig h args s = true ∧
      trees sig args ps = true := by
  rw [tree] at ok
  cases profile : sig.profile? h with
  | none => simp [profile] at ok
  | some pair =>
    obtain ⟨args, t⟩ := pair
    simp only [profile, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨rfl, valid, children⟩ := ok
    refine ⟨args, ?_, valid, children⟩
    first | rfl | exact profile

structure HeadFacts (sig : Signature) (w : Frame) (h : Head) (ts : List KSort)
    (s : KSort) : Prop where
  mono : h.sorts = []
  ctor : isConstructor sig ⟨h, ts, s⟩
  function : w.M.Functional ⟨h, ts, s⟩
  sorted : w.M.HasProfile h ts s

theorem HeadFacts.fixed (f : HeadFacts sig w h ts s) (σ : SortEnv) : h.subst σ = h := by
  exact Head.subst_ground σ h (by simp [f.mono])

theorem Basis.head (b : Basis sig w) (profile : sig.profile? h = some (ts,s))
    (ok : declared sig h ts s = true) : HeadFacts sig w h ts s := by
  unfold declared at ok
  obtain ⟨d, hd, valid⟩ := List.any_eq_true.mp ok
  obtain ⟨params, mono, ctor, term, op⟩ := of_decide_eq_true valid
  have ground : h.sorts.all (sig.sortOK []) = true := by simp [mono]
  have decl : Declared sig d ⟨h, ts, s⟩ := by
    refine ⟨hd, ?_, ground, ?_⟩
    · change h.sorts.length = d.params.length
      simp only [mono, params, List.length_nil]
    · change (⟨h, ts, s⟩ : Operation) = d.operation h.sorts
      rw [mono]
      exact op
  exact ⟨mono, ⟨d, decl, ctor⟩, b.laws.ctorCount d _ decl term b.count,
    b.sorted.symbols _ _ _ profile ground⟩

def Value (M : Model) (p : Pat) (z : M.Val) : Prop :=
  ∀ (σ : SortEnv) (ρ : Valuation M) (a : M.Val), M.denote σ ρ p a ↔ a = z

def Values (M : Model) (ps : List Pat) (zs : List M.Val) : Prop :=
  ∀ (σ : SortEnv) (ρ : Valuation M) (xs : List M.Val), M.denoteArgs σ ρ ps xs ↔ xs = zs

mutual
  theorem value (b : Basis sig w) (s : KSort) (p : Pat) (ok : tree sig s p = true) :
      ∃ z, w.M.carrier s z ∧ Value w.M p z := by
    cases p with
    | app h ps =>
      obtain ⟨ts, profile, declaredHead, children⟩ := decompose ok
      have f := b.head profile declaredHead
      obtain ⟨zs, typed, vals⟩ := values b ts ps children
      obtain ⟨z, hz, one⟩ := w.M.functional_unique f.function typed
      refine ⟨z, f.sorted zs typed z hz, ?_⟩
      intro σ ρ a
      rw [Model.denote, f.fixed σ]
      constructor
      · rintro ⟨xs, hx, rel⟩
        rw [(vals σ ρ xs).mp hx] at rel
        exact one a rel
      · rintro rfl
        exact ⟨zs, (vals σ ρ zs).mpr rfl, hz⟩
    | _ => simp [tree] at ok

  theorem values (b : Basis sig w) (ts : List KSort) (ps : List Pat)
      (ok : trees sig ts ps = true) :
      ∃ zs, w.M.TypedArgs ts zs ∧ Values w.M ps zs := by
    cases ps with
    | nil =>
      cases ts with
      | nil => exact ⟨[], trivial, fun _ _ _ => Iff.rfl⟩
      | cons => simp [trees] at ok
    | cons p ps =>
      cases ts with
      | nil => simp [trees] at ok
      | cons s ts =>
        rw [trees, Bool.and_eq_true] at ok
        obtain ⟨z, hz, v⟩ := value b s p ok.1
        obtain ⟨zs, hzs, vs⟩ := values b ts ps ok.2
        refine ⟨z :: zs, ⟨hz, hzs⟩, ?_⟩
        intro σ ρ xs
        rw [Model.denoteArgs]
        constructor
        · rintro ⟨a, as', rfl, ha, has⟩
          rw [(v σ ρ a).mp ha, (vs σ ρ as').mp has]
        · rintro rfl
          exact ⟨z, zs, rfl, (v σ ρ z).mpr rfl, (vs σ ρ zs).mpr rfl⟩
end

theorem typed_args (b : Basis sig w) {σ : SortEnv} {ρ : Valuation w.M}
    {xs : List w.M.Val} (ok : trees sig ts ps = true)
    (hx : w.M.denoteArgs σ ρ ps xs) : w.M.TypedArgs ts xs := by
  obtain ⟨zs, typed, vals⟩ := values b ts ps ok
  rw [(vals σ ρ xs).mp hx]
  exact typed

end KoreLean.Exec.Ground
