import KoreLean.Proofs.Monotone.Order

namespace KoreLean.Model

variable {M : Model}

private theorem equal_regions {α : Type} {a b : Region α}
    (ab : Included a b) (ba : Included b a) : a = b :=
  funext fun z => propext ⟨ab z, ba z⟩

private theorem test_included {a s : KSort} (op : TestOp) {p q : Region M.Val}
    (h : Included p q) : Included (M.testRegion a s op p) (M.testRegion a s op q) := by
  cases op with
  | ceil =>
    rintro z ⟨hz, y, hy⟩
    exact ⟨hz, y, h y hy⟩
  | floor =>
    rintro z ⟨hz, all⟩
    exact ⟨hz, fun y hy => h y (all y hy)⟩

mutual
  /-- Inclusion for either polarity, in every model and sort environment.
      The proof reverses the valuation order in antitone positions. -/
  theorem included_of_polarity (σ : SortEnv) (x : Var) (up : Bool)
      (ρ η : Valuation M) (p : Pat) (order : Valuation.Ordered x up ρ η)
      (ok : (p.polarity x).permits up = true) :
      Included (M.denote σ ρ p) (M.denote σ η p) := by
    cases p with
    | var y => exact order.var σ y ok
    | lit _ | top _ | bot _ | dv _ _ => exact fun _ hz => hz
    | app h ps =>
      rw [Pat.polarity] at ok
      have args := args_included_of_polarity σ x up ρ η ps order ok
      simp only [denote]
      rintro z ⟨ys, values, rel⟩
      exact ⟨ys, args ys values, rel⟩
    | test op a s p =>
      rw [Pat.polarity] at ok
      exact test_included (M := M) (a := a.subst σ) (s := s.subst σ) op
        (included_of_polarity σ x up ρ η p order ok)
    | un op s p =>
      cases op with
      | neg =>
        simp only [denote, unary]
        rw [Pat.polarity, Polarity.permits_flip] at ok
        have rev := included_of_polarity σ x (!up) η ρ p order.swap ok
        exact fun z hz => ⟨hz.1, fun h => hz.2 (rev z h)⟩
      | next =>
        simp only [denote, unary]
        rw [Pat.polarity] at ok
        have ih := included_of_polarity σ x up ρ η p order ok
        rintro z ⟨y, step, h⟩
        exact ⟨y, step, ih y h⟩
    | bin op s p q =>
      cases op with
      | conj =>
        simp only [denote, binary]
        rw [Pat.polarity, Polarity.permits_meet] at ok
        have left := included_of_polarity σ x up ρ η p order ok.1
        have right := included_of_polarity σ x up ρ η q order ok.2
        exact fun z hz => ⟨left z hz.1, right z hz.2⟩
      | disj =>
        simp only [denote, binary]
        rw [Pat.polarity, Polarity.permits_meet] at ok
        have left := included_of_polarity σ x up ρ η p order ok.1
        have right := included_of_polarity σ x up ρ η q order ok.2
        exact fun z hz => Or.imp (left z) (right z) hz
      | imp =>
        simp only [denote, binary]
        rw [Pat.polarity, Polarity.permits_meet, Polarity.permits_flip] at ok
        have left := included_of_polarity σ x (!up) η ρ p order.swap ok.1
        have right := included_of_polarity σ x up ρ η q order ok.2
        exact fun z hz => ⟨hz.1, fun h => right z (hz.2 (left z h))⟩
      | rewrites =>
        simp only [denote, binary, unary]
        rw [Pat.polarity, Polarity.permits_meet, Polarity.permits_flip] at ok
        have left := included_of_polarity σ x (!up) η ρ p order.swap ok.1
        have right := included_of_polarity σ x up ρ η q order ok.2
        intro z hz
        refine ⟨hz.1, ?_⟩
        intro h
        obtain ⟨y, step, hy⟩ := hz.2 (left z h)
        exact ⟨y, step, right y hy⟩
      | iff =>
        simp only [Pat.polarity, Polarity.permits_invariant, Polarity.permits_meet] at ok
        have left := equal_regions (included_of_polarity σ x up ρ η p order ok.1.1)
          (included_of_polarity σ x (!up) η ρ p order.swap ok.2.1)
        have right := equal_regions (included_of_polarity σ x up ρ η q order ok.1.2)
          (included_of_polarity σ x (!up) η ρ q order.swap ok.2.2)
        rw [denote, denote, left, right]
        exact fun _ h => h
    | cmp op a s p q =>
      cases op with
      | mem =>
        simp only [denote]
        rw [Pat.polarity, Polarity.permits_meet] at ok
        have left := included_of_polarity σ x up ρ η p order ok.1
        have right := included_of_polarity σ x up ρ η q order ok.2
        rintro z ⟨hz, y, hy, hy'⟩
        exact ⟨hz, y, left y hy, right y hy'⟩
      | eq =>
        simp only [Pat.polarity, Polarity.permits_invariant, Polarity.permits_meet] at ok
        have left := equal_regions (included_of_polarity σ x up ρ η p order ok.1.1)
          (included_of_polarity σ x (!up) η ρ p order.swap ok.2.1)
        have right := equal_regions (included_of_polarity σ x up ρ η q order ok.1.2)
          (included_of_polarity σ x (!up) η ρ q order.swap ok.2.2)
        rw [denote, denote, left, right]
        exact fun _ h => h
    | bind b s y p =>
      cases b with
      | ex =>
        simp only [denote, quantify]
        simp [Pat.polarity, Binder.fixed] at ok
        rintro z ⟨v, hv, h⟩
        exact ⟨v, hv, included_of_polarity σ x up (ρ.put y v) (η.put y v) p
          (order.put y v) ok z h⟩
      | all =>
        simp only [denote, quantify]
        simp [Pat.polarity, Binder.fixed] at ok
        exact fun z hz => ⟨hz.1, fun v hv =>
          included_of_polarity σ x up (ρ.put y v) (η.put y v) p
            (order.put y v) ok z (hz.2 v hv)⟩
      | mu =>
        by_cases same : y = x
        · subst y
          simp only [denote, quantify, order.shadow]
          exact fun _ h => h
        · simp [Pat.polarity, Binder.fixed, same] at ok
          simp only [denote, quantify]
          apply Fix.least_mono
          intro a z hz
          let inside := fun v => M.carrier (y.ty.subst σ) v ∧ a v
          exact ⟨hz.1, included_of_polarity σ x up (ρ.putSet y inside) (η.putSet y inside)
            p (order.putSet y inside) ok z hz.2⟩
      | nu =>
        by_cases same : y = x
        · subst y
          simp only [denote, quantify, order.shadow]
          exact fun _ h => h
        · simp [Pat.polarity, Binder.fixed, same] at ok
          simp only [denote, quantify]
          apply Fix.greatest_mono
          intro a z hz
          let inside := fun v => M.carrier (y.ty.subst σ) v ∧ a v
          exact ⟨hz.1, included_of_polarity σ x up (ρ.putSet y inside) (η.putSet y inside)
            p (order.putSet y inside) ok z hz.2⟩

  theorem args_included_of_polarity (σ : SortEnv) (x : Var) (up : Bool)
      (ρ η : Valuation M) (ps : List Pat) (order : Valuation.Ordered x up ρ η)
      (ok : (Pat.polarityArgs x ps).permits up = true) :
      Included (M.denoteArgs σ ρ ps) (M.denoteArgs σ η ps) := by
    cases ps with
    | nil => exact fun _ h => h
    | cons p ps =>
      rw [Pat.polarityArgs, Polarity.permits_meet] at ok
      have hdOk := included_of_polarity σ x up ρ η p order ok.1
      have rest := args_included_of_polarity σ x up ρ η ps order ok.2
      simp only [denoteArgs]
      rintro xs ⟨v, vs, eq, hv, hvs⟩
      exact ⟨v, vs, eq, hdOk v hv, rest vs hvs⟩
end

end KoreLean.Model
