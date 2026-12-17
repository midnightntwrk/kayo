import KoreLean.Proofs.Ground.Values
import KoreLean.Theory.Plain

namespace KoreLean.Exec.Ground

variable {sig : Signature} {w : Frame} {s : KSort}
  {σ τ : SortEnv} {ρ η : Valuation w.M}

private theorem same_head (b : Basis sig w) {h g : Head} {ts us : List KSort}
    (f : HeadFacts sig w h ts s) (k : HeadFacts sig w g us s)
    {a : w.M.Val} (hf : w.M.Produces ⟨h,ts,s⟩ a) (hk : w.M.Produces ⟨g,us,s⟩ a) :
    h = g := by
  by_cases eq : h.name = g.name
  · have sorts := f.mono.trans k.mono.symm
    exact (show (⟨h.name,h.sorts⟩ : Head) = ⟨g.name,g.sorts⟩ by rw [eq, sorts])
  · exact False.elim (unopposed_apart b.laws b.clear (.of_clear b.clear f.ctor) (.of_clear b.clear k.ctor) eq rfl a hf hk)

/- Equality of two constructor values entails syntactic equality on the
    checked fragment. There is no assumption about arbitrary KORE terms. -/
mutual
  theorem overlap (b : Basis sig w) (t : KSort) (p q : Pat)
      (hp : tree sig t p = true) (hq : tree sig t q = true) (a : w.M.Val)
      (ha : w.M.denote σ ρ p a) (hb : w.M.denote τ η q a) : p = q := by
    cases p with
    | app h ps =>
      cases q with
      | app g qs =>
        obtain ⟨ts, prof, dh, ch⟩ := decompose hp
        obtain ⟨us, prof', dg, cg⟩ := decompose hq
        have f := b.head prof dh
        have k := b.head prof' dg
        rw [Model.denote, f.fixed σ] at ha
        rw [Model.denote, k.fixed τ] at hb
        obtain ⟨xs, hx, rel⟩ := ha
        obtain ⟨ys, hy, rel'⟩ := hb
        have tx := typed_args b ch hx
        have ty := typed_args b cg hy
        have eq := same_head b f k ⟨xs, tx, rel⟩ ⟨ys, ty, rel'⟩
        subst g
        have types : ts = us := congrArg Prod.fst (Option.some.inj (prof.symm.trans prof'))
        subst us
        have inj := b.laws.constructorMono b.clear _ (.of_clear b.clear f.ctor)
        have args := inj xs ys tx ty a rel rel'
        subst ys
        rw [overlap_args b ts ps qs ch cg xs hx hy]
      | _ => simp [tree] at hq
    | _ => simp [tree] at hp

  theorem overlap_args (b : Basis sig w) (ts : List KSort) (ps qs : List Pat)
      (hp : trees sig ts ps = true) (hq : trees sig ts qs = true) (xs : List w.M.Val)
      (ha : w.M.denoteArgs σ ρ ps xs) (hb : w.M.denoteArgs τ η qs xs) : ps = qs := by
    cases ps with
    | nil =>
      cases qs with
      | nil => rfl
      | cons q qs =>
        change xs = [] at ha
        rw [Model.denoteArgs] at hb
        obtain ⟨v, vs, eq, _⟩ := hb
        rw [ha] at eq
        contradiction
    | cons p ps =>
      rw [Model.denoteArgs] at ha
      obtain ⟨a, rest, rfl, head, tail⟩ := ha
      cases qs with
      | nil => rw [Model.denoteArgs] at hb; contradiction
      | cons q qs =>
        cases ts with
        | nil => simp [trees] at hp
        | cons t ts =>
          rw [trees, Bool.and_eq_true] at hp hq
          rw [Model.denoteArgs] at hb
          obtain ⟨u, us, eq, head', tail'⟩ := hb
          obtain ⟨rfl, rfl⟩ := List.cons.inj eq
          rw [overlap b t p q hp.1 hq.1 _ head head',
              overlap_args b ts ps qs hp.2 hq.2 _ tail tail']
end

end KoreLean.Exec.Ground
