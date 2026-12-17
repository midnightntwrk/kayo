import KoreLean.Proofs.Requirement
import KoreLean.Proofs.Normalize.Basis
import KoreLean.Proofs.Normalize.Traversal

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model}

private theorem topSingleton (b : Basis ctx M) {a : KSort} {p q : Pat}
    (checked : Checked ctx.sig [] a q) (hit : ctx.topSingleton a p q = true)
    {ρ : Valuation M} (sorted : ρ.Sorted ctx.sig KSort.var) :
    ¬ SameRegion (M.denotes ρ p) (M.denotes ρ q) := by
  simp only [Context.topSingleton,Signature.boolSort,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨rfl,single⟩,domain⟩ := hit
  obtain ⟨z,unique⟩ := b.single ρ sorted q checked.2 single
  intro same
  have collapse {d : Builtin.Domain} (r : Builtin.Representation d M a) (x y : d.Carrier) : x = y := by
    have eq (v : d.Carrier) : r.encode v = z := by
      apply (unique _).mp
      apply (same _).mp
      rw [Model.denotes,Model.denote,KSort.subst_id,r.carrier]
      exact ⟨v,rfl⟩
    exact r.injective _ _ ((eq x).trans (eq y).symm)
  rcases domain with h|h
  · obtain ⟨r⟩ := b.scalars.bools a (b.sort _ _ checked) h
    exact Bool.false_ne_true (collapse r false true)
  · obtain ⟨r⟩ := b.scalars.texts a (b.sort _ _ checked) h
    exact (by decide : ("" : String) ≠ "x") (collapse r "" "x")

theorem logicRoot (b : Basis ctx M) : Preserves ctx.sig M ctx.logicRoot := by
  intro s raw hp
  unfold Context.logicRoot
  split
  next a u p q =>
    have us : u = s := Option.some.inj hp.1
    subst u
    split
    next hit =>
      apply retain hp
      intro ρ sorted
      funext z
      apply propext
      refine ⟨fun h => ?_,False.elim⟩
      rcases Bool.or_eq_true_iff.mp hit with l|r
      · exact topSingleton b hp.compare.2 l sorted h.2
      · exact topSingleton b hp.compare.1 r sorted (fun v => (h.2 v).symm)
    · exact .refl hp
  next u p =>
    split
    next t hit =>
      apply retain hp
      intro ρ _
      exact (Plain.flip_denote (Plain.boolModel b.scalars.bools) hit).symm
    · exact .refl hp
  next u p q =>
    split
    next h =>
      apply retain hp
      intro ρ _
      funext z
      exact propext ⟨And.left,fun hit => ⟨hit,Plain.absorbs_disj h z hit⟩⟩
    split
    next h =>
      apply retain hp
      intro ρ _
      funext z
      exact propext ⟨And.right,fun hit => ⟨Plain.absorbs_disj h z hit,hit⟩⟩
    · exact .refl hp
  next u p q =>
    split
    next h =>
      apply retain hp
      intro ρ _
      funext z
      exact propext ⟨Or.rec id (Plain.absorbs_conj h z),Or.inl⟩
    split
    next h =>
      apply retain hp
      intro ρ _
      funext z
      exact propext ⟨Or.rec (Plain.absorbs_conj h z) id,Or.inr⟩
    · exact .refl hp
  next u p q =>
    split
    next same =>
      have eq : p = q := eq_of_beq same
      subst eq
      apply retain hp
      intro ρ _
      funext z
      apply propext
      change (M.carrier (u.subst KSort.var) z ∧ (M.denotes ρ p z ↔ M.denotes ρ p z)) ↔
        M.carrier (u.subst KSort.var) z
      exact ⟨fun h => h.1, fun h => ⟨h, Iff.rfl⟩⟩
    next =>
      split
      next empty =>
        cases p <;> simp only [isBot, Bool.false_eq_true] at empty
        apply retain hp
        intro ρ _
        funext z
        apply propext
        change (M.carrier (u.subst KSort.var) z ∧ (False ↔ M.denotes ρ q z)) ↔
          (M.carrier (u.subst KSort.var) z ∧ ¬ M.denotes ρ q z)
        exact ⟨fun h => ⟨h.1, fun hq => h.2.mpr hq⟩, fun h => ⟨h.1, False.elim, h.2⟩⟩
      next =>
        split
        next empty =>
          cases q <;> simp only [isBot, Bool.false_eq_true] at empty
          apply retain hp
          intro ρ _
          funext z
          apply propext
          change (M.carrier (u.subst KSort.var) z ∧ (M.denotes ρ p z ↔ False)) ↔
            (M.carrier (u.subst KSort.var) z ∧ ¬ M.denotes ρ p z)
          exact ⟨fun h => ⟨h.1, h.2.mp⟩, fun h => ⟨h.1, h.2, False.elim⟩⟩
        next =>
          have us : u = s := Option.some.inj hp.1
          subst u
          split
          next full =>
            rw [eq_of_beq full] at hp ⊢
            apply retain hp
            intro ρ sorted
            funext z
            apply propext
            have inside := (b.sorted sorted hp.binary.2).inside z
            exact ⟨fun h => h.2.mp h.1, fun h => ⟨inside h,fun _ => h,inside⟩⟩
          split
          next full =>
            rw [eq_of_beq full] at hp ⊢
            apply retain hp
            intro ρ sorted
            funext z
            apply propext
            have inside := (b.sorted sorted hp.binary.1).inside z
            exact ⟨fun h => h.2.mpr h.1, fun h => ⟨inside h,inside,fun _ => h⟩⟩
          · exact .refl hp
  next a u t =>
    split
    next same =>
      have eq : t = a := eq_of_beq same
      subst eq
      apply retain hp
      intro ρ _
      funext z
      apply propext
      change (M.carrier (u.subst KSort.var) z ∧
          Included (M.carrier (t.subst KSort.var)) (M.carrier (t.subst KSort.var))) ↔
        M.carrier (u.subst KSort.var) z
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ hy => hy⟩⟩
    · exact .refl hp
  next a u t p =>
    split
    next ok =>
      obtain ⟨same, inh⟩ := Bool.and_eq_true_iff.mp ok
      have eq : t = a := eq_of_beq same
      subst eq
      have us : u = s := Option.some.inj hp.1
      subst us
      have inner := hp.test.unary
      apply retain hp
      intro ρ sorted
      obtain ⟨y, hy⟩ := b.inhabited ρ sorted p inner.2 inh
      have inside := b.model.of_every p t inner.2 inner.1 ρ sorted y hy
      funext z
      apply propext
      change (M.carrier (u.subst KSort.var) z ∧ Included (M.carrier (t.subst KSort.var))
          (fun v => M.carrier (t.subst KSort.var) v ∧ ¬ M.denotes ρ p v)) ↔ False
      refine ⟨fun h => ?_, False.elim⟩
      exact (h.2 y (by rw [KSort.subst_id]; exact inside)).2 hy
    · exact .refl hp
  next u x t =>
    split
    next same =>
      have eq : t = u := eq_of_beq same
      subst eq
      apply retain hp
      intro ρ _
      funext z
      apply propext
      change (M.carrier (t.subst KSort.var) z ∧
          ∀ v, M.carrier (x.ty.subst KSort.var) v → M.carrier (t.subst KSort.var) z) ↔
        M.carrier (t.subst KSort.var) z
      exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => h⟩⟩
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
