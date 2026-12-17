import KoreLean.Proofs.Normalize.Quantified

namespace KoreLean.Exec.Normalize

open Guards

variable {ctx : Context} {M : Model} {s : KSort} {ρ : Valuation M} {p q : Pat}

/-- A replacement that passes the check may use that it is checked. -/
theorem retain_checked (hp : Checked ctx.sig [] s p)
    (same : Checked ctx.sig [] s q → ∀ ρ : Valuation M, ρ.Sorted ctx.sig KSort.var →
      M.denotes ρ p = M.denotes ρ q) :
    Replaces ctx.sig M s p (ctx.retain p q) := by
  unfold Context.retain
  split
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at ok
    have checked : Checked ctx.sig [] s q := ⟨ok.1.1.trans hp.1, ok.1.2⟩
    exact ⟨checked, ok.2, same checked⟩
  · exact .refl hp

private theorem liftArg_spec {a m : Pat} {u : KSort}
    (hit : ctx.liftArg? p = some (a, u, m)) :
    ∃ t, p = .bin .conj t a (.test .ceil u t m) ∧ ctx.sig.result? a = some t := by
  unfold Context.liftArg? at hit
  split at hit
  next t a' u' v m' =>
    split at hit
    next ok =>
      cases hit
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨rfl, result⟩ := ok
      exact ⟨t, rfl, result⟩
    · cases hit
  · cases hit

/-- The arguments have the values of the ones without the test exactly
    where the tested term has a value. -/
private theorem liftArgs_meaning (b : Basis ctx M) (sorted : ρ.Sorted ctx.sig KSort.var)
    {ps qs : List Pat} {u : KSort} {m : Pat} (hit : ctx.liftArgs ps = some (qs, u, m))
    (nodes : ∀ p ∈ ps, p.every (P1.nodeOK ctx.sig []) = true) (xs : List M.Val) :
    M.denoteArgs KSort.var ρ ps xs ↔
      (M.denoteArgs KSort.var ρ qs xs ∧ Inhabits (M.denotes ρ m)) := by
  induction ps generalizing qs xs with
  | nil => cases hit
  | cons p ps ih =>
    rw [Context.liftArgs] at hit
    cases first : ctx.liftArg? p with
    | some found =>
      obtain ⟨a, u', m'⟩ := found
      rw [first] at hit
      cases Option.some.inj hit
      obtain ⟨t, rfl, result⟩ := liftArg_spec first
      have whole : Checked ctx.sig [] t (.bin .conj t a (.test .ceil u t m)) :=
        ⟨rfl, nodes _ (.head _)⟩
      have inside := (b.sorted sorted whole.binary.1).inside
      simp only [Model.denoteArgs]
      constructor
      · rintro ⟨v, vs, eq, ⟨ha, _, alive⟩, rest⟩
        exact ⟨⟨v, vs, eq, ha, rest⟩, alive⟩
      · rintro ⟨⟨v, vs, eq, ha, rest⟩, alive⟩
        exact ⟨v, vs, eq, ⟨ha, inside v ha, alive⟩, rest⟩
    | none =>
      rw [first] at hit
      obtain ⟨⟨rest', u', m'⟩, inner, eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      simp only [Model.denoteArgs]
      constructor
      · rintro ⟨v, vs, eq, hv, rest⟩
        obtain ⟨tail, alive⟩ := (ih inner (fun q hq => nodes q (.tail _ hq)) vs).mp rest
        exact ⟨⟨v, vs, eq, hv, tail⟩, alive⟩
      · rintro ⟨⟨v, vs, eq, hv, tail⟩, alive⟩
        exact ⟨v, vs, eq, hv, (ih inner (fun q hq => nodes q (.tail _ hq)) vs).mpr ⟨tail, alive⟩⟩

theorem liftTest (b : Basis ctx M) : Preserves ctx.sig M ctx.liftTest := by
  intro s raw hp
  unfold Context.liftTest
  split
  next h ps =>
    split
    next qs u m t found result =>
      have eq : t = s := Option.some.inj (result.symm.trans hp.1)
      subst t
      obtain ⟨_, _, _, _, children⟩ := P1.checked_app hp.2 hp.1
      apply retain_checked hp
      intro out ρ sorted
      funext z
      apply propext
      change (∃ xs, M.denoteArgs KSort.var ρ ps xs ∧ M.rel (h.subst KSort.var) xs z) ↔
        ((∃ xs, M.denoteArgs KSort.var ρ qs xs ∧ M.rel (h.subst KSort.var) xs z) ∧
          (M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denotes ρ m)))
      constructor
      · rintro ⟨xs, args, rel⟩
        obtain ⟨tail, alive⟩ := (liftArgs_meaning b sorted found children xs).mp args
        exact ⟨⟨xs, tail, rel⟩, (b.sorted sorted out.binary.1).inside z ⟨xs, tail, rel⟩, alive⟩
      · rintro ⟨⟨xs, tail, rel⟩, _, alive⟩
        exact ⟨xs, (liftArgs_meaning b sorted found children xs).mpr ⟨tail, alive⟩, rel⟩
    · exact .refl hp
  · exact .refl hp

mutual
  /-- A term without a value leaves no value to a call that reads it
      through applications alone. -/
  private theorem strict_empty {x : Var} {t : Pat} (none : ∀ v, ¬ M.denotes ρ t v) :
      ∀ p : Pat, Context.strictAt x p = true →
        ∀ z, ¬ M.denotes ρ (p.subst KSort.var (Witness.assign x t)) z
    | .var y, strict, z => by
      rw [Context.strictAt] at strict
      rw [eq_of_beq strict]
      simp only [Pat.subst, Witness.assign, beq_self_eq_true, ite_true, Option.getD_some]
      exact none z
    | .app h ps, strict, z => by
      rw [Context.strictAt] at strict
      rw [Pat.subst]
      rintro ⟨xs, args, _⟩
      exact strict_emptyArgs none ps strict xs args
    | .lit _, strict, _ | .top _, strict, _ | .bot _, strict, _ | .un _ _ _, strict, _
    | .bin _ _ _ _, strict, _ | .bind _ _ _ _, strict, _ | .test _ _ _ _, strict, _
    | .cmp _ _ _ _ _, strict, _ | .dv _ _, strict, _ => by
      simp [Context.strictAt] at strict

  private theorem strict_emptyArgs {x : Var} {t : Pat} (none : ∀ v, ¬ M.denotes ρ t v) :
      ∀ ps : List Pat, Context.strictArgs x ps = true →
        ∀ xs, ¬ M.denoteArgs KSort.var ρ (Pat.substList KSort.var (Witness.assign x t) ps) xs
    | [], strict, _ => by simp [Context.strictArgs] at strict
    | p :: ps, strict, xs => by
      rw [Context.strictArgs] at strict
      rw [Pat.substList, Model.denoteArgs]
      rintro ⟨v, vs, _, hv, rest⟩
      rcases Bool.or_eq_true_iff.mp strict with head | tail
      · exact strict_empty none p head v hv
      · exact strict_emptyArgs none ps tail vs rest
end

private theorem dropAt_meaning (b : Basis ctx M) (sep : Separates ctx M) {cap : Nat}
    {raw t out : Pat} (hit : ctx.dropAt? cap s raw t = some out)
    (sorted : ρ.Sorted ctx.sig KSort.var) : M.denotes ρ raw = M.denotes ρ out := by
  unfold Context.dropAt? at hit
  split at hit
  · cases hit
  next a result =>
    dsimp only at hit
    split at hit
    next ok =>
      cases Option.some.inj hit
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, free⟩, strict⟩, written⟩, sort⟩, nodes⟩, termNodes⟩, one⟩,
        gone⟩ := ok
      have elem : (Context.holeVar a).isSet = false := rfl
      have ht : Checked ctx.sig [] a t := ⟨result, termNodes⟩
      have simple := simplify b sep s _ ⟨sort, nodes⟩
      have absent : Context.holeVar a ∉
          (ctx.simplify (Context.abstract t (Context.holeVar a) raw)).freeVars := fun mem => by
        rw [List.contains_iff_mem.mpr mem] at gone
        cases gone
      funext z
      apply propext
      change M.denotes ρ raw z ↔
        (M.denotes ρ (ctx.simplify (Context.abstract t (Context.holeVar a) raw)) z ∧
          (M.carrier (s.subst KSort.var) z ∧ Inhabits (M.denotes ρ t)))
      by_cases alive : Inhabits (M.denotes ρ t)
      · obtain ⟨v, hv⟩ := alive
        have most := b.atMostOne sorted ht one
        have only : M.denotes ρ t = fun y => y = v :=
          funext fun y => propext ⟨fun hy => most y v hy hv, fun eq => eq ▸ hv⟩
        have inside : M.carrier ((Context.holeVar a).ty.subst KSort.var) v :=
          (b.sorted sorted ht).inside v hv
        have same : M.denotes ρ raw =
            M.denotes ρ (ctx.simplify (Context.abstract t (Context.holeVar a) raw)) := by
          have read := assigned_open (ρ := ρ) elem free only
          rw [written] at read
          rw [read, simple.meaning _ (sorted.put (x := Context.holeVar a) inside)]
          exact Model.denote_put_of_fresh KSort.var ρ (P1.binderKinds_of_nodes simple.checked.2)
            absent v
        rw [same]
        exact ⟨fun value => ⟨value, (b.sorted sorted simple.checked).inside z value, v, hv⟩,
          And.left⟩
      · constructor
        · intro value
          rw [← written] at value
          exact (strict_empty (fun v hv => alive ⟨v, hv⟩) _ strict z value).elim
        · exact fun both => (alive both.2.2).elim
    · cases hit

theorem dropArgument (b : Basis ctx M) (sep : Separates ctx M) (cap : Nat) :
    Preserves ctx.sig M (ctx.dropArgument cap) := by
  intro s raw hp
  unfold Context.dropArgument
  split
  next h ps =>
    split
    · exact .refl hp
    next t _ =>
      split
      next out found =>
        obtain ⟨term, _, hit⟩ := List.exists_of_findSome?_eq_some found
        exact retain hp (fun ρ sorted => dropAt_meaning b sep hit sorted)
      · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
