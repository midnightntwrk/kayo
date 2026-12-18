import KoreLean.Proofs.Normalize.Comparison
import KoreLean.Semantics.Applications

namespace KoreLean.Exec.Normalize

open Guards Builtin.CheckedCall

variable {ctx : Context} {M : Model} {s : KSort} {ρ : Valuation M} {p q answer : Pat}

/-- The unit operand is neutral at the closed side by the first reply, so
    the second reply reads the meet itself. -/
theorem hostMeet_meaning (b : Basis ctx M) (hit : ctx.hostMeet? s p q = some answer)
    (sorted : ρ.Sorted ctx.sig KSort.var) :
    Checked ctx.sig [] s answer ∧
      ∀ z, (M.denotes ρ p z ∧ M.denotes ρ q z) ↔ M.denotes ρ answer z := by
  unfold Context.hostMeet? at hit
  obtain ⟨attrs, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨unit, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨concat, _, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨probe, askP, hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨query, askQ, hit⟩ := Option.bind_eq_some_iff.mp hit
  have first := b.host _ _ _ askP ρ sorted
  have second := b.host _ _ _ askQ ρ sorted
  obtain ⟨headP, argsP⟩ := call_source askP
  obtain ⟨headQ, argsQ⟩ := call_source askQ
  split at hit
  next same reply one two =>
    split at hit
    next ok =>
      cases Option.some.inj hit
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨⟨rfl, result⟩, nodes⟩ := ok
      rw [one] at first
      rw [two] at second
      simp only [Builtin.CorrectResult, headP, argsP] at first
      simp only [Builtin.CorrectResult, headQ, argsQ] at second
      obtain ⟨keep, z0, only⟩ := first
      refine ⟨⟨result, nodes⟩, fun z => ⟨?_, fun holds => ?_⟩⟩
      · rintro ⟨hp, hz⟩
        have whole := (keep z).mpr hz
        have here : z = z0 := (only z).mp whole
        rw [Model.denotes, Model.app_binary] at whole
        obtain ⟨x, y, hx, hy, rel⟩ := whole
        have there : y = z0 := (only y).mp ((keep y).mpr hy)
        rw [there.trans here.symm] at rel
        apply (second z).mp
        rw [Model.denotes, Model.app_binary]
        exact ⟨x, z, hx, ⟨hp, hz⟩, rel⟩
      · have asked := (second z).mpr holds
        rw [Model.denotes, Model.app_binary] at asked
        obtain ⟨x, y, hx, ⟨hpy, hqy⟩, rel⟩ := asked
        have whole : M.denotes ρ (.app concat [.app unit [], same]) z := by
          rw [Model.denotes, Model.app_binary]
          exact ⟨x, y, hx, hqy, rel⟩
        have here : z = z0 := (only z).mp whole
        have there : y = z0 := (only y).mp ((keep y).mpr hqy)
        rw [there.trans here.symm] at hpy hqy
        exact ⟨hpy, hqy⟩
    · cases hit
  · cases hit

theorem simplifyMeet (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.simplifyMeet := by
  intro s p hp
  cases p with
  | bin op t p q =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    have rep := Replaces.binary op hp (simplifyMeet b sep _ p hp.binary.1)
      (simplifyMeet b sep _ q hp.binary.2)
    exact rep.trans (simplifyRoot b sep _ _ rep.checked)
  | test op a t p =>
    have eq : t = s := Option.some.inj hp.1
    subst t
    have rep := Replaces.test op hp (simplifyMeet b sep _ p hp.test)
    exact rep.trans (simplifyRoot b sep _ _ rep.checked)
  | _ => exact .refl hp
termination_by structural _ p => p

theorem meetAnswer (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.meetAnswer := by
  unfold Context.meetAnswer
  split
  · exact simplifyMeet b sep
  · exact simplify b sep

theorem hostEmpty_sound (b : Basis ctx M) (sep : Separates ctx M)
    (sorted : ρ.Sorted ctx.sig KSort.var) (check : ctx.hostEmpty p q = true) (z : M.Val)
    (l : M.denotes ρ p z) (r : M.denotes ρ q z) : False := by
  unfold Context.hostEmpty at check
  split at check
  next t _ =>
    obtain ⟨_, found⟩ := Bool.and_eq_true_iff.mp check
    cases hit : ctx.hostMeet? t p q with
    | none => simp [hit] at found
    | some answer =>
      simp only [hit, Option.any_some] at found
      obtain ⟨checked, same⟩ := hostMeet_meaning b hit sorted
      have holds := (same z).mp ⟨l, r⟩
      rw [(meetAnswer b sep _ _ checked).meaning ρ sorted] at holds
      cases shape : ctx.meetAnswer answer with
      | bot _ =>
        rw [shape] at holds
        exact holds
      | _ => simp [shape, isBot] at found
  · cases check

mutual
  /-- A shared element of two calls of one injective head is the value of
      one argument tuple, so some argument pair shares an element. -/
  theorem clash_sound (b : Basis ctx M) (sep : Separates ctx M)
      (sorted : ρ.Sorted ctx.sig KSort.var) {p q : Pat} {s : KSort}
      (hp : Checked ctx.sig [] s p) (hq : Checked ctx.sig [] s q)
      (check : ctx.clash p q = true) (z : M.Val)
      (l : M.denotes ρ p z) (r : M.denotes ρ q z) : False := by
    cases p with
    | app h ps =>
      cases q with
      | app g qs =>
        rw [Context.clash] at check
        rcases Bool.or_eq_true_iff.mp check with rest | back
        · rcases Bool.or_eq_true_iff.mp rest with inner | forth
          · obtain ⟨⟨same, mono⟩, args⟩ := Bool.and_eq_true_iff.mp inner |>.imp_left
              Bool.and_eq_true_iff.mp
            have eq := eq_of_beq same
            subst g
            obtain ⟨ts, prof, ground, typed, children⟩ := P1.checked_app hp.2 hp.1
            obtain ⟨us, other, _, rest, others⟩ := P1.checked_app hq.2 hq.1
            have sorts : ts = us := congrArg Prod.fst (Option.some.inj (prof.symm.trans other))
            subst us
            rw [Model.denotes, Model.denote, Head.subst_id] at l r
            obtain ⟨xs, lx, hx⟩ := l
            obtain ⟨ys, ry, hy⟩ := r
            have eq := b.injective ⟨h, ts, s⟩ ⟨prof, ground⟩ mono xs ys
              (b.model.args_of_every ps ts children typed ρ sorted xs lx)
              (b.model.args_of_every qs ts others rest ρ sorted ys ry) z hx hy
            subst ys
            exact clashArgs_sound b sep sorted children others typed rest args xs lx ry
          · exact hostEmpty_sound b sep sorted forth z l r
        · exact hostEmpty_sound b sep sorted back z r l
      | _ => simp [Context.clash] at check
    | _ => simp [Context.clash] at check

  theorem clashArgs_sound (b : Basis ctx M) (sep : Separates ctx M)
      (sorted : ρ.Sorted ctx.sig KSort.var) {ps qs : List Pat} {ts : List KSort}
      (left : ∀ p ∈ ps, p.every (P1.nodeOK ctx.sig []) = true)
      (right : ∀ q ∈ qs, q.every (P1.nodeOK ctx.sig []) = true)
      (first : P1.argumentsOK ctx.sig ps ts = true) (second : P1.argumentsOK ctx.sig qs ts = true)
      (check : ctx.clashArgs ps qs = true) (xs : List M.Val)
      (l : M.denoteArgs KSort.var ρ ps xs) (r : M.denoteArgs KSort.var ρ qs xs) : False := by
    cases ps with
    | nil => simp [Context.clashArgs] at check
    | cons p ps =>
      cases qs with
      | nil => simp [Context.clashArgs] at check
      | cons q qs =>
        cases ts with
        | nil => simp [P1.argumentsOK] at first
        | cons t ts =>
          obtain ⟨hp, tail⟩ := P1.checked_args_cons first
          obtain ⟨hq, rest⟩ := P1.checked_args_cons second
          rw [Model.denoteArgs] at l r
          obtain ⟨a, as', rfl, ha, hs⟩ := l
          obtain ⟨c, cs, eq, hc, ht⟩ := r
          cases eq
          rw [Context.clashArgs] at check
          rcases Bool.or_eq_true_iff.mp check with head | more
          · exact clash_sound b sep sorted ⟨hp, left p (.head _)⟩ ⟨hq, right q (.head _)⟩
              head a ha hc
          · exact clashArgs_sound b sep sorted (fun v h => left v (.tail _ h))
              (fun v h => right v (.tail _ h)) tail rest more _ hs ht
end

theorem meetEmpty (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.meetEmpty := by
  intro s raw hp
  unfold Context.meetEmpty
  split
  next u p q =>
    have eq : u = s := Option.some.inj hp.1
    subst u
    split
    next check =>
      obtain ⟨hl, hr⟩ := hp.binary
      apply retain hp
      intro ρ sorted
      funext z
      apply propext
      exact ⟨fun both => (clash_sound b sep sorted hl hr check z both.1 both.2).elim,
        fun no => False.elim no⟩
    · exact .refl hp
  · exact .refl hp

end KoreLean.Exec.Normalize
