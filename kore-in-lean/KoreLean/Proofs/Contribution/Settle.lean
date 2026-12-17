import KoreLean.Proofs.Contribution.Setup

/-! A domain written as solved forms is a finite case distinction on the
    rule valuation. Each case gives the contribution of one substitution,
    and their union is the symbolic contribution. -/

namespace KoreLean.Exec.Contribution

open Guards Normalize Match

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src : Pat} {r : Schemas.Instance}

theorem unsolved_sound {s : KSort} {q : Pat} {cases : List (Bindings × Pat)}
    (hit : unsolved s q = some cases) : solved s cases = q := by
  unfold unsolved at hit
  split at hit
  next found _ =>
    split at hit
    next same =>
      cases hit
      exact eq_of_beq same
    next => contradiction
  next => contradiction

theorem equated_body {sig : Signature} {s : KSort} {vs : List Var} {env : Bindings} {body : Pat}
    (h : Part sig s vs (equated s env body)) : Part sig s vs body := by
  induction env with
  | nil => exact h
  | cons e rest ih =>
    have whole : Checked sig [] s (.bin .conj s (equation s e) (equated s rest body)) := h.checked
    refine ih ⟨whole.binary.2, fun x hx => h.support x ?_⟩
    change x ∈ (equation s e).freeVars ++ ((equated s rest body).freeVars ++ [])
    rw [List.append_nil]
    exact List.mem_append_right _ hx

theorem solved_bodies {sig : Signature} {s : KSort} {vs : List Var}
    {cases : List (Bindings × Pat)} (h : Part sig s vs (solved s cases)) :
    ∀ c ∈ cases, Part sig s vs c.2 := by
  induction cases with
  | nil => exact fun _ hc => (nomatch hc)
  | cons c rest ih =>
    have whole : Checked sig [] s (.bin .disj s (equated s c.1 c.2) (solved s rest)) := h.checked
    have free : ∀ x, x ∈ (equated s c.1 c.2).freeVars ++ ((solved s rest).freeVars ++ []) →
        x ∈ vs := h.support
    intro d hd
    rcases List.mem_cons.mp hd with rfl | later
    · exact equated_body ⟨whole.binary.1, fun x hx => free x (List.mem_append_left _ hx)⟩
    · refine ih ⟨whole.binary.2, fun x hx => free x ?_⟩ d later
      rw [List.append_nil]
      exact List.mem_append_right _ hx

theorem unite_iff {M : Model} {ρ : Valuation M} (s : KSort) (a b : Pat) (z : M.Val) :
    M.denotes ρ (unite s a b) z ↔ M.denotes ρ a z ∨ M.denotes ρ b z := by
  unfold unite
  split
  next dead => exact ⟨.inl, fun h => h.elim id fun hb => (bot_empty dead z hb).elim⟩
  next =>
    split
    next dead => exact ⟨.inr, fun h => h.elim (fun ha => (bot_empty dead z ha).elim) id⟩
    next => exact Iff.rfl

theorem unite_domain {sig : Signature} {s : KSort} {a b : Pat} (ty : sig.sortOK [] s = true)
    (ha : Sweep.Domain sig s a) (hb : Sweep.Domain sig s b) : Sweep.Domain sig s (unite s a b) := by
  unfold unite
  split
  · exact ha
  · split
    · exact hb
    · exact Sweep.Domain.binary .disj ty ha hb

theorem join_spec (b : Basis ctx w.M) (sorted : η.Sorted ctx.sig KSort.var) {s : KSort}
    (ty : ctx.sig.sortOK [] s = true) {parts : List Contribution}
    (each : ∀ c ∈ parts, Sweep.Domain ctx.sig s c.blocks ∧ Sweep.Domain ctx.sig s c.target) :
    Sweep.Domain ctx.sig s (Contribution.join s parts).blocks ∧
      Sweep.Domain ctx.sig s (Contribution.join s parts).target ∧
      (∀ z, w.M.denotes η (Contribution.join s parts).blocks z ↔
        ∃ c ∈ parts, w.M.denotes η c.blocks z) ∧
      ∀ y, w.M.denotes η (Contribution.join s parts).target y ↔
        ∃ c ∈ parts, w.M.denotes η c.target y := by
  induction parts with
  | nil =>
    exact ⟨Sweep.Domain.bot ty, Sweep.Domain.bot ty,
      fun _ => ⟨False.elim, fun h => (nomatch h.choose_spec.1)⟩,
      fun _ => ⟨False.elim, fun h => (nomatch h.choose_spec.1)⟩⟩
  | cons c rest ih =>
    obtain ⟨blocks, target, guard, image⟩ := ih fun d hd => each d (.tail _ hd)
    obtain ⟨here, there⟩ := each c (.head _)
    refine ⟨Sweep.Domain.either ty here blocks, unite_domain ty there target, ?_, ?_⟩
    · intro z
      have split : w.M.denotes η (disjoin s c.blocks (Contribution.join s rest).blocks) z ↔
          w.M.denotes η c.blocks z ∨ w.M.denotes η (Contribution.join s rest).blocks z :=
        disjoin_iff (b.sorted sorted here.checked) (b.sorted sorted blocks.checked) z
      refine split.trans ?_
      rw [guard z]
      constructor
      · rintro (h | ⟨d, hd, h⟩)
        · exact ⟨c, .head _, h⟩
        · exact ⟨d, .tail _ hd, h⟩
      · rintro ⟨d, hd, h⟩
        rcases List.mem_cons.mp hd with rfl | later
        · exact .inl h
        · exact .inr ⟨d, later, h⟩
    · intro y
      refine (unite_iff s _ _ y).trans ?_
      rw [image y]
      constructor
      · rintro (h | ⟨d, hd, h⟩)
        · exact ⟨c, .head _, h⟩
        · exact ⟨d, .tail _ hd, h⟩
      · rintro ⟨d, hd, h⟩
        rcases List.mem_cons.mp hd with rfl | later
        · exact .inl h
        · exact .inr ⟨d, later, h⟩

end KoreLean.Exec.Contribution
