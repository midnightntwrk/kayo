import KoreLean.Proofs.Normalize.Basis
import KoreLean.Proofs.Normalize.Carrier
import KoreLean.Proofs.Contribution.Held
import KoreLean.Proofs.Sweep.Expand

/-! A cut state with at most one value shares no element with the left
    side that cut it, so an output claiming both denotes nothing. -/

namespace KoreLean.Exec.Contribution

open Guards Normalize

variable {ctx : Context} {M : Model} {η : Valuation M} {s : KSort} {p : Pat}

theorem alternatives_sound {σ : SortEnv} {z : M.Val} (cut c : Pat)
    (mem : c ∈ Context.alternatives cut) (hz : M.denote σ η c z) : M.denote σ η cut z := by
  fun_induction Context.alternatives cut with
  | case1 t a b left right =>
    rcases List.mem_append.mp mem with h | h
    · exact .inl (left h)
    · exact .inr (right h)
  | case2 q =>
    rw [List.mem_singleton] at mem
    subst c
    exact hz

/-- An element of the first pattern is the one element of the second. -/
theorem oneSorted_same (b : Basis ctx M) (sorted : η.Sorted ctx.sig KSort.var) {state c : Pat}
    (one : ctx.oneSorted state c = true) {z : M.Val} (hz : M.denotes η state z) :
    ∃ y, M.denotes η c y ∧ z = y := by
  unfold Context.oneSorted at one
  rcases Bool.or_eq_true_iff.mp one with one | fuelled
  · obtain ⟨s, listed, ok⟩ := List.any_eq_true.mp one
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨ts, tc⟩, ns⟩, nc⟩, inh⟩ := ok
    have zs := (b.sorted sorted ⟨ts, ns⟩).inside z hz
    obtain ⟨y, hy⟩ := b.inhabited η sorted c nc inh
    have ys := (b.sorted sorted ⟨tc, nc⟩).inside y hy
    rw [KSort.subst_id] at zs ys
    exact ⟨y, hy, b.oneSort s listed z y zs ys⟩
  · obtain ⟨_, found⟩ := Bool.and_eq_true_iff.mp fuelled
    split at found
    next s ts =>
      simp only [Bool.and_eq_true, beq_iff_eq] at found
      obtain ⟨⟨⟨⟨single, tc⟩, ns⟩, nc⟩, inh⟩ := found
      have zs := (b.sorted sorted ⟨ts, ns⟩).inside z hz
      obtain ⟨y, hy⟩ := b.inhabited η sorted c nc inh
      have ys := (b.sorted sorted ⟨tc, nc⟩).inside y hy
      rw [KSort.subst_id] at zs ys
      exact ⟨y, hy, Normalize.oneSort b sorted _ s single z y zs ys⟩
    next => contradiction

theorem heldSame_inside (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : η.Sorted ctx.sig KSort.var) {state cut : Pat} {t : KSort}
    (hs : Checked ctx.sig [] t state) (h : ctx.heldSame state cut = true) {z : M.Val}
    (hz : M.denotes η state z) : M.denotes η cut z := by
  unfold Context.heldSame at h
  rcases Bool.or_eq_true_iff.mp h with h | own
  rotate_left
  · exact alternatives_sound cut state (List.contains_iff_mem.mp own) hz
  rcases Bool.or_eq_true_iff.mp h with h | single
  rotate_left
  · obtain ⟨c, mem, one⟩ := List.any_eq_true.mp single
    obtain ⟨y, hy, same⟩ := oneSorted_same b sorted one hz
    subst same
    exact alternatives_sound cut c mem hy
  rcases Bool.or_eq_true_iff.mp h with h | other
  rotate_left
  · obtain ⟨c, mem, same⟩ := List.any_eq_true.mp other
    rw [sameValue_meaning b sep eqs same η sorted] at hz
    exact alternatives_sound cut c mem hz
  split at h
  next f args =>
    split at h
    · contradiction
    next entries found =>
      obtain ⟨e, mem, hit⟩ := List.any_eq_true.mp h
      split at hit
      next c applied =>
        have same := applied_meaning b sep eqs (simplify b sep) found mem hs applied η sorted
        rw [same] at hz
        exact alternatives_sound cut c (List.contains_iff_mem.mp hit) hz
      next => contradiction
  next => contradiction

theorem void_empty (b : Basis ctx M) (sep : Separates ctx M) (eqs : Equations ctx M)
    (sorted : η.Sorted ctx.sig KSort.var)
    (h : ctx.void s p = true) : ∀ z, ¬ M.denotes η p z := by
  intro z hz
  unfold Context.void at h
  dsimp only at h
  split at h
  next t state u cut shape =>
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨which, ty, nodes⟩ := h
    have hp : Checked ctx.sig [] s p := ⟨ty, nodes⟩
    have spec := split_spec p hp
    obtain ⟨inBase, conds⟩ := (spec.meaning M KSort.var η z).mp hz
    have baseOK := spec.base
    rw [shape] at inBase baseOK
    have eq : t = s := Option.some.inj baseOK.1
    subst t
    obtain ⟨inState, _, outside⟩ := inBase
    rcases Bool.or_eq_true_iff.mp which with known | empty
    case inr =>
      have same := (Normalize.normalize b sep eqs s p hp).meaning η sorted
      rw [same] at hz
      exact bot_empty empty z hz
    rcases Bool.or_eq_true_iff.mp known with first | held
    · obtain ⟨one, hit⟩ := Bool.and_eq_true_iff.mp first
      obtain ⟨c, hc, test⟩ := List.any_eq_true.mp hit
      split at test
      next x y v l r =>
        obtain ⟨_, w, wl, wr⟩ := conds _ hc
        have unique := b.atMostOne sorted baseOK.binary.1 one
        rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
          List.contains_iff_mem, List.contains_iff_mem] at test
        rcases test with ⟨rfl, mem⟩ | ⟨rfl, mem⟩
        · have same := unique w z wl inState
          subst w
          exact outside (alternatives_sound cut r mem wr)
        · have same := unique w z wr inState
          subst w
          exact outside (alternatives_sound cut l mem wl)
      next => contradiction
    · exact outside (heldSame_inside b sep eqs sorted baseOK.binary.1 held inState)
  next => contradiction

theorem prunes {w : Frame} {ν : Valuation w.M} (b : Basis ctx w.M) (sep : Separates ctx w.M)
    (eqs : Equations ctx w.M)
    (sorted : ν.Sorted ctx.sig KSort.var) : Sweep.Prunes ctx w s ν :=
  fun _ h => void_empty b sep eqs sorted h

theorem splits {w : Frame} {ν : Valuation w.M} (b : Basis ctx w.M) (sep : Separates ctx w.M)
    (eqs : Equations ctx w.M) (sig : w.sig = ctx.sig)
    (sorted : ν.Sorted ctx.sig KSort.var) : Sweep.Splits ctx w s ν := by
  intro q hq
  rw [sig] at hq ⊢
  exact stateParts_sound b sep eqs sorted hq

end KoreLean.Exec.Contribution
