import KoreLean.Proofs.Local
import KoreLean.Proofs.Uniqueness
import KoreLean.Interpreter.Conditions
import KoreLean.Proofs.Guards
import KoreLean.Proofs.Sorting
import KoreLean.Validity

/-! Relate individual contributions to the complete local row. This proof
    does not depend on rank density, on a choice of enumeration within a
    rank, or on disjointness of competing rules. -/

namespace KoreLean.Exec

abbrev Pieces := List (Rule × Contribution)

def Blocked (M : Model) (η : Valuation M) (cs : Pieces) : Region M.Val :=
  fun z => ∃ r c, (r,c) ∈ cs ∧ M.denotes η c.blocks z

def Targets (M : Model) (η : Valuation M) (cs : Pieces) : Region M.Val :=
  fun y => ∃ r c, (r,c) ∈ cs ∧ M.denotes η c.target y

/-- Blocks are inspected only on the remaining source at their priority.
    A match outside it may have been discarded. A contribution with an
    empty target may still be needed to eliminate a terminal element. -/
structure Accounts (w : Frame) (s : KSort) (η : Valuation w.M) (p : Pat)
    (cs : Pieces) : Prop where
  coverage : ∀ r z, w.M.denotes η p z → w.Enabled s r z → ∃ c, (r,c) ∈ cs
  guard : ∀ r c, (r,c) ∈ cs → ∀ z, w.Remaining s (w.M.denotes η p) (w.priority r) z →
    (w.M.denotes η c.blocks z ↔ w.Applies s r z)
  target : ∀ r c, (r,c) ∈ cs →
    SameRegion (w.M.denotes η c.target) (w.RuleImage s (w.M.denotes η p) r)
  unique : ∀ r z σ ρ, w.M.denotes η p z → w.Enabled s r z → w.MatchAt s r σ ρ z →
    AtMostOne (w.M.denote σ ρ r.rhs)

namespace Accounts

variable {w : Frame} {s : KSort} {η : Valuation w.M} {p : Pat} {cs : Pieces}

theorem final_iff (acc : Accounts w s η p cs) {z : w.M.Val} (hz : w.M.denotes η p z) :
    w.Final s z ↔ ¬ Blocked w.M η cs z := by
  constructor
  · rintro final ⟨r, c, hc, hb⟩
    have rem : w.Remaining s (w.M.denotes η p) (w.priority r) z :=
      ⟨hz, fun t _ => final t⟩
    exact final r ((acc.guard r c hc z rem).mp hb)
  · intro unblocked _ applies
    obtain ⟨r, enabled⟩ := applies.enabled
    obtain ⟨c, hc⟩ := acc.coverage r z hz enabled
    exact unblocked ⟨r, c, hc, (acc.guard r c hc z ⟨hz, enabled.2⟩).mpr enabled.1⟩

theorem targets_iff (acc : Accounts w s η p cs) (hw : w.Lawful) (y : w.M.Val) :
    Targets w.M η cs y ↔ ∃ z, w.M.denotes η p z ∧ w.M.step s z y := by
  constructor
  · rintro ⟨r, c, hc, hy⟩
    obtain ⟨z, σ, ρ, rem, applies, matched, result⟩ := (acc.target r c hc y).mp hy
    have enabled : w.Enabled s r z := ⟨applies, rem.2⟩
    have one := acc.unique r z σ ρ rem.1 enabled matched
    exact ⟨z, rem.1, Frame.step_of_unique hw enabled matched result
      (fun u hu => one u y hu result)⟩
  · rintro ⟨z, hz, step⟩
    obtain ⟨r, σ, ρ, enabled, matched, result⟩ := hw.closure _ _ _ step
    obtain ⟨c, hc⟩ := acc.coverage r z hz enabled
    exact ⟨r, c, hc, (acc.target r c hc y).mpr
      ⟨z, σ, ρ, ⟨hz, enabled.2⟩, enabled.1, matched, result⟩⟩

theorem row (acc : Accounts w s η p cs) (hw : w.Lawful) {e : Expansion}
    (terminal : ∀ z, w.M.unionOf η e.finals z ↔ w.M.denotes η p z ∧ ¬ Blocked w.M η cs z)
    (image : SameRegion (w.M.unionOf η e.successors) (Targets w.M η cs)) :
    Exact w s η ⟨p,e⟩ := by
  constructor
  · intro z
    refine (terminal z).trans ?_
    exact ⟨fun h => ⟨h.1, (acc.final_iff h.1).mpr h.2⟩,
      fun h => ⟨h.1, (acc.final_iff h.1).mp h.2⟩⟩
  · exact fun y => (image y).trans (acc.targets_iff hw y)

end Accounts

namespace Exact

variable {w : Frame} {s : KSort} {η : Valuation w.M}

theorem dedup {p : Pat} {e : Expansion} (h : Exact w s η ⟨p,e⟩) :
    Exact w s η ⟨p, ⟨e.finals.eraseDups, e.successors.eraseDups⟩⟩ := by
  constructor
  · intro z
    simpa only [Model.unionOf, List.mem_eraseDups] using h.terminal z
  · intro y
    simpa only [Model.unionOf, List.mem_eraseDups] using h.image y

/-- Reattaching a source predicate is sound when it has a single truth
    value at the fixed valuation, independent of the state being examined. -/
theorem restrict {p q : Pat} {e f : Expansion} {C : Prop}
    (h : Exact w s η ⟨p,e⟩)
    (source : ∀ z, w.M.denotes η q z ↔ w.M.denotes η p z ∧ C)
    (finals : ∀ z, w.M.unionOf η f.finals z ↔ w.M.unionOf η e.finals z ∧ C)
    (successors : ∀ z, w.M.unionOf η f.successors z ↔ w.M.unionOf η e.successors z ∧ C) :
    Exact w s η ⟨q,f⟩ := by
  constructor
  · intro z
    refine (finals z).trans ?_
    change w.M.unionOf η e.finals z ∧ C ↔ w.M.denotes η q z ∧ w.Final s z
    rw [source z]
    have ht : w.M.unionOf η e.finals z ↔ w.M.denotes η p z ∧ w.Final s z := h.terminal z
    rw [ht]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  · intro y
    refine (successors y).trans ?_
    rw [h.image y]
    constructor
    · rintro ⟨⟨z, hz, step⟩, hc⟩
      exact ⟨z, (source z).mpr ⟨hz, hc⟩, step⟩
    · rintro ⟨z, hz, step⟩
      have cond := (source z).mp hz
      exact ⟨⟨z, cond.1, step⟩, cond.2⟩

end Exact
end KoreLean.Exec

/-! Factor predicates out of a source, then add them back to each target.
    Their truth value may depend on the model and the current valuation.
    It must be the same at every element of the result carrier. -/

namespace KoreLean.Exec.Guards

def Checked (sig : Signature) (params : List String) (s : KSort) (p : Pat) : Prop :=
  sig.result? p = some s ∧ p.every (P1.nodeOK sig params) = true

variable {sig : Signature} {params : List String} {s : KSort}
  {M : Model} {σ : SortEnv} {ρ : Valuation M} {p q : Pat}

theorem Checked.of_patternOK (ty : sig.result? p = some s)
    (ok : P1.patternOK sig params p = true) : Checked sig params s p := by
  rw [P1.patternOK, Bool.and_eq_true, Bool.and_eq_true] at ok
  exact ⟨ty, ok.1.2⟩

theorem Checked.binary {o : Binary} (ok : Checked sig params s (.bin o s p q)) :
    Checked sig params s p ∧ Checked sig params s q := by
  let check := P1.nodeOK sig params
  have h : (check (.bin o s p q) && (p.every check && (q.every check && true))) = true :=
    ok.2
  simp only [Bool.and_eq_true] at h
  have node := h.1
  simp only [check, P1.nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  exact ⟨⟨node.2.1, h.2.1⟩, ⟨node.2.2, h.2.2.1⟩⟩

theorem Checked.unary {o : Unary} (ok : Checked sig params s (.un o s p)) :
    Checked sig params s p := by
  let check := P1.nodeOK sig params
  have h : (check (.un o s p) && (p.every check && true)) = true := ok.2
  simp only [Bool.and_eq_true] at h
  have node := h.1
  simp only [check, P1.nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  exact ⟨node.2, h.2.1⟩

theorem Checked.body {o : Binder} {v : Var} (ok : Checked sig params s (.bind o s v p)) :
    Checked sig params s p := by
  let check := P1.nodeOK sig params
  have h : (check (.bind o s v p) && (p.every check && true)) = true := ok.2
  simp only [Bool.and_eq_true] at h
  have node := h.1
  simp only [check, P1.nodeOK, Bool.and_eq_true, beq_iff_eq] at node
  exact ⟨node.2.2, h.2.1⟩

/-- No condition on admissible interpretations is needed for uniformity.
    Binding a local element changes the valuation for both points together. -/
theorem predicate_uniform (p : Pat) (ok : Checked sig params s p) (pred : predicate p = true)
    (ρ : Valuation M) (x y : M.Val) (hx : M.carrier (s.subst σ) x)
    (hy : M.carrier (s.subst σ) y) :
    M.denote σ ρ p x ↔ M.denote σ ρ p y := by
  cases p with
  | top t =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    exact ⟨fun _ => hy, fun _ => hx⟩
  | bot _ => exact Iff.rfl
  | var _ | app _ _ | dv _ _ | lit _ => simp [predicate] at pred
  | test op a t q =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    exact ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  | cmp op a t q r =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    exact ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  | un op t q =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    cases op with
    | next => simp [predicate] at pred
    | neg =>
      have ih := predicate_uniform q ok.unary pred ρ x y hx hy
      exact ⟨fun h => ⟨hy, fun h' => h.2 (ih.mpr h')⟩,
        fun h => ⟨hx, fun h' => h.2 (ih.mp h')⟩⟩
  | bin op t q r =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    have children : predicate q = true ∧ predicate r = true := by
      cases op <;> simp [predicate] at pred <;> exact pred
    have left := predicate_uniform q ok.binary.1 children.1 ρ x y hx hy
    have right := predicate_uniform r ok.binary.2 children.2 ρ x y hx hy
    cases op with
    | rewrites => simp [predicate] at pred
    | conj | disj | imp | iff => simp only [Model.denote, Model.binary, left, right, hx, hy]
  | bind op t v q =>
    have eq : t = s := Option.some.inj ok.1
    subst t
    have child : predicate q = true := by
      cases op <;> simp [predicate] at pred <;> exact pred
    have ih := fun u : M.Val => predicate_uniform q ok.body child (ρ.put v u) x y hx hy
    cases op with
    | ex =>
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨u, hu, (ih u).mp h⟩
      · rintro ⟨u, hu, h⟩
        exact ⟨u, hu, (ih u).mpr h⟩
    | all =>
      exact ⟨fun h => ⟨hy, fun u hu => (ih u).mp (h.2 u hu)⟩,
        fun h => ⟨hx, fun u hu => (ih u).mpr (h.2 u hu)⟩⟩
    | mu | nu => simp [predicate] at pred

def AllAt (M : Model) (σ : SortEnv) (ρ : Valuation M) (cs : List Pat) (z : M.Val) : Prop :=
  ∀ c ∈ cs, M.denote σ ρ c z

def Predicates (sig : Signature) (params : List String) (s : KSort) (cs : List Pat) : Prop :=
  ∀ c ∈ cs, Checked sig params s c ∧ predicate c = true

structure SplitSpec (sig : Signature) (params : List String) (s : KSort)
    (p : Pat) (parts : Pat × List Pat) : Prop where
  base : Checked sig params s parts.1
  conditions : Predicates sig params s parts.2
  meaning : ∀ (M : Model) (σ : SortEnv) (ρ : Valuation M) (z : M.Val),
    M.denote σ ρ p z ↔ M.denote σ ρ parts.1 z ∧ AllAt M σ ρ parts.2 z

theorem SplitSpec.keep (ok : Checked sig params s p) :
    SplitSpec sig params s p (p, []) := by
  refine ⟨ok, ?_, ?_⟩
  · exact fun _ h => False.elim (List.not_mem_nil h)
  · intro M σ ρ z
    exact ⟨fun h => ⟨h, fun _ hc => False.elim (List.not_mem_nil hc)⟩, And.left⟩

theorem SplitSpec.push {base : Pat} {cs : List Pat} (spec : SplitSpec sig params s p (base, cs))
    (checked : Checked sig params s q) (pred : predicate q = true) :
    SplitSpec sig params s (.bin .conj s p q) (base, q :: cs) := by
  refine ⟨spec.base, ?_, ?_⟩
  · intro c hc
    cases List.mem_cons.mp hc with
    | inl eq =>
      subst c
      exact ⟨checked, pred⟩
    | inr tail => exact spec.conditions c tail
  · intro M σ ρ z
    change M.denote σ ρ p z ∧ M.denote σ ρ q z ↔
      M.denote σ ρ base z ∧ AllAt M σ ρ (q :: cs) z
    rw [spec.meaning M σ ρ z]
    constructor
    · rintro ⟨⟨hb, tail⟩, hq⟩
      refine ⟨hb, ?_⟩
      intro c hc
      cases List.mem_cons.mp hc with
      | inl eq => exact eq.symm ▸ hq
      | inr h => exact tail c h
    · rintro ⟨hb, all⟩
      exact ⟨⟨hb, fun c hc => all c (.tail _ hc)⟩, all q (.head _)⟩

theorem split_spec (p : Pat) (ok : Checked sig params s p) :
    SplitSpec sig params s p (splitConditions p) := by
  cases p with
  | bin op t a b =>
    cases op with
    | conj =>
      have eq : t = s := Option.some.inj ok.1
      subst t
      rw [splitConditions]
      split
      next pred =>
        have spec := split_spec a ok.binary.1
        cases he : splitConditions a with
        | mk base cs =>
          rw [he] at spec
          exact spec.push ok.binary.2 pred
      next => exact SplitSpec.keep ok
    | _ => exact SplitSpec.keep ok
  | _ => exact SplitSpec.keep ok

variable {cs : List Pat} {z : M.Val}

theorem fold_conjoin_iff (cs : List Pat) (base : Pat)
    (hb : SortedAt sig M σ ρ s base) (hc : ∀ c ∈ cs, SortedAt sig M σ ρ s c) (z : M.Val) :
    M.denote σ ρ (cs.foldl (conjoin s) base) z ↔
      M.denote σ ρ base z ∧ AllAt M σ ρ cs z := by
  cases cs with
  | nil => exact ⟨fun h => ⟨h, fun _ hm => False.elim (List.not_mem_nil hm)⟩, And.left⟩
  | cons c cs =>
    have head := hc c (.head _)
    have rest := fun d (hd : d ∈ cs) => hc d (.tail _ hd)
    rw [List.foldl_cons, fold_conjoin_iff cs _ (sorted_conjoin hb head) rest z,
      conjoin_iff hb head z]
    unfold AllAt
    rw [List.forall_mem_cons]
    exact and_assoc

theorem inconsistent (h : cs.any (fun a => cs.any (complement a)) = true)
    (z : M.Val) : ¬ AllAt M σ ρ cs z := by
  obtain ⟨a, ha, marked⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, opposite⟩ := List.any_eq_true.mp marked
  intro all
  exact complement_excludes opposite z (all a ha) (all b hb)

/-- The fast path for complementary guards rejects exactly those branches
    where it has a proof that all the guards cannot hold together. -/
theorem assemble_iff {base : Pat} (hb : SortedAt sig M σ ρ s base)
    (hc : ∀ c ∈ cs, SortedAt sig M σ ρ s c) (z : M.Val) :
    M.denote σ ρ (if cs.any (fun a => cs.any (complement a)) then .bot s
      else cs.foldl (conjoin s) base) z ↔ M.denote σ ρ base z ∧ AllAt M σ ρ cs z := by
  split
  next h => exact ⟨fun hz => False.elim hz, fun hz => False.elim (inconsistent h z hz.2)⟩
  next => exact fold_conjoin_iff cs base hb hc z

theorem merged_mem (cs ds : List Pat) (q : Pat) :
    q ∈ (cs.reverse ++ ds.reverse).eraseDups ↔ q ∈ cs ∨ q ∈ ds := by
  rw [List.mem_eraseDups, List.mem_append, List.mem_reverse, List.mem_reverse]

theorem merged_iff (cs ds : List Pat) (z : M.Val) :
    AllAt M σ ρ (cs.reverse ++ ds.reverse).eraseDups z ↔
      AllAt M σ ρ cs z ∧ AllAt M σ ρ ds z := by
  constructor
  · intro all
    exact ⟨fun c hc => all c ((merged_mem cs ds c).mpr (.inl hc)),
      fun d hd => all d ((merged_mem cs ds d).mpr (.inr hd))⟩
  · rintro ⟨left, right⟩ q hq
    exact ((merged_mem cs ds q).mp hq).elim (left q) (right q)

/-- The sorting theorem for this signature and valuation is kept separate
    from factoring and attachment, which can also run on intermediate terms. -/
def SoundSort (sig : Signature) (params : List String) (s : KSort)
    (M : Model) (σ : SortEnv) (ρ : Valuation M) : Prop :=
  ∀ q, Checked sig params s q → Included (M.denote σ ρ q) (M.carrier (s.subst σ))

theorem soundSort_of_sorted (hm : M.Sorted sig) (hρ : ρ.Sorted sig KSort.var) :
    SoundSort sig [] s M KSort.var ρ := by
  intro q hq
  rw [KSort.subst_id]
  exact hm.of_every q s hq.2 hq.1 ρ hρ

theorem attach_iff (sorts : SoundSort sig params s M σ ρ)
    (ok : Checked sig params s p) (checked : ∀ c ∈ cs, Checked sig params s c)
    (z : M.Val) :
    M.denote σ ρ (attach s cs p) z ↔ M.denote σ ρ p z ∧ AllAt M σ ρ cs z := by
  have spec := split_spec p ok
  unfold attach
  cases he : splitConditions p with
  | mk base extra =>
    rw [he] at spec
    have hb : SortedAt sig M σ ρ s base := ⟨spec.base.1, sorts _ spec.base⟩
    have hc : ∀ q ∈ (cs.reverse ++ extra.reverse).eraseDups, SortedAt sig M σ ρ s q := by
      intro q hq
      have good : Checked sig params s q :=
        ((merged_mem cs extra q).mp hq).elim (checked q) (fun h => (spec.conditions q h).1)
      exact ⟨good.1, sorts q good⟩
    refine (assemble_iff hb hc z).trans ?_
    rw [merged_iff, spec.meaning M σ ρ z]
    exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- Truth at a fixed valuation, independent of a choice of point. -/
def HoldsAll (M : Model) (σ : SortEnv) (ρ : Valuation M) (cs : List Pat) : Prop :=
  ∀ c ∈ cs, Inhabits (M.denote σ ρ c)

theorem allAt_iff (sorts : SoundSort sig params s M σ ρ)
    (pred : Predicates sig params s cs) (hz : M.carrier (s.subst σ) z) :
    AllAt M σ ρ cs z ↔ HoldsAll M σ ρ cs := by
  constructor
  · intro here c hc
    exact ⟨z, here c hc⟩
  · intro holds c hc
    obtain ⟨y, hy⟩ := holds c hc
    obtain ⟨ok, isPred⟩ := pred c hc
    exact (predicate_uniform c ok isPred ρ y z (sorts c ok y hy) hz).mp hy

theorem split_uniform (sorts : SoundSort sig params s M σ ρ) (ok : Checked sig params s p)
    (z : M.Val) :
    M.denote σ ρ p z ↔ M.denote σ ρ (splitConditions p).1 z ∧
      HoldsAll M σ ρ (splitConditions p).2 := by
  have spec := split_spec p ok
  rw [spec.meaning M σ ρ z]
  constructor
  · rintro ⟨base, here⟩
    exact ⟨base, (allAt_iff sorts spec.conditions (sorts _ spec.base z base)).mp here⟩
  · rintro ⟨base, holds⟩
    exact ⟨base, (allAt_iff sorts spec.conditions (sorts _ spec.base z base)).mpr holds⟩

theorem attach_uniform (sorts : SoundSort sig params s M σ ρ)
    (ok : Checked sig params s p) (pred : Predicates sig params s cs) (z : M.Val) :
    M.denote σ ρ (attach s cs p) z ↔ M.denote σ ρ p z ∧ HoldsAll M σ ρ cs := by
  rw [attach_iff sorts ok (fun c hc => (pred c hc).1) z]
  constructor
  · rintro ⟨hp, here⟩
    exact ⟨hp, (allAt_iff sorts pred (sorts p ok z hp)).mp here⟩
  · rintro ⟨hp, holds⟩
    exact ⟨hp, (allAt_iff sorts pred (sorts p ok z hp)).mpr holds⟩

theorem conditioned_union (sorts : SoundSort sig params s M KSort.var ρ)
    (pred : Predicates sig params s cs) {ps : List Pat}
    (checked : ∀ q ∈ ps, Checked sig params s q) (z : M.Val) :
    M.unionOf ρ (conditioned s cs ps) z ↔
      M.unionOf ρ ps z ∧ HoldsAll M KSort.var ρ cs := by
  constructor
  · rintro ⟨out, member, hz⟩
    unfold conditioned at member
    obtain ⟨mapped, _⟩ := List.mem_filter.mp (List.mem_eraseDups.mp member)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mapped
    obtain ⟨inside, holds⟩ := (attach_uniform sorts (checked a ha) pred z).mp hz
    exact ⟨⟨a, ha, inside⟩, holds⟩
  · rintro ⟨⟨a, ha, inside⟩, holds⟩
    have hz := (attach_uniform sorts (checked a ha) pred z).mpr ⟨inside, holds⟩
    have keep : isBot (attach s cs a) ≠ true := fun h => bot_empty h z hz
    refine ⟨attach s cs a, ?_, hz⟩
    unfold conditioned
    apply List.mem_eraseDups.mpr
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    change (!isBot (attach s cs a)) = true
    cases h : isBot (attach s cs a) with
    | false => rfl
    | true => exact False.elim (keep h)

/-- Lift an exact expansion of a normalized base through source factoring.
    A separate normalization lemma relates the original source to the
    term whose conditions were split off. -/
theorem conditioned_row {w : Frame} {η : Valuation w.M} {source normal : Pat}
    {e : Expansion} (sorts : SoundSort w.sig [] s w.M KSort.var η)
    (ok : Checked w.sig [] s normal)
    (same : SameRegion (w.M.denotes η source) (w.M.denotes η normal))
    (row : Exact w s η ⟨(splitConditions normal).1, e⟩)
    (finals : ∀ q ∈ e.finals, Checked w.sig [] s q)
    (targets : ∀ q ∈ e.successors, Checked w.sig [] s q) :
    Exact w s η ⟨source, ⟨conditioned s (splitConditions normal).2 e.finals,
      conditioned s (splitConditions normal).2 e.successors⟩⟩ := by
  have guards := (split_spec normal ok).conditions
  exact Exact.restrict (C := HoldsAll w.M KSort.var η (splitConditions normal).2)
    row (fun z => (same z).trans (split_uniform sorts ok z))
    (conditioned_union sorts guards finals) (conditioned_union sorts guards targets)

/-- The executable postprocessing of an exact base expansion. -/
theorem finish_exact {w : Frame} {η : Valuation w.M} {source normal : Pat}
    {e : Expansion} (hm : w.M.Sorted w.sig) (hη : η.Sorted w.sig KSort.var)
    (ok : Checked w.sig [] s normal)
    (same : SameRegion (w.M.denotes η source) (w.M.denotes η normal))
    (row : Exact w s η ⟨(splitConditions normal).1, e⟩)
    (finals : ∀ q ∈ e.finals, Checked w.sig [] s q)
    (targets : ∀ q ∈ e.successors, Checked w.sig [] s q) :
    Exact w s η ⟨source, finish s (splitConditions normal).2 e⟩ :=
  conditioned_row (soundSort_of_sorted hm hη) ok same row finals targets

end KoreLean.Exec.Guards
