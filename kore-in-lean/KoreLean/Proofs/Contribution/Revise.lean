import KoreLean.Proofs.Contribution.Run
import KoreLean.Interpreter.Consistency

namespace KoreLean.Exec.Contribution
open Guards Normalize

variable {ctx : Context} {w : Frame} {η : Valuation w.M} {p src : Pat} {r : Schemas.Instance}

theorem pin {s : KSort} {t u : String} {f : Formula}
    (law : w.Lawful) (ty : w.sig.sortOK [] s = true)
    (mem : f ∈ w.sig.axioms) (fact : factAxiom w.sig f = true)
    (hit : Context.pin? t f = some u) : w.M.token s t = w.M.token s u := by
  obtain ⟨z, hz⟩ := law.text.sorted.nonempty s ty
  let σ : SortEnv := fun _ => s
  obtain ⟨μ, hμ⟩ := valuation_exists law.text.sorted σ z
  have sat := fun a (out : w.sig.result? f.body = some (.var a)) =>
    law.text.fact f mem fact _ out σ (fun _ _ => ty) μ hμ z hz
  unfold Context.pin? at hit
  split at hit
  next a b c d v y body =>
    split at hit
    next ok =>
      cases hit
      have h := sat b (by rw [body]; rfl)
      rw [body, Model.denote, Model.compareRegion, Model.denote, Model.denote] at h
      rw [← (eq_of_beq (Bool.and_eq_true_iff.mp ok).2 : d = t)]
      exact funext fun i => propext (h.2 i)
    · contradiction
  next a b c d e g v y body =>
    split at hit
    next ok =>
      cases hit
      have h := sat b (by rw [body]; rfl)
      simp only [body, Model.denote, Model.compareRegion, Model.binary, KSort.subst, σ] at h
      rw [← (eq_of_beq (Bool.and_eq_true_iff.mp ok).2 : d = t)]
      exact funext fun i => propext ((h.2 i).trans
        ⟨And.right, fun hi => ⟨law.text.sorted.tokens s _ ty i hi, hi⟩⟩)
    · contradiction
  next a x b c d e v y body =>
    split at hit
    next ok =>
      cases hit
      have h := sat a (by rw [body]; rfl)
      simp only [body, Model.denote, Model.quantify, Model.compareRegion, KSort.subst, σ] at h
      have xt := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
      rw [← (eq_of_beq (Bool.and_eq_true_iff.mp ok).2 : e = t)]
      exact funext fun i => propext ((h.2 z (by rw [xt]; exact hz)).2 i)
    · contradiction
  · contradiction

theorem explain (d : Base ctx w η p src r) (law : w.Lawful) :
    Preserves ctx.sig w.M ctx.explainTerm := by
  intro s q hq
  unfold Context.explainTerm
  split
  next a t =>
    have same : a = s := Option.some.inj hq.1
    subst a
    split
    · exact .refl hq
    split
    next u found =>
      obtain ⟨f, mem, test⟩ := List.exists_of_findSome?_eq_some found
      split at test
      next fact =>
        have ty := d.basis.sort _ _ hq
        rw [← d.sig] at ty mem fact
        apply retain hq
        intro μ _
        simpa only [Model.denotes, Model.denote, KSort.subst_id] using pin law ty mem fact test
      · contradiction
    next =>
      dsimp only
      split
      next call found =>
        have ok := List.find?_some found
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        apply retain hq
        intro μ hμ
        have h := (d.norm s call ⟨ok.1.1.1, ok.1.1.2⟩).meaning μ hμ
        rw [ok.2] at h
        exact h.symm
      · exact .refl hq
  next h a =>
    split
    next t out =>
      split
      next found =>
        obtain ⟨decl, mem, test⟩ := List.any_eq_true.mp found
        unfold Context.identityAlias at test
        split at test
        next alias g x y =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
          obtain ⟨⟨⟨elem, rfl⟩, tx⟩, head⟩ := test
          obtain ⟨t', _, _, checked⟩ := unary_parts hq
          have eq : t' = t := Option.some.inj (checked.1.symm.trans out)
          subst t'
          have ty := d.basis.sort _ _ checked
          rw [← d.sig] at mem ty
          apply retain hq
          intro μ hμ
          have ident : ∀ v, w.M.denotes μ a v → ∀ z, w.M.rel h [v] z ↔ z = v := by
            intro v hv z
            obtain ⟨ν, hν⟩ := valuation_exists law.text.sorted (fun _ => t) v
            have inSort := (d.basis.sorted hμ checked).inside v hv
            rw [KSort.subst_id] at inSort
            have sat := law.text.aliases _ _ _ mem (fun _ => t) (fun _ _ => ty)
              (ν.put x v) (hν.put (by rw [tx]; exact inSort)) z
            simpa only [Model.app_unary, Model.elem_iff elem, head, Valuation.put, beq_self_eq_true,
              ite_true, exists_eq_left] using sat
          funext z
          rw [Model.denotes, Model.app_unary, Head.subst_id]
          apply propext
          constructor
          · rintro ⟨v, hv, rel⟩
            exact ((ident v hv z).mp rel).symm ▸ hv
          · exact fun hz => ⟨z, hz, (ident z hz z).mpr rfl⟩
        · contradiction
      · exact .refl hq
    · exact .refl hq
  · exact .refl hq

theorem transfer {M : Model} {sig : Signature} {q : Pat} {μ : Valuation M}
    (same : Context.key p = Context.key q) (sorted : μ.Sorted sig KSort.var) :
    ∃ ν : Valuation M, ν.Sorted sig KSort.var ∧ M.denotes μ p = M.denotes ν q := by
  obtain ⟨ρ, hρ, left⟩ := Schemas.Related.to_ground (Schemas.keys p) sorted
  obtain ⟨ν, hν, right⟩ := Schemas.Related.from_ground (Schemas.keys q) KSort.var hρ
  refine ⟨ν, hν, ?_⟩
  unfold Model.denotes
  rw [left.denote p (fun _ h => h), right.denote q (fun _ h => h), show
    Schemas.ground (Schemas.keys p) KSort.var p = _ from same]
  rfl

def Equivalent (w : Frame) (r : Schemas.Instance) (p q : Pat) : Prop :=
  ∀ μ : Valuation w.M, μ.Sorted w.sig KSort.var →
    ∃ ν : Valuation w.M, ν.Sorted w.sig KSort.var ∧
      w.M.denotes μ p = w.M.denotes ν q ∧
      w.M.denotes μ r.rhs = w.M.denotes ν r.rhs ∧
      w.M.denotes μ r.blocker = w.M.denotes ν r.blocker

theorem Base.domainName (d : Base ctx w η p src r) :
    Checked ctx.sig [] r.sort (ctx.representative src r) ∧
    (∀ v ∈ (ctx.representative src r).freeVars, v.isSet ≠ true) ∧
    Equivalent w r r.lhs (ctx.representative src r) ∧ Equivalent w r (ctx.representative src r) r.lhs := by
  have old : Checked ctx.sig [] r.sort r.lhs ∧ (∀ v ∈ r.lhs.freeVars, v.isSet ≠ true) ∧
      Equivalent w r r.lhs r.lhs ∧ Equivalent w r r.lhs r.lhs := by
    have eq : Equivalent w r r.lhs r.lhs := fun μ hμ => ⟨μ, hμ, rfl, rfl, rfl⟩
    exact ⟨d.left, fun v hv => d.elems _ (List.mem_append_left _ (List.mem_append_left _ hv)), eq, eq⟩
  unfold Context.representative
  split
  next closed =>
    dsimp only
    generalize found : List.find? _ _ = res
    cases res with
    | none => exact old
    | some q =>
      have test := List.find?_some found
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
      obtain ⟨⟨⟨⟨ty, nodes⟩, vars⟩, _⟩, key⟩ := test
      obtain ⟨⟨rhs, pre⟩, _⟩ := by simpa only [Bool.and_eq_true] using closed
      have both : ∀ a b, Context.key a = Context.key b → Equivalent w r a b := by
        intro a b eq μ hμ
        obtain ⟨ν, hν, same⟩ := transfer eq hμ
        exact ⟨ν, hν, same, Model.denote_closed _ _ _ (P1.binderKinds_of_nodes d.right.2) rhs,
          Model.denote_closed _ _ _ (P1.binderKinds_of_nodes d.pre.2) pre⟩
      exact ⟨⟨ty, nodes⟩, List.any_eq_false.mp vars, both _ _ key.symm, both _ _ key⟩
  · exact old

theorem Base.revised (d : Base ctx w η p src r) (law : w.Lawful) :
    Base ctx w η p src (ctx.revise src r) := by
  obtain ⟨left, vars, fwd, rev⟩ := d.domainName
  have rhs : Replaces ctx.sig w.M r.sort r.rhs (ctx.revise src r).rhs := by
    simp only [Context.revise]
    split
    · exact .refl d.right
    · exact (explain d law).bottomUp _ _ d.right
  refine ⟨d.basis, d.sep, d.inj, d.norm, d.sig, d.reads, d.sorted, ?_,
    d.ty, left, rhs.checked, d.pre, ?_, d.scope, d.rem⟩
  · constructor
    · intro μ z hμ h
      obtain ⟨ν, hν, same, right, pre⟩ := rev μ hμ
      obtain ⟨ρ, matched, obs⟩ := d.real.recover ν z hν (same ▸ h)
      rw [d.sig] at hμ
      exact ⟨ρ, matched, obs.lhs.trans same.symm,
        (obs.rhs.trans right.symm).trans (rhs.meaning μ hμ), obs.blocker.trans pre.symm⟩
    · intro σ ρ z fit m
      obtain ⟨ν, hν, h, obs⟩ := d.real.emit σ ρ z fit m
      obtain ⟨μ, hμ, same, right, pre⟩ := fwd ν hν
      refine ⟨μ, hμ, same ▸ h, ?_, ?_⟩
      · rw [d.sig] at hμ
        exact (right.trans (rhs.meaning μ hμ)) ▸ obs.rhs
      · exact pre ▸ obs.blocker
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · rcases List.mem_append.mp h with hl | hr
      · exact vars v hl
      · exact d.elems v (List.mem_append_left _ (List.mem_append_right _ (rhs.support v hr)))
    · exact d.elems v (List.mem_append_right _ h)

end KoreLean.Exec.Contribution

namespace KoreLean.Exec.Contribution
open Guards Normalize Builtin.CheckedCall

variable {ctx : Context} {w : Frame} {M : Model} {s : KSort} {p : Pat}

theorem generalizeCall (b : Basis ctx w.M) (law : w.Lawful) (sig : w.sig = ctx.sig)
    (ty : ctx.sig.sortOK [] s = true) : Preserves ctx.sig w.M (ctx.generalizeCall s) := by
  intro t p hp
  unfold Context.generalizeCall
  split
  next q found =>
    obtain ⟨f, mem, hit⟩ := List.exists_of_findSome?_eq_some found
    unfold Context.overloadAt at hit
    obtain ⟨marks, rest⟩ := guard_some hit
    split at rest
    next u r a d body =>
      dsimp only at rest
      obtain ⟨env, _, rest⟩ := bind_some rest
      obtain ⟨checks, result⟩ := guard_some rest
      cases result
      simp only [Bool.and_eq_true, beq_iff_eq] at checks
      obtain ⟨⟨⟨left, right⟩, ok⟩, matchEq⟩ := checks
      apply retain hp
      intro ρ hρ
      obtain ⟨ν, hν, vals⟩ := realizeBindings b hρ env _ ok
      let σ : SortEnv := fun _ => s
      let vs := Schemas.keys a ++ Schemas.keys d
      obtain ⟨μ, hμ, rel⟩ := Schemas.Related.from_ground vs σ hν
      have fact := (Bool.and_eq_true_iff.mp marks).2
      rw [← sig] at mem fact hμ ty
      obtain ⟨z, hz⟩ := law.text.sorted.nonempty s ty
      have h := law.text.fact f mem fact (.var r) (by rw [body]; rfl)
        σ (fun _ _ => ty) μ hμ z hz
      rw [body, Model.denote, Model.compareRegion, rel.denote a (fun _ h => List.mem_append_left _ h),
        rel.denote d (fun _ h => List.mem_append_right _ h)] at h
      have eq := funext fun y => propext (h.2 y)
      rw [Model.denotes, Model.denotes, ← matchEq,
        denote_plug _ _ right (fun x hx => vals x (List.mem_append_right _ hx)),
        denote_plug _ _ left (fun x hx => vals x (List.mem_append_left _ hx))]
      split <;> first | exact eq.symm | exact eq
    · contradiction
  · exact .refl hp

theorem guardLast (hp : Checked ctx.sig [] s p) :
    Replaces ctx.sig M s p (Context.guardLast p) := by
  unfold Context.guardLast
  split
  next t a b =>
    split
    · have eq : t = s := Option.some.inj hp.1
      subst t
      refine ⟨Sweep.Typed.binary .conj (P1.checked_local hp.2 (.head _)) hp.binary.2 hp.binary.1,
        ?_, fun _ _ => funext fun z => propext and_comm⟩
      intro x hx
      simp only [Pat.freeVars, Pat.fold, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append] at hx ⊢
      exact Or.symm hx
    · exact .refl hp
  · exact .refl hp

theorem rejectMany (b : Basis ctx M) (sep : Separates ctx M) :
    Preserves ctx.sig M ctx.rejectMany := by
  intro s p hp
  unfold Context.rejectMany
  split
  next t u x q =>
    split
    next many =>
      have eq : u = s := Option.some.inj hp.1
      subst u
      obtain ⟨elem, multiple⟩ := Bool.and_eq_true_iff.mp many
      obtain ⟨cover, test⟩ := Bool.and_eq_true_iff.mp multiple
      obtain ⟨a, ha, others⟩ := List.any_eq_true.mp test
      obtain ⟨d, hd, apart⟩ := List.any_eq_true.mp others
      have pa := (List.mem_filter.mp ha).2
      have pd := (List.mem_filter.mp hd).2
      simp only [Bool.and_eq_true, beq_iff_eq] at pa pd
      refine ⟨(Sweep.Domain.bot (b.sort _ _ hp)).checked, by simp [Pat.freeVars, Pat.fold], ?_⟩
      intro ρ hρ
      funext z
      apply propext
      refine ⟨fun h => ?_, False.elim⟩
      obtain ⟨v, hv⟩ := b.inhabited ρ hρ a pa.1.2 pa.2
      obtain ⟨w, hw⟩ := b.inhabited ρ hρ d pd.1.2 pd.2
      have av := (b.sorted hρ pa.1).inside v hv
      have dw := (b.sorted hρ pd.1).inside w hw
      rw [KSort.subst_id] at av dw
      have all := (b.only t q (eq_of_beq cover) ρ hρ).2.2
      have v' := (h.2 v).mpr (all v av)
      have w' := (h.2 w).mpr (all w dw)
      simp only [Bool.not_eq_true'] at elem
      rw [Model.elem_iff elem] at v' w'
      cases v'.trans w'.symm
      exact sep _ _ _ pa.1 pd.1 ρ hρ apart v hv hw
    · exact .refl hp
  · exact .refl hp

theorem Setup.comparisonView {src : Pat} {r : Schemas.Instance} {η : Valuation w.M}
    (d : Setup ctx w η p src r) (law : w.Lawful) :
    Setup ctx w η p (ctx.comparisonView r.sort r.lhs src).2
      { r with lhs := (ctx.comparisonView r.sort r.lhs src).1 } := by
  have general := (generalizeCall d.basis law d.sig d.ty).bottomUp
  have ordered := guardLast (M := w.M) d.left
  have swapped := ordered.trans ((rejectMany d.basis d.sep).bottomUp _ _ ordered.checked)
  have left := swapped.trans (general _ _ swapped.checked)
  have right := general _ _ d.scope
  have both : Replaces ctx.sig w.M r.sort r.lhs (ctx.comparisonView r.sort r.lhs src).1 ∧
      Replaces ctx.sig w.M r.sort src (ctx.comparisonView r.sort r.lhs src).2 := by
    simp only [Context.comparisonView]
    split
    · exact ⟨swapped, .refl d.scope⟩
    split
    · exact ⟨left, right⟩
    · exact ⟨swapped, .refl d.scope⟩
  obtain ⟨left, right⟩ := both
  refine ⟨⟨d.basis, d.sep, d.inj, d.norm, d.sig, d.reads, d.sorted, ?_, d.ty, left.checked,
        d.right, d.pre, ?_, right.checked, ?_⟩, (right.domain d.source).free⟩
  · constructor
    · intro μ z hμ hz
      have eq := left.meaning μ (by rw [← d.sig]; exact hμ)
      obtain ⟨ν, matched, obs⟩ := d.real.recover μ z hμ (eq.symm ▸ hz)
      exact ⟨ν, matched, obs.lhs.trans eq, obs.rhs, obs.blocker⟩
    · intro σ ρ z fits m
      obtain ⟨μ, hμ, lhs, obs⟩ := d.real.emit σ ρ z fits m
      have eq := left.meaning μ (by rw [← d.sig]; exact hμ)
      exact ⟨μ, hμ, eq ▸ lhs, obs.rhs, obs.blocker⟩
  · intro v hv
    apply d.elems v
    simp only [Schemas.Instance.freeVars, List.mem_append] at hv ⊢
    exact hv.imp_left (fun h => h.imp_left (left.support v))
  · dsimp only
    rw [← right.meaning η d.sorted]
    exact d.rem

end KoreLean.Exec.Contribution
