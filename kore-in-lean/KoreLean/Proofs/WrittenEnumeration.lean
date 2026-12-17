import KoreLean.Proofs.WrittenFacts

namespace KoreLean.Exec.Context

private theorem enumerate_origin {ctx : Context} {s : KSort} {ps : List Pat}
    (found : ctx.enumerate? s = some ps) :
    ∃ hs, (s, hs) ∈ ctx.info.covers ∧ (∀ h ∈ hs, ctx.sig.profile? h = some ([], s)) ∧
      ps = hs.map (fun h => Pat.app h []) := by
  unfold enumerate? at found
  obtain ⟨⟨t,hs⟩, picked, result⟩ := Option.bind_eq_some_iff.mp found
  have mem := List.mem_of_mem_head? picked
  rw [List.mem_mergeSort, List.mem_filter] at mem
  obtain ⟨source, test⟩ := mem
  obtain ⟨eq, checked⟩ := Bool.and_eq_true_iff.mp test
  have same : t = s := eq_of_beq eq
  subst t
  exact ⟨hs, source, fun h hit => eq_of_beq (List.all_eq_true.mp checked h hit),
    (Option.some.inj result).symm⟩

private theorem nullary_checked {sig : Signature} {h : Head} {s : KSort}
    (profile : sig.profile? h = some ([], s))
    (sorts : h.sorts.all (sig.sortOK []) = true) :
    sig.result? (.app h []) = some s ∧ (Pat.app h []).every (P1.nodeOK sig []) = true := by
  constructor
  · rw [Signature.result?, profile]
    rfl
  · simp [Pat.every, Pat.fold, Pat.foldList, P1.nodeOK, Pat.localSorts, profile, sorts,
      P1.argumentsOK]

private theorem nullary_value {sig : Signature} {M : Model} {η : Valuation M}
    {s : KSort} {f : Operation} {z : M.Val}
    (typed : Written.Profiled sig f) (profile : sig.profile? f.head = some ([], s))
    (value : M.Produces f z) : M.denotes η (.app f.head []) z := by
  have eq : f.args = [] := congrArg Prod.fst (Option.some.inj (typed.1.symm.trans profile))
  obtain ⟨xs, args, rel⟩ := value
  rw [eq] at args
  rw [Model.denotes, Model.app_nullary, Head.subst_id]
  cases xs with
  | nil => exact rel
  | cons _ _ => exact False.elim args

/-- The written cover licenses complete enumeration of the carrier by
    well-sorted terms. Distinct names may still overlap in a model. -/
theorem enumerate_sound {x : Request} {host : Builtin.Host} {s : KSort} {ps : List Pat}
    {std : Standard} {w : Frame} {η : Valuation w.M}
    (valid : P1.Answerable x) (hw : w.Realizes std x) (sorted : η.Sorted w.sig KSort.var)
    (found : (Context.make x host).enumerate? s = some ps) :
    (∀ a ∈ ps, w.sig.result? a = some s ∧ a.every (P1.nodeOK w.sig []) = true) ∧
      ∀ z, w.M.carrier s z ↔ w.M.unionOf η ps z := by
  obtain ⟨hs, picked, profiles, rfl⟩ := enumerate_origin found
  have basis := Written.Indexed.of_frame valid hw
  obtain ⟨cover, sorts⟩ := basis.noJunk (s := s) (hs := hs) picked
  rw [hw.2.1] at sorted ⊢
  have checked : ∀ a ∈ hs.map (fun h => Pat.app h []),
      x.signature.result? a = some s ∧ a.every (P1.nodeOK x.signature []) = true := by
    rw [List.forall_mem_map]
    exact fun h mem => nullary_checked (profiles h mem) (sorts h mem)
  refine ⟨checked, ?_⟩
  intro z
  constructor
  · intro hz
    rcases cover z hz with absurd | ⟨f, listed, _, value⟩
    · exact False.elim absurd
    · exact ⟨.app f.head [], List.mem_map.mpr ⟨f.head, listed.1, rfl⟩,
        nullary_value listed.2 (profiles f.head listed.1) value⟩
  · rintro ⟨a, mem, value⟩
    obtain ⟨out, nodes⟩ := checked a mem
    exact basis.sorted.of_every a s nodes out η sorted z value

/-- A cover listing one generator, possibly repeatedly, is that generator's
    denotation: every element of the carrier is a value of it. -/
theorem onlyValue_sound {x : Request} {host : Builtin.Host} {s : KSort} {c : Pat}
    {std : Standard} {w : Frame} {η : Valuation w.M}
    (valid : P1.Answerable x) (hw : w.Realizes std x) (sorted : η.Sorted w.sig KSort.var)
    (found : (Context.make x host).onlyValue? s = some c) :
    w.sig.result? c = some s ∧ c.every (P1.nodeOK w.sig []) = true ∧
      ∀ z, w.M.carrier s z → w.M.denotes η c z := by
  unfold onlyValue? at found
  obtain ⟨ps, listed, rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨first, head, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨same, result⟩ := Written.after_guard rest
  cases Option.some.inj result
  have mem : c ∈ ps := List.mem_of_mem_head? head
  obtain ⟨checked, carrier⟩ := enumerate_sound valid hw sorted listed
  refine ⟨(checked c mem).1, (checked c mem).2, fun z hz => ?_⟩
  obtain ⟨a, ha, value⟩ := (carrier z).mp hz
  have eq : a = c := eq_of_beq (List.all_eq_true.mp same a ha)
  rw [← eq]
  exact value

end KoreLean.Exec.Context
