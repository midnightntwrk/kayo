import KoreLean.Proofs.Answers

/-! Syntactic graphs have a useful property independent of denotation.
    An exact adjacency list plus replay characterizes finite paths. -/

namespace KoreLean.Exec

variable {step : Stepper} {rows : Certificate} {root p q : Pat} {R : Pat → Pat → Prop}

theorem records_iff : records rows p = true ↔ Covered rows p := by
  simp only [records, List.contains_iff_mem, List.mem_map, Covered]

theorem replayed (ok : check step root rows = true) :
    ∀ r ∈ rows, step r.source = .ok r.result := by
  simp only [check, Bool.and_eq_true, List.all_eq_true] at ok
  exact fun r hr => replayRow_ok (ok.2 r hr).1

private theorem introduced (rs : Certificate)
    (edges : ∀ r ∈ rs, ∀ v ∈ r.result.successors, R r.source v)
    (known : List Pat) (paths : ∀ v ∈ known, Path R root v)
    (seen : discovered known rs = true) :
    ∀ r ∈ rs, Path R root r.source := by
  induction rs generalizing known with
  | nil => simp
  | cons r rs ih =>
    rw [discovered, Bool.and_eq_true, List.contains_iff_mem] at seen
    have src := paths _ seen.1
    have next : ∀ v ∈ r.result.successors ++ known, Path R root v := by
      intro v hv
      cases List.mem_append.mp hv with
      | inl h => exact src.trans (.cons (edges r (.head _) v h) (.refl v))
      | inr h => exact paths v h
    intro a ha
    cases List.mem_cons.mp ha with
    | inl h => subst a; exact src
    | inr h => exact ih (fun b hb => edges b (.tail _ hb)) _ next seen.2 a h

theorem Covered.follow (closed : ∀ a b, Covered rows a → R a b → Covered rows b)
    (path : Path R p q) (start : Covered rows p) : Covered rows q := by
  induction path with
  | refl => exact start
  | cons edge _ ih => exact ih (closed _ _ start edge)

theorem records_iff_path (ok : check step root rows = true)
    (edges : ∀ r ∈ rows, ∀ v, v ∈ r.result.successors ↔ R r.source v) :
    records rows q = true ↔ Path R root q := by
  rw [records_iff]
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_map] at ok
  constructor
  · rintro ⟨r, hr, rfl⟩
    have first : ∀ v ∈ [root], Path R root v := by
      intro v hv
      rw [List.mem_singleton.mp hv]
      exact .refl root
    exact introduced rows (fun a ha v hv => (edges a ha v).mp hv) [root] first ok.1.1 r hr
  · intro path
    refine Covered.follow ?_ path ok.1.2
    rintro a b ⟨r, hr, rfl⟩ edge
    exact (ok.2 r hr).2 b ((edges r hr b).mpr edge)

end KoreLean.Exec
