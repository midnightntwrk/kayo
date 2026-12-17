import KoreLean.Proofs.Generated.Seeds

namespace KoreLean.GeneratedModel

/-- Under this restriction a declaration contributes at most one
    result sort. Distinct declarations may contribute the same sort. -/
def monomorphic (sig : Signature) : Bool :=
  sig.declarations.all fun d => d.params.isEmpty

def productive (sig : Signature) : List KSort :=
  derive sig sig.declarations.length

variable {sig : Signature} {a b : List KSort} {n : Nat} {s : KSort}

private theorem round_mono (sub : a ⊆ b) : round sig a ⊆ round sig b := by
  intro t ht
  rw [round_iff] at ht ⊢
  rcases ht with mem | ⟨d, hd, ok, eq⟩
  · exact .inl (sub mem)
  · refine .inr ⟨d, hd, ?_, eq⟩
    simp only [produces, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at ok ⊢
    exact ⟨ok.1, fun u hu => sub (ok.2 u hu)⟩

private theorem increases (sig : Signature) (n : Nat) :
    derive sig n ⊆ derive sig (n + 1) := by
  intro s hs
  rw [derive, round_iff]
  exact .inl hs

private theorem pool (sig : Signature) (n : Nat) :
    derive sig n ⊆ sig.declarations.map (fun d => (d.operation []).result) := by
  induction n with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ n ih =>
    intro t ht
    rw [derive, round_iff] at ht
    rcases ht with mem | ⟨d, hd, _, eq⟩
    · exact ih mem
    · exact List.mem_map.mpr ⟨d, hd, eq⟩

private def Growth (sig : Signature) (n : Nat) : Prop :=
  ∃ t ∈ derive sig (n+1), t ∉ derive sig n

private theorem prior (h : Growth sig (n+1)) : Growth sig n := by
  apply Classical.byContradiction
  intro stop
  have sub : derive sig (n+1) ⊆ derive sig n := by
    intro t ht
    by_cases mem : t ∈ derive sig n
    · exact mem
    · exact False.elim (stop ⟨t, ht, mem⟩)
  obtain ⟨t, ht, fresh⟩ := h
  exact fresh (round_mono (sig := sig) sub ht)

/-- Record one distinct sort for each strict increase. No property of
    the enumeration order or the duplicate-removal strategy is needed. -/
private theorem growth_witness (h : Growth sig n) :
    ∃ ts, ts.Nodup ∧ ts ⊆ derive sig (n+1) ∧ ts.length = n+1 := by
  induction n with
  | zero =>
    obtain ⟨t, ht, _⟩ := h
    refine ⟨[t], by simp, ?_, rfl⟩
    intro u hu
    rw [List.mem_singleton.mp hu]
    exact ht
  | succ n ih =>
    obtain ⟨ts, nd, sub, len⟩ := ih (prior h)
    obtain ⟨t, ht, fresh⟩ := h
    have absent : t ∉ ts := fun hmem => fresh (sub hmem)
    refine ⟨t :: ts, List.nodup_cons.mpr ⟨absent, nd⟩, ?_, congrArg Nat.succ len⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact ht
    · exact increases sig (n+1) (sub mem)

theorem saturated (sig : Signature) : round sig (productive sig) ⊆ productive sig := by
  intro t ht
  by_cases mem : t ∈ productive sig
  · exact mem
  · have grew : Growth sig sig.declarations.length := ⟨t, ht, mem⟩
    obtain ⟨ts, nd, sub, len⟩ := growth_witness grew
    have bound := nd.length_le_of_subset (List.Subset.trans sub (pool sig _))
    rw [List.length_map, len] at bound
    exact False.elim (Nat.not_succ_le_self _ bound)

theorem productive_of_args {f : Operation} (mono : monomorphic sig = true) (ctor : isConstructor sig f)
    (args : ∀ t ∈ f.args, t ∈ productive sig) : f.result ∈ productive sig := by
  obtain ⟨d, ⟨mem, arity, _, eq⟩, mark⟩ := ctor
  unfold monomorphic at mono
  have empty := List.all_eq_true.mp mono d mem
  have params := List.isEmpty_iff.mp empty
  rw [params] at arity
  have ground : f.head.sorts = [] := List.length_eq_zero_iff.mp arity
  rw [ground] at eq
  rw [eq] at args ⊢
  refine saturated sig ?_
  rw [round_iff]
  refine .inr ⟨d, mem, ?_, rfl⟩
  simp only [produces, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨⟨empty, mark⟩, args⟩

theorem all_args {α : Type} {P : KSort → Prop} {ts : List KSort} {xs : List α}
    (arity : ts.length = xs.length) (pairs : ∀ p ∈ ts.zip xs, P p.1) :
    ∀ t ∈ ts, P t := by
  induction ts generalizing xs with
  | nil => exact fun _ h => False.elim (List.not_mem_nil h)
  | cons t ts ih =>
    cases xs with
    | nil => simp at arity
    | cons _ xs =>
      rw [List.zip_cons_cons, List.forall_mem_cons] at pairs
      rw [List.forall_mem_cons]
      exact ⟨pairs.1, ih (xs := xs) (Nat.succ.inj arity) pairs.2⟩

theorem productive_iff (mono : monomorphic sig = true) :
    s ∈ productive sig ↔ ∃ z, Built sig s z := by
  refine ⟨derive_sound (sig := sig) sig.declarations.length s, ?_⟩
  rintro ⟨z, built⟩
  induction built with
  | @node f xs ctor arity _ ih =>
    exact productive_of_args mono ctor (all_args (P := fun t => t ∈ productive sig) arity ih)

end KoreLean.GeneratedModel
