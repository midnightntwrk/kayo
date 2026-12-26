import KoreLean.Proofs.Generated.Model

namespace KoreLean.GeneratedModel

open TermModel (Term)

/-! A finite sufficient check for the seed obligation. It starts with
    no known sorts and closes under monomorphic declarations. Each pass
    constructs one additional layer, without materializing any term. -/

def produces (known : List KSort) (d : SymbolDecl) : Bool :=
  d.params.isEmpty && bare d.attrs "constructor" &&
    (d.operation []).args.all known.contains

def round (sig : Signature) (known : List KSort) : List KSort :=
  (known ++ (sig.declarations.filter (produces known)).map
    (fun d => (d.operation []).result)).eraseDups

def derive (sig : Signature) : Nat → List KSort
  | 0 => []
  | n + 1 => round sig (derive sig n)

@[specialize] def untilStable {α : Type} [BEq α] (step : α → α) : Nat → α → α
  | 0, current => current
  | n + 1, current =>
    let next := step current
    if next == current then current else untilStable step n next

private theorem repeat_step {α : Type} (step : α → α) (n : Nat) (current : α) :
    Nat.repeat step n (step current) = step (Nat.repeat step n current) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Nat.repeat, ih]

theorem untilStable_eq {α : Type} [BEq α] [LawfulBEq α] (step : α → α)
    (n : Nat) (current : α) : untilStable step n current = Nat.repeat step n current := by
  induction n generalizing current with
  | zero => rfl
  | succ n ih =>
    rw [untilStable, Nat.repeat, ← repeat_step step n current]
    dsimp only
    split
    · rename_i stable
      have fixed := eq_of_beq stable
      rw [fixed]
      have repeated : ∀ k, Nat.repeat step k current = current := by
        intro k
        induction k with
        | zero => rfl
        | succ k hk => rw [Nat.repeat, hk, fixed]
      exact (repeated n).symm
    · exact ih _

def deriveFast (sig : Signature) (n : Nat) : List KSort :=
  untilStable (round sig) n []

@[csimp] theorem derive_eq_fast : derive = deriveFast := by
  funext sig n
  rw [deriveFast, untilStable_eq]
  induction n with
  | zero => rfl
  | succ n ih => rw [derive, Nat.repeat, ih]

/-- A single nullary declaration seeds every ground instance of a sort family. -/
def uniform (d : SortDecl) (a : SymbolDecl) : Bool :=
  decide (bare a.attrs "constructor" = true ∧ a.args = [] ∧
    a.params.length = d.params.length ∧ a.params.Nodup ∧
    a.result = .app d.name (a.params.map KSort.var))

/-- The cap is a search budget. A failed check alone says nothing about
    P3. Polymorphic clients can instead supply Seeded directly. -/
def seeds (sig : Signature) : Bool :=
  let known := derive sig sig.declarations.length
  sig.sentences.all fun
    | .sortDecl d => (d.params.isEmpty && known.contains (.app d.name [])) ||
        sig.declarations.any (uniform d)
    | _ => true

variable {sig : Signature} {V : P1.Spec.Context} {s : KSort}

private theorem collect (ts : List KSort) (ok : ∀ t ∈ ts, ∃ z, Built sig t z) :
    ∃ xs : List Term, ts.length = xs.length ∧
      ∀ p ∈ ts.zip xs, Built sig p.1 p.2 := by
  induction ts with
  | nil => exact ⟨[], rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons t ts ih =>
    obtain ⟨z, hz⟩ := ok t (.head _)
    obtain ⟨zs, arity, children⟩ := ih (fun u hu => ok u (.tail _ hu))
    refine ⟨z :: zs, congrArg Nat.succ arity, ?_⟩
    rw [List.zip_cons_cons, List.forall_mem_cons]
    exact ⟨hz, children⟩

theorem build {f : Operation} (ctor : isConstructor sig f)
    (ok : ∀ t ∈ f.args, ∃ z, Built sig t z) : ∃ z, Built sig f.result z := by
  obtain ⟨xs, arity, children⟩ := collect _ ok
  exact ⟨Term.node f.head xs, Built.node ctor arity children⟩

theorem round_iff {known : List KSort} :
    s ∈ round sig known ↔ s ∈ known ∨ ∃ d ∈ sig.declarations,
      produces known d = true ∧ (d.operation []).result = s := by
  simp only [round, List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter,
    and_assoc]

theorem derive_sound (n : Nat) : ∀ t ∈ derive sig n, ∃ z, Built sig t z := by
  induction n with
  | zero => exact fun _ h => False.elim (List.not_mem_nil h)
  | succ n ih =>
    intro t ht
    rw [derive, round_iff] at ht
    rcases ht with earlier | ⟨d, mem, valid, rfl⟩
    · exact ih t earlier
    · simp only [produces, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true,
        List.contains_iff_mem] at valid
      obtain ⟨⟨params, ctor⟩, args⟩ := valid
      have decl : Declared sig d (d.operation []) := by
        refine ⟨mem, ?_, rfl, rfl⟩
        change ([] : List KSort).length = d.params.length
        simp only [params, List.length_nil]
      exact build (f := d.operation []) ⟨d, decl, ctor⟩ (fun u hu => ih u (args u hu))

private theorem instantiate {ns : List String} {ts : List KSort}
    (distinct : ns.Nodup) (arity : ns.length = ts.length) :
    KSort.substList (KSort.inst ns ts) (ns.map KSort.var) = ts := by
  rw [KSort.substList_map, List.map_map]
  induction ns generalizing ts with
  | nil => exact (List.length_eq_zero_iff.mp arity.symm).symm
  | cons n ns ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
      rw [List.map_cons]
      congr 1
      · simp [KSort.subst, KSort.inst]
      · refine Eq.trans ?_ (ih rest (Nat.succ.inj arity))
        apply List.map_congr_left
        intro x mem
        have ne : x ≠ n := fun eq => fresh (eq ▸ mem)
        simp [KSort.subst, KSort.inst, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]

theorem seeds_sound (pr : sig.Presents V) (ok : seeds sig = true) : Seeded sig := by
  intro t valid
  have typed := (P1.Spec.sortOK_iff pr [] t).mp valid
  unfold P1.Spec.WellSorted at typed
  cases typed with
  | var bad => exact False.elim (List.not_mem_nil bad)
  | @app n ts found children =>
    obtain ⟨d, hd, name, arity⟩ := found
    unfold seeds at ok
    have entry := List.all_eq_true.mp ok _ ((pr.text _).mpr hd)
    change ((d.params.isEmpty &&
      (derive sig sig.declarations.length).contains (.app d.name [])) ||
      sig.declarations.any (uniform d)) = true at entry
    rw [← name]
    rcases Bool.or_eq_true_iff.mp entry with mono | poly
    · obtain ⟨empty, seen⟩ := Bool.and_eq_true_iff.mp mono
      have noArgs : ts = [] := List.length_eq_zero_iff.mp
        (arity.symm.trans (List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp empty)))
      rw [noArgs]
      exact derive_sound (sig := sig) sig.declarations.length _ (List.contains_iff_mem.mp seen)
    · obtain ⟨a, mem, check⟩ := List.any_eq_true.mp poly
      obtain ⟨ctor, args, len, distinct, out⟩ := of_decide_eq_true check
      have size := len.trans arity
      have ground := List.all_eq_true.mpr (fun t h => (P1.Spec.sortOK_iff pr [] t).mpr (children t h))
      have decl : Declared sig a (a.operation ts) := ⟨mem, size.symm, ground, rfl⟩
      have result := seed_of_constant (f := a.operation ts) ⟨a, decl, ctor⟩
        (by simp [SymbolDecl.operation, args])
      simpa only [SymbolDecl.operation, out, KSort.subst, instantiate distinct size] using result

end KoreLean.GeneratedModel
