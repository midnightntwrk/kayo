import KoreLean.Builtins.Collections.More.Framework

namespace KoreLean.Builtin.Collections.Sequence

open More (Library withRole withRole_correct input input_correct emit emit_correct)

/-- t504. Preserve a trailing representative of every model item.
    Equality is delegated to the same reader as all collection lookups. -/
def dedup (cmp : Pat → Pat → Option Bool) : Rows Pat → Option (Rows Pat)
  | [] => some []
  | row :: xs => do
    let found ← find cmp row.1 xs
    let rest ← dedup cmp xs
    return if found.isSome then rest else row :: rest

def dedupIndexed {cmp : Pat → Pat → Option Bool} (index : Indexer cmp) :=
  KeyBuckets.fold index (fun row hit tail => do
    let found ← hit
    let rest ← tail
    return if found.isSome then rest else row :: rest) (some []) (dedup cmp)

theorem dedupIndexed_eq {cmp : Pat → Pat → Option Bool} (index : Indexer cmp) :
    dedupIndexed index = dedup cmp :=
  KeyBuckets.fold_eq _ _ _ _ rfl (fun _ _ => by rw [dedup])

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

theorem dedup_correct (b : Basis u choice M ρ c)
    {xs ys : Rows Pat} (ok : Ready .list (fun p => u.accept p = true) xs)
    (runEq : dedup u.cmp xs = some ys) :
    ∀ x, x ∈ (liftRows b.atoms.value ys).map Prod.fst ↔
      x ∈ (liftRows b.atoms.value xs).map Prod.fst := by
  induction xs generalizing ys with
  | nil =>
    have eq : [] = ys := Option.some.inj runEq
    subst ys
    exact fun _ => Iff.rfl
  | cons row xs ih =>
    rw [dedup] at runEq
    obtain ⟨found,test,rest⟩ := CheckedCall.bind_some runEq
    obtain ⟨zs,tail,out⟩ := CheckedCall.bind_some rest
    have eq : (if found.isSome then zs else row :: zs) = ys := Option.some.inj out
    have ready : Ready .list (fun p => u.accept p = true) xs := fun p h => ok p (.tail _ h)
    have fact := find_sound b.atoms (ok row (.head _)).1 ready test
    have keys := ih ready tail
    intro x
    rw [← eq]
    change _ ↔ x ∈ b.atoms.value row.1 :: (liftRows b.atoms.value xs).map Prod.fst
    rw [List.mem_cons]
    cases found with
    | none =>
      change x ∈ b.atoms.value row.1 :: (liftRows b.atoms.value zs).map Prod.fst ↔ _
      rw [List.mem_cons, keys]
    | some v =>
      change x ∈ (liftRows b.atoms.value zs).map Prod.fst ↔ _
      rw [keys]
      constructor
      · exact Or.inr
      · rintro (eq | mem)
        · subst x
          exact List.mem_map.mpr ⟨_,fact.2,rfl⟩
        · exact mem

structure TransformLaws (sig : Signature) (M : Model) : Prop where
  dedup : ∀ r (g : Library sig M .list r) t (a : Library sig M .set t) h,
    Named sig h [r.sort] t.sort "SET.list2set" →
    ∀ xs, Usable M .list xs → ∀ ys, Usable M .set ys →
    (∀ x, x ∈ ys.map Prod.fst ↔ x ∈ xs.map Prod.fst) →
    ∀ z, M.rel h [g.pack xs] z ↔ a.pack ys = z
  push : ∀ r (g : Library sig M .list r) h,
    Named sig h [item,r.sort] r.sort "LIST.push" →
    ∀ x, M.carrier item x → ∀ xs, Usable M .list xs →
    ∀ z, M.rel h [x,g.pack xs] z ↔ g.pack ((x,x) :: xs) = z

def list2set (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [p] =>
    withRole u .list s fun r =>
    withRole u .set c.op.result fun t =>
    input u .list r p fun xs =>
      match dedupIndexed u.index xs with
      | none => .unknown
      | some ys => emit u .set t ys
  | _, _ => .unknown

theorem list2set_correct (b : Basis u choice M ρ c) (laws : TransformLaws u.sig M)
    (hk : c.key = "SET.list2set") : CorrectResult M ρ c (list2set u c) := by
  unfold list2set
  split
  next s p types args =>
    apply withRole_correct b
    intro r sort g
    rw [← sort] at types
    apply withRole_correct b
    intro t out a
    apply input_correct b g
    intro xs ready good val
    rw [dedupIndexed_eq]
    cases runEq : dedup u.cmp xs with
    | none => exact True.intro
    | some ys =>
      apply emit_correct b a
      intro output z
      have law := laws.dedup _ g _ a _ (named_for b.checked types out.symm hk)
        _ good _ output (dedup_correct b ready runEq)
      rw [args]
      exact (val.unary _ z).trans (law z)
  next => exact True.intro

/-- t564. Push is a prepend, including when a duplicate is introduced. -/
def push (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [q,p] =>
    if c.op.args = [item,c.op.result] ∧ u.accept q = true then
      withRole u .list c.op.result fun r =>
      input u .list r p fun xs => emit u .list r ((q,q) :: xs)
    else .unknown
  | _ => .unknown

theorem push_correct (b : Basis u choice M ρ c) (laws : TransformLaws u.sig M)
    (hk : c.key = "LIST.push") : CorrectResult M ρ c (push u c) := by
  unfold push
  split
  next q p args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply input_correct b g
      intro xs _ good val
      apply emit_correct b g
      intro _ z
      have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have law := laws.push _ g _ (named_for b.checked types sort.symm hk)
        _ (b.atoms.typed _ hq) _ good
      rw [args]
      exact (key.binary val _ z).trans (law z)
    next => exact True.intro
  next => exact True.intro

end KoreLean.Builtin.Collections.Sequence
