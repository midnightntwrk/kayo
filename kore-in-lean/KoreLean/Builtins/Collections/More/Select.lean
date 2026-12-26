import KoreLean.Builtins.Collections.More.Framework

namespace KoreLean.Builtin.Collections.More

variable {α : Type}

theorem functional {xs : Rows α} (distinct : (xs.map Prod.fst).Nodup)
    {k x y : α} (hx : (k,x) ∈ xs) (hy : (k,y) ∈ xs) : x = y := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp hx with eq | left
    · subst a
      rcases List.mem_cons.mp hy with eq | right
      · exact (Prod.mk.inj eq).2.symm
      · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,right,rfl⟩))
    · rcases List.mem_cons.mp hy with eq | right
      · subst a
        exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,left,rfl⟩))
      · exact ih distinct.2 left right

/-- Map difference compares pairs. Removing the keys of a map instead
    discards every old binding at each common key, even for unequal values. -/
inductive MatchBy where
  | key | pair

def MatchBy.present : MatchBy → α × α → Rows α → Prop
  | .key, p, ys => p.1 ∈ ys.map Prod.fst
  | .pair, p, ys => p ∈ ys

def hit (cmp : Pat → Pat → Option Bool) (byWhat : MatchBy) (p : Pat × Pat)
    (ys : Rows Pat) : Option Bool :=
  match find cmp p.1 ys with
  | none => none
  | some none => some false
  | some (some v) =>
    match byWhat with
    | .key => some true
    | .pair => cmp p.2 v

def liftPair {β : Type} (f : α → β) (p : α × α) : β × β := (f p.1,f p.2)

variable {M : Model} {ρ : Valuation M} {accept : Pat → Bool} {cmp : Pat → Pat → Option Bool}
  {k j : Kind} {ys : Rows Pat}

theorem hit_correct (a : Items M ρ accept cmp)
    (good : Ready j (fun q => accept q = true) ys)
    (distinct : ((liftRows a.value ys).map Prod.fst).Nodup)
    {byWhat : MatchBy} {p : Pat × Pat} (hp : accept p.1 = true) (hv : accept p.2 = true)
    {ans : Bool} (ok : hit cmp byWhat p ys = some ans) :
    ans = true ↔ byWhat.present (liftPair a.value p) (liftRows a.value ys) := by
  unfold hit at ok
  cases test : find cmp p.1 ys with
  | none => rw [test] at ok; contradiction
  | some q =>
    rw [test] at ok
    have result := find_sound a hp good test
    cases q with
    | none =>
      have no : false = ans := Option.some.inj ok
      rw [← no]
      cases byWhat with
      | key =>
        exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (result h)⟩
      | pair =>
        exact ⟨fun h => False.elim (Bool.false_ne_true h),
          fun h => False.elim (result (List.mem_map.mpr ⟨_,h,rfl⟩))⟩
    | some v =>
      cases byWhat with
      | key =>
        exact ⟨fun _ => List.mem_map.mpr ⟨_,result.2,rfl⟩,fun _ => (Option.some.inj ok).symm⟩
      | pair =>
        change ans = true ↔ (a.value p.1, a.value p.2) ∈ liftRows a.value ys
        rw [a.reflects p.2 v hv result.1 ans ok]
        exact ⟨fun h => by rw [h]; exact result.2,fun h => functional distinct h result.2⟩

def keepIf (keep : Bool) (P : Prop) : Prop := if keep then P else ¬P

theorem keepIf_iff {keep b : Bool} {P : Prop} (eq : b = true ↔ P) :
    b = keep ↔ keepIf keep P := by
  cases keep <;> cases b <;> simp [keepIf, ← eq]

def select (cmp : Pat → Pat → Option Bool) (byWhat : MatchBy) (keep : Bool) (ys : Rows Pat) :
    Rows Pat → Option (Rows Pat)
  | [] => some []
  | p :: ps => do
    let found ← hit cmp byWhat p ys
    let tail ← select cmp byWhat keep ys ps
    return if found = keep then p :: tail else tail

private def selectBy (cmp : Pat → Pat → Option Bool)
    (query : Pat → Option (Option Pat)) (mode : MatchBy) (keep : Bool) :
    Rows Pat → Option (Rows Pat)
  | [] => some []
  | p :: ps => do
    let found ← (match query p.1 with
      | none => none
      | some none => some false
      | some (some v) => match mode with
        | .key => some true
        | .pair => cmp p.2 v)
    let tail ← selectBy cmp query mode keep ps
    return if found = keep then p :: tail else tail

private def prepare (index : Indexer cmp) (ys : Rows Pat) : Pat → Option (Option Pat) :=
  match ys with
  | (p,_) :: _ =>
    match index p with
    | some i =>
      match KeyBuckets.build i ys with
      | some b => b.query
      | none => fun q => find cmp q ys
    | none => fun q => find cmp q ys
  | [] => fun _ => some none

private theorem prepare_eq (index : Indexer cmp) (ys : Rows Pat) :
    prepare index ys = fun q => find cmp q ys := by
  unfold prepare
  split
  · split
    · split
      next b _ => exact funext b.query_eq
      · rfl
    · rfl
  · rfl

def selectIndexed (index : Indexer cmp) (mode : MatchBy) (keep : Bool) (ys : Rows Pat) :=
  selectBy cmp (prepare index ys) mode keep

theorem selectIndexed_eq (index : Indexer cmp) (mode : MatchBy) (keep : Bool) (ys : Rows Pat) :
    selectIndexed index mode keep ys = select cmp mode keep ys := by
  unfold selectIndexed
  rw [prepare_eq]
  funext xs
  induction xs with
  | nil => rfl
  | cons p ps ih => rw [selectBy, select, ih]; rfl

theorem select_correct (a : Items M ρ accept cmp)
    (good : Ready j (fun q => accept q = true) ys)
    (distinct : ((liftRows a.value ys).map Prod.fst).Nodup)
    {xs zs : Rows Pat} (ready : Ready k (fun q => accept q = true) xs)
    {byWhat : MatchBy} {keep : Bool} (ok : select cmp byWhat keep ys xs = some zs) :
    ∀ e, e ∈ liftRows a.value zs ↔ e ∈ liftRows a.value xs ∧
      keepIf keep (byWhat.present e (liftRows a.value ys)) := by
  induction xs generalizing zs with
  | nil =>
    have eq : [] = zs := Option.some.inj ok
    subst zs
    simp [liftRows]
  | cons p ps ih =>
    rw [select] at ok
    obtain ⟨b,check,tail⟩ := CheckedCall.bind_some ok
    obtain ⟨us,rest,out⟩ := CheckedCall.bind_some tail
    have eq : (if b = keep then p :: us else us) = zs := Option.some.inj out
    obtain ⟨key,val,_⟩ := ready p (.head _)
    have first := keepIf_iff (keep := keep) (hit_correct a good distinct key val check)
    have nextRows := ih (fun t ht => ready t (.tail _ ht)) rest
    intro e
    rw [← eq]
    change _ ↔ e ∈ liftPair a.value p :: liftRows a.value ps ∧ _
    rw [List.mem_cons]
    split
    next yes =>
      change e ∈ liftPair a.value p :: liftRows a.value us ↔ _
      rw [List.mem_cons, nextRows]
      constructor
      · rintro (h | ⟨mem,ok⟩)
        · subst e
          exact ⟨.inl rfl,first.mp yes⟩
        · exact ⟨.inr mem,ok⟩
      · rintro ⟨h | mem,ok⟩
        · exact .inl h
        · exact .inr ⟨mem,ok⟩
    next no =>
      rw [nextRows]
      constructor
      · exact fun h => ⟨.inr h.1,h.2⟩
      · rintro ⟨h | mem,ok⟩
        · subst e
          exact False.elim (no (first.mpr ok))
        · exact ⟨mem,ok⟩

end KoreLean.Builtin.Collections.More
