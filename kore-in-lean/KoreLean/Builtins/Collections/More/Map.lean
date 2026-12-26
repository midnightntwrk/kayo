import KoreLean.Builtins.Collections.More.Select

namespace KoreLean.Builtin.Collections.More

/-- Extensional graphs on model elements. In particular the fallback
    branch requires absence of the key, never just failure to find a
    syntactically identical pattern. -/
structure MapLaws (sig : Signature) (M : Model) : Prop where
  found : ∀ r (g : Library sig M .map r) h,
    Named sig h [r.sort,item,item] item "MAP.lookupOrDefault" →
    ∀ xs, Usable M .map xs → ∀ x y d, (x,y) ∈ xs → M.carrier item d →
    ∀ z, M.rel h [g.pack xs,x,d] z ↔ y = z
  fallback : ∀ r (g : Library sig M .map r) h,
    Named sig h [r.sort,item,item] item "MAP.lookupOrDefault" →
    ∀ xs, Usable M .map xs → ∀ x d, M.carrier item x → M.carrier item d →
    x ∉ xs.map Prod.fst → ∀ z, M.rel h [g.pack xs,x,d] z ↔ d = z
  remove : ∀ r (g : Library sig M .map r) h,
    Named sig h [r.sort,item] r.sort "MAP.remove" →
    ∀ xs, Usable M .map xs → ∀ x, M.carrier item x → ∀ ys, Usable M .map ys →
    (∀ e, e ∈ ys ↔ e ∈ xs ∧ e.1 ≠ x) →
    ∀ z, M.rel h [g.pack xs,x] z ↔ g.pack ys = z
  update : ∀ r (g : Library sig M .map r) h,
    Named sig h [r.sort,item,item] r.sort "MAP.update" →
    ∀ xs, Usable M .map xs → ∀ x y, M.carrier item x → M.carrier item y →
    ∀ ys, Usable M .map ys → (∀ e, e ∈ ys ↔ e = (x,y) ∨ (e ∈ xs ∧ e.1 ≠ x)) →
    ∀ z, M.rel h [g.pack xs,x,y] z ↔ g.pack ys = z
  keys : ∀ r (g : Library sig M .map r) t (a : Library sig M .set t) h,
    Named sig h [r.sort] t.sort "MAP.keys" →
    ∀ xs, Usable M .map xs → ∀ ys, Usable M .set ys →
    (∀ x, x ∈ ys.map Prod.fst ↔ x ∈ xs.map Prod.fst) →
    ∀ z, M.rel h [g.pack xs] z ↔ a.pack ys = z

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def orDefault (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s,t,w], [p,q,d] =>
    if t = item ∧ w = item ∧ c.op.result = item ∧ u.accept q = true ∧ u.accept d = true then
      withRole u .map s fun r => input u .map r p fun xs =>
        match KeyBuckets.findOne u.index q xs with
        | none => .unknown
        | some none => .value d
        | some (some v) => .value v
    else .unknown
  | _, _ => .unknown

theorem orDefault_correct (b : Basis u choice M ρ c) (laws : MapLaws u.sig M)
    (hook : c.key = "MAP.lookupOrDefault") : CorrectResult M ρ c (orDefault u c) := by
  unfold orDefault
  split
  next s t w p q d types args =>
    split
    next ok =>
      obtain ⟨rfl,rfl,out,hq,hd⟩ := ok
      apply withRole_correct b
      intro r sort g
      subst s
      apply input_correct b g
      intro xs ready good val
      have named := named_for b.checked types out hook
      have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
      have fb : Value M ρ d (b.atoms.value d) := b.atoms.exactValue _ hd
      rw [KeyBuckets.findOne_eq]
      cases test : find u.cmp q xs with
      | none => exact True.intro
      | some result =>
        have search := find_sound b.atoms hq ready test
        cases result with
        | none =>
          have law := laws.fallback _ g _ named _ good _ _ (b.atoms.typed _ hq)
            (b.atoms.typed _ hd) search
          intro z
          rw [args]
          exact (RangeMap.Runtime.ternary val key fb _ z).trans ((law z).trans (fb z).symm)
        | some v =>
          have law := laws.found _ g _ named _ good _ _ _ search.2 (b.atoms.typed _ hd)
          intro z
          rw [args]
          exact (RangeMap.Runtime.ternary val key fb _ z).trans
            ((law z).trans (b.atoms.exactValue v search.1 z).symm)
    next => exact True.intro
  next => exact True.intro

def eraseKey (u : Runtime) (q : Pat) (xs : Rows Pat) :=
  selectIndexed u.index .key false [(q,q)] xs

theorem eraseKey_correct (b : Basis u choice M ρ c) {q : Pat} (accepted : u.accept q = true)
    {xs ys : Rows Pat} (ready : Ready .map (fun p => u.accept p = true) xs)
    (ok : eraseKey u q xs = some ys) :
    ∀ e, e ∈ liftRows b.atoms.value ys ↔ e ∈ liftRows b.atoms.value xs ∧
      e.1 ≠ b.atoms.value q := by
  rw [eraseKey, selectIndexed_eq] at ok
  have one : Ready .set (fun p => u.accept p = true) [(q,q)] := by simp [Ready,accepted]
  have distinct : ((liftRows b.atoms.value [(q,q)]).map Prod.fst).Nodup := by simp [liftRows]
  intro e
  have same := select_correct b.atoms one distinct ready (byWhat := .key) (keep := false)
    (zs := ys) ok e
  simpa [keepIf, MatchBy.present, liftRows] using same

def remove (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,q] =>
    if c.op.args = [c.op.result,item] ∧ u.accept q = true then
      withRole u .map c.op.result fun r => input u .map r p fun xs =>
        match eraseKey u q xs with
        | none => .unknown
        | some ys => emit u .map r ys
    else .unknown
  | _ => .unknown

theorem remove_correct (b : Basis u choice M ρ c) (laws : MapLaws u.sig M)
    (hook : c.key = "MAP.remove") : CorrectResult M ρ c (remove u c) := by
  unfold remove
  split
  next p q args =>
    split
    next ok =>
      obtain ⟨types,hq⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply input_correct b g
      intro xs ready good val
      cases test : eraseKey u q xs with
      | none => exact True.intro
      | some ys =>
        apply emit_correct b g
        intro output z
        have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
        have law := laws.remove _ g _ (named_for b.checked types sort.symm hook)
          _ good _ (b.atoms.typed _ hq) _ output (eraseKey_correct b hq ready test)
        rw [args]
        exact (val.binary key _ z).trans (law z)
    next => exact True.intro
  next => exact True.intro

def update (u : Runtime) (c : Call) : Result :=
  match c.args with
  | [p,q,d] =>
    if c.op.args = [c.op.result,item,item] ∧ u.accept q = true ∧ u.accept d = true then
      withRole u .map c.op.result fun r => input u .map r p fun xs =>
        match eraseKey u q xs with
        | none => .unknown
        | some ys => emit u .map r ((q,d) :: ys)
    else .unknown
  | _ => .unknown

theorem update_correct (b : Basis u choice M ρ c) (laws : MapLaws u.sig M)
    (hook : c.key = "MAP.update") : CorrectResult M ρ c (update u c) := by
  unfold update
  split
  next p q d args =>
    split
    next ok =>
      obtain ⟨types,hq,hd⟩ := ok
      apply withRole_correct b
      intro r sort g
      rw [← sort] at types
      apply input_correct b g
      intro xs ready good val
      cases test : eraseKey u q xs with
      | none => exact True.intro
      | some ys =>
        apply emit_correct b g
        intro output z
        have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue _ hq
        have entry : Value M ρ d (b.atoms.value d) := b.atoms.exactValue _ hd
        have law := laws.update _ g _ (named_for b.checked types sort.symm hook)
          _ good _ _ (b.atoms.typed _ hq) (b.atoms.typed _ hd) _ output
        rw [args]
        refine (RangeMap.Runtime.ternary val key entry _ z).trans (law ?_ z)
        intro e
        change e ∈ (b.atoms.value q,b.atoms.value d) :: liftRows b.atoms.value ys ↔ _
        rw [List.mem_cons, eraseKey_correct b hq ready test]
    next => exact True.intro
  next => exact True.intro

def keys (u : Runtime) (c : Call) : Result :=
  match c.op.args, c.args with
  | [s], [p] =>
    withRole u .map s fun r =>
    withRole u .set c.op.result fun t =>
    input u .map r p fun xs => emit u .set t (xs.map fun e => (e.1,e.1))
  | _, _ => .unknown

theorem keys_correct (b : Basis u choice M ρ c) (laws : MapLaws u.sig M)
    (hook : c.key = "MAP.keys") : CorrectResult M ρ c (keys u c) := by
  unfold keys
  split
  next s p types args =>
    apply withRole_correct b
    intro r sort g
    subst s
    apply withRole_correct b
    intro t out a
    apply input_correct b g
    intro xs ready good val
    apply emit_correct b a
    intro output z
    have law := laws.keys _ g _ a _ (named_for b.checked types out.symm hook) _ good _ output
    rw [args]
    refine (val.unary _ z).trans (law ?_ z)
    simp [liftRows,List.map_map,Function.comp_def]
  next => exact True.intro

end KoreLean.Builtin.Collections.More
