import KoreLean.Builtins.Substitution

namespace KoreLean.Builtin.Substitution

open Collections (item)

variable {edges : Edges} {x y : Key} {h : Head} {p q : Pat}

/-- A simultaneous substitution never processes the term it just inserted,
    even if the remaining entries would replace that term. -/
theorem simultaneous_item (tail : List Entry) (free : List Key) :
    (occurrence edges x item p).apply (⟨x,q,free⟩ :: tail) [] = .term q := by
  simp [occurrence, place]

/-- The outer binding protects the last argument, including from an
    entry that would be ill-sorted at that position. -/
theorem shadowed (env : List Entry) (bound : List Key) (s : KSort) :
    (occurrence edges x s p).apply env (x :: bound) = .term p := by
  simp [occurrence]

/-- t796. The same variable in a middle argument is free. Its replacement
    may contain the binder name without capture in that position. -/
theorem middle_free (free : List Key) :
    (binder h x [occurrence edges x item p] (occurrence edges x item p)).apply
      [⟨x,q,free⟩] [] = .term (.app h [.dv x.1 x.2,q,p]) := by
  rw [binder]
  change wrap h [.term (.dv x.1 x.2), (occurrence edges x item p).apply [⟨x,q,free⟩] [],
    (occurrence edges x item p).apply [⟨x,q,free⟩] [x]] = _
  rw [simultaneous_item,shadowed]
  rfl

/-- A free binder name in a replacement for a different variable in the
    body forces the unnamed answer. -/
theorem body_capture (ne : x ≠ y) :
    (binder h y [] (occurrence edges x item p)).apply [⟨x,q,[y]⟩] [] = .capture := by
  have out : (occurrence edges x item p).apply [⟨x,q,[y]⟩] [y] = .capture := by
    simp [occurrence, place, ne]
  change wrap h [.term (.dv y.1 y.2), (occurrence edges x item p).apply [⟨x,q,[y]⟩] [y]] = _
  rw [out]
  rfl

theorem chain_rejected (rs : Readings) (sig : Signature) (es : Edges) (a b c : KSort) (p : Pat) :
    walk? rs sig es (.app (injection b c).head [.app (injection a b).head [p]]) = none := by
  rw [walk?,Pat.fold,walkNode]
  simp only [injection,canonical,Bool.false_and]
  cases (Pat.foldList (walkNode rs sig es) [Pat.app ⟨"inj",[a,b]⟩ [p]]).mapM id <;> rfl

/-- For a variable key, a replacement written with two successive casts
    cannot impose any graph obligation, even when the key is unused. -/
theorem no_chain_graph {rs : Readings} {sig : Signature} {es : Edges} {a b s v : KSort}
    {n : String} {p q : Pat} {out : Answer}
    (key : apart sig es (.app (injection v item).head [.dv v n]) = false) :
    ¬ Graph rs sig es s one [s,item,item]
      [p,.app (injection b item).head [.app (injection a b).head [q]],
        .app (injection v item).head [.dv v n]] out := by
  intro g
  generalize hk : one = op at g
  cases g with
  | single _ e =>
    have no := chain_rejected rs sig es a b item q
    unfold injection at no
    simp [entry?,injection,no] at e
  | unusedKey _ check => simp [Pat.every,Pat.fold,injection,canonical] at check
  | wrong h _ => simp [key] at h

theorem oneValue_sound {rs : Readings} {c : Choice} {sig : Signature} {M : Model} {d f}
    (ext : ExtendsReadings c rs) (laws : AttributeLaws sig c M) (decl : Declared sig d f)
    (ok : oneValue rs d = true) : M.Functional f := by
  simp only [oneValue,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem] at ok
  rcases ok with ⟨mark,h⟩|⟨ctor,h⟩
  · exact laws.functional d f decl mark (ext _ _ h)
  · exact laws.ctorCount d f decl ctor (ext _ _ h)

end KoreLean.Builtin.Substitution
