import KoreLean.Builtins.Collections.Runtime

namespace KoreLean.Builtin.Collections.Runtime

variable {u : Runtime} {choice : Choice} {M : Model} {ρ : Valuation M} {c : Call}

def lookup (u : Runtime) (c : Call) (s t : KSort) (p q : Pat) : Result :=
  if t = item ∧ c.op.result = item ∧ u.accept q = true then
    u.withRows .map s p fun xs =>
      match KeyBuckets.findOne u.index q xs with
      | none => .unknown
      | some none => .undefined
      | some (some v) => .value v
  else .unknown

theorem lookup_correct (b : Basis u choice M ρ c) {s t : KSort} {p q : Pat}
    (hk : c.key = "MAP.lookup") (types : c.op.args = [s,t]) (args : c.args = [p,q]) :
    CorrectResult M ρ c (u.lookup c s t p q) := by
  unfold lookup
  split
  next ok =>
    obtain ⟨sortKey, out, accepted⟩ := ok
    subst t
    apply withRows_correct b
    intro r sort g xs good usable val
    subst s
    have named := named_for b.checked types out hk
    have key : Value M ρ q (b.atoms.value q) := b.atoms.exactValue q accepted
    rw [KeyBuckets.findOne_eq]
    cases test : find u.cmp q xs with
    | none => exact True.intro
    | some hit =>
      have search := find_sound b.atoms accepted good test
      cases hit with
      | none =>
        have absent := g.missing rfl _ named _ usable _ (b.atoms.typed q accepted) search
        rintro ⟨z,hz⟩
        rw [args] at hz
        exact absent z ((val.binary key _ z).mp hz)
      | some v =>
        have law := g.lookup rfl _ named _ usable _ _ search.2
        intro z
        rw [args]
        exact (val.binary key _ z).trans ((law z).trans (b.atoms.exactValue v search.1 z).symm)
  next => exact True.intro

def get (u : Runtime) (c : Call) (s t : KSort) (p q : Pat) : Result :=
  match q with
  | .dv v text =>
    if v = t ∧ c.op.result = item ∧ domainName? u.sig t = some integers.hook then
      match intToken? text with
      | none => .unknown
      | some i =>
        u.withRows .list s p fun xs =>
          match position xs i with
          | some row => .value row.1
          | none =>
            if (offRange.key, "no-value") ∈ u.rs then .undefined else .unknown
    else .unknown
  | _ => .unknown

private theorem positioned {xs : Rows Pat} {i : Int} {row : Pat × Pat}
    (h : position xs i = some row) : row ∈ xs := by
  let j := if i < 0 then Int.ofNat xs.length + i else i
  change (if j < 0 then none else xs[j.toNat]?) = some row at h
  split at h
  · contradiction
  · exact List.mem_of_getElem? h

theorem get_correct (b : Basis u choice M ρ c) {s t : KSort} {p q : Pat}
    (hk : c.key = "LIST.get") (types : c.op.args = [s,t]) (args : c.args = [p,q]) :
    CorrectResult M ρ c (u.get c s t p q) := by
  cases q with
  | dv v text =>
    simp only [get]
    split
    next ok =>
      obtain ⟨eq, out, domain⟩ := ok
      subst v
      have goodSort : u.sig.sortOK [] t = true :=
        List.all_eq_true.mp b.checked.operands t (by rw [types]; simp)
      obtain ⟨ri⟩ := b.laws.ints t goodSort domain
      cases num : intToken? text with
      | none => exact True.intro
      | some i =>
        simp only
        have key : Value M ρ (.dv t text) (ri.encode i) :=
          (Scalar.Spells.int num).denotes ri ρ
        apply withRows_correct b
        intro r sort g xs ready usable val
        subst s
        have named := named_for b.checked types out hk
        have mapped := position_lift b.atoms.value xs i
        cases pos : position xs i with
        | some row =>
          rw [pos] at mapped
          have law := g.get rfl _ _ named domain ri _ usable i
            (b.atoms.value row.1, b.atoms.value row.2) mapped
          have accepted := (ready row (positioned pos)).1
          intro z
          rw [args]
          exact (val.binary key _ z).trans
            ((law z).trans (b.atoms.exactValue _ accepted z).symm)
        | none =>
          simp only
          split
          next active =>
            rw [pos] at mapped
            have absent := g.outOfBounds rfl (b.selected _ _ active) _ _ named domain ri
              _ usable i mapped
            rintro ⟨z,hz⟩
            rw [args] at hz
            exact absent z ((val.binary key _ z).mp hz)
          next => exact True.intro
    next => exact True.intro
  | _ => exact True.intro

end KoreLean.Builtin.Collections.Runtime
