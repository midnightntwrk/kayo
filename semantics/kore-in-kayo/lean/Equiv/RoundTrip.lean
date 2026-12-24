import Equiv.Ast

open KayoSpec KoreLean

namespace KoreEquiv

mutual
theorem ofPat_toPat : ∀ (k : KorePattern) (p : Pat), toPat k = some p → ofPat p = some k
  | .ElemVar (.ElemVar n s), p, h => by
    cases h; simp [toElemVar, ofPat, ofSort_toSort]
  | .SetVar (.SetVar n s), p, h => by
    cases h; simp [toSetVar, ofPat, ofSort_toSort]
  | .App a, p, h => by rw [toPat] at h; exact ofPat_toApp a p h
  | .StrLit t, p, h => by cases h; rfl
  | .Top s, p, h => by cases h; simp [ofPat, ofSort_toSort]
  | .Bottom s, p, h => by cases h; simp [ofPat, ofSort_toSort]
  | .Dv s t, p, h => by cases h; simp [ofPat, ofSort_toSort]
  | .LeftAssoc _, p, h => by cases h
  | .RightAssoc _, p, h => by cases h
  | .Not s x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Next s x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Ceil s r x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Floor s r x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Exists s (.ElemVar n t) x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [toElemVar, ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Forall s (.ElemVar n t) x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [toElemVar, ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Mu (.SetVar n t) x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [toSetVar, ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Nu (.SetVar n t) x, p, h => by
    simp only [toPat, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    simp [toSetVar, ofPat, ofPat_toPat x a ha, ofSort_toSort]
  | .Implies s x y, p, h => by
    simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofPat_toPat y b hb, ofSort_toSort]
  | .Iff s x y, p, h => by
    simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofPat_toPat y b hb, ofSort_toSort]
  | .Rewrites s x y, p, h => by
    simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofPat_toPat y b hb, ofSort_toSort]
  | .Equals s r x y, p, h => by
    simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofPat_toPat y b hb, ofSort_toSort]
  | .In s r x y, p, h => by
    simp only [toPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    simp [ofPat, ofPat_toPat x a ha, ofPat_toPat y b hb, ofSort_toSort]
  | .And s ks, p, h => by
    rw [toPat] at h
    split at h
    next a b hab =>
      cases h
      obtain ⟨x, xs, rfl, hx, hxs⟩ := ofPats_cons_some (ofPats_toPats ks [a, b] hab)
      obtain ⟨y, ys, rfl, hy, hys⟩ := ofPats_cons_some hxs
      cases hys
      simp [ofPat, hx, hy, ofSort_toSort]
    next => cases h
  | .Or s ks, p, h => by
    rw [toPat] at h
    split at h
    next a b hab =>
      cases h
      obtain ⟨x, xs, rfl, hx, hxs⟩ := ofPats_cons_some (ofPats_toPats ks [a, b] hab)
      obtain ⟨y, ys, rfl, hy, hys⟩ := ofPats_cons_some hxs
      cases hys
      simp [ofPat, hx, hy, ofSort_toSort]
    next => cases h
theorem ofPat_toApp : ∀ (a : KoreApp) (p : Pat), toApp a = some p → ofPat p = some (.App a)
  | .App f ss ks, p, h => by
    simp only [toApp, Option.map_eq_some_iff] at h
    obtain ⟨as', ha, rfl⟩ := h
    simp [ofPat, ofPats_toPats ks as' ha, ofSorts_toSorts]
theorem ofPats_toPats : ∀ (ks : List KorePattern) (ps : List Pat),
    toPats ks = some ps → ofPats ps = some ks
  | [], ps, h => by cases h; rfl
  | k :: ks, ps, h => by
    simp only [toPats, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    simp [ofPats, ofPat_toPat k a ha, ofPats_toPats ks as' has]
end

mutual
theorem toPat_ofPat : ∀ (p : Pat) (k : KorePattern), ofPat p = some k → toPat k = some p
  | .var ⟨n, t, false⟩, k, h => by cases h; simp [toPat, toElemVar, toSort_ofSort]
  | .var ⟨n, t, true⟩, k, h => by cases h; simp [toPat, toSetVar, toSort_ofSort]
  | .lit t, k, h => by cases h; rfl
  | .top s, k, h => by cases h; simp [toPat, toSort_ofSort]
  | .bot s, k, h => by cases h; simp [toPat, toSort_ofSort]
  | .dv s t, k, h => by cases h; simp [toPat, toSort_ofSort]
  | .app ⟨f, ss⟩ ps, k, h => by
    simp only [ofPat, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    simp [toPat, toApp, toPats_ofPats ps ks hks, toSorts_ofSorts]
  | .un op s p, k, h => by
    cases op <;>
    · simp only [ofPat, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      simp [toPat, toPat_ofPat p a ha, toSort_ofSort]
  | .test op s r p, k, h => by
    cases op <;>
    · simp only [ofPat, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, rfl⟩ := h
      simp [toPat, toPat_ofPat p a ha, toSort_ofSort]
  | .bin op s p q, k, h => by
    cases op <;>
    · simp only [ofPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [toPat, toPats, toPat_ofPat p a ha, toPat_ofPat q b hb, toSort_ofSort]
  | .cmp op s r p q, k, h => by
    cases op <;>
    · simp only [ofPat, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp [toPat, toPat_ofPat p a ha, toPat_ofPat q b hb, toSort_ofSort]
  | .bind op s ⟨n, t, set⟩ p, k, h => by
    cases op <;> cases set <;> simp only [ofPat] at h <;> first
      | cases h
      | (simp only [Option.map_eq_some_iff] at h
         obtain ⟨a, ha, rfl⟩ := h
         simp [toPat, toElemVar, toPat_ofPat p a ha, toSort_ofSort])
      | (split at h
         · simp only [Option.map_eq_some_iff] at h
           obtain ⟨a, ha, rfl⟩ := h
           subst s
           simp [toPat, toSetVar, toPat_ofPat p a ha, toSort_ofSort]
         · cases h)
theorem toPats_ofPats : ∀ (ps : List Pat) (ks : List KorePattern),
    ofPats ps = some ks → toPats ks = some ps
  | [], ks, h => by cases h; rfl
  | p :: ps, ks, h => by
    simp only [ofPats, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, as', has, rfl⟩ := h
    simp [toPats, toPat_ofPat p a ha, toPats_ofPats ps as' has]
end

theorem toPat_injective {a b : KorePattern} {p : Pat}
    (ha : toPat a = some p) (hb : toPat b = some p) : a = b :=
  Option.some.inj ((ofPat_toPat a p ha).symm.trans (ofPat_toPat b p hb))

theorem ofPat_injective {p q : Pat} {k : KorePattern}
    (hp : ofPat p = some k) (hq : ofPat q = some k) : p = q :=
  Option.some.inj ((toPat_ofPat p k hp).symm.trans (toPat_ofPat q k hq))

theorem relPattern_iff (k : KorePattern) (p : Pat) : RelPattern k p ↔ ofPat p = some k :=
  ⟨ofPat_toPat k p, toPat_ofPat p k⟩

/-- info: 'KoreEquiv.relPattern_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relPattern_iff

/-- info: 'KoreEquiv.toPat_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms toPat_injective

/-- info: 'KoreEquiv.ofPat_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ofPat_injective

end KoreEquiv
