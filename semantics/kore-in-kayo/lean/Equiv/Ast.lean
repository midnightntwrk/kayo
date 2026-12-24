import Spec.Ast
import KoreLean.Syntax

open KayoSpec KoreLean

namespace KoreEquiv

mutual
def toSort : KoreSort → KSort
  | .Var n => .var n
  | .App n ss => .app n (toSorts ss)
def toSorts : List KoreSort → List KSort
  | [] => []
  | s :: ss => toSort s :: toSorts ss
end

mutual
def ofSort : KSort → KoreSort
  | .var n => .Var n
  | .app n ss => .App n (ofSorts ss)
def ofSorts : List KSort → List KoreSort
  | [] => []
  | s :: ss => ofSort s :: ofSorts ss
end

mutual
theorem ofSort_toSort : ∀ s : KoreSort, ofSort (toSort s) = s
  | .Var _ => rfl
  | .App n ss => by rw [toSort, ofSort, ofSorts_toSorts ss]
theorem ofSorts_toSorts : ∀ ss : List KoreSort, ofSorts (toSorts ss) = ss
  | [] => rfl
  | s :: ss => by rw [toSorts, ofSorts, ofSort_toSort s, ofSorts_toSorts ss]
end

mutual
theorem toSort_ofSort : ∀ s : KSort, toSort (ofSort s) = s
  | .var _ => rfl
  | .app n ss => by rw [ofSort, toSort, toSorts_ofSorts ss]
theorem toSorts_ofSorts : ∀ ss : List KSort, toSorts (ofSorts ss) = ss
  | [] => rfl
  | s :: ss => by rw [ofSorts, toSorts, toSort_ofSort s, toSorts_ofSorts ss]
end

theorem toSort_injective {a b : KoreSort} (h : toSort a = toSort b) : a = b := by
  rw [← ofSort_toSort a, h, ofSort_toSort]

theorem ofSort_injective {a b : KSort} (h : ofSort a = ofSort b) : a = b := by
  rw [← toSort_ofSort a, h, toSort_ofSort]

theorem toSorts_injective {a b : List KoreSort} (h : toSorts a = toSorts b) : a = b := by
  rw [← ofSorts_toSorts a, h, ofSorts_toSorts]

theorem toSorts_eq_map (ss : List KoreSort) : toSorts ss = ss.map toSort := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [toSorts, ih, List.map_cons]

def RelSort (k : KoreSort) (s : KSort) : Prop := toSort k = s

theorem relSort_iff (k : KoreSort) (s : KSort) : RelSort k s ↔ ofSort s = k :=
  ⟨fun h => by rw [← h, ofSort_toSort], fun h => by rw [RelSort, ← h, toSort_ofSort]⟩

def toElemVar : KoreElemVar → Var
  | .ElemVar n s => ⟨n, toSort s, false⟩

def toSetVar : KoreSetVar → Var
  | .SetVar n s => ⟨n, toSort s, true⟩

mutual
/-- `KorePattern` keeps multiary `\and`, `\or`, `\left-assoc` and `\right-assoc`.
    `Pat` holds only what the `kore-in-lean` parser emits after it expands them,
    so the translation is defined on binary `\and` and `\or` and undefined on the rest. -/
def toPat : KorePattern → Option Pat
  | .ElemVar x => some (.var (toElemVar x))
  | .SetVar x => some (.var (toSetVar x))
  | .App a => toApp a
  | .StrLit t => some (.lit t)
  | .Top s => some (.top (toSort s))
  | .Bottom s => some (.bot (toSort s))
  | .Not s p => (toPat p).map (.un .neg (toSort s))
  | .And s ps =>
    match toPats ps with
    | some [a, b] => some (.bin .conj (toSort s) a b)
    | _ => none
  | .Or s ps =>
    match toPats ps with
    | some [a, b] => some (.bin .disj (toSort s) a b)
    | _ => none
  | .Implies s p q => (toPat p).bind fun a => (toPat q).map (.bin .imp (toSort s) a)
  | .Iff s p q => (toPat p).bind fun a => (toPat q).map (.bin .iff (toSort s) a)
  | .Exists s x p => (toPat p).map (.bind .ex (toSort s) (toElemVar x))
  | .Forall s x p => (toPat p).map (.bind .all (toSort s) (toElemVar x))
  | .Mu x p => (toPat p).map (.bind .mu (toSetVar x).ty (toSetVar x))
  | .Nu x p => (toPat p).map (.bind .nu (toSetVar x).ty (toSetVar x))
  | .Ceil a r p => (toPat p).map (.test .ceil (toSort a) (toSort r))
  | .Floor a r p => (toPat p).map (.test .floor (toSort a) (toSort r))
  | .Equals a r p q => (toPat p).bind fun x => (toPat q).map (.cmp .eq (toSort a) (toSort r) x)
  | .In a r p q => (toPat p).bind fun x => (toPat q).map (.cmp .mem (toSort a) (toSort r) x)
  | .Next s p => (toPat p).map (.un .next (toSort s))
  | .Rewrites s p q => (toPat p).bind fun a => (toPat q).map (.bin .rewrites (toSort s) a)
  | .Dv s t => some (.dv (toSort s) t)
  | .LeftAssoc _ => none
  | .RightAssoc _ => none
def toApp : KoreApp → Option Pat
  | .App f ss ps => (toPats ps).map (.app ⟨f, toSorts ss⟩)
def toPats : List KorePattern → Option (List Pat)
  | [] => some []
  | p :: ps => (toPat p).bind fun a => (toPats ps).map (a :: ·)
end

mutual
/-- `Pat` admits a set variable under `\exists`, an element variable under `\mu`,
    and a fixed point whose sort differs from its variable's sort.
    `KorePattern` cannot write any of them, so the inverse is undefined there. -/
def ofPat : Pat → Option KorePattern
  | .var ⟨n, t, false⟩ => some (.ElemVar (.ElemVar n (ofSort t)))
  | .var ⟨n, t, true⟩ => some (.SetVar (.SetVar n (ofSort t)))
  | .lit t => some (.StrLit t)
  | .app h ps => (ofPats ps).map fun ks => .App (.App h.name (ofSorts h.sorts) ks)
  | .top s => some (.Top (ofSort s))
  | .bot s => some (.Bottom (ofSort s))
  | .un .neg s p => (ofPat p).map (.Not (ofSort s))
  | .un .next s p => (ofPat p).map (.Next (ofSort s))
  | .bin .conj s p q => (ofPat p).bind fun a => (ofPat q).map fun b => .And (ofSort s) [a, b]
  | .bin .disj s p q => (ofPat p).bind fun a => (ofPat q).map fun b => .Or (ofSort s) [a, b]
  | .bin .imp s p q => (ofPat p).bind fun a => (ofPat q).map (.Implies (ofSort s) a)
  | .bin .iff s p q => (ofPat p).bind fun a => (ofPat q).map (.Iff (ofSort s) a)
  | .bin .rewrites s p q => (ofPat p).bind fun a => (ofPat q).map (.Rewrites (ofSort s) a)
  | .bind .ex s ⟨n, t, false⟩ p => (ofPat p).map (.Exists (ofSort s) (.ElemVar n (ofSort t)))
  | .bind .all s ⟨n, t, false⟩ p => (ofPat p).map (.Forall (ofSort s) (.ElemVar n (ofSort t)))
  | .bind .mu s ⟨n, t, true⟩ p =>
    if s = t then (ofPat p).map (.Mu (.SetVar n (ofSort t))) else none
  | .bind .nu s ⟨n, t, true⟩ p =>
    if s = t then (ofPat p).map (.Nu (.SetVar n (ofSort t))) else none
  | .bind _ _ _ _ => none
  | .test .ceil a r p => (ofPat p).map (.Ceil (ofSort a) (ofSort r))
  | .test .floor a r p => (ofPat p).map (.Floor (ofSort a) (ofSort r))
  | .cmp .eq a r p q => (ofPat p).bind fun x => (ofPat q).map (.Equals (ofSort a) (ofSort r) x)
  | .cmp .mem a r p q => (ofPat p).bind fun x => (ofPat q).map (.In (ofSort a) (ofSort r) x)
  | .dv s t => some (.Dv (ofSort s) t)
def ofPats : List Pat → Option (List KorePattern)
  | [] => some []
  | p :: ps => (ofPat p).bind fun a => (ofPats ps).map (a :: ·)
end

def RelPattern (k : KorePattern) (p : Pat) : Prop := toPat k = some p

theorem toPats_cons_some {k : KorePattern} {ks : List KorePattern} {qs : List Pat}
    (h : toPats (k :: ks) = some qs) :
    ∃ a as', qs = a :: as' ∧ toPat k = some a ∧ toPats ks = some as' := by
  rw [toPats] at h
  cases ha : toPat k with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    cases hb : toPats ks with
    | none => rw [hb] at h; cases h
    | some as' =>
      rw [hb] at h
      cases h
      exact ⟨a, as', rfl, rfl, rfl⟩

theorem toPats_pair {ks : List KorePattern} {a b : Pat} (h : toPats ks = some [a, b]) :
    ∃ x y, ks = [x, y] ∧ toPat x = some a ∧ toPat y = some b := by
  match ks, h with
  | x :: y :: [], h =>
    obtain ⟨a', as', e, hx, h⟩ := toPats_cons_some h
    obtain ⟨b', bs', e', hy, _⟩ := toPats_cons_some h
    cases e
    cases e'
    exact ⟨x, y, rfl, hx, hy⟩
  | x :: y :: z :: zs, h =>
    obtain ⟨_, _, e, _, h⟩ := toPats_cons_some h
    obtain ⟨_, _, e', _, h⟩ := toPats_cons_some h
    obtain ⟨_, _, e'', _, _⟩ := toPats_cons_some h
    cases e
    cases e'
    cases e''
  | [x], h =>
    obtain ⟨_, _, e, _, h⟩ := toPats_cons_some h
    cases e
    cases h

theorem ofPats_cons_some {p : Pat} {ps : List Pat} {ks : List KorePattern}
    (h : ofPats (p :: ps) = some ks) :
    ∃ a as', ks = a :: as' ∧ ofPat p = some a ∧ ofPats ps = some as' := by
  rw [ofPats] at h
  cases ha : ofPat p with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    cases hb : ofPats ps with
    | none => rw [hb] at h; cases h
    | some as' =>
      rw [hb] at h
      cases h
      exact ⟨a, as', rfl, rfl, rfl⟩

end KoreEquiv
