import Equiv.RoundTrip
import KoreLean.End

open KayoSpec KoreLean

namespace KoreEquiv

def toReasons : List String → Option Reasons
  | [] => none
  | x :: xs => some ⟨x, xs⟩

/-- `Reasons` holds at least one entry.
    `KoreEnd.NoModel []` and `KoreEnd.Open []` have no image. -/
def toEnd : KoreEnd → Option End
  | .Finals ps => (toPats ps).map .finals
  | .NoModel why => (toReasons why).map .noModel
  | .Open why => (toReasons why).map .openPoints
  | .Undetermined entry => some (.undetermined entry)
  | .Unwritable s entry => some (.unwritable (toSort s) entry)
  | .Refused entry => some (.refused entry)
  | .Unsupported ticket => some (.unsupported ticket)

def ofEnd : End → Option KoreEnd
  | .finals ps => (ofPats ps).map .Finals
  | .noModel why => some (.NoModel why.entries)
  | .openPoints why => some (.Open why.entries)
  | .undetermined entry => some (.Undetermined entry)
  | .unwritable s entry => some (.Unwritable (ofSort s) entry)
  | .refused entry => some (.Refused entry)
  | .unsupported ticket => some (.Unsupported ticket)

def RelEnd (k : KoreEnd) (e : End) : Prop := toEnd k = some e

theorem toReasons_entries {why : List String} {r : Reasons} (h : toReasons why = some r) :
    r.entries = why := by
  cases why with
  | nil => cases h
  | cons x xs => cases h; rfl

theorem ofEnd_toEnd {k : KoreEnd} {e : End} (h : toEnd k = some e) : ofEnd e = some k := by
  cases k with
  | Finals ps =>
    simp only [toEnd, Option.map_eq_some_iff] at h
    obtain ⟨xs, hxs, rfl⟩ := h
    simp [ofEnd, ofPats_toPats ps xs hxs]
  | NoModel why =>
    simp only [toEnd, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp [ofEnd, toReasons_entries hr]
  | Open why =>
    simp only [toEnd, Option.map_eq_some_iff] at h
    obtain ⟨r, hr, rfl⟩ := h
    simp [ofEnd, toReasons_entries hr]
  | Unwritable s entry => cases h; simp [ofEnd, ofSort_toSort]
  | Undetermined _ | Refused _ | Unsupported _ => cases h; rfl

theorem toEnd_ofEnd {e : End} {k : KoreEnd} (h : ofEnd e = some k) : toEnd k = some e := by
  cases e with
  | finals ps =>
    simp only [ofEnd, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    simp [toEnd, toPats_ofPats ps ks hks]
  | noModel why => cases h; rfl
  | openPoints why => cases h; rfl
  | unwritable s entry => cases h; simp [toEnd, toSort_ofSort]
  | undetermined _ | refused _ | unsupported _ => cases h; rfl

theorem relEnd_iff (k : KoreEnd) (e : End) : RelEnd k e ↔ ofEnd e = some k :=
  ⟨ofEnd_toEnd, toEnd_ofEnd⟩

theorem toEnd_injective {a b : KoreEnd} {e : End} (ha : toEnd a = some e)
    (hb : toEnd b = some e) : a = b :=
  Option.some.inj ((ofEnd_toEnd ha).symm.trans (ofEnd_toEnd hb))

theorem mem_toPats {ks : List KorePattern} {xs : List Pat} (h : toPats ks = some xs) (p : Pat) :
    p ∈ xs ↔ ∃ k ∈ ks, toPat k = some p := by
  induction ks generalizing xs with
  | nil => cases h; simp
  | cons k ks ih =>
    obtain ⟨a, as', rfl, ha, has⟩ := toPats_cons_some h
    simp only [List.mem_cons, ih has, exists_eq_or_imp, ha, Option.some.injEq]
    exact or_congr eq_comm Iff.rfl

theorem toPats_defined {ks : List KorePattern} {xs : List Pat} (h : toPats ks = some xs)
    {k : KorePattern} (hk : k ∈ ks) : ∃ p, toPat k = some p := by
  induction ks generalizing xs with
  | nil => cases hk
  | cons k' ks ih =>
    obtain ⟨a, as', rfl, ha, has⟩ := toPats_cons_some h
    cases hk with
    | head => exact ⟨a, ha⟩
    | tail _ hk => exact ih has hk

/-- `End.Agrees` on translated final sets is equality of the `KorePattern` sets. -/
theorem finals_agree_iff {ps qs : List KorePattern} {xs ys : List Pat}
    (hp : toPats ps = some xs) (hq : toPats qs = some ys) :
    (End.finals xs).Agrees (.finals ys) ↔ ∀ k, k ∈ ps ↔ k ∈ qs := by
  have move {as' bs : List KorePattern} {us vs : List Pat} (ha : toPats as' = some us)
      (hb : toPats bs = some vs) (sub : ∀ p, p ∈ us → p ∈ vs) (k : KorePattern)
      (hk : k ∈ as') : k ∈ bs := by
    obtain ⟨p, hkp⟩ := toPats_defined ha hk
    obtain ⟨k', hk', hk'p⟩ := (mem_toPats hb p).mp (sub p ((mem_toPats ha p).mpr ⟨k, hk, hkp⟩))
    rw [toPat_injective hkp hk'p]
    exact hk'
  have back {as' bs : List KorePattern} {us vs : List Pat} (ha : toPats as' = some us)
      (hb : toPats bs = some vs) (sub : ∀ k, k ∈ as' → k ∈ bs) (p : Pat)
      (hp : p ∈ us) : p ∈ vs := by
    obtain ⟨k, hk, hkp⟩ := (mem_toPats ha p).mp hp
    exact (mem_toPats hb p).mpr ⟨k, sub k hk, hkp⟩
  constructor
  · intro h k
    exact ⟨move hp hq (fun p => (h p).mp) k, move hq hp (fun p => (h p).mpr) k⟩
  · intro h p
    exact ⟨back hp hq (fun k => (h k).mp) p, back hq hp (fun k => (h k).mpr) p⟩

/-- info: 'KoreEquiv.relEnd_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms relEnd_iff

/-- info: 'KoreEquiv.finals_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finals_agree_iff

end KoreEquiv
