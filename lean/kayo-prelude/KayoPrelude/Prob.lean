module

public import KayoPrelude.Refine

@[expose] public section
namespace KayoPrelude

structure ErrBound where
  num : Nat
  den : Nat
  den_pos : 0 < den

namespace ErrBound

def ofNat (n : Nat) : ErrBound := ⟨n, 1, Nat.zero_lt_one⟩

instance (n : Nat) : OfNat ErrBound n := ⟨ofNat n⟩

def dyadic (k bits : Nat) : ErrBound := ⟨k, 2 ^ bits, Nat.two_pow_pos bits⟩

def add (a b : ErrBound) : ErrBound :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

instance : Add ErrBound := ⟨add⟩

def le (a b : ErrBound) : Prop := a.num * b.den ≤ b.num * a.den

instance : LE ErrBound := ⟨le⟩

instance (a b : ErrBound) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

theorem le_def (a b : ErrBound) : a ≤ b ↔ a.num * b.den ≤ b.num * a.den := Iff.rfl

theorem add_num (a b : ErrBound) : (a + b).num = a.num * b.den + b.num * a.den := rfl

theorem add_den (a b : ErrBound) : (a + b).den = a.den * b.den := rfl

theorem le_refl (a : ErrBound) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : ErrBound} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rw [le_def] at *
  apply Nat.le_of_mul_le_mul_right _ b.den_pos
  calc a.num * c.den * b.den
      = a.num * b.den * c.den := by ac_rfl
    _ ≤ b.num * a.den * c.den := Nat.mul_le_mul_right _ h1
    _ = b.num * c.den * a.den := by ac_rfl
    _ ≤ c.num * b.den * a.den := Nat.mul_le_mul_right _ h2
    _ = c.num * a.den * b.den := by ac_rfl

theorem zero_le (a : ErrBound) : (0 : ErrBound) ≤ a := by
  rw [le_def]
  show 0 * a.den ≤ a.num * 1
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem le_add_right (a b : ErrBound) : a ≤ a + b := by
  rw [le_def, add_num, add_den]
  calc a.num * (a.den * b.den)
      = a.num * b.den * a.den := by ac_rfl
    _ ≤ (a.num * b.den + b.num * a.den) * a.den :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem le_add_left (a b : ErrBound) : b ≤ a + b := by
  rw [le_def, add_num, add_den]
  calc b.num * (a.den * b.den)
      = b.num * a.den * b.den := by ac_rfl
    _ ≤ (a.num * b.den + b.num * a.den) * b.den :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem add_comm (a b : ErrBound) : a + b = b + a := by
  show add a b = add b a
  simp only [add, Nat.add_comm (a.num * b.den), Nat.mul_comm a.den]

theorem ext {a b : ErrBound} (hn : a.num = b.num) (hd : a.den = b.den) : a = b := by
  cases a
  cases b
  cases hn
  cases hd
  rfl

theorem add_assoc (a b c : ErrBound) : a + b + c = a + (b + c) := by
  apply ext
  · show (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
      a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den
    grind
  · exact Nat.mul_assoc _ _ _

theorem add_le_add {a a' b b' : ErrBound} (ha : a ≤ a') (hb : b ≤ b') : a + b ≤ a' + b' := by
  rw [le_def] at ha hb
  rw [le_def, add_num, add_den, add_num, add_den]
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = a.num * a'.den * (b.den * b'.den) + b.num * b'.den * (a.den * a'.den) := by grind
    _ ≤ a'.num * a.den * (b.den * b'.den) + b'.num * b.den * (a.den * a'.den) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by grind

theorem add_zero_le (a : ErrBound) : a + 0 ≤ a := by
  rw [le_def, add_num, add_den]
  show (a.num * 1 + 0 * a.den) * a.den ≤ a.num * (a.den * 1)
  rw [Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.mul_one]
  exact Nat.le_refl _

theorem zero_add_le (a : ErrBound) : 0 + a ≤ a := by
  rw [add_comm]
  exact add_zero_le a

def Holds (ε : ErrBound) (bad total : Nat) : Prop := bad * ε.den ≤ ε.num * total

instance (ε : ErrBound) (bad total : Nat) : Decidable (ε.Holds bad total) :=
  inferInstanceAs (Decidable (bad * ε.den ≤ ε.num * total))

theorem Holds.zero (ε : ErrBound) (total : Nat) : ε.Holds 0 total := by
  show 0 * ε.den ≤ ε.num * total
  rw [Nat.zero_mul]
  exact Nat.zero_le _

theorem Holds.add {ε1 ε2 : ErrBound} {c c1 c2 total : Nat}
    (h1 : ε1.Holds c1 total) (h2 : ε2.Holds c2 total) (hc : c ≤ c1 + c2) :
    (ε1 + ε2).Holds c total := by
  show c * (ε1.den * ε2.den) ≤ (ε1.num * ε2.den + ε2.num * ε1.den) * total
  have h1' : c1 * ε1.den ≤ ε1.num * total := h1
  have h2' : c2 * ε2.den ≤ ε2.num * total := h2
  calc c * (ε1.den * ε2.den)
      ≤ (c1 + c2) * (ε1.den * ε2.den) := Nat.mul_le_mul_right _ hc
    _ = c1 * ε1.den * ε2.den + c2 * ε2.den * ε1.den := by
      rw [Nat.add_mul]; ac_rfl
    _ ≤ ε1.num * total * ε2.den + ε2.num * total * ε1.den :=
      Nat.add_le_add (Nat.mul_le_mul_right _ h1') (Nat.mul_le_mul_right _ h2')
    _ = (ε1.num * ε2.den + ε2.num * ε1.den) * total := by
      rw [Nat.add_mul]; ac_rfl

theorem Holds.mono {ε ε' : ErrBound} {c total : Nat} (hle : ε ≤ ε') (h : ε.Holds c total) :
    ε'.Holds c total := by
  show c * ε'.den ≤ ε'.num * total
  have h' : c * ε.den ≤ ε.num * total := h
  rw [le_def] at hle
  apply Nat.le_of_mul_le_mul_right _ ε.den_pos
  calc c * ε'.den * ε.den
      = c * ε.den * ε'.den := by ac_rfl
    _ ≤ ε.num * total * ε'.den := Nat.mul_le_mul_right _ h'
    _ = ε.num * ε'.den * total := by ac_rfl
    _ ≤ ε'.num * ε.den * total := Nat.mul_le_mul_right _ hle
    _ = ε'.num * total * ε.den := by ac_rfl

end ErrBound

class Sample (Ω : Type) where
  support : List Ω
  nonempty : support ≠ []
  complete : ∀ ω, ω ∈ support
  nodup : support.Nodup

instance : Sample Unit where
  support := [()]
  nonempty := List.cons_ne_nil _ _
  complete _ := List.Mem.head _
  nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩

instance : Sample Bool where
  support := [false, true]
  nonempty := List.cons_ne_nil _ _
  complete b := by cases b <;> simp
  nodup := by simp

instance (n : Nat) [NeZero n] : Sample (Fin n) where
  support := List.finRange n
  nonempty h := NeZero.ne n (by rw [← List.length_finRange (n := n), h]; rfl)
  complete := List.mem_finRange
  nodup := List.nodup_finRange n

instance {α β : Type} [Sample α] [Sample β] : Sample (α × β) where
  support := (Sample.support (Ω := α)).flatMap fun a => (Sample.support (Ω := β)).map fun b => (a, b)
  nonempty h := by
    have hmem : ∀ x : α × β, x ∈ (Sample.support (Ω := α)).flatMap
        (fun a => (Sample.support (Ω := β)).map fun b => (a, b)) := fun x =>
      List.mem_flatMap.mpr ⟨x.1, Sample.complete x.1, List.mem_map.mpr ⟨x.2, Sample.complete x.2, rfl⟩⟩
    cases ha : Sample.support (Ω := α) with
    | nil => exact Sample.nonempty ha
    | cons a _ =>
      cases hb : Sample.support (Ω := β) with
      | nil => exact Sample.nonempty hb
      | cons b _ =>
        have := hmem (a, b)
        rw [h] at this
        cases this
  complete x :=
    List.mem_flatMap.mpr ⟨x.1, Sample.complete x.1, List.mem_map.mpr ⟨x.2, Sample.complete x.2, rfl⟩⟩
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr
        ((Sample.nodup (Ω := β)).imp fun hne heq => hne (congrArg Prod.snd heq))
    · refine (Sample.nodup (Ω := α)).imp ?_
      intro a1 a2 hne x hx y hy heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact hne (congrArg Prod.fst heq)

def badCount {Ω : Type} [Sample Ω] (bad : Ω → Bool) : Nat :=
  (Sample.support (Ω := Ω)).countP bad

def sampleSize (Ω : Type) [Sample Ω] : Nat := (Sample.support (Ω := Ω)).length

theorem sampleSize_pos (Ω : Type) [Sample Ω] : 0 < sampleSize Ω :=
  List.length_pos_iff.mpr Sample.nonempty

theorem countP_or_le {Ω : Type} (p q : Ω → Bool) (l : List Ω) :
    l.countP (fun x => p x || q x) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

theorem countP_const_false {Ω : Type} (l : List Ω) : l.countP (fun _ => false) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

section ProbRef

variable {E F : Iface} {Ev : Type} {Ω : Type} [Sample Ω]

def ProbRef (ε : ErrBound) (impl spec : Ω → Sem E F Ev) : Prop :=
  ∃ bad : Ω → Bool, (∀ ω, bad ω = false → Refines (impl ω) (spec ω)) ∧
    ε.Holds (badCount bad) (sampleSize Ω)

theorem ProbRef.ofRefines {a b : Ω → Sem E F Ev} (h : ∀ ω, Refines (a ω) (b ω)) :
    ProbRef 0 a b :=
  ⟨fun _ => false, fun ω _ => h ω, by
    show ErrBound.Holds 0 ((Sample.support (Ω := Ω)).countP fun _ => false) (sampleSize Ω)
    rw [countP_const_false]
    exact ErrBound.Holds.zero _ _⟩

theorem ProbRef.trans {a b c : Ω → Sem E F Ev} {ε1 ε2 : ErrBound}
    (h1 : ProbRef ε1 a b) (h2 : ProbRef ε2 b c) : ProbRef (ε1 + ε2) a c := by
  obtain ⟨bad1, hr1, hb1⟩ := h1
  obtain ⟨bad2, hr2, hb2⟩ := h2
  refine ⟨fun ω => bad1 ω || bad2 ω, ?_, ErrBound.Holds.add hb1 hb2 (countP_or_le _ _ _)⟩
  intro ω hω
  have hω' : bad1 ω = false ∧ bad2 ω = false := by
    cases h1 : bad1 ω <;> cases h2 : bad2 ω <;> simp_all
  exact (hr1 ω hω'.1).trans (hr2 ω hω'.2)

theorem ProbRef.mono {a b : Ω → Sem E F Ev} {ε ε' : ErrBound} (hle : ε ≤ ε')
    (h : ProbRef ε a b) : ProbRef ε' a b := by
  obtain ⟨bad, hr, hb⟩ := h
  exact ⟨bad, hr, hb.mono hle⟩

theorem ProbRef.exists_good {a b : Ω → Sem E F Ev} {ε : ErrBound} (h : ProbRef ε a b)
    (hε : ε.num < ε.den) : ∃ ω, Refines (a ω) (b ω) := by
  obtain ⟨bad, hr, hb⟩ := h
  cases hall : (Sample.support (Ω := Ω)).all bad with
  | false =>
    obtain ⟨ω, _, hω⟩ := List.all_eq_false.mp hall
    exact ⟨ω, hr ω (Bool.eq_false_iff.mpr hω)⟩
  | true =>
    exfalso
    have hcount : badCount bad = sampleSize Ω :=
      List.countP_eq_length.mpr (List.all_eq_true.mp hall)
    have hb' : badCount bad * ε.den ≤ ε.num * sampleSize Ω := hb
    rw [hcount, Nat.mul_comm ε.num] at hb'
    exact Nat.not_le_of_gt hε (Nat.le_of_mul_le_mul_left hb' (sampleSize_pos Ω))

theorem ProbRef.exact {a b : Ω → Sem E F Ev} (h : ProbRef 0 a b)
    (ω : Ω) : Refines (a ω) (b ω) := by
  have hω : ω ∈ Sample.support (Ω := Ω) := Sample.complete ω
  obtain ⟨bad, hr, hb⟩ := h
  apply hr
  have h0 : badCount bad = 0 := by
    have h' : badCount bad * 1 ≤ 0 * sampleSize Ω := hb
    rw [Nat.zero_mul, Nat.mul_one] at h'
    exact Nat.le_zero.mp h'
  cases hbad : bad ω with
  | false => rfl
  | true =>
    have hpos : 0 < (Sample.support (Ω := Ω)).countP bad :=
      List.countP_pos_iff.mpr ⟨ω, hω, hbad⟩
    have h0' : (Sample.support (Ω := Ω)).countP bad = 0 := h0
    omega

end ProbRef

theorem Refines.toProbRef {E F : Iface} {Ev : Type} {a b : Sem E F Ev} (Ω : Type) [Sample Ω]
    (h : Refines a b) : ProbRef (Ω := Ω) 0 (fun _ => a) (fun _ => b) :=
  ProbRef.ofRefines fun _ => h

end KayoPrelude
