import KoreLean.Builtins.MInt.Observations
import KoreLean.Builtins.Collections.Operations

namespace KoreLean.Builtin.MInt

open Collections (Named)

/-- The selected model must realize the graphs at each admitted sort
    instance. Round has a named result only for unequal widths (t562).
    Neither same-width round nor sign extension gets an invented value. -/
structure Operations (sig : Signature) (choice : Choice) (M : Model) (s : KSort) (w : Nat) where
  rep : Representation (words w choice) M s
  observe : ∀ (op : Observe) h t, Named sig h [s] t op.key →
    domainName? sig t = some integers.hook → ∀ r : Representation integers M t,
    ∀ (x : BitVec w) z, M.rel h [rep.encode x] z ↔ r.encode (op.measure x) = z
  integer : ∀ h t, Named sig h [t] s "MINT.integer" →
    domainName? sig t = some integers.hook → ∀ r : Representation integers M t,
    ∀ (i : Int) z, M.rel h [r.encode i] z ↔
      ∃ x : BitVec w, x.toNat = (i % (2^w : Nat)).toNat ∧ rep.encode x = z
  round : ∀ h t v, Named sig h [s] t "MINT.round" →
    Width sig choice t v → w ≠ v → ∀ r : Representation (words v choice) M t,
    ∀ (x : BitVec w) z, M.rel h [rep.encode x] z ↔
      ∃ y : BitVec v, y.toNat = x.toNat % 2^v ∧ r.encode y = z
  unary : ∀ (op : Unary) h, Named sig h [s] s op.key →
    ∀ (x : BitVec w) z, M.rel h [rep.encode x] z ↔
      ∃ y, op.graph x y ∧ rep.encode y = z
  compare : ∀ (op : Compare) h t, Named sig h [s,s] t op.key →
    domainName? sig t = some booleans.hook → ∀ r : Representation booleans M t,
    ∀ (x y : BitVec w) b, (b = true ↔ op.holds x y) →
    ∀ z, M.rel h [rep.encode x,rep.encode y] z ↔ r.encode b = z
  binary : ∀ (op : Binary) h, Named sig h [s,s] s op.key →
    ∀ x y : BitVec w, ¬ (op.divides = true ∧ y = 0) →
    ∀ z, M.rel h [rep.encode x,rep.encode y] z ↔
      ∃ a, op.graph x y a ∧ rep.encode a = z
  zeroDivisor : choice division.key = "no-value" →
    ∀ (op : Binary) h, Named sig h [s,s] s op.key → op.divides = true →
    ∀ x z, ¬ M.rel h [rep.encode x,rep.encode (0 : BitVec w)] z
  modulusZero : choice division.key = "modulus-dividend" →
    ∀ (op : Binary) h, Named sig h [s,s] s op.key → op.modulus = true →
    ∀ x z, M.rel h [rep.encode x,rep.encode (0 : BitVec w)] z ↔ rep.encode x = z

def LiteralBound (sig : Signature) (M : Model) : Prop :=
  ∀ s t, disputed sig s t = true → ∀ a b, M.token s t a → M.token s t b → a = b

theorem LiteralBound.absent {sig : Signature} {M : Model}
    (no : ∀ (m : String) (d : SortDecl), sig.sorts[m]? = some d → hookName? d.attrs ≠ some "MINT.MInt") :
    LiteralBound sig M := by
  intro _ _ h
  obtain ⟨_,_,_,_,_,_,hd,key,_⟩ := family h
  exact False.elim (no _ _ hd key)

structure Laws (sig : Signature) (choice : Choice) (M : Model) : Prop where
  index : HookIndex sig
  ints : Interprets integers sig M
  bools : Interprets booleans sig M
  bound : LiteralBound sig M
  instances : ∀ s w, Width sig choice s w → Nonempty (Operations sig choice M s w)

theorem singleton {α β : Type} {P : α → Prop} {f : α → β} {x : α}
    (eq : ∀ a, P a ↔ x = a) (z : β) :
    (∃ a, P a ∧ f a = z) ↔ f x = z := by
  constructor
  · rintro ⟨a,h,v⟩
    rw [(eq a).mp h]
    exact v
  · exact fun h => ⟨x, (eq x).mpr rfl, h⟩

theorem resultBits {w : Nat} {n : Nat} {x : BitVec w} {β : Type} {f : BitVec w → β}
    (eq : x.toNat = n) (z : β) :
    (∃ y : BitVec w, y.toNat = n ∧ f y = z) ↔ f x = z := by
  apply singleton
  intro a
  rw [← eq, BitVec.toNat_inj, eq_comm]

end KoreLean.Builtin.MInt
