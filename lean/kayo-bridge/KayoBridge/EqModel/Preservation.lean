import KayoBridge.EqModel.GeneratedEval
import KayoBridge.EqModel.Realization

namespace KayoBridge.EqModel.Production
open KoreLean KoreLean.Bridge KayoSpec
open KayoSpec.IrSpec

variable {std : Standard} {req : Request} {w : Frame}
  (A : ProductionEvidence std req w) (ρ : Valuation w.M)

include A in
theorem badd_right (ty : Width) (tag : Option Nat) (a b : Int)
    (ha : ty.Valid a) (hb : ty.Valid b) :
    SameRegion (w.M.denotes ρ (badd (encodeNumber ty a) (rightNumber ty tag b)))
      (w.M.denotes ρ (encodeResult ty (checked ty (a + b)))) := by
  obtain ⟨s, va, vb, v₂, vw⟩ := A.numeric ρ ty tag a b ha hb
  have sum := sum_eq A.hooks ty tag a b hb va vb
  have nonneg : ty = .u256 → 0 ≤ a + b := by
    intro h
    subst ty
    exact Int.add_nonneg ha.1 hb.1
  obtain ⟨guard, lhs, rhs⟩ := guard_result A.hooks ty tag _ nonneg sum s.z s.carrier
  have eq := region_eq (realized_equation A.realized s guard)
  rw [lhs, rhs] at eq
  exact region_iff ((app₂_eq "LblBAdd" (number_eq ty va)
    (right_eq ty tag b vb v₂ vw)).symm.trans eq)

include A in
theorem badd_preserves (ty : Width) (a b : Int) (ha : ty.Valid a) (hb : ty.Valid b) :
    SameRegion (w.M.denotes ρ (badd (encodeNumber ty a) (encodeNumber ty b)))
      (w.M.denotes ρ (encodeResult ty (checked ty (a + b)))) := by
  have h := badd_right A ρ ty none a b ha hb
  rw [show rightNumber ty none b = encodeNumber ty b by cases ty <;> rfl] at h
  exact h

include A in
theorem badd_contextual (ty : Width) (a b : Int) (ha : ty.Valid a) (hb : ty.Valid b) :
    SameRegion (w.M.denotes ρ (badd (encodeNumber ty a) (valInt 6 b)))
      (w.M.denotes ρ (encodeResult ty (checked ty (a + b)))) := by
  have h := badd_right A ρ ty (some 6) a b ha hb
  rw [show rightNumber ty (some 6) b = valInt 6 b by cases ty <;> rfl] at h
  exact h

include A in
theorem badd_u8_success (a b : Int) (rightWidth : Nat) (ha : Width.Valid .u8 a)
    (hb : Width.Valid .u8 b) (h : a + b ≤ 255) :
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [valInt 0 a, valInt rightWidth b]))
      (w.M.denotes ρ (valInt 0 (a + b))) := by
  have eq := badd_right A ρ .u8 (some rightWidth) a b ha hb
  rw [add_u8_success a b ha hb h] at eq
  exact eq

include A in
theorem badd_u8_overflow (a b : Int) (rightWidth : Nat) (ha : Width.Valid .u8 a)
    (hb : Width.Valid .u8 b) (h : 255 < a + b) :
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [valInt 0 a, valInt rightWidth b]))
      (w.M.denotes ρ (encodeFault "int-overflow")) := by
  have eq := badd_right A ρ .u8 (some rightWidth) a b ha hb
  rw [add_u8_overflow a b h] at eq
  exact eq

include A in
theorem badd_i64_underflow (a b : Int) (ha : Width.Valid .i64 a) (hb : Width.Valid .i64 b)
    (h : a + b < -9223372036854775808) :
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [valInt 4 a, valInt 4 b]))
      (w.M.denotes ρ (encodeFault "int-underflow")) := by
  have eq := badd_preserves A ρ .i64 a b ha hb
  rw [add_i64_underflow a b h] at eq
  exact eq

include A in
theorem abrupt_left_result (c : String) (ty : Width) (r : Result) (q : Pat)
    (valid : Result.Valid ty r)
    (rep : q = encodeResult ty r ∨ ∃ n, r = .value n ∧ q = valInt 6 n) :
    SameRegion (w.M.denotes ρ (badd (encodeFault c) q)) (w.M.denotes ρ (encodeFault c)) := by
  obtain ⟨s, hx, hb⟩ := A.left ρ c ty r q valid rep
  have eq := region_eq (realized_equation A.realized s s.carrier)
  have abr := app₁_eq "LblAbr" hx
  exact region_iff (((app₂_eq "LblBAdd" abr hb).symm.trans eq).trans abr)

include A in
theorem abrupt_right_value (ty : Width) (a : Int) (c : String) (ha : ty.Valid a) :
    SameRegion (w.M.denotes ρ (badd (encodeNumber ty a) (encodeFault c)))
      (w.M.denotes ρ (encodeFault c)) := by
  obtain ⟨s, hl, hx⟩ := A.right ρ ty a c ha
  have eq := region_eq (realized_equation A.realized s s.carrier)
  have abr := app₁_eq "LblAbr" hx
  exact region_iff (((app₂_eq "LblBAdd" hl abr).symm.trans eq).trans abr)

def Represents (pos : Position) (ty : Width) (r : Result) (p : Pat) : Prop :=
  p = encodeResult ty r ∨
    (pos = .contextualRight ∧ ∃ n, r = .value n ∧ p = valInt 6 n)

theorem ordinary {ty : Width} {r : Result} {p : Pat} (h : Represents .ordinary ty r p) :
    p = encodeResult ty r := h.resolve_right (by rintro ⟨h, _⟩; cases h)

include A in
theorem combine_preserves (ty : Width) (x y : Result) (q : Pat)
    (hx : Result.Valid ty x) (hy : Result.Valid ty y) (hq : Represents .contextualRight ty y q) :
    SameRegion (w.M.denotes ρ (badd (encodeResult ty x) q))
      (w.M.denotes ρ (encodeResult ty (combine ty x y))) := by
  cases x with
  | fault c => exact abrupt_left_result A ρ c ty y q hy (hq.imp_right And.right)
  | value a =>
    rcases hq with rfl | ⟨_, b, rfl, rfl⟩
    · cases y with
      | fault c => exact abrupt_right_value A ρ ty a c hx
      | value b => exact badd_preserves A ρ ty a b hx hy
    · exact badd_contextual A ρ ty a b hx hy

include A in
theorem compiled_denotation {pos : Position} {ty : Width} {e : CoreExpr} {p : Pat}
    {r : Result} {d : Nat} (compiled : Compiles pos ty e p) (evaluated : Evaluates ty e r d) :
    ∃ q, Represents pos ty r q ∧ SameRegion (w.M.denotes ρ p) (w.M.denotes ρ q) := by
  induction compiled generalizing r d with
  | num pos kind ty n _ _ _ =>
    cases evaluated
    refine ⟨_, ?_, region_iff rfl⟩
    cases pos <;> cases kind <;> first | exact .inl rfl | exact .inr ⟨rfl, _, rfl, rfl⟩
  | bin _ _ l r =>
    cases evaluated with
    | bin hl hr =>
      obtain ⟨_, hp, ep⟩ := l hl
      obtain ⟨q, hq, eq⟩ := r hr
      rw [ordinary hp] at ep
      refine ⟨_, .inl rfl, ?_⟩
      have children := app₂_congr "LblBAdd" ep eq
      have parent := combine_preserves A ρ _ _ _ q hl.valid hr.valid hq
      exact fun z => (children z).trans (parent z)

include A in
theorem production_preservation {ty : Width} {e : CoreExpr} {p : Pat} {r : Result} {d : Nat}
    (compiled : Compiles .ordinary ty e p) (evaluated : Evaluates ty e r d)
    (env : Env) (world : World) (fuel : Nat) (enough : d ≤ fuel) :
    __kayo_fn_eval_fuel fuel e env world = .ok (sourceResult ty r) ∧
    SameRegion (w.M.denotes ρ p) (w.M.denotes ρ (encodeResult ty r)) := by
  obtain ⟨q, rep, eq⟩ := compiled_denotation A ρ compiled evaluated
  rw [ordinary rep] at eq
  exact ⟨generated_eval_correct evaluated env world fuel enough, eq⟩

include A in
theorem production_adequacy {ty : Width} {e : CoreExpr} {r : Result} {d : Nat}
    (compiled : Compiles .ordinary ty e req.start) (evaluated : Evaluates ty e r d)
    (live : Inhabits (w.M.denotes ρ req.start)) :
    Inhabits (w.M.denotes ρ (encodeResult ty r)) := by
  obtain ⟨q, rep, eq⟩ := compiled_denotation A ρ compiled evaluated
  rw [ordinary rep] at eq
  exact (region_eq eq) ▸ live

include A in
theorem badd_fault_order (c₁ c₂ : String) :
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [encodeFault c₁, encodeFault c₂]))
      (w.M.denotes ρ (encodeFault c₁)) :=
  abrupt_left_result A ρ c₁ .int (.fault c₂) _ trivial (.inl rfl)

include A in
theorem badd_u256_overflow (a b : Int) (ha : Width.Valid .u256 a) (hb : Width.Valid .u256 b)
    (h : 2^256 ≤ a + b) :
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [valU256 a.toNat, valInt 6 b]))
      (w.M.denotes ρ (encodeFault "int-overflow")) := by
  have eq := badd_contextual A ρ .u256 a b ha hb
  rw [encode_u256 a ha.1, add_u256_overflow a b h] at eq
  exact eq

include A in
theorem compiled_total {ty : Width} {e : CoreExpr} {p : Pat}
    (compiled : Compiles .ordinary ty e p) :
    ∃ r d, ∀ (env : Env) (world : World) (fuel : Nat), d ≤ fuel →
      __kayo_fn_eval_fuel fuel e env world = .ok (sourceResult ty r) ∧
      SameRegion (w.M.denotes ρ p) (w.M.denotes ρ (encodeResult ty r)) := by
  obtain ⟨r, d, evaluated⟩ := closed_total compiled.closed
  exact ⟨r, d, production_preservation A ρ compiled evaluated⟩

include A in
example (env : Env) (world : World) :
    __kayo_fn_eval_fuel 2 (add .u8 (literal .u8 (.Positive 255)) (literal .u8 (.Positive 1)))
        env world = .ok (.error (.Fault "int-overflow")) ∧
    SameRegion (w.M.denotes ρ (ctor "LblBAdd" [valInt 0 255, valInt 6 1]))
      (w.M.denotes ρ (encodeFault "int-overflow")) := by
  have va : Width.Valid .u8 (signedValue (.Positive 255)) := by
    simp [Width.Valid, Width.bounds, signedValue]
  have vb : Width.Valid .u8 (signedValue (.Positive 1)) := by
    simp [Width.Valid, Width.bounds, signedValue]
  exact production_preservation A ρ
    (.bin (.num _ .small _ _ (by decide) va (by intro; decide))
          (.num _ .small _ _ (by decide) vb (by intro; decide)))
    (.bin (.num _ _ (by decide) va) (.num _ _ (by decide) vb)) env world 2 (by decide)

end KayoBridge.EqModel.Production
