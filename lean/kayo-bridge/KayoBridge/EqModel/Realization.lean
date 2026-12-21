import KayoBridge.EqModel.Equations
import KayoBridge.Model

namespace KayoBridge.EqModel.Production
open KoreLean KoreLean.Bridge

variable {std : Standard} {req : Request} {w : Frame}

structure Selection (req : Request) (w : Frame) (e : Equation) where
  member : e.formula ∈ req.signature.axioms
  assertedEq : asserted e.formula = true
  kept : CellErratum.kept w.sig e.formula = true
  σ : SortEnv
  ground : GroundEnv w.sig ["R"] σ
  η : Valuation w.M
  sorted : η.Sorted w.sig σ
  z : w.M.Val
  carrier : w.M.carrier ((KSort.var "R").subst σ) z
  clear : ¬ EquationOrder.Suppressed w.sig w.choice
    (EquationOrder.rank (w.std.unresolvedPriority w.choice) w.unstated w.choice)
    w.M e.formula σ η z

theorem realized_equation (hw : w.Realizes std req) {e : Equation} (s : Selection req w e)
    (guard : w.M.denote s.σ s.η e.premise s.z) :
    SameRegion (w.M.denote s.σ s.η e.lhs) (w.M.denote s.σ s.η e.rhs) := by
  have mem : e.formula ∈ w.sig.axioms := hw.2.1.symm ▸ s.member
  have holds := hw.2.2.2.text.sentences e.formula mem s.assertedEq s.kept
  exact (EquationOrder.holds_imp_iff.mp holds s.σ s.ground s.η s.sorted s.z s.carrier
    ⟨guard, s.clear⟩).2

theorem region_eq {α : Type} {p q : Region α} (h : SameRegion p q) : p = q :=
  funext fun z => propext (h z)

theorem region_iff {α : Type} {p q : Region α} (h : p = q) : SameRegion p q :=
  fun z => iff_of_eq (congrFun h z)

section
variable {M : KoreLean.Model} {σ τ : SortEnv} {ρ η : Valuation M}
  {a b a' b' : Pat}

theorem app₁_eq (name : String) (ha : M.denote σ η a = M.denote τ ρ a') :
    M.denote σ η (ctor name [a]) = M.denote τ ρ (ctor name [a']) := by
  simp only [ctor, KoreLean.Model.denote, KoreLean.Model.denoteArgs, Head.subst,
    KSort.substList, ha]

theorem app₂_eq (name : String) (ha : M.denote σ η a = M.denote τ ρ a')
    (hb : M.denote σ η b = M.denote τ ρ b') :
    M.denote σ η (hook₂ name a b) = M.denote τ ρ (hook₂ name a' b') := by
  simp only [hook₂, ctor, KoreLean.Model.denote, KoreLean.Model.denoteArgs, Head.subst,
    KSort.substList, ha, hb]

theorem app₂_congr (name : String)
    (ha : SameRegion (M.denotes ρ a) (M.denotes ρ a'))
    (hb : SameRegion (M.denotes ρ b) (M.denotes ρ b')) :
    SameRegion (M.denotes ρ (ctor name [a, b])) (M.denotes ρ (ctor name [a', b'])) :=
  region_iff (app₂_eq name (region_eq ha) (region_eq hb))

theorem number_eq (w : Width) (ha : M.denote σ η a = M.denote τ ρ a') :
    M.denote σ η (numberPat w a) = M.denote τ ρ (numberPat w a') := by
  unfold numberPat
  split
  · exact app₁_eq _ ha
  · exact app₂_eq _ rfl ha

end

def boolTrue : Pat := .dv sortBool "true"

structure ArithmeticModel (M : KoreLean.Model) : Prop where
  intAdd : ∀ (ρ : Valuation M) (a b : Int),
    M.denotes ρ (hook₂ "LblIntAdd" (intDV a) (intDV b)) = M.denotes ρ (intDV (a + b))
  intEMod : ∀ (ρ : Valuation M) (b : Int),
    M.denotes ρ (hook₂ "LblIntEMod" (intDV b) (intDV (2^256))) = M.denotes ρ (intDV (b % 2^256))
  intLt : ∀ (ρ : Valuation M) (a b : Int), a < b →
    M.denotes ρ (hook₂ "LblIntLt" (intDV a) (intDV b)) = M.denotes ρ boolTrue
  intGt : ∀ (ρ : Valuation M) (a b : Int), b < a →
    M.denotes ρ (hook₂ "LblIntGt" (intDV a) (intDV b)) = M.denotes ρ boolTrue
  intGe : ∀ (ρ : Valuation M) (a b : Int), b ≤ a →
    M.denotes ρ (hook₂ "LblIntGe" (intDV a) (intDV b)) = M.denotes ρ boolTrue
  intLe : ∀ (ρ : Valuation M) (a b : Int), a ≤ b →
    M.denotes ρ (hook₂ "LblIntLe" (intDV a) (intDV b)) = M.denotes ρ boolTrue
  boolAnd : ∀ (ρ : Valuation M),
    M.denotes ρ (hook₂ "LblBoolAnd" boolTrue boolTrue) = M.denotes ρ boolTrue

structure ProductionEvidence (std : Standard) (req : Request) (w : Frame) : Prop where
  realized : w.Realizes std req
  hooks : ArithmeticModel w.M
  numeric : ∀ (ρ : Valuation w.M) (ty : Width) (tag : Option Nat) (a b : Int),
    ty.Valid a → ty.Valid b →
    ∃ s : Selection req w (addEquation ty tag (a + b)),
      w.M.denote s.σ s.η (ivar "a") = w.M.denotes ρ (intDV a) ∧
      w.M.denote s.σ s.η (ivar "b") = w.M.denotes ρ (intDV b) ∧
      w.M.denote s.σ s.η (ivar "w2") = w.M.denotes ρ (intDV (tag.getD ty.code)) ∧
      w.M.denote s.σ s.η (ivar "wb") = w.M.denotes ρ (intDV (tag.getD ty.code))
  left : ∀ (ρ : Valuation w.M) (c : String) (ty : Width) (r : Result) (q : Pat),
    Result.Valid ty r →
    (q = encodeResult ty r ∨ ∃ n, r = .value n ∧ q = valInt 6 n) →
    ∃ s : Selection req w abruptLeft,
      w.M.denote s.σ s.η (vvar "x") = w.M.denotes ρ (refused c) ∧
      w.M.denote s.σ s.η (vvar "b") = w.M.denotes ρ q
  right : ∀ (ρ : Valuation w.M) (ty : Width) (a : Int) (c : String), ty.Valid a →
    ∃ s : Selection req w abruptRight,
      w.M.denote s.σ s.η (vvar "a") = w.M.denotes ρ (encodeNumber ty a) ∧
      w.M.denote s.σ s.η (vvar "x") = w.M.denotes ρ (refused c)

section
variable {M : KoreLean.Model} {σ : SortEnv} {η ρ : Valuation M}

theorem right_eq (ty : Width) (tag : Option Nat) (b : Int)
    (hb : M.denote σ η (ivar "b") = M.denotes ρ (intDV b))
    (h₂ : M.denote σ η (ivar "w2") = M.denotes ρ (intDV (tag.getD ty.code)))
    (hw : M.denote σ η (ivar "wb") = M.denotes ρ (intDV (tag.getD ty.code))) :
    M.denote σ η (rightPat ty tag) = M.denotes ρ (rightNumber ty tag b) := by
  cases ty <;> cases tag <;> first
    | exact app₂_eq "LblVInt" h₂ hb
    | exact app₂_eq "LblVInt" hw hb
    | exact app₁_eq "LblVU256" hb
    | exact app₂_eq "LblVInt" rfl hb

theorem sum_eq (H : ArithmeticModel M) (ty : Width) (tag : Option Nat) (a b : Int)
    (valid : ty.Valid b)
    (ha : M.denote σ η (ivar "a") = M.denotes ρ (intDV a))
    (hb : M.denote σ η (ivar "b") = M.denotes ρ (intDV b)) :
    M.denote σ η (addTerm ty tag) = M.denotes ρ (intDV (a + b)) := by
  refine Eq.trans ?_ (H.intAdd ρ a b)
  unfold addTerm
  apply app₂_eq "LblIntAdd" ha
  split
  · next hm =>
      rw [hm.1] at valid
      simp [Width.Valid, Width.bounds] at valid
      have mod := H.intEMod ρ b
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at mod
      exact (app₂_eq "LblIntEMod" hb rfl).trans mod
  · exact hb

theorem guard_result (H : ArithmeticModel M) (ty : Width) (tag : Option Nat) (n : Int)
    (nonneg : ty = .u256 → 0 ≤ n)
    (ht : M.denote σ η (addTerm ty tag) = M.denotes ρ (intDV n))
    (z : M.Val) (carrier : M.carrier ((KSort.var "R").subst σ) z) :
    M.denote σ η (addEquation ty tag n).premise z ∧
    (addEquation ty tag n).lhs = addLhs ty tag ∧
    M.denote σ η (addEquation ty tag n).rhs = M.denotes ρ (encodeResult ty (checked ty n)) := by
  have guard (p : Pat) (h : M.denote σ η p = M.denotes ρ boolTrue) :
      M.denote σ η (trueGuard p) z := ⟨carrier, region_iff h⟩
  have cmp (op : String) (k : Int) :
      M.denote σ η (hook₂ op (addTerm ty tag) (intDV k)) =
      M.denotes ρ (hook₂ op (intDV n) (intDV k)) := app₂_eq op ht rfl
  have rhs : M.denote σ η (numberPat ty (addTerm ty tag)) = M.denotes ρ (encodeNumber ty n) :=
    number_eq ty ht
  simp only [addEquation, checked]
  rcases bounds : ty.bounds with _ | ⟨lo, hi⟩
  · exact ⟨carrier, rfl, rhs⟩
  · have loBound : n < lo → ty ≠ .u256 := by
      intro lt eq
      subst ty
      simp [Width.bounds] at bounds
      have := nonneg rfl
      omega
    simp only [show (ty ≠ .u256 ∧ n < lo) = (n < lo) from
      propext ⟨And.right, fun lt => ⟨loBound lt, lt⟩⟩]
    split
    · next h => exact ⟨guard _ ((cmp _ lo).trans (H.intLt ρ n lo h)), rfl, rfl⟩
    next low =>
      split
      · next h => exact ⟨guard _ ((cmp _ hi).trans (H.intGt ρ n hi h)), rfl, rfl⟩
      next high =>
        refine ⟨guard _ ?_, rfl, rhs⟩
        have upper := (cmp _ hi).trans (H.intLe ρ n hi (by omega))
        split
        · exact upper
        · have lower := (cmp _ lo).trans (H.intGe ρ n lo (by omega))
          exact (app₂_eq "LblBoolAnd" lower upper).trans (H.boolAnd ρ)

end

end KayoBridge.EqModel.Production
