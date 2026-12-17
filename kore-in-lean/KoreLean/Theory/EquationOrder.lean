import KoreLean.Theory.Attributes
import KoreLean.Priority

/-! Equation order, stage1-kore-in-k-freeze, t12 and t214.
    A premise is tested at the same predicate element as the obligation.
    Siblings have independent valuations. Joint membership of argument
    tuples implements the conjunction of the pairwise membership tests. -/

namespace KoreLean

def Point.equationNonexec : Point :=
  ⟨"equation-nonexecutable-beside-owise", "kk:t214-eq-nonexec-owise"⟩

namespace EquationOrder

structure Lhs where
  predicate : KSort
  premise : Pat
  head : Head
  args : List Pat

/-- A syntactic key. Bare equalities and symmetric presentations of
    an equation do not compete with the function on the right. -/
def lhs? : Pat → Option Lhs
  | .bin .imp t p (.cmp .eq _ u (.app h args) _) =>
    if t == u then some ⟨t, p, h, args⟩ else none
  | _ => none

def participates (c : Choice) (f : Formula) : Prop :=
  simplificationAttr f.attrs = false ∧
    (bare f.attrs "non-executable" = false ∨ c Point.equationNonexec.key = "in-order")

def rank (policy : Formula → Option Nat) (unstated : Formula → Nat) (c : Choice)
    (f : Formula) : Int :=
  (Priority.resolve (Priority.total c) .equation f.attrs).getD
    (Int.ofNat ((policy f).getD (unstated f)))

def Competes (sig : Signature) (c : Choice) (f : Formula) (lhs : Lhs) : Prop :=
  lhs? f.body = some lhs ∧ participates c f ∧
    ∃ d ∈ sig.declarations, d.name = lhs.head.name ∧ FunctionAt c d

/-- A sibling need only match the arguments. It may have an empty RHS,
    including because its ensures clause fails. Substitutions align both
    the predicate result sort and the same ground instance of the head. -/
def Earlier (sig : Signature) (c : Choice) (number : Formula → Int) (M : Model)
    (f : Formula) (lhs : Lhs) (σ : SortEnv) (ρ : Valuation M) (z : M.Val) : Prop :=
  ∃ g ∈ sig.axioms, ∃ sibling, Competes sig c g sibling ∧ number g < number f ∧
    ∃ τ, GroundEnv sig g.params τ ∧ sibling.head.subst τ = lhs.head.subst σ ∧
      sibling.predicate.subst τ = lhs.predicate.subst σ ∧
      ∃ η : Valuation M, η.Sorted sig τ ∧ M.denote τ η sibling.premise z ∧
        ∃ vs, M.denoteArgs σ ρ lhs.args vs ∧ M.denoteArgs τ η sibling.args vs

def Suppressed (sig : Signature) (c : Choice) (number : Formula → Int) (M : Model)
    (f : Formula) (σ : SortEnv) (ρ : Valuation M) (z : M.Val) : Prop :=
  ∃ lhs, Competes sig c f lhs ∧ Earlier sig c number M f lhs σ ρ z

/-- On a carrier element the restricted implication is equivalent to
    requiring the original implication where no earlier premise matches.
    A non-equation is never suppressed. -/
def Holds (sig : Signature) (c : Choice) (number : Formula → Int) (M : Model)
    (f : Formula) : Prop :=
  ∀ s, sig.result? f.body = some s →
  ∀ σ, GroundEnv sig f.params σ →
  ∀ ρ : Valuation M, ρ.Sorted sig σ →
  ∀ z, M.carrier (s.subst σ) z → ¬ Suppressed sig c number M f σ ρ z →
    M.denote σ ρ f.body z

variable {sig : Signature} {c : Choice} {number : Formula → Int} {M : Model} {f : Formula}

theorem of_satisfies (h : M.Satisfies sig f) : Holds sig c number M f :=
  fun s out σ ground ρ sorted z hz _ => h s out σ ground ρ sorted z hz

theorem Holds.satisfies (h : Holds sig c number M f)
    (clear : ∀ σ (ρ : Valuation M) z, ¬ Suppressed sig c number M f σ ρ z) :
    M.Satisfies sig f :=
  fun s out σ ground ρ sorted z hz => h s out σ ground ρ sorted z hz (clear σ ρ z)

theorem Holds.other (h : Holds sig c number M f) (key : lhs? f.body = none) :
    M.Satisfies sig f := by
  apply h.satisfies
  rintro _ _ _ ⟨_, ⟨found, _⟩, _⟩
  rw [key] at found
  contradiction

theorem Holds.outside (h : Holds sig c number M f) (off : ¬ participates c f) :
    M.Satisfies sig f := by
  apply h.satisfies
  rintro _ _ _ ⟨_, ⟨_, active, _⟩, _⟩
  exact off active

/-- The restriction is a negated earlier-premise test in the antecedent.
    Both directions quantify over the same carrier, even for nonuniform
    predicates which hold at only part of the result sort. -/
theorem holds_imp_iff {ps : List String} {t : KSort} {p q : Pat} {attrs : Attrs} :
    Holds sig c number M ⟨ps, .bin .imp t p q, attrs⟩ ↔
      ∀ σ, GroundEnv sig ps σ → ∀ ρ : Valuation M, ρ.Sorted sig σ →
      ∀ z, M.carrier (t.subst σ) z →
        M.denote σ ρ p z ∧ ¬ Suppressed sig c number M ⟨ps, .bin .imp t p q, attrs⟩ σ ρ z →
          M.denote σ ρ q z := by
  constructor
  · rintro h σ hg ρ hs z hz ⟨hp, clear⟩
    have hit := h t rfl σ hg ρ hs z hz clear
    change M.carrier (t.subst σ) z ∧ (M.denote σ ρ p z → M.denote σ ρ q z) at hit
    exact hit.2 hp
  · intro h u hu σ hg ρ hs z hz clear
    have eq : t = u := Option.some.inj hu
    subst u
    exact ⟨hz, fun hp => h σ hg ρ hs z hz ⟨hp, clear⟩⟩

end EquationOrder
end KoreLean
