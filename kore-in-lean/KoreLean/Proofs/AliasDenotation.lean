import KoreLean.Proofs.RuleAliasLaw

namespace KoreLean.Parser.RuleAliases

variable {M : Model} {σ : SortEnv} {ss : List Sentence}

/-- Pointwise interpretation requires a local law at each instantiated
call. In particular a closed term need not denote a singleton. The written
macro interpretation in Alias.Written does not require these hypotheses. -/
structure CallLaws (M : Model) (σ : SortEnv) (ss : List Sentence) : Prop where
  value : ∀ {d l r} {h : Head} {ps : List Pat} {q}, Sentence.aliasDecl d l r ∈ ss →
    d.name = h.name → writesRewrite r = false → ps.all (valueArgument (aliases ss)) = true →
    Boundary.instantiateAlias? d l r h ps = some q →
    ∀ ρ, SameRegion (M.denote σ ρ (.app h ps)) (M.denote σ ρ q)
  forward : ∀ {s h ps q}, s ∈ ss → apply? h ps s = some q →
    ∀ ρ, SameRegion (M.denote σ ρ (.app h ps)) (M.denote σ ρ q)

private theorem app_value (laws : CallLaws M σ ss) (ρ : Valuation M) (h : Head)
    (ps qs : List Pat) :
    M.denote σ ρ (valueNode ss (.app h ps) qs) = M.denote σ ρ (.app h qs) := by
  simp only [valueNode,Pat.withChildren]
  generalize hit : List.findSome? _ _ = result
  cases result with
  | none => rfl
  | some q =>
    obtain ⟨s,mem,ok⟩ := List.exists_of_findSome?_eq_some hit
    split at ok
    · split at ok
      next guard =>
        simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at guard
        exact funext fun z => propext (laws.value mem guard.1.1 guard.1.2 guard.2 ok ρ z).symm
      · contradiction
    · contradiction

mutual
private theorem values_eq (laws : CallLaws M σ ss) (ρ : Valuation M) (p : Pat) :
    M.denote σ ρ (Pat.fold (valueNode ss) p) = M.denote σ ρ p := by
  cases p with
  | app h ps =>
    rw [Pat.fold,app_value laws,Model.denote,Model.denote,args_eq laws ρ ps]
  | bind b s x p =>
    simp only [Pat.fold,valueNode,Pat.withChildren,Model.denote]
    exact congrArg _ (funext fun η => values_eq laws η p)
  | un _ _ p | test _ _ _ p =>
    simp only [Pat.fold,valueNode,Pat.withChildren,Model.denote,values_eq laws ρ p]
  | bin _ _ p q | cmp _ _ _ p q =>
    simp only [Pat.fold,valueNode,Pat.withChildren,Model.denote,values_eq laws ρ p,values_eq laws ρ q]
  | _ => rfl
private theorem args_eq (laws : CallLaws M σ ss) (ρ : Valuation M) (ps : List Pat) :
    M.denoteArgs σ ρ (Pat.foldList (valueNode ss) ps) = M.denoteArgs σ ρ ps := by
  cases ps with
  | nil => rfl
  | cons p ps => rw [Pat.foldList,Model.denoteArgs,Model.denoteArgs,values_eq laws ρ p,args_eq laws ρ ps]
end

theorem ValueSteps.denote {p q : Pat} (steps : ValueSteps ss p q) (laws : CallLaws M σ ss)
    (ρ : Valuation M) : SameRegion (M.denote σ ρ p) (M.denote σ ρ q) := by
  induction steps with
  | done => exact fun _ => Iff.rfl
  | step _ _ ih => rw [← values_eq laws ρ]; exact ih

theorem Expands.denote {p q : Pat} (steps : Expands ss p q) (laws : CallLaws M σ ss)
    (ρ : Valuation M) : SameRegion (M.denote σ ρ p) (M.denote σ ρ q) := by
  induction steps using Expands.rec
    (motive_2 := fun ps qs _ => M.denoteArgs σ ρ ps = M.denoteArgs σ ρ qs) with
  | conditions steps => exact steps.denote laws ρ
  | other => exact fun _ => Iff.rfl
  | nil => rfl
  | cons _ _ head tail =>
    rw [Model.denoteArgs,Model.denoteArgs,tail,funext fun z => propext (head z)]
  | stuck _ _ kids =>
    rw [Model.denote,Model.denote,kids]
    exact fun _ => Iff.rfl
  | @call d xs rhs us args resolved q _ mem sorts arity ground closed linear allowed _ kids next =>
    have step : apply? ⟨d.name,us⟩ resolved
        (.aliasDecl d (.app ⟨d.name,d.params.map KSort.var⟩ xs) rhs) =
        some (rhs.subst (KSort.inst d.params us) (fun v => (xs.zip resolved).lookup (.var v))) := by
      simp [apply?,sorts,arity,ground,closed,linear,allowed,guard]
    have same : M.denote σ ρ (.app ⟨d.name,us⟩ args) = M.denote σ ρ (.app ⟨d.name,us⟩ resolved) := by
      rw [Model.denote,Model.denote,kids]
    rw [same]
    exact fun z => (laws.forward mem step ρ z).trans (next z)


variable {sig : Signature} {d : SymbolDecl} {h : Head}

/-- The local identity law extends by unions to arbitrary sorted arguments. -/
theorem identity_denote {u : Var} {g : Head} {a : Pat} (element : u.isSet = false)
    (law : M.Defines sig d (.app h [.var u]) (.var u))
    (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {τ : SortEnv} {κ : Valuation M} (head : g.subst τ = h.subst σ)
    (typed : ∀ v, M.denote τ κ a v → M.carrier (u.ty.subst σ) v) :
    SameRegion (M.denote τ κ (.app g [a])) (M.denote τ κ a) := by
  intro z
  have atValue (v : M.Val) (hv : M.denote τ κ a v) : M.rel (h.subst σ) [v] z ↔ z = v := by
    have ok : (ρ.put u v).Sorted sig σ := by
      intro x good
      refine ⟨?_,(sorted x good).2⟩
      change M.carrier (x.ty.subst σ) (if x == u then v else ρ.elem x)
      split
      next eq => exact eq_of_beq eq ▸ typed v hv
      exact (sorted x good).1
    have defined := law σ ground _ ok z
    rw [Model.app_unary] at defined
    simpa [Model.denote,element,Valuation.put] using defined
  rw [Model.app_unary,head]
  constructor
  · rintro ⟨v,hv,rel⟩
    exact ((atValue v hv).mp rel).symm ▸ hv
  · intro hz
    exact ⟨z,hz,(atValue z hz).mpr rfl⟩

theorem forwarding_denote {u y : Var} {g : Head} {j k : Head} {a b : Pat}
    (element : u.isSet = false) (other : y.isSet = false) (apart : u ≠ y)
    (law : M.Defines sig d (.app h [.var u,.var y]) (.app j [.var u,.var y]))
    {σ : SortEnv} (ground : GroundEnv sig d.params σ) {ρ : Valuation M} (sorted : ρ.Sorted sig σ)
    {v w : M.Val} (first : M.carrier (u.ty.subst σ) v) (second : M.carrier (y.ty.subst σ) w)
    {τ : SortEnv} {κ : Valuation M}
    (left : ∀ z, M.denote τ κ a z ↔ z = v) (right : ∀ z, M.denote τ κ b z ↔ z = w)
    (head : g.subst τ = h.subst σ) (result : k.subst τ = j.subst σ) :
    SameRegion (M.denote τ κ (.app g [a,b])) (M.denote τ κ (.app k [a,b])) := by
  let η := (ρ.put u v).put y w
  have atU : η.elem u = v := by
    change (if u == y then w else if u == u then v else ρ.elem u) = v
    rw [ite_eq_right (fun eq => apart (eq_of_beq eq))]
    simp
  have atY : η.elem y = w := by
    change (if y == y then w else _) = w
    simp
  have ok : η.Sorted sig σ := by
    intro x good
    refine ⟨?_,(sorted x good).2⟩
    change M.carrier (x.ty.subst σ) (if x == y then w else if x == u then v else ρ.elem x)
    split
    next eq => exact eq_of_beq eq ▸ second
    split
    next eq => exact eq_of_beq eq ▸ first
    exact (sorted x good).1
  intro z
  have defined := law σ ground η ok z
  rw [Model.app_binary,Model.app_binary] at defined ⊢
  simp only [Model.denote,ite_eq_right (Bool.eq_false_iff.mp element),
    ite_eq_right (Bool.eq_false_iff.mp other),atU,atY] at defined
  simpa only [left,right,head,result] using defined

end KoreLean.Parser.RuleAliases
