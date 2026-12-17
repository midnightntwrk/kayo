import KoreLean.Builtins.Equality.Singleton

namespace KoreLean.Builtin.Equality

open Collections (Value)

variable {M : Model} {ρ : Valuation M}
  {p q test : Pat} {x : M.Val} {h : Head} {s : KSort} {a : Bool}

/-- Evaluate the condition, retaining the complete two branch regions. -/
theorem condition_args (hx : Value M ρ test x) (z : M.Val) :
    M.denotes ρ (.app h [test,p,q]) z ↔
      ∃ y w, M.denotes ρ p y ∧ M.denotes ρ q w ∧ M.rel h [x,y,w] z := by
  rw [Model.denotes,Model.denote,Head.subst_id]
  constructor
  · rintro ⟨vs,inputs,rel⟩
    rw [Model.denoteArgs] at inputs
    obtain ⟨u,tail,rfl,hu,rest⟩ := inputs
    rw [Model.denoteArgs] at rest
    obtain ⟨y,more,rfl,hy,last⟩ := rest
    rw [Model.denoteArgs] at last
    obtain ⟨w,emptyArgs,rfl,hw,empty⟩ := last
    rw [Model.denoteArgs] at empty
    subst emptyArgs
    rw [← (hx u).mp hu] at rel
    exact ⟨y,w,hy,hw,rel⟩
  · rintro ⟨y,w,hy,hw,rel⟩
    refine ⟨[x,y,w],?_,rel⟩
    rw [Model.denoteArgs]
    refine ⟨x,[y,w],rfl,(hx _).mpr rfl,?_⟩
    rw [Model.denoteArgs]
    refine ⟨y,[w],rfl,hy,?_⟩
    rw [Model.denoteArgs]
    exact ⟨w,[],rfl,hw,rfl⟩

/-- A strict KORE conditional denotes the selected region provided
    the other region has a witness. The selected region may be empty,
    a singleton, or contain many values. Neither is evaluated lazily. -/
theorem conditional (hx : Value M ρ test x)
    (hp : Included (M.denotes ρ p) (M.carrier s))
    (hq : Included (M.denotes ρ q) (M.carrier s))
    (law : ∀ y w, M.carrier s y → M.carrier s w →
       ∀ z, M.rel h [x,y,w] z ↔ (if a then y else w) = z)
    (z : M.Val) :
    M.denotes ρ (.app h [test,p,q]) z ↔
      M.denotes ρ (if a then p else q) z ∧ Inhabits (M.denotes ρ (if a then q else p)) := by
  rw [condition_args hx]
  constructor
  · rintro ⟨y,w,hy,hw,rel⟩
    have eq := (law y w (hp _ hy) (hq _ hw) z).mp rel
    subst z
    cases a
    · exact ⟨hw,y,hy⟩
    · exact ⟨hy,w,hw⟩
  · cases a
    · rintro ⟨hw,y,hy⟩
      exact ⟨y,z,hy,hw,(law _ _ (hp _ hy) (hq _ hw) z).mpr rfl⟩
    · rintro ⟨hy,w,hw⟩
      exact ⟨z,w,hy,hw,(law _ _ (hp _ hy) (hq _ hw) z).mpr rfl⟩

/- Every argument on a path of applications has a witness whenever
    the outer application does. This includes a path of length zero. -/
mutual
  def requiresTerm (q : Pat) : Pat → Bool
    | p@(.app _ ps) => p == q || requiresArg q ps
    | p => p == q

  def requiresArg (q : Pat) : List Pat → Bool
    | [] => false
    | p :: ps => requiresTerm q p || requiresArg q ps
end

mutual
  theorem requiresTerm_sound (p : Pat) (ok : requiresTerm q p = true)
      (live : Inhabits (M.denotes ρ p)) : Inhabits (M.denotes ρ q) := by
    unfold requiresTerm at ok
    split at ok
    next h ps =>
      rcases Bool.or_eq_true_iff.mp ok with same | arg
      · rw [← eq_of_beq same]; exact live
      · obtain ⟨z,hz⟩ := live
        rw [Model.denotes,Model.denote] at hz
        obtain ⟨vs,inputs,_⟩ := hz
        exact requiresArg_sound ps arg inputs
    next =>
      rw [← eq_of_beq ok]
      exact live

  theorem requiresArg_sound (ps : List Pat) {vs : List M.Val}
      (ok : requiresArg q ps = true) (live : M.denoteArgs KSort.var ρ ps vs) :
      Inhabits (M.denotes ρ q) := by
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rw [Model.denoteArgs] at live
      obtain ⟨v,tail,_,hv,rest⟩ := live
      rw [requiresArg, Bool.or_eq_true] at ok
      exact ok.elim (fun h => requiresTerm_sound p h ⟨v,hv⟩)
        (fun h => requiresArg_sound ps h rest)
end

variable {u : Runtime} {choice : Choice}

/-- The witness search reuses the cache's singleton proofs, admits
    top, and can follow either side of a disjunction. -/
def Runtime.populated (u : Runtime) : Pat → Bool
  | .top _ => true
  | .bin .disj _ l r => u.populated l || u.populated r
  | pat => u.single pat

theorem Basis.populated (b : Basis u choice M ρ) {pat : Pat}
    (typed : pat.every (P1.nodeOK u.sig []) = true)
    (ok : u.populated pat = true) : Inhabits (M.denotes ρ pat) := by
  have one : u.single pat = true → Inhabits (M.denotes ρ pat) := by
    intro single
    obtain ⟨v,hv⟩ := b.value typed single
    exact ⟨v,(hv v).mpr rfl⟩
  cases pat with
  | top s =>
    rw [Model.denotes,Model.denote,KSort.subst_id]
    exact b.sorted.nonempty s (P1.checked_local typed (.head _))
  | bin op t l r =>
    cases op with
    | disj =>
      obtain ⟨_,_,left,right⟩ := P1.checked_bin typed
      rw [Runtime.populated] at ok
      rw [Model.denotes,Model.denote,Model.binary]
      rcases Bool.or_eq_true_iff.mp ok with hl | hr
      · obtain ⟨v,hv⟩ := b.populated left hl
        exact ⟨v,.inl hv⟩
      · obtain ⟨v,hv⟩ := b.populated right hr
        exact ⟨v,.inr hv⟩
    | _ => exact one ok
  | _ => exact one ok

end KoreLean.Builtin.Equality
