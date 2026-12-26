import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.ModelCheck.Runtime
import KoreLean.Proofs.Structural.Deployed
import KoreLean.Registry.Witness

namespace KoreLean.ModelCheck
open Builtin Rulings

/-- Without domains or marked symbols, the one-element algebra can realize
    all data applications and literals, including both sides of each alias. -/
private def dataModel : Model :=
  { SingletonModel.algebra (fun _ _ _ => False) with token := fun _ _ _ => True }

mutual
  private theorem dataValue (σ : SortEnv) (ρ : Valuation dataModel) (p : Pat)
      (ok : p.checkTree dataNode = true) (z : dataModel.Val) : dataModel.denote σ ρ p z := by
    cases p with
    | app h ps =>
      rw [Pat.checkTree] at ok
      exact ⟨_, dataArgs σ ρ ps (Bool.and_eq_true_iff.mp ok).2, trivial⟩
    | dv => exact True.intro
    | _ => contradiction
  private theorem dataArgs (σ : SortEnv) (ρ : Valuation dataModel) (ps : List Pat)
      (ok : Pat.checkTrees dataNode ps = true) :
      dataModel.denoteArgs σ ρ ps (List.replicate ps.length ()) := by
    cases ps with
    | nil => exact rfl
    | cons p ps =>
      rw [Pat.checkTrees, Bool.and_eq_true] at ok
      exact ⟨(), _, rfl, dataValue σ ρ p ok.1 (), dataArgs σ ρ ps ok.2⟩
end

theorem alias_deployed (priority : Choice → Formula → Option Nat) {x : Request}
    (ok : stationaryAliases x = true) : P3 (Structural.deployed priority) x := by
  obtain ⟨hasAlias,shape,noDomains,pass,readings⟩ := of_decide_eq_true ok
  have pr := ((P1.refusal_none x).mp pass).1.requestPresents x
  have absent := noDomains_sound pr noDomains
  obtain ⟨c,ext,adm⟩ := (Registry.accepts_iff.mp readings).has_assignment
  have aliases {d l r} (mem : Sentence.aliasDecl d l r ∈ x.signature.sentences) :
      d.hooked = false ∧ l.checkTree dataNode = true ∧ r.checkTree dataNode = true := by
    have check := List.all_eq_true.mp shape _ mem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at check
    exact ⟨check.1.1,check.1.2,check.2⟩
  have index : HookIndex x.signature := by
    intro n d hit hooked
    obtain ⟨src,name⟩ := (pr.symbol _ _).mp hit
    rcases src with mem | ⟨l,r,mem⟩
    · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr mem),name⟩
    · rw [(aliases ((pr.text _).mpr mem)).1] at hooked
      contradiction
  have empty : x.signature.axioms = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun _ mem => Bool.false_ne_true (List.all_eq_true.mp shape _ (Signature.axiom_occurs mem))
  have flat {a b} (sub : Below x.signature a b) : False := by
    induction sub with
    | trans _ _ ih _ => exact ih
    | edge edge =>
      obtain ⟨_,mem,_⟩ := edge
      rw [empty] at mem
      contradiction
  have unmarked {d} (m : d ∈ x.signature.declarations) : d.attrs = [] :=
    List.isEmpty_iff.mp (List.all_eq_true.mp shape _ (Signature.mem_declarations.mp m))
  have noLaw (d) (m : d ∈ x.signature.declarations) : lawForm d = false := by
    unfold lawForm
    rw [unmarked m]
    rfl
  have algebra : Algebra.Laws x.signature dataModel := Algebra.absent noLaw
  have ctor {f} (h : ConstructorAt x.signature c f) : False := by
    obtain ⟨_,decl,mark,_⟩ := h
    rw [unmarked decl.1] at mark
    contradiction
  have functional (f : Operation) : dataModel.Functional f :=
    ⟨fun _ _ => ⟨(),trivial⟩,fun _ _ a b _ _ => Subsingleton.elim (α := Unit) a b⟩
  have attrs : AttributeLaws x.signature c dataModel := by
    refine ⟨fun _ _ h => False.elim (ctor h),algebra,
      fun _ f _ _ => (functional f).2,fun _ f _ _ _ => (functional f).1,
      fun _ f _ _ => (functional f).1,fun _ f _ _ _ => functional f,
      fun _ f _ _ _ => functional f,fun _ f _ _ _ => functional f,
      ?_,
      fun _ _ h => False.elim (ctor h),fun _ h => False.elim (ctor h),
      fun _ _ h => False.elim (h.elim ctor (fun ⟨_,_,_,_,edge,_⟩ => flat edge)),
      fun _ h => False.elim (ctor h),fun _ h => False.elim (ctor h)⟩
    intro _ _ decl mark
    rw [unmarked decl.1] at mark
    contradiction
  have laws : Structural.Laws x.signature c dataModel := by
    have no (plain : Generation.plain x.signature = true) : False := by
      obtain ⟨s,mem,hit⟩ := List.any_eq_true.mp hasAlias
      have check := List.all_eq_true.mp plain s mem
      cases s <;> contradiction
    refine ⟨HookImages.absent (fun d _ => absent.impossible d),
      fun _ _ sub => False.elim (flat sub),fun _ _ sub => False.elim (flat sub),
      fun _ _ sub => False.elim (flat sub),?_,fun _ d => False.elim (absent.impossible d),
      fun _ _ _ _ _ d => False.elim (absent.impossible d),
      ⟨fun h => False.elim (no h),fun h => False.elim (no h),fun h => False.elim (no h)⟩,
      ⟨fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),?_⟩,
      algebra,fun _ _ _ _ _ _ _ _ _ _ d => False.elim (absent.impossible d)⟩
    · intro _ _ _ m h
      simp [Collapse.sole,stableConstructor,unmarked m,bare] at h
    · intro _ _ _ _ _ _ _ _ loose
      rw [Separation.looseMember,empty] at loose
      contradiction
  have inj : dataModel.InjectionLaws x.signature :=
    ⟨fun _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
     fun _ _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
     fun _ _ _ e => False.elim (flat e)⟩
  refine ⟨dataModel,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨(),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
      sentences := by simp [empty]
      aliases := fun _ l r mem σ _ ρ _ z => iff_of_true
        (dataValue σ ρ l (aliases mem).2.1 z) (dataValue σ ρ r (aliases mem).2.2 z)
      attributes := attrs
      units := Units.formless noLaw
      injections := inj
      builtin := Backend.runtime_preserves _ _ _ absent index inj
      extra := ⟨trivial,laws⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ x.signature.rules := matched.1
    rw [Signature.rules,empty] at mem
    contradiction

end KoreLean.ModelCheck
