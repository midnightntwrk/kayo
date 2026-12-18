import KoreLean.Proofs.LibraryModel
import KoreLean.Proofs.Structural.FreeFacts

namespace KoreLean.CycleModel
open Builtin Rulings

def a := KSort.app "A" []
def b := KSort.app "B" []
def decl : SymbolDecl :=
  ⟨"inj",["U","V"],[.var "U"],.var "V",false,[.app ⟨"sortInjection",[]⟩ []]⟩

def edge (s t : KSort) : Formula :=
  let v := Var.mk "V" t false
  let x := Var.mk "X" s false
  ⟨[],.bind .ex a v (.cmp .eq t a (.var v) (.app (injection s t).head [.var x])),
    [.app ⟨"subsort",[s,t]⟩ []]⟩
def ss : List Sentence := [.sortDecl ⟨"A",[],false,[]⟩,.sortDecl ⟨"B",[],false,[]⟩,
  .symbol decl,.ax (edge a b),.ax (edge b a)]
def request : Request := ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app (injection b a).head [.top b],[],[], .auto⟩
abbrev sig := request.signature
theorem source : sig = { Signature.ofSentences ss with
    writtenStart := sig.writtenStart, writtenCensus := sig.writtenCensus, predicateRequires := sig.predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]
theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem axs : sig.axioms = [edge a b,edge b a] := by rw [Signature.axioms,sentences]; rfl
theorem decls : sig.declarations = [decl] := by rw [Signature.declarations,sentences]; rfl

def model : Model where
  Val := Nat
  carrier _ _ := True
  rel _ xs z := xs = [z]
  token _ _ _ := False
  step _ _ _ := False

theorem active : Below sig a b ∧ Below sig b a ∧ uniqueInjection sig = true ∧
    model.rel (injection a b).head [(1:Nat)] (1:Nat) ∧
    model.rel (injection b a).head [(1:Nat)] (1:Nat) ∧
    model.rel (injection a a).head [(1:Nat)] (1:Nat) := by
  exact ⟨.edge ⟨edge a b,by simp [axs],a,b,.head _,KSort.var,
    fun _ m => False.elim (List.not_mem_nil m),rfl,rfl⟩,
    .edge ⟨edge b a,by simp [axs],b,a,.head _,KSort.var,
    fun _ m => False.elim (List.not_mem_nil m),rfl,rfl⟩,
    by rw [uniqueInjection,decls]; rfl,rfl,rfl,rfl⟩

theorem symmetric {s t} (sub : Below sig s t) : Below sig t s := by
  induction sub with
  | trans _ _ l r => exact .trans r l
  | edge e =>
    obtain ⟨f,m,u,v,k,σ,_,rfl,rfl⟩ := e
    simp [axs] at m
    rcases m with rfl|rfl <;> simp [edge,Formula.conventions,simplificationAttr] at k <;>
      obtain ⟨rfl,rfl⟩ := k
    · exact active.2.1
    · exact active.1

theorem inj : model.InjectionLaws sig where
  written := by
    intro _ _ _ _
    refine ⟨?_,fun _ _ u v l r => (List.cons.inj (show [u] = [v] from Eq.trans (Eq.symm l) r)).1⟩
    intro xs typed
    match xs with
    | [u] => exact ⟨u,rfl⟩
    | [] => contradiction
    | _::_::_ => exact False.elim typed.2
  mono := fun _ _ _ _ _ _ _ _ _ l r => Eq.trans l (Eq.symm r)
  triangle := by
    intro _ _ _ _ _ _ _ _ _ i z _
    change [i] = [z] ↔ ∃ y, [i] = [y] ∧ [y] = [z]
    simp
  apartCtor := fun _ _ e _ no => False.elim (no (.inr (symmetric e)))
  overlap := by
    intro s t u l r _ v y z _ _ hv hy
    have eq {p i} (h : model.Cast p u i z) : i = z :=
      h.elim And.right fun h => (List.cons.inj h.2).1
    have cast (p) : model.Cast u p z z := by
      by_cases e : u = p
      · exact .inl ⟨e,rfl⟩
      · exact .inr ⟨e,rfl⟩
    have e := eq hv
    subst v
    have e := eq hy
    subst y
    exact ⟨u,z,.inr (symmetric l),.inr (symmetric r),trivial,cast s,cast t⟩

theorem absent : NoDomains sig := by
  have clean {n : String} {d : SortDecl} (h : sig.sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    rw [source] at h
    have mem := (Signature.sort_origin h).1
    simp [ss] at mem
    rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨⟨fun _ _ h => (clean h).1⟩,?_⟩,fun _ _ h => (clean h).2⟩
  intro d mem
  rw [List.mem_singleton.mp (decls ▸ Signature.mem_declarations.mpr mem : d ∈ [decl])]
  rfl

theorem fixture : LibraryModel.Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss]
  symbols := by rw [decls]; rfl
  sorts := by
    intro d m
    simp [sentences,ss] at m
    rcases m with rfl|rfl <;> exact ⟨rfl,.inl rfl⟩

theorem structural (c : Choice) : Structural.Laws sig c model := by
  have off : Generation.plain sig ≠ true := by rw [Generation.plain,sentences]; decide
  refine ⟨HookImages.absent (fun d _ => absent.impossible d),
    fun _ _ sub no => False.elim (no (.inr (symmetric sub))),?_,fun _ _ _ dom => False.elim (absent.impossible dom),?_,
    fun _ dom => False.elim (absent.impossible dom),
    fun _ _ _ _ _ dom => False.elim (absent.impossible dom),
    ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
    ⟨fun _ _ _ e no => False.elim (no (.inr (symmetric e))),?_,?_⟩,
    Algebra.absent (fun d m => by rw [List.mem_singleton.mp (decls ▸ m : d ∈ [decl])]; rfl),
    fun _ _ _ _ _ _ _ _ _ _ dom => False.elim (absent.impossible dom)⟩
  · intro _ _ _ _ _ i z _
    change [i] = [z] ↔ ∃ y, [i] = [y] ∧ [y] = [z]
    simp
  · intro _ _ d m h
    rw [decls,List.mem_singleton] at m
    subst d
    simp [Collapse.sole,stableConstructor,decl,bare] at h
  · intro _ _ _ _ _ h
    rw [Separation.twoMembers,axs] at h
    contradiction
  · intro _ _ _ _ _ _ _ _ h
    rw [Separation.looseMember,axs] at h
    contradiction

theorem holds (s t) : model.Satisfies sig (edge s t) := by
  intro _ _ σ _ η _ _ _
  let x := Var.mk "X" s false
  refine ⟨η.elem x,trivial,trivial,fun y => ?_⟩
  simp [Valuation.put,x,model,Model.denote,Model.denoteArgs]
  exact ⟨fun e => congrArg (fun n => [n]) e.symm,fun e => (List.cons.inj e).1.symm⟩

theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) request := by
  have valid : Registry.Valid Registry.parameters request.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  have attr : AttributeLaws sig c model := by
    apply fixture.attributes
    · rintro d op ⟨m,_⟩ mark
      rw [decls,List.mem_singleton] at m
      subst d
      contradiction
    · exact fun _ _ ⟨_,_,_,_,e,no,_⟩ => False.elim (no (.inr (symmetric e)))
  have facts (f) (m : f ∈ sig.axioms) : model.Satisfies sig f := by
    simp [axs] at m
    rcases m with rfl|rfl <;> exact holds _ _
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨(0:Nat),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ h => False.elim h,fun _ _ _ h => False.elim h⟩
      attributes := attr
      sentences := fun f m _ _ => EquationOrder.of_satisfies (facts f m)
      aliases := fun d l r m => False.elim (fixture.aliases d l r m)
      units := Units.absent (fun _ m => (fixture.marks m).2.2.2.2.2.2.1)
      injections := inj
      builtin := Backend.runtime_preserves _ _ _ absent (fun _ _ h _ => fixture.symbol_origin h) inj
      extra := ⟨trivial,structural c⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ sig.rules := matched.1
    rw [Signature.rules,axs] at mem
    contradiction

end KoreLean.CycleModel
