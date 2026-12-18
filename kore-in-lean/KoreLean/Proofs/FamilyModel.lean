import KoreLean.Proofs.CycleModel

/-! A strict injection onto the even naturals. The general production
    has the odd image, and the specific production restricts it to
    arguments in the injection's image. -/
namespace KoreLean.FamilyModel
open Builtin Rulings
open CycleModel (a b decl)

def p : Head := ⟨"p",[]⟩
def g : Head := ⟨"g",[]⟩
def j := (injection a b).head
def prod (h : Head) (s : KSort) : SymbolDecl :=
  ⟨h.name,[],[s],b,false,[.app ⟨"anywhere",[]⟩ []]⟩
def sub : Formula := ⟨[],.top b,[.app ⟨"subsort",[a,b]⟩ []]⟩
def v : Var := ⟨"X",a,false⟩
def equation : Formula :=
  ⟨[],.cmp .eq b b (.app g [.app j [.var v]]) (.app p [.var v]),
   [.app ⟨"symbol-overload",[]⟩ [.app g [],.app p []]]⟩
def ss : List Sentence := [.sortDecl ⟨"A",[],false,[]⟩,.sortDecl ⟨"B",[],false,[]⟩,
  .symbol decl,.symbol (prod p a),.symbol (prod g b),.ax sub,.ax equation]
def request : Request := ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app p [.top a],
  [(Point.overload.key,"overload-equal"),(Point.uncovered.key,"meet-closed-family")],[], .auto⟩
abbrev sig := request.signature
theorem source : sig = { Signature.ofSentences ss with
    writtenStart := sig.writtenStart, writtenCensus := sig.writtenCensus, predicateRequires := sig.predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]
theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem axs : sig.axioms = [sub,equation] := by rw [Signature.axioms,sentences]; rfl
theorem decls : sig.declarations = [decl,prod p a,prod g b] := by rw [Signature.declarations,sentences]; rfl

def value (h : Head) (i : Nat) :=
  if h.name == "p" then 4*i+1 else if h.name == "g" then 2*i+1 else 2*i
def model : Model where
  Val := Nat
  carrier _ _ := True
  rel h xs z := z = value h (xs.headD 0)
  token _ _ _ := False
  step _ _ _ := False

theorem only {s t} (e : Below sig s t) : s = a ∧ t = b := by
  induction e with
  | trans _ _ l r => exact ⟨l.1,r.2⟩
  | edge e =>
    obtain ⟨f,m,u,w,k,σ,_,rfl,rfl⟩ := e
    simp [axs] at m
    rcases m with rfl|rfl <;> simp [sub,equation,Formula.conventions,simplificationAttr] at k
    obtain ⟨rfl,rfl⟩ := k
    exact ⟨rfl,rfl⟩

theorem noCycle {s t} (e : Below sig s t) (r : Below sig t s) : False :=
  (by decide : a ≠ b) ((only e).1.symm.trans (only r).2)

theorem active : Below sig a b ∧ ¬ LeSort sig b a ∧ Family.site sig a b p g [a] [b] = true ∧
    (Point.overload.key,"overload-equal") ∈ request.readings ∧
    (Point.uncovered.key,"meet-closed-family") ∈ request.readings ∧
    model.rel j [(1:Nat)] (2:Nat) ∧ model.rel p [(1:Nat)] (5:Nat) ∧
    model.rel g [(2:Nat)] (5:Nat) ∧ model.rel g [(1:Nat)] (3:Nat) ∧
    (∀ i, ¬ model.rel j [i] (1:Nat)) := by
  have up : Below sig a b :=
    .edge ⟨sub,by simp [axs],a,b,.head _,KSort.var,fun _ m => False.elim (List.not_mem_nil m),rfl,rfl⟩
  refine ⟨up,fun h => h.elim (by decide) (noCycle up),?_,by decide,by decide,rfl,rfl,rfl,rfl,?_⟩
  · simp only [Family.site,Family.production,Separation.opOK,uniqueInjection,OverloadPolicy.edges,
      decls,axs,p,g,List.all_nil]; decide +kernel
  · intro i h
    change Nat at i
    change 1 = 2*i at h
    omega

theorem marks {d} (m : d ∈ sig.declarations) :
    constructorTerm d = false ∧ bare d.attrs "constructor" = false ∧ lawForm d = false := by
  simp [decls] at m
  rcases m with rfl|rfl|rfl <;> decide

theorem inj : model.InjectionLaws sig where
  written := fun _ _ _ _ => ⟨fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ l r => l.trans r.symm⟩
  mono := by
    intro _ _ _ _ xs ys tx ty z l r
    match xs,ys with
    | [i],[k] =>
      change Nat at z i k
      change z = 2*i at l
      change z = 2*k at r
      rw [show i = k by omega]
    | [],_ | _,[] => contradiction
    | _::_::_,_ => exact False.elim tx.2
    | _,_::_::_ => exact False.elim ty.2
  triangle := fun _ _ _ l r => False.elim ((by decide : a ≠ b) ((only r).1.symm.trans (only l).2))
  apartCtor := fun _ _ _ _ _ _ _ _ ⟨_,d,m⟩ => False.elim (Bool.false_ne_true ((marks d.1).1.symm.trans m))
  overlap := by
    intro s t u l r _ x y z _ _ hx hy
    obtain ⟨rfl,rfl⟩ := only l
    obtain ⟨rfl,_⟩ := only r
    rcases hx with ⟨bad,_⟩|⟨_,hx⟩
    · contradiction
    rcases hy with ⟨bad,_⟩|⟨_,hy⟩
    · contradiction
    change Nat at x y z
    change z = 2*x at hx
    change z = 2*y at hy
    have eq : x = y := by omega
    subst y
    exact ⟨a,x,.inl rfl,.inl rfl,trivial,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

theorem families (c : Choice) : Family.Laws sig c model := by
  intro s t up _ _ _ h k ts us test
  obtain ⟨rfl,rfl⟩ := only up
  simp only [Family.site,Bool.and_eq_true] at test
  have form {f u} (ok : Family.production sig f u b = true) :
      (f = p ∧ u = [a]) ∨ (f = g ∧ u = [b]) := by
    obtain ⟨d,m,good⟩ := List.any_eq_true.mp ok
    simp only [Bool.and_eq_true] at good
    have dec : Declared sig d ⟨f,u,b⟩ := by unfold Declared; exact of_decide_eq_true good.1.1.1.1.1.1.1
    simp [decls] at m
    rcases m with rfl|rfl|rfl
    · exact False.elim (Bool.false_ne_true good.2)
    all_goals
      have e := dec.2.2.2
      rw [List.length_eq_zero_iff.mp dec.2.1] at e
      obtain ⟨rfl,rfl,_⟩ := Operation.mk.inj e
      first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩
  rcases form test.1.1.1.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases form test.1.1.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals first | exact False.elim (Bool.false_ne_true test.1.1.1.1.1) | skip
  · constructor
    · rintro z ⟨xs,_,l⟩ ⟨ys,_,r⟩
      change Nat at z
      change List Nat at xs ys
      change z = 2*xs.headD 0 at l
      change z = 4*ys.headD 0+1 at r
      omega
    · intro _ _ i k z _ _ l r
      change Nat at z i k
      change z = 4*i+1 at l
      change z = 2*k+1 at r
      exact ⟨i,trivial,show k = 2*i by omega⟩
  · have bad := test.2
    simp [a,b] at bad

theorem absent : NoDomains sig := by
  have clean {n : String} {d : SortDecl} (h : sig.sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    rw [source] at h
    have mem := (Signature.sort_origin h).1
    simp [ss] at mem
    rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨⟨fun _ _ h => (clean h).1⟩,?_⟩,fun _ _ h => (clean h).2⟩
  intro d mem
  have m := Signature.mem_declarations.mpr mem
  simp [decls] at m
  rcases m with rfl|rfl|rfl <;> rfl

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
    families c,fun _ _ up down => False.elim (noCycle up down),
    fun _ _ _ dom => False.elim (absent.impossible dom),?_,
    fun _ dom => False.elim (absent.impossible dom),
    fun _ _ _ _ _ dom => False.elim (absent.impossible dom),
    ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
    ⟨?_,?_,?_⟩,Algebra.absent (fun _ m => (marks m).2.2),
    fun _ _ _ _ _ _ _ _ _ _ dom => False.elim (absent.impossible dom)⟩
  · intro _ _ d m h
    simp [Collapse.sole,stableConstructor,(marks m).2.1] at h
  · intro _ _ _ _ _ _ _ _ d _ site
    simp [Separation.ordinary,(marks d.1).1,(marks d.1).2.1] at site
  · intro _ _ _ _ _ both d
    simp [Separation.twoMembers,(marks d.1).2.1] at both
  · intro _ _ _ _ _ d _ _ _ _ _ mark
    exact False.elim (Bool.false_ne_true ((marks d.1).2.1.symm.trans mark))

theorem facts (f : Formula) (m : f ∈ sig.axioms) : model.Satisfies sig f := by
  intro _ _ σ _ η _ _ _
  simp [axs] at m
  rcases m with rfl|rfl
  · exact trivial
  · refine ⟨trivial,fun z => ?_⟩
    simp [Model.denote,Model.denoteArgs,model,value,v,j,g,p,Head.subst,injection]
    omega

theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) request := by
  have valid : Registry.Valid Registry.parameters request.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  have attr : AttributeLaws sig c model := by
    apply fixture.attributes
    · exact fun _ _ _ _ => ⟨fun _ _ => ⟨_,rfl⟩,fun _ _ _ _ l r => l.trans r.symm⟩
    · rintro _ _ ⟨⟨_,d,scope⟩,_⟩
      exact False.elim (Bool.false_ne_true ((marks d.1).1.symm.trans (castScope_term scope)))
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

end KoreLean.FamilyModel
