import KoreLean.Proofs.LibraryModel
import KoreLean.Proofs.Structural.FreeFacts

/-! A live t332 presentation. The integer function, its overload and the
    injection are all identities on ℤ. Both generators have nonempty images. -/
namespace KoreLean.UnaryModel
open Builtin Builtin.Collections Rulings

def t := KSort.app "I" []
def s := KSort.app "E" []
def d : Head := ⟨"wide",[]⟩
def g : Head := ⟨"narrow",[]⟩
def mark (n : String) := Pat.app ⟨n,[]⟩ []
def i := Var.mk "I" t false
def x := Var.mk "X" s false
def j := (injection t s).head
def sub : Formula := ⟨[],.top s,[.app ⟨"subsort",[t,s]⟩ []]⟩
def ov : Formula := ⟨[],.cmp .eq s s (.app d [.app j [.var i]]) (.app j [.app g [.var i]]),
    [.app ⟨"symbol-overload",[]⟩ [.app d [],.app g []]]⟩
def gen : Formula := ⟨[],UnaryTerms.cover s t d x i,[mark "constructor"]⟩
def ss : List Sentence :=
  [.sortDecl ⟨"I",[],true,[CellCollection.hook "INT.Int"]⟩,.sortDecl ⟨"E",[],false,[]⟩,
   .symbol ⟨"inj",["A","B"],[.var "A"],.var "B",false,[mark "sortInjection"]⟩,
   .symbol ⟨"wide",[],[s],s,false,[mark "anywhere"]⟩,
   .symbol ⟨"narrow",[],[t],t,false,[mark "function"]⟩,.ax sub,.ax ov,.ax gen]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app d [.app j [.dv t "3"]],
    [(UnaryTerms.point.key,"terms-only"),(Point.finiteTerms.key,"generated"),
     (Point.constructorMeaning.key,"constructors-unless-equated")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := sig.writtenStart, writtenCensus := sig.writtenCensus, predicateRequires := sig.predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]
theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem axs : sig.axioms = [sub,ov,gen] := by rw [Signature.axioms,sentences]; rfl
theorem decls : sig.declarations = ss.filterMap (fun | .symbol a => some a | _ => none) := by
  rw [Signature.declarations,sentences]; rfl

def model : Model where
  Val := Int
  carrier _ _ := True
  rel _ xs z := xs = [z]
  token u a z := u = t ∧ intToken? a = some z
  step _ _ _ := False

theorem edge : Below sig t s :=
  .edge ⟨sub,by simp [axs],t,s,.head _,KSort.var,fun _ m => False.elim (List.not_mem_nil m),
    (KSort.subst_id _).symm,(KSort.subst_id _).symm⟩

theorem active : UnaryTerms.site sig s t d = true ∧ domainName? sig t = some integers.hook ∧
    (UnaryTerms.point.key,"terms-only") ∈ request.readings ∧
    (Point.finiteTerms.key,"generated") ∈ request.readings ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ request.readings ∧
    model.rel j [(3:Int)] (3:Int) ∧ model.rel d [(3:Int)] (3:Int) := by
  refine ⟨?_,?_,by decide,by decide,by decide,rfl,rfl⟩
  · rw [UnaryTerms.site,uniqueInjection,decls,axs,sentences]; decide
  · rw [t,domainName?,source,Signature.lookup_sort]; rfl

theorem sorts {n : String} {u : SortDecl} (hit : sig.sorts[n]? = some u) :
    (u = ⟨"I",[],true,[CellCollection.hook "INT.Int"]⟩ ∨ u = ⟨"E",[],false,[]⟩) ∧ u.name = n := by
  rw [source] at hit
  simpa [ss] using Signature.sort_origin hit

theorem dom {u k} (hit : domainName? sig u = some k) : u = t ∧ k = "INT.Int" := by
  match u with
  | .app n [] =>
    rw [domainName?] at hit
    obtain ⟨e,found,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨_,hk⟩ := CheckedCall.guard_some rest
    rcases sorts found with ⟨rfl|rfl,rfl⟩
    · exact ⟨rfl,(Option.some.inj hk).symm⟩
    · contradiction
  | .var _ | .app _ (_::_) => contradiction

theorem noName {h ts u k} (n : Named sig h ts u k) : False := by
  obtain ⟨a,⟨mem,_⟩,hook⟩ := n
  simp [decls,ss] at mem
  rcases mem with rfl|rfl|rfl <;> contradiction

theorem profile : LibraryProfile sig model where
  domain := fun h => (dom h).2.symm ▸ (by decide : "INT.Int" ∈ libraryDomains)
  keys := fun n => False.elim (noName n)
  bound := MInt.LiteralBound.absent (by
    intro _ _ h
    rcases (sorts h).1 with rfl|rfl <;> decide)
  noWidth := by
    rintro _ _ _ ⟨_,_,_,_,_,_,_,h,_,hk,_⟩
    rcases (sorts h).1 with rfl|rfl <;> contradiction
  noToken := by
    intro u
    match u with
    | .app n [] =>
      cases h : sig.sorts[n]? with
      | none => simp [Text.hookless,h]
      | some e => rcases (sorts h).1 with rfl|rfl <;> rw [Text.hookless,h] <;> rfl
    | .var _ | .app _ (_::_) => rfl
  index := by
    intro _ _ h _
    rw [source] at h
    obtain ⟨mem,eq⟩ := Signature.symbol_origin h
    simp [ss] at mem
    exact ⟨by simp [decls,ss,mem],eq⟩
  ints := by
    intro u _ h
    obtain rfl := (dom h).1
    refine ⟨⟨id,fun _ _ e => e,fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩,?_⟩⟩
    intro a _ z
    change (t = t ∧ intToken? a = some z) ↔ ∃ v : Int, intToken? a = some v ∧ v = z
    exact ⟨fun h => ⟨_,h.2,rfl⟩,fun ⟨_,e,rfl⟩ => ⟨rfl,e⟩⟩
  texts := fun _ _ h => False.elim ((by decide : strings.hook ≠ "INT.Int") (dom h).2)

theorem inj : model.InjectionLaws sig where
  written := by
    intro a b _ _
    refine ⟨?_,fun _ _ u v l r => (List.cons.inj (show [u] = [v] from Eq.trans (Eq.symm l) r)).1⟩
    intro xs typed
    match xs with
    | [u] => exact ⟨u,rfl⟩
    | [] => contradiction
    | _::_::_ => exact False.elim typed.2
  mono := fun _ _ _ _ _ _ _ _ _ l r => Eq.trans l (Eq.symm r)
  triangle := by
    intro _ _ _ _ _ _ _ _ _ a z _
    change [a] = [z] ↔ ∃ y, [a] = [y] ∧ [y] = [z]
    simp
  apartCtor := by
    rintro _ _ _ _ _ _ _ ⟨⟨_,⟨mem,_⟩,mark,_⟩,_⟩
    simp [decls,ss] at mem
    rcases mem with rfl|rfl|rfl <;> contradiction
  overlap := by
    intro a b u ha hb _ v y z _ _ hv hy
    have eq {p i} (h : model.Cast p u i z) : i = z :=
      h.elim And.right fun h => (List.cons.inj h.2).1
    have e := eq hv; subst v
    have e := eq hy; subst y
    have same {p q} (h : Below sig p q) : p = t ∧ q = s := by
      induction h with
      | trans _ _ l r => exact ⟨l.1,r.2⟩
      | edge h =>
        obtain ⟨f,m,i,j,k,σ,_,rfl,rfl⟩ := h
        simp [axs] at m
        rcases m with rfl|rfl|rfl
        · change Pat.app ⟨"subsort",[i,j]⟩ [] ∈ [Pat.app ⟨"subsort",[t,s]⟩ []] at k
          simp at k
          obtain ⟨rfl,rfl⟩ := k
          exact ⟨rfl,rfl⟩
        all_goals simp [ov,gen,mark,Formula.conventions,simplificationAttr] at k
    obtain rfl := (same ha).1.trans (same hb).1.symm
    exact ⟨a,z,.inl rfl,.inl rfl,trivial,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  have absent {u k} (h : domainName? sig u = some k) (ne : k ≠ "INT.Int") := ne (dom h).2
  have quiet : LibraryProfile.Graphs sig c model :=
    ⟨Substitution.Laws.absent (fun _ h => absent h (by decide)),World.Laws.absent (fun n => False.elim (noName n)),
      fun _ _ _ n => False.elim (noName n)⟩
  have basic : Collections.Laws sig c model :=
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),
      fun k _ g => False.elim (absent g.domain (by cases k <;> decide)),fun _ h => False.elim (absent h (by decide))⟩
  exact profile.runtime quiet (profile.withoutBytes (fun _ h => absent h (by decide))) inj basic
    (profile.float (fun _ h => absent h (by decide))) (fun _ _ _ _ n => False.elim (noName n))
    (fun _ h => False.elim (absent h (by decide))) (fun _ h => False.elim (absent h (by decide)))
    ⟨profile.index,profile.ints,basic.bools,inj,fun _ g => False.elim (absent g.domain (by decide)),
      fun _ h => False.elim (absent h (by decide))⟩
    ⟨profile.index,profile.texts,fun _ _ h => False.elim (absent h (by decide))⟩

theorem marks {a} (m : a ∈ sig.declarations) :
    bare a.attrs "constructor" = false ∧ bare a.attrs "functional" = false ∧
    bare a.attrs "injective" = false ∧ bare a.attrs "total" = false ∧
    constructorTerm a = false ∧ lawForm a = false ∧ hasUnit a.attrs = false ∧
    Separation.ordinary sig a = false := by
  simp [decls,ss] at m
  rcases m with rfl|rfl|rfl <;> rw [Separation.ordinary,axs] <;> decide

theorem attr (c : Choice) : AttributeLaws sig c model := by
  have no {f} (h : ConstructorAt sig c f) : False := by
    obtain ⟨_,decl,mark,_⟩ := h
    exact Bool.false_ne_true ((marks decl.1).1.symm.trans mark)
  exact {
    presentation := fun _ _ h => False.elim (no h)
    algebraic := Algebra.absent (fun _ m => (marks m).2.2.2.2.2.1)
    functionBoundAt := fun _ _ _ _ _ _ u v l r =>
      (List.cons.inj (show [u] = [v] from Eq.trans (Eq.symm l) r)).1
    totalBound := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.2.2.1.symm.trans h))
    ctorTotal := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.2.2.2.1.symm.trans h))
    ctorCount := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.2.2.2.1.symm.trans h))
    functional := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.1.symm.trans h))
    uniqueOutput := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.2.1.symm.trans h))
    injective := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd.1).2.2.1.symm.trans h))
    constructorTotal := fun _ _ h => False.elim (no h)
    monoAt := fun _ h => False.elim (no h)
    apartAt := by
      rintro _ _ (h|⟨⟨_,decl,scope⟩,_⟩)
      · exact False.elim (no h)
      · exact False.elim (Bool.false_ne_true ((marks decl.1).2.2.2.2.1.symm.trans (castScope_term scope)))
    cover := fun _ h => False.elim (no h)
    finite := fun _ h => False.elim (no h) }

theorem structural (c : Choice) : Structural.Laws sig c model := by
  have off : Generation.plain sig ≠ true := by rw [Generation.plain,sentences]; decide
  have cycles : CyclicCast.Laws sig model := by
    intro _ _ _ _ _ a z _
    change [a] = [z] ↔ ∃ y, [a] = [y] ∧ [y] = [z]
    simp
  have families : Family.Laws sig c model := by
    intro _ _ _ _ _ _ _ _ _ _ h
    have off {p ts s} : Family.production sig p ts s = true → p.name = "wide" := by
      intro yes
      obtain ⟨u,m,tst⟩ := List.any_eq_true.mp yes
      simp only [Bool.and_eq_true] at tst
      have dec : Declared sig u ⟨p,ts,s⟩ := by unfold Declared; exact of_decide_eq_true tst.1.1.1.1.1.1.1
      have eq := congrArg (fun op => op.head.name) dec.2.2.2
      simp [decls,ss] at m
      rcases m with rfl|rfl|rfl
      · exact False.elim (Bool.false_ne_true tst.2)
      · exact eq
      · exact False.elim (Bool.false_ne_true tst.1.1.1.2)
    simp only [Family.site,Bool.and_eq_true,bne_iff_ne] at h
    exact False.elim (h.1.1.1.1.1 ((off h.1.1.1.2).trans (off h.1.1.2).symm))
  refine ⟨HookImages.absent (fun d m => (by decide : "INT.Int" ∉ [booleans.hook,strings.hook]) ((dom d).2 ▸ m)),families,cycles,?_,?_,fun _ h => False.elim ((by decide : Kind.map.hook ≠ "INT.Int") (dom h).2),
    fun _ _ _ _ n => False.elim (noName n),
    ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
    ⟨?_,?_,?_⟩,(attr c).algebraic,
    fun _ _ _ _ _ _ _ _ decl hk => False.elim (noName ⟨_,decl,hk⟩)⟩
  · intro _ _ _ _ _ _ _ _ _ _ base _ z _
    exact base z z trivial rfl
  · intro _ _ _ m h
    simp [Collapse.sole,stableConstructor,(marks m).1] at h
  · intro _ _ _ _ _ _ _ _ decl _ scope
    simp [(marks decl.1).1,(marks decl.1).2.2.2.2.2.2.2] at scope
  · intro _ _ _ _ _ h decl
    simp [Separation.twoMembers,(marks decl.1).1] at h
  · intro _ _ _ _ _ decl _ _ _ _ _ h
    rw [(marks decl.1).1] at h
    contradiction

theorem facts (f) (m : f ∈ sig.axioms) : model.Satisfies sig f := by
  simp [axs] at m
  intro u out σ _ η _ z hz
  rcases m with rfl|rfl|rfl
  · exact trivial
  · refine ⟨trivial,fun y => ?_⟩
    simp only [Model.app_unary]
    rfl
  · exact .inl ⟨z,trivial,Model.app_unary.mpr ⟨z,(Model.elem_iff (x := x) rfl).mpr
      (by simp [Valuation.put]),rfl⟩⟩

theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) request := by
  have valid : Registry.Valid Registry.parameters request.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨(0:Int),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,fun _ _ _ h => False.elim h⟩
      attributes := attr c
      sentences := fun f mem _ _ => EquationOrder.of_satisfies (facts f mem)
      aliases := by simp [sentences,ss]
      units := Units.absent (fun _ m => (marks m).2.2.2.2.2.2.1)
      injections := inj
      builtin := hooks c
      extra := ⟨trivial,structural c⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ sig.rules := matched.1
    rw [Signature.rules,axs] at mem
    contradiction

end KoreLean.UnaryModel
