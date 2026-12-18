import KoreLean.Proofs.LibraryModel
import KoreLean.Proofs.Structural.FreeFacts

namespace KoreLean.LookupModel
open Builtin Builtin.Collections LibraryModel Rulings

def mapSort : KSort := .app "M" []
def el : Head := ⟨"bind",[]⟩
def lk : Head := ⟨"lookup",[]⟩

def ss : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],false,[]⟩,
   .sortDecl ⟨"M",[],true,[CellCollection.hook "MAP.Map",.app ⟨"element",[]⟩ [.app el []]]⟩,
   .symbol (symbol el.name [item,item] mapSort "MAP.element"),
   .symbol (symbol lk.name [mapSort,item] item "MAP.lookup")]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app lk [.app el [.top item,.top item],.top item],
    [(declaredSort.key,"hook-carries")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := sig.writtenStart, writtenCensus := sig.writtenCensus, predicateRequires := sig.predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]

theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem empty : sig.axioms = [] := by rw [Signature.axioms,sentences]; rfl

theorem fixture : Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss]
  symbols := by rw [Signature.declarations,sentences]; rfl
  sorts := by
    intro d mem
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl
    · exact ⟨by decide,.inl rfl⟩
    · exact ⟨by decide,.inr ⟨"MAP.Map",by decide,rfl⟩⟩

theorem domain {s k} (hit : domainName? sig s = some k) : s = mapSort ∧ k = "MAP.Map" := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl
  · contradiction
  · exact ⟨rfl,(Option.some.inj hk).symm⟩

theorem names {h ts s k} (n : Named sig h ts s k) :
    k = "MAP.element" ∨ k = "MAP.lookup" := by
  obtain ⟨d,⟨mem,_⟩,hk⟩ := n
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl
  · exact .inl (Option.some.inj hk).symm
  · exact .inr (Option.some.inj hk).symm

/-- false is the only item. The two finite maps are the empty map and
    the binding of that item to itself, represented by false and true. -/
def model : Model where
  Val := Bool
  carrier s z := s = mapSort ∨ z = false
  rel h xs z := (h = el ∧ xs = [false,false] ∧ z = true) ∨
    (h = lk ∧ xs = [true,false] ∧ z = false)
  token _ _ _ := False
  step _ _ _ := False

theorem sorted : model.Sorted sig where
  nonempty := fun _ _ => ⟨false,.inr rfl⟩
  symbols := by
    intro h ts s prof _ xs _ z rel
    rcases rel with ⟨rfl,_,_⟩|⟨_,_,rfl⟩
    · have e : sig.profile? el = some ([item,item],mapSort) := by
        rw [Signature.profile?,source,Signature.lookup_symbol]; rfl
      cases Option.some.inj (e.symm.trans prof)
      exact .inl rfl
    · exact .inr rfl
  tokens := fun _ _ _ _ h => False.elim h
  steps := fun _ _ _ h => False.elim h

theorem flat {a b : KSort} : ¬ Below sig a b := by
  intro below
  induction below with
  | edge e => obtain ⟨_,mem,_⟩ := e; rw [empty] at mem; contradiction
  | trans _ _ ih _ => exact ih

theorem inj : model.InjectionLaws sig :=
  ⟨fun _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
    fun _ _ _ e => False.elim (flat e),fun _ _ e => False.elim (flat e),
    fun _ _ _ e => False.elim (flat e)⟩

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · exact fun _ _ h => False.elim ((by decide : integers.hook ≠ "MAP.Map") (domain h).2)
  · exact fun _ _ h => False.elim ((by decide : strings.hook ≠ "MAP.Map") (domain h).2)
  · intro _ _ _ _ n
    rcases names n with rfl|rfl <;> decide

theorem basic (c : Choice) : Collections.Laws sig c model where
  index := profile.index
  ints := profile.ints
  bools := profile.interprets _ (by decide)
  library := by
    intro k _ g
    have bad := names g.empty
    exfalso; cases k <;> revert bad <;> decide
  singletonImage := by
    intro t dom
    exact False.elim ((by decide : "SET.Set" ≠ "MAP.Map") (domain dom).2)

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl))
    (profile.withoutBytes ?_) inj (basic c) (profile.float ?_) ?_ ?_ ?_
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),inj,?_,?_⟩
    ⟨profile.index,profile.texts,?_⟩
  · exact fun _ d => (by decide : Bytes.domain.hook ≠ "MAP.Map") (domain d).2
  · exact fun _ d => (by decide : "FLOAT.Float" ≠ "MAP.Map") (domain d).2
  · intro _ _ _ _ n
    have bad := names n
    exfalso; revert bad; decide
  · exact fun _ d => False.elim ((by decide : "LIST.List" ≠ "MAP.Map") (domain d).2)
  · exact fun _ d => False.elim ((by decide : "LIST.List" ≠ "MAP.Map") (domain d).2)
  · exact fun _ g => False.elim ((by decide : "RANGEMAP.RangeMap" ≠ "MAP.Map") (domain g.domain).2)
  · exact fun _ d => False.elim ((by decide : "RANGEMAP.RangeMap" ≠ "MAP.Map") (domain d).2)
  · exact fun _ _ d => False.elim ((by decide : buffers.hook ≠ "MAP.Map") (domain d).2)

theorem lookup : Collapse.Lookup sig model := by
  intro s dom _ h named k v hk hv
  obtain ⟨rfl,_⟩ := domain dom
  obtain ⟨d,⟨mem,len,_,op⟩,key⟩ := named
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl
  · contradiction
  · have same : h = lk := by
      have args : h.sorts = [] := List.length_eq_zero_iff.mp len
      rw [args] at op
      exact congrArg Operation.head op
    have keyEq := hk.resolve_left (by decide)
    have valEq := hv.resolve_left (by decide)
    exact ⟨true,.inl rfl,.inr ⟨same,by rw [keyEq]; rfl,valEq⟩⟩

theorem active : domainName? sig mapSort = some Kind.map.hook ∧
    libraryElement sig .map mapSort = true ∧ Named sig lk [mapSort,item] item "MAP.lookup" := by
  refine ⟨?_,?_,named_sound ?_⟩
  · rw [mapSort,domainName?,source,Signature.lookup_sort]; rfl
  · rw [libraryElement,element?,mapSort,attributes?,source,Signature.lookup_sort]; rfl
  · rw [named,sentences]; rfl

theorem algebra : Algebra.Laws sig model :=
  Algebra.absent fun _ mem => by
    simpa only [Bool.not_eq_true'] using
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixture.symbols _ mem)).2

theorem structural (c : Choice) : Structural.Laws sig c model := by
  have off : Generation.plain sig ≠ true := by rw [Generation.plain,sentences]; decide
  have data : Collapse.LocalCover sig c model := by
    intro _ _ d mem site
    have mark := (fixture.marks mem).2.2.2.1
    simp [Collapse.sole,stableConstructor,mark] at site
  refine ⟨HookImages.absent (fun d m => (by decide : "MAP.Map" ∉ [booleans.hook,strings.hook]) ((domain d).2 ▸ m)),
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),data,lookup,?_,⟨fun h => False.elim (off h),fun h => False.elim (off h),
    fun h => False.elim (off h)⟩,
    ⟨fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),?_⟩,algebra,?_⟩
  · intro _ _ _ _ _ dom
    exact False.elim ((by decide : integers.hook ≠ "MAP.Map") (domain dom).2)
  · intro _ _ _ _ _ _ _ _ loose
    simp [Separation.looseMember,empty] at loose
  · intro _ _ _ _ _ _ _ _ _ _ dom
    exact False.elim ((by decide : "BOOL.Bool" ≠ "MAP.Map") (domain dom).2)

/-- The lookup obligation is live in the deployed standard. The singleton
    map witnesses the graph, and lookup itself is injective on its domain. -/
theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) request := by
  have valid : Registry.Valid Registry.parameters request.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  have attr : AttributeLaws sig c model := by
    apply fixture.attributes
    · rintro d op ⟨mem,_⟩ mark
      simp [Signature.declarations,sentences,ss] at mem
      rcases mem with rfl|rfl <;> contradiction
    · exact fun _ _ ⟨_,_,_,_,e,_⟩ => False.elim (flat e)
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := sorted
      attributes := attr
      sentences := fun _ mem => False.elim (List.not_mem_nil (empty ▸ mem))
      aliases := fun d l r mem => False.elim (fixture.aliases d l r mem)
      units := Units.absent (fun _ mem => (fixture.marks mem).2.2.2.2.2.2.1)
      injections := inj
      builtin := hooks c
      extra := ⟨trivial,structural c⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ sig.rules := matched.1
    rw [Signature.rules,empty] at mem
    contradiction

theorem injective : model.Injective ⟨lk,[mapSort,item],item⟩ := by
  intro xs ys _ _ z hx hy
  rcases hx with ⟨ne,_⟩|⟨_,rfl,_⟩
  · contradiction
  rcases hy with ⟨ne,_⟩|⟨_,rfl,_⟩
  · contradiction
  rfl

end KoreLean.LookupModel
