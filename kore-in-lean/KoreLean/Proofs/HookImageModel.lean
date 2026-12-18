import KoreLean.Proofs.LibraryModel
import KoreLean.Proofs.Structural.FreeFacts

namespace KoreLean.HookImageModel
open Builtin Builtin.Collections LibraryModel Rulings

def t : KSort := .app "T" []
def pk : Head := ⟨"showTerm",[]⟩
def bad : Head := ⟨"foreignUnit",[]⟩

def ss : List Sentence :=
  [.sortDecl ⟨"SortK",[],false,[]⟩,
   .sortDecl ⟨"T",[],true,[CellCollection.hook "STRING.String"]⟩,
   .symbol (symbol pk.name [World.k] t "KREFLECTION.printKORE"),
   .symbol (symbol bad.name [] t "SET.unit")]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app pk [.top World.k],
    [(declaredSort.key,"hook-carries"),(HookImages.unparse.key,"any-member")],[], .auto⟩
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
    · exact ⟨by decide,.inr ⟨"STRING.String",by decide,rfl⟩⟩

theorem domain {s k} (hit : domainName? sig s = some k) : s = t ∧ k = "STRING.String" := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl
  · contradiction
  · exact ⟨rfl,(Option.some.inj hk).symm⟩

theorem names {h ts s k} (n : Named sig h ts s k) :
    k = "KREFLECTION.printKORE" ∨ k = "SET.unit" := by
  obtain ⟨d,⟨mem,_⟩,hk⟩ := n
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl
  · exact .inl (Option.some.inj hk).symm
  · exact .inr (Option.some.inj hk).symm

/-- Every K element prints as the empty string. The set unit has
    no graph at the foreign string domain. -/
def model : Model where
  Val := String
  carrier _ _ := True
  rel h _ z := h = pk ∧ z = ""
  token s text z := s = t ∧ text = z
  step _ _ _ := False

theorem sorted : model.Sorted sig where
  nonempty := fun _ _ => ⟨"",trivial⟩
  symbols := fun _ _ _ _ _ _ _ _ _ => trivial
  tokens := fun _ _ _ _ _ => trivial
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
  · exact fun _ _ h => False.elim ((by decide : integers.hook ≠ "STRING.String") (domain h).2)
  · intro s _ h
    obtain rfl := (domain h).1
    refine ⟨⟨id,fun _ _ e => e,fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩,?_⟩⟩
    intro txt _ z
    change (t = t ∧ txt = z) ↔ ∃ a : String, txt = a ∧ a = z
    simp
  · intro _ _ _ _ n
    rcases names n with rfl|rfl <;> decide

theorem basic (c : Choice) : Collections.Laws sig c model where
  index := profile.index
  ints := profile.ints
  bools := profile.interprets _ (by decide)
  library := by
    intro k _ g
    have bad := (domain g.domain).2
    exfalso; cases k <;> revert bad <;> decide
  singletonImage := by
    intro t dom
    exact False.elim ((by decide : "SET.Set" ≠ "STRING.String") (domain dom).2)

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl))
    (profile.withoutBytes ?_) inj (basic c) (profile.float ?_) ?_ ?_ ?_
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),inj,?_,?_⟩
    ⟨profile.index,profile.texts,?_⟩
  · exact fun _ d => (by decide : Bytes.domain.hook ≠ "STRING.String") (domain d).2
  · exact fun _ d => (by decide : "FLOAT.Float" ≠ "STRING.String") (domain d).2
  · intro _ _ _ _ n
    have bad := names n
    exfalso; revert bad; decide
  · exact fun _ d => False.elim ((by decide : "LIST.List" ≠ "STRING.String") (domain d).2)
  · exact fun _ d => False.elim ((by decide : "LIST.List" ≠ "STRING.String") (domain d).2)
  · exact fun _ g => False.elim ((by decide : "RANGEMAP.RangeMap" ≠ "STRING.String") (domain g.domain).2)
  · exact fun _ d => False.elim ((by decide : "RANGEMAP.RangeMap" ≠ "STRING.String") (domain d).2)
  · exact fun _ _ d => False.elim ((by decide : buffers.hook ≠ "STRING.String") (domain d).2)

theorem images (c : Choice) : HookImages.Laws sig c model where
  print := by
    rintro _ _ _ h ⟨d,⟨mem,len,_,op⟩,key⟩ _ _
    simp [Signature.declarations,sentences,ss] at mem
    rcases mem with rfl|rfl
    · rw [List.length_eq_zero_iff.mp len] at op
      exact ⟨"",congrArg Operation.head op,rfl⟩
    · contradiction
  unit := by
    rintro _ _ _ _ _ h ⟨d,⟨mem,len,_,op⟩,key⟩ _ ⟨eq,_⟩
    simp [Signature.declarations,sentences,ss] at mem
    rcases mem with rfl|rfl
    · contradiction
    · rw [List.length_eq_zero_iff.mp len] at op
      exact (by decide : pk ≠ bad) (eq.symm.trans (congrArg Operation.head op))

theorem active : domainName? sig t = some strings.hook ∧
    Named sig pk [World.k] t "KREFLECTION.printKORE" ∧ Named sig bad [] t "SET.unit" ∧
    (HookImages.unparse.key,"any-member") ∈ request.readings ∧
    (declaredSort.key,"hook-carries") ∈ request.readings ∧
    model.rel pk [("k":String)] ("" : String) ∧ ∀ z, ¬ model.rel bad [] z := by
  refine ⟨?_,named_sound ?_,named_sound ?_,by decide,by decide,⟨rfl,rfl⟩,fun _ h => ?_⟩
  · rw [t,domainName?,source,Signature.lookup_sort]; rfl
  · rw [named,sentences]; rfl
  · rw [named,sentences]; rfl
  · exact (by decide : bad ≠ pk) h.1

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
  refine ⟨images c,
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),
    fun _ _ sub => False.elim (flat sub),data,fun _ d => False.elim ((by decide : Kind.map.hook ≠ "STRING.String") (domain d).2),?_,⟨fun h => False.elim (off h),fun h => False.elim (off h),
    fun h => False.elim (off h)⟩,
    ⟨fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),?_⟩,algebra,?_⟩
  · intro _ _ _ _ _ dom
    exact False.elim ((by decide : integers.hook ≠ "STRING.String") (domain dom).2)
  · intro _ _ _ _ _ _ _ _ loose
    simp [Separation.looseMember,empty] at loose
  · intro _ _ _ _ _ _ _ _ _ _ dom
    exact False.elim ((by decide : "BOOL.Bool" ≠ "STRING.String") (domain dom).2)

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

end KoreLean.HookImageModel
