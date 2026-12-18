import KoreLean.Proofs.LibraryModel

namespace KoreLean.SingletonSetModel
open Builtin Builtin.Collections LibraryModel

def num : KSort := .app "N" []
def seq : KSort := .app "L" []
def bag : KSort := .app "T" []
def el : Head := ⟨"el",[]⟩
def conv : Head := ⟨"conv",[]⟩
def put : Head := ⟨"put",[]⟩

def ss : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],true,[CellCollection.hook integers.hook]⟩,
   .sortDecl ⟨"N",[],true,[CellCollection.hook integers.hook]⟩,
   .sortDecl ⟨"L",[],true,[CellCollection.hook "LIST.List"]⟩,
   .sortDecl ⟨"T",[],true,[CellCollection.hook "SET.Set"]⟩,
   .symbol (symbol el.name [item] seq "LIST.element"),
   .symbol (symbol conv.name [seq] bag "SET.list2set"),
   .symbol (symbol put.name [num] bag "SET.element")]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app conv [.app el [.dv item "1"]],[(declaredSort.key,"hook-carries")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := (sig).writtenStart, writtenCensus := (sig).writtenCensus, predicateRequires := (sig).predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]

theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]

theorem fixture : Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss]
  symbols := by rw [Signature.declarations,sentences]; rfl
  sorts := by
    intro d mem
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨by decide,.inr ⟨integers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨integers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"LIST.List",by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"SET.Set",by decide,rfl⟩⟩

def domains := [integers.hook,"LIST.List","SET.Set"]
def keys := ["LIST.element","SET.list2set","SET.element"]

theorem domain {s k} (hit : domainName? sig s = some k) : k ∈ domains := by
  obtain ⟨d,mem,_,hk⟩ := fixture.domain hit
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rw [← Option.some.inj hk] <;> decide

theorem names {h ts s k} (n : Named sig h ts s k) : k ∈ keys := by
  obtain ⟨d,⟨mem,_⟩,hk⟩ := n
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl|rfl <;> rw [← Option.some.inj hk] <;> decide

/-- The fragment only constructs singleton collections. Represent each
    by its unique integer member at each of the four declared sorts. -/
def model : Model where
  Val := Int
  carrier _ _ := True
  rel _ xs z := xs = [z]
  token _ text z := intToken? text = some z
  step _ _ _ := False

def numbers (s : KSort) : Representation integers model s where
  encode x := x
  injective _ _ eq := eq
  carrier z := ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩
  tokens := by
    intro t _ z
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · exact fun _ _ _ => ⟨numbers _⟩
  · exact fun _ _ h => False.elim ((by decide : strings.hook ∉ domains) (domain h))
  · intro _ _ _ k n
    have mem := names n
    simp [keys] at mem
    rcases mem with rfl|rfl|rfl <;> decide

theorem flat {a b : KSort} : ¬ Below sig a b := by
  intro below
  induction below with
  | edge e =>
    obtain ⟨_,mem,_⟩ := e
    rw [Signature.axioms,sentences] at mem
    contradiction
  | trans _ _ ih _ => exact ih

theorem injections : model.InjectionLaws sig := by
  have no {a b : KSort} : ¬ Below sig a b := flat
  exact ⟨fun _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e)⟩

theorem basic (c : Choice) : Collections.Laws sig c model where
  index := profile.index
  ints := profile.ints
  bools := profile.interprets _ (by decide)
  library := fun k _ g => False.elim ((show k.tag ++ ".unit" ∉ keys by cases k <;> decide)
    (names g.empty))
  singletonImage := by
    intro t _ l _ s _ _ _ e h g _ _ _ ri rs n
    rw [Representation.unique Bytes.intCodec ri (numbers _),
      Representation.unique Bytes.intCodec rs (numbers _)]
    exact ⟨n,n,fun _ => List.singleton_inj,fun _ => List.singleton_inj,fun _ => List.singleton_inj⟩

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl))
    (profile.withoutBytes ?_) injections (basic c) (profile.float ?_) ?_ ?_ ?_
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),injections,?_,?_⟩
    ⟨profile.index,profile.texts,?_⟩
  · exact fun _ d => (by decide : Bytes.domain.hook ∉ domains) (domain d)
  · exact fun _ d => (by decide : "FLOAT.Float" ∉ domains) (domain d)
  · exact fun _ _ _ _ n => False.elim ((by decide : "SET.size" ∉ keys) (names n))
  · intro s _ h attr
    obtain ⟨d,mem,rfl,_⟩ := fixture.domain (s := s) (k := "LIST.List") (by assumption)
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      rw [element?,attributes?,source,Signature.lookup_sort] at attr <;> contradiction
  · intro s dom elem
    obtain ⟨d,mem,rfl,_⟩ := fixture.domain dom
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl|rfl|rfl <;>
      rw [libraryElement,element?,attributes?,source,Signature.lookup_sort] at elem <;> contradiction
  · exact fun _ g => False.elim ((by decide : "RANGEMAP.RangeMap" ∉ domains) (domain g.domain))
  · exact fun _ d => False.elim ((by decide : "RANGEMAP.RangeMap" ∉ domains) (domain d))
  · exact fun _ _ d => False.elim ((by decide : buffers.hook ∉ domains) (domain d))

theorem declared : Named sig el [item] seq "LIST.element" ∧ Named sig conv [seq] bag "SET.list2set" ∧
    Named sig put [num] bag "SET.element" := by
  refine ⟨named_sound ?_,named_sound ?_,named_sound ?_⟩
  all_goals rw [named,sentences]; rfl

theorem realizes : P3 standard request := by
  refine fixture.realizes (M := model) (Registry.accepts_iff.mp (by decide +kernel))
    ⟨fun _ _ => ⟨(0 : Int),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩ ?_ injections
    (fun _ _ ⟨_,_,_,_,e,_⟩ => False.elim (flat e)) ?_
    (fun c _ => hooks c) ?_ (fun _ _ _ h => h)
  · rintro d f ⟨mem,_⟩ mark
    rw [Signature.declarations,sentences] at mem
    change d ∈ [_,_,_] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> contradiction
  · intro f mem
    rw [Signature.axioms,sentences] at mem
    contradiction
  · rw [Signature.rules,Signature.axioms,sentences]; rfl

end KoreLean.SingletonSetModel
