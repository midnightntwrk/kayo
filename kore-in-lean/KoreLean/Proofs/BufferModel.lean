import KoreLean.Proofs.LibraryModel

namespace KoreLean.BufferModel
open Builtin Builtin.Collections LibraryModel

def buf : KSort := .app "Buffer" []
def str : KSort := .app "String" []
def empty : Head := ⟨"empty",[]⟩
def append : Head := ⟨"append",[]⟩
def content : Head := ⟨"content",[]⟩
def ss : List Sentence :=
  [.sortDecl ⟨"Buffer",[],true,[CellCollection.hook buffers.hook]⟩,
   .sortDecl ⟨"String",[],true,[CellCollection.hook strings.hook]⟩,
   .symbol (symbol empty.name [] buf "BUFFER.empty"),
   .symbol (symbol append.name [buf,str] buf "BUFFER.concat"),
   .symbol (symbol content.name [buf] str "BUFFER.toString")]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",.app content [.app append [.app empty [],.dv str "a"]],[],[], .auto⟩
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
    rcases mem with rfl|rfl
    · exact ⟨by decide,.inr ⟨buffers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨strings.hook,by decide,rfl⟩⟩

theorem domains {s k} (hit : domainName? sig s = some k) :
    (s = buf ∧ k = buffers.hook) ∨ (s = str ∧ k = strings.hook) := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl
  · exact .inl ⟨rfl,(Option.some.inj hk).symm⟩
  · exact .inr ⟨rfl,(Option.some.inj hk).symm⟩

theorem names {h ts s k} (named : Named sig h ts s k) :
    (h = empty ∧ s = buf ∧ k = "BUFFER.empty") ∨
    (h = append ∧ s = buf ∧ k = "BUFFER.concat") ∨
    (h = content ∧ s = str ∧ k = "BUFFER.toString") := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := named
  rw [Signature.declarations,sentences] at mem
  change d ∈ [_,_,_] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h ts s = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
  · exact .inl ⟨congrArg Operation.head eq,congrArg Operation.result eq,(Option.some.inj hk).symm⟩
  · exact .inr (.inl ⟨congrArg Operation.head eq,congrArg Operation.result eq,(Option.some.inj hk).symm⟩)
  · exact .inr (.inr ⟨congrArg Operation.head eq,congrArg Operation.result eq,(Option.some.inj hk).symm⟩)

def model : Model where
  Val := String
  carrier _ _ := True
  rel h xs z := match xs with
    | [] => h = empty ∧ "" = z
    | [b,t] => h = append ∧ b ++ t = z
    | [b] => h = content ∧ b = z
    | _ => False
  token s t z := s = str ∧ t = z
  step _ _ _ := False

def text : Representation strings model str where
  encode x := x
  injective _ _ eq := eq
  carrier z := ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩
  tokens t _ _ := ⟨fun h => ⟨t,rfl,h.2⟩,fun ⟨_,eq,e⟩ => ⟨rfl,Eq.trans eq e⟩⟩

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · intro _ _ hit
    rcases domains hit with ⟨_,h⟩|⟨_,h⟩ <;> contradiction
  · intro _ _ hit
    rcases domains hit with ⟨_,h⟩|⟨rfl,_⟩
    · contradiction
    · exact ⟨text⟩
  · intro h ts s k named
    rcases names named with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> decide

def operations : Buffer.Operations sig model buf where
  encode x := x
  injective _ _ eq := eq
  carrier z := ⟨fun _ => ⟨z,rfl⟩,fun _ => trivial⟩
  tokens := by rintro _ ⟨_,h⟩; contradiction
  empty := by
    intro h named z
    rcases names named with ⟨rfl,_,_⟩|⟨_,_,bad⟩|⟨_,_,bad⟩ <;> try contradiction
    exact and_iff_right rfl
  concat := by
    intro h t named dom w b x z
    rcases names named with ⟨_,_,bad⟩|⟨rfl,_,_⟩|⟨_,_,bad⟩ <;> try contradiction
    rcases domains dom with ⟨_,bad⟩|⟨rfl,_⟩ <;> try contradiction
    rw [Representation.unique Reader.stringCodec w text]
    exact and_iff_right rfl
  content := by
    intro h t named dom w b z
    rcases names named with ⟨_,_,bad⟩|⟨_,_,bad⟩|⟨rfl,rfl,_⟩ <;> try contradiction
    rw [Representation.unique Reader.stringCodec w text]
    exact and_iff_right rfl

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

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  apply profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl)) (profile.withoutBytes (by
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction))
    injections
  case floats =>
    apply profile.float
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  case card =>
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  case obs =>
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  case lists =>
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · refine ⟨profile.index,profile.ints,profile.interprets _ (by decide),?_,fun _ dom => False.elim (by
      rcases domains dom with ⟨_,h⟩|⟨_,h⟩ <;> contradiction)⟩
    intro k r known
    rcases domains known.domain with ⟨_,h⟩|⟨_,h⟩ <;> cases k <;> contradiction
  · refine ⟨profile.index,profile.ints,profile.interprets _ (by decide),injections,?_,?_⟩
    · intro r known
      rcases domains known.domain with ⟨_,h⟩|⟨_,h⟩ <;> contradiction
    · intro _ hit
      rcases domains hit with ⟨_,h⟩|⟨_,h⟩ <;> contradiction
  · refine ⟨profile.index,profile.texts,?_⟩
    intro s _ dom
    rcases domains dom with ⟨rfl,_⟩|⟨_,h⟩
    · exact ⟨operations⟩
    · contradiction

theorem declared : domainName? sig buf = some buffers.hook ∧ domainName? sig str = some strings.hook ∧
    Named sig empty [] buf "BUFFER.empty" ∧ Named sig append [buf,str] buf "BUFFER.concat" ∧
    Named sig content [buf] str "BUFFER.toString" := by
  refine ⟨?_,?_,named_sound ?_,named_sound ?_,named_sound ?_⟩
  · rw [source,buf,domainName?,Signature.lookup_sort]; rfl
  · rw [source,str,domainName?,Signature.lookup_sort]; rfl
  all_goals rw [named,sentences]; rfl

theorem realizes : P3 standard request := by
  refine fixture.realizes (M := model) ⟨.nil,by simp [request]⟩
    ⟨fun _ _ => ⟨"",trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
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

end KoreLean.BufferModel
