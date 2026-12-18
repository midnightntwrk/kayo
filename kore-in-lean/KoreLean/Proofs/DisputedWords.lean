import KoreLean.Proofs.LookupModel

namespace KoreLean.DisputedWords
open Builtin Builtin.Collections Rulings

def word := KSort.app "M" [.app "W" []]
def family : SortDecl := ⟨"M",["X"],true,[CellCollection.hook "MINT.MInt"]⟩
def width : SortDecl := ⟨"W",[],false,[]⟩
def ss := [Sentence.sortDecl family,.sortDecl width]
def request : Request := ⟨⟨[],[⟨"D",ss,[]⟩]⟩,"D",
  .bin .disj word (.dv word "1p8") (.dv word "0p16"),
  [(MInt.conflict.key,"marks-width"),(MInt.widthPoint.key,"by-name")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := sig.writtenStart, writtenCensus := sig.writtenCensus, predicateRequires := sig.predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]
theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]
theorem empty : sig.axioms = [] := by rw [Signature.axioms,sentences]; rfl
theorem noSym {d} (h : d ∈ sig.declarations) : False := by
  rw [Signature.declarations,sentences] at h
  contradiction

theorem sorts {n : String} {d : SortDecl} (h : sig.sorts[n]? = some d) :
    (n = "M" ∧ d = family) ∨ (n = "W" ∧ d = width) := by
  rw [source] at h
  obtain ⟨mem,rfl⟩ := Signature.sort_origin h
  simp [ss] at mem
  rcases mem with rfl|rfl
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

theorem absent {s k} (h : domainName? sig s = some k) : False := by
  match s with
  | .app _ [] =>
    rw [domainName?] at h
    obtain ⟨_,found,rest⟩ := CheckedCall.bind_some h
    obtain ⟨nil,hook⟩ := CheckedCall.guard_some rest
    rcases sorts found with ⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
  | .app _ (_::_) | .var _ => contradiction

def model : Model where
  Val := Int × Nat
  carrier _ _ := True
  rel _ _ _ := False
  token _ t v := MInt.parts? t = some v
  step _ _ _ := False

theorem first : MInt.parts? "1p8" = some (1,8) := by
  unfold MInt.parts?
  rw [show ("1p8".toList.splitOnP (fun c => c == 'p' || c == 'P')).map String.ofList = ["1","8"] by decide +kernel]
  simp [show "8".contains '_' = false by rw [String.contains_char_eq]; decide +kernel, show "8".toNat? = some 8 from Nat.toNat?_repr 8, show intToken? "1" = some 1 from intToken?_repr 1,guard]

theorem second : MInt.parts? "0p16" = some (0,16) := by
  unfold MInt.parts?
  rw [show ("0p16".toList.splitOnP (fun c => c == 'p' || c == 'P')).map String.ofList = ["0","16"] by decide +kernel]
  simp [show "16".contains '_' = false by rw [String.contains_char_eq]; decide +kernel, show "16".toNat? = some 16 from Nat.toNat?_repr 16, show intToken? "0" = some 0 from intToken?_repr 0,guard]

theorem words : MInt.wordFamily sig "M" = true := by
  have h : sig.sorts["M"]? = some family := by rw [source,Signature.lookup_sort]; rfl
  rw [MInt.wordFamily,h]
  rfl

theorem plain (roots : List Pat) : MInt.instances sig roots = some [] := by
  rw [MInt.instances,MInt.rows,sentences]
  rfl

theorem expansion_root_iff (text : Signature) (p : Pat) :
    p ∈ MInt.active text ↔ ∃ f, Sentence.ax f ∈ text.sentences ∧
      simplificationAttr f.attrs = false ∧ f.body = p := by
  simp [MInt.active,Signature.axioms,List.mem_filterMap]
  constructor
  · rintro ⟨f,⟨s,mem,shape⟩,ok⟩
    split at shape
    · cases Option.some.inj shape
      exact ⟨_,mem,ok⟩
    · contradiction
  · rintro ⟨f,mem,active,rfl⟩
    exact ⟨f,⟨.ax f,mem,rfl⟩,active,rfl⟩

theorem noRoots : MInt.active sig = [] := by rw [MInt.active,empty]; rfl

theorem marks : MInt.census sig word = [8,16] := by
  have start : sig.writtenStart = some request.start := rfl
  have text : MInt.written sig = [] := by rw [MInt.written,Signature.writtenBodies,sentences]; rfl
  have fresh : sig.writtenCensus = [] := rfl
  simp [MInt.census,fresh,MInt.textCensus,MInt.startCensus,MInt.read,word,noRoots,plain,text,start,request,
    MInt.suffixes,Pat.fold,words,first,second]

theorem active : MInt.disputed sig word "1p8" = true ∧ MInt.disputed sig word "0p16" = true ∧
    model.token word "1p8" (1,8) ∧ model.token word "0p16" (0,16) := by
  have h : sig.sorts["M"]? = some family := by rw [source,Signature.lookup_sort]; rfl
  have g : sig.sorts["W"]? = some width := by rw [source,Signature.lookup_sort]; rfl
  change _ ∧ _ ∧ MInt.parts? "1p8" = some (1,8) ∧ MInt.parts? "0p16" = some (0,16)
  have m := marks
  unfold word at m
  simp only [MInt.disputed,word,h,g,Option.any_some,first,second,m]
  decide +kernel

theorem noWidth {s c w} (h : MInt.Width sig c s w) : False := by
  obtain ⟨_,_,m,n,d,ts,rfl,hd,_,hook,_,x,hx,arity,shape,mark⟩ := h
  rcases sorts hd with ⟨rfl,rfl⟩|⟨_,rfl⟩
  · have off : MInt.compound sig = false := by
      have text : MInt.written sig = [] := by rw [MInt.written,Signature.writtenBodies,sentences]; rfl
      simp only [MInt.compound,MInt.sources,plain,text]
      rfl
    have nil := shape.resolve_right (by simp [off])
    subst ts
    rcases sorts hx with ⟨_,rfl⟩|⟨rfl,rfl⟩
    · contradiction
    have both := marks
    unfold word at both
    simp [MInt.Marked,MInt.Mark,show MInt.name? "W" = none by decide +kernel,MInt.nat?,width,MInt.Literals,both] at mark
    grind
  · contradiction

theorem clear : unopposed sig = true := by rw [unopposed,sentences]; rfl
theorem inj : model.InjectionLaws sig := injections_of_clear clear model
theorem noName {h ts s k} (n : Named sig h ts s k) : False := by
  obtain ⟨_,decl,_⟩ := n
  exact noSym decl.1

theorem profile : LibraryProfile sig model where
  domain := fun d => False.elim (absent d)
  keys := fun d => False.elim (noName d)
  bound := fun _ _ _ _ _ h g => Option.some.inj (h.symm.trans g)
  noWidth := noWidth
  noToken := by
    intro s
    match s with
    | .app n [] =>
      cases h : sig.sorts[n]? with
      | none => simp [Text.hookless,h]
      | some d => rcases sorts h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rw [Text.hookless,h] <;> rfl
    | .app _ (_::_) | .var _ => rfl
  index := by
    intro _ _ h
    rw [source] at h
    obtain ⟨mem,_⟩ := Signature.symbol_origin h
    simp [ss] at mem
  ints := fun _ _ d => False.elim (absent d)
  texts := fun _ _ d => False.elim (absent d)

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  have quiet : LibraryProfile.Graphs sig c model :=
    ⟨Substitution.Laws.absent (fun _ h => absent h),World.Laws.absent (fun d => False.elim (noName d)),
      fun _ _ _ d => False.elim (noName d)⟩
  have basic : Collections.Laws sig c model :=
    ⟨profile.index,profile.ints,profile.interprets _ (by decide),
      fun _ _ g => False.elim (absent g.domain),fun _ h => False.elim (absent h)⟩
  exact profile.runtime quiet (profile.withoutBytes (fun _ h => absent h)) inj basic
    (profile.float (fun _ h => absent h)) (fun _ _ _ _ n => False.elim (noName n))
    (fun _ h => False.elim (absent h)) (fun _ h => False.elim (absent h))
    ⟨profile.index,profile.ints,basic.bools,inj,fun _ g => False.elim (absent g.domain),
      fun _ h => False.elim (absent h)⟩
    ⟨profile.index,profile.texts,fun _ _ h => False.elim (absent h)⟩

theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) request := by
  have valid : Registry.Valid Registry.parameters request.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  have ctor {f} (h : ConstructorAt sig c f) : False := by
    obtain ⟨_,d,_⟩ := h
    exact noSym d.1
  have algebra : Algebra.Laws sig model := Algebra.absent (fun _ h => False.elim (noSym h))
  have attr : AttributeLaws sig c model := by
    refine ⟨fun _ _ h => False.elim (ctor h),algebra,?_,?_,?_,?_,?_,?_,?_,
      fun _ _ h => False.elim (ctor h),fun _ h => False.elim (ctor h),?_,
      fun _ h => False.elim (ctor h),fun _ h => False.elim (ctor h)⟩
    all_goals first | exact fun _ _ d => False.elim (noSym d.1) |
      exact fun _ _ d => False.elim (d.elim ctor (fun ⟨_,_,_,_,h,_⟩ => unopposed_no_below clear h))
  have off : Generation.plain sig ≠ true := by rw [Generation.plain,sentences]; decide
  have laws : Structural.Laws sig c model := by
    refine ⟨HookImages.absent (fun d _ => absent d),
    fun _ _ sub => False.elim (unopposed_no_below clear sub),
      fun _ _ sub => False.elim (unopposed_no_below clear sub),
      fun _ _ sub => False.elim (unopposed_no_below clear sub),fun _ _ _ m => False.elim (noSym m),fun _ d => False.elim (absent d),
      fun _ _ _ _ _ d => False.elim (absent d),
      ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
      ⟨fun _ _ _ h => False.elim (unopposed_no_below clear h),
       fun _ _ h => False.elim (unopposed_no_below clear h),?_⟩,
      algebra,fun _ _ _ _ _ _ _ _ _ _ d => False.elim (absent d)⟩
    intro _ _ _ _ _ _ _ _ loose
    simp [Separation.looseMember,empty] at loose
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨(0,0),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
      attributes := attr
      sentences := fun _ mem => False.elim (List.not_mem_nil (empty ▸ mem))
      aliases := fun _ _ _ m => by simp [sentences,ss] at m
      units := Units.absent (fun _ m => False.elim (noSym m))
      injections := inj
      builtin := hooks c
      extra := ⟨trivial,laws⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ sig.rules := matched.1
    rw [Signature.rules,empty] at mem
    contradiction

end KoreLean.DisputedWords
