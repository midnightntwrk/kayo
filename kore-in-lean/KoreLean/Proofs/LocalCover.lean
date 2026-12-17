import KoreLean.Proofs.Models.Base
import KoreLean.Proofs.Structural.FreeFacts

namespace KoreLean.LocalCoverModel
open Models Rulings Builtin

def dataSort := sort "T"
def ctor : SymbolDecl := ⟨"a",[],[],dataSort,false,[mark "constructor"]⟩
def ss : List Sentence :=
  [.sortDecl ⟨"T",[],false,[]⟩,.sortDecl ⟨"U",[],true,[]⟩,
   .symbol ctor,.symbol ⟨"f",[],[sort "U"],dataSort,false,[mark "function"]⟩,
   .symbol ⟨"u",[],[],sort "U",true,[]⟩]
def req := request ss (.app (head "f") [mark "u"])
  [(Point.constructorMeaning.key,"constructors-unless-equated")]
abbrev sig := req.signature

theorem sentences : sig.sentences = ss := by
  simp [sig,req,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,Signature.sentences_ofSentences,ss]
theorem empty : sig.axioms = [] := by rw [Signature.axioms,sentences]; rfl
theorem src : Source sig := Source.of_request (by rw [sentences]; rfl)

def model : Model where
  Val := Unit
  carrier _ _ := True
  rel _ _ _ := True
  token _ _ _ := False
  step _ _ _ := False

theorem flat {a b} : ¬ Below sig a b := by
  intro h
  induction h with
  | trans _ _ ih _ => exact ih
  | edge e => obtain ⟨_,mem,_⟩ := e; rw [empty] at mem; contradiction

theorem absent : NoDomains sig := by
  have clean {n : String} {d : SortDecl} (hit : sig.sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    have mem := (src.declaredSort hit).1
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩
  refine ⟨⟨⟨fun _ _ h => (clean h).1⟩,?_⟩,fun _ _ h => (clean h).2⟩
  intro d mem
  simp [sentences,ss] at mem
  rcases mem with rfl|rfl|rfl <;> rfl

theorem shape {f} (h : isConstructor sig f) : f = ctor.operation [] := by
  obtain ⟨d,⟨mem,len,_,eq⟩,mark⟩ := h
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl|rfl
  · exact eq.trans (by rw [List.length_eq_zero_iff.mp len])
  all_goals contradiction

theorem active : ctor ∈ sig.declarations ∧ Collapse.sole sig dataSort ctor = true ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ req.readings := by
  rw [Collapse.sole,Signature.rules,empty,Signature.declarations,sentences]
  decide

theorem realizes (priority : Choice → Formula → Option Nat) :
    P3 (Structural.deployed priority) req := by
  have valid : Registry.Valid Registry.parameters req.readings :=
    Registry.accepts_iff.mp (by decide +kernel)
  obtain ⟨c,ext,adm⟩ := valid.has_assignment
  have attrs : AttributeLaws sig c model := by
    apply src.attributes (M := model) (by rw [ext _ _ active.2.2]; decide)
      (fun _ _ => by rw [unopposed,sentences]; rfl) (fun _ _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _)
    · intro f h
      rw [shape h]
      refine ⟨⟨fun _ _ => ⟨(),trivial⟩,fun _ _ _ _ _ _ => Subsingleton.elim (α := Unit) _ _⟩,?_⟩
      intro xs ys hx hy _ _ _
      cases xs <;> cases ys <;> first | rfl | contradiction
    · intro f g hf hg
      rw [shape hf,shape hg]
    · rintro _ _ _ ⟨_,_,_,below,_⟩
      exact False.elim (flat below)
  have inj := src.flat empty model
  have off : Generation.plain sig ≠ true := by rw [Generation.plain,sentences]; decide
  have laws : Structural.Laws sig c model := by
    refine ⟨HookImages.absent (fun d _ => absent.impossible d),
    fun _ _ sub => False.elim (flat sub),
      fun _ _ sub => False.elim (flat sub),
      fun _ _ sub => False.elim (flat sub),fun _ _ _ _ _ _ _ => trivial,fun _ d => False.elim (absent.impossible d),
      fun _ _ _ _ _ d => False.elim (absent.impossible d),
      ⟨fun h => False.elim (off h),fun h => False.elim (off h),fun h => False.elim (off h)⟩,
      ⟨fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),?_⟩,
      attrs.algebraic,fun _ _ _ _ _ _ _ _ _ _ d => False.elim (absent.impossible d)⟩
    intro _ _ _ _ _ _ _ _ loose
    simp [Separation.looseMember,empty] at loose
  refine ⟨model,c,fun _ => 50,ext,adm,?_,?_,fun _ _ _ h => False.elim h⟩
  · exact {
      sorted := ⟨fun _ _ => ⟨(),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
        fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
      attributes := attrs
      sentences := fun _ mem => False.elim (List.not_mem_nil (empty ▸ mem))
      aliases := fun d l r m => False.elim (src.aliases d l r m)
      units := Units.absent (fun _ mem => (src.symbol mem).2.1)
      injections := inj
      builtin := Backend.runtime_preserves _ _ _ absent (fun _ _ hit _ => src.lookup hit) inj
      extra := ⟨trivial,laws⟩ }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ sig.rules := matched.1
    rw [Signature.rules,empty] at mem
    contradiction

end KoreLean.LocalCoverModel
