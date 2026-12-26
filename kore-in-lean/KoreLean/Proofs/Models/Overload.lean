import KoreLean.Proofs.Models.Base
import KoreLean.Proofs.Generated.PlainRuntime

namespace KoreLean.Models.Overload
open Builtin LibraryModel Rulings

def s := sort "S"
def t := sort "T"
def a : SymbolDecl := ⟨"a",[],[],s,false,[mark "constructor"]⟩
def d : SymbolDecl := ⟨"d",[],[t],s,false,[mark "anywhere"]⟩
def e : SymbolDecl := ⟨"e",[],[],s,false,[mark "anywhere"]⟩
def family : Formula := ⟨[],.top s,[.app (head "symbol-overload") [mark "d",mark "e"]]⟩
def ss : List Sentence := [.sortDecl ⟨"S",[],false,[]⟩,.sortDecl ⟨"T",[],false,[]⟩,
  .symbol a,.symbol d,.symbol e,.ax family]
def x := request ss (mark "e") [(Point.constructorMeaning.key,"constructors-unless-equated"),
  (Point.overload.key,"overload-equal"),(Point.uncovered.key,"overload-equal")]
abbrev sig := x.signature

theorem sentences : sig.sentences = ss := by
  simp [sig,x,request,Request.signature,Signature.ofModule,Signature.sentences_ofSentences,
    Definition.scope,KModule.imports,ss]
theorem src : Source sig := Source.of_request (by rw [sentences]; rfl)
theorem axioms : sig.axioms = [family] := by rw [Signature.axioms,sentences]; rfl

def value (h : Head) (xs : List Nat) : Nat :=
  if h.name == "a" then 0 else if h.name == "e" then 1 else xs.headD 0 + 2

def model : Model where
  Val := Nat
  carrier _ _ := True
  rel h xs z := value h xs = z
  token _ _ _ := False
  step _ _ _ := False

theorem flat {x y} : ¬ Below sig x y := by
  intro below
  induction below with
  | edge h =>
    obtain ⟨f,mem,_,_,attr,_⟩ := h
    simp [axioms] at mem
    subst f
    simp [family,head,Formula.conventions,simplificationAttr] at attr
  | trans _ _ ih _ => exact ih

theorem inj : model.InjectionLaws sig :=
  ⟨fun _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),
    fun _ _ _ h => False.elim (flat h),fun _ _ h => False.elim (flat h),
    fun _ _ _ h => False.elim (flat h)⟩

theorem forms {u f} (dec : Declared sig u f) :
    (u = a ∧ f = a.operation []) ∨ (u = d ∧ f = d.operation []) ∨ (u = e ∧ f = e.operation []) := by
  obtain ⟨mem,len,_,eq⟩ := dec
  simp [Signature.declarations,sentences,ss] at mem
  rcases mem with rfl|rfl|rfl
  all_goals
    rw [List.length_eq_zero_iff.mp len] at eq
    simp [eq]

theorem constructor {f} (h : isConstructor sig f) : f = a.operation [] := by
  obtain ⟨u,dec,ctor⟩ := h
  rcases forms dec with ⟨_,rfl⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> first | rfl | contradiction

theorem separation (c : Choice) : Separation.Laws sig c model where
  apart := fun _ _ _ h => False.elim (flat h)
  covered := fun _ _ h => False.elim (flat h)
  loose := by
    intro u f v g dec out anywhere _ _ _ _ ctor _ _ z left right
    rw [constructor ⟨v,out,ctor⟩] at right
    obtain ⟨xs,_,l⟩ := left
    obtain ⟨ys,_,r⟩ := right
    change (0 : Nat) = z at r
    rw [← r] at l
    rcases forms dec with ⟨rfl,_⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · contradiction
    · change ((show List Nat from xs).headD 0) + 2 = 0 at l
      omega
    · contradiction

theorem active :
    Declared sig e (e.operation []) ∧ Declared sig a (a.operation []) ∧
    bare e.attrs "anywhere" = true ∧ Separation.looseMember sig e.name "overload-equal" = true ∧
    Separation.eligible228 sig a = true ∧ bare a.attrs "constructor" = true ∧
    Separation.unequated sig a.name = true ∧ (e.operation []).result = (a.operation []).result ∧
    model.Produces (e.operation []) (1:Nat) ∧ model.Produces (a.operation []) (0:Nat) := by
  refine ⟨⟨?_,rfl,rfl,rfl⟩,⟨?_,rfl,rfl,rfl⟩,rfl,?_,?_,rfl,?_,rfl,
    ⟨[],trivial,rfl⟩,⟨[],trivial,rfl⟩⟩
  · simp [Signature.declarations,sentences,ss]
  · simp [Signature.declarations,sentences,ss]
  · rw [Separation.looseMember,OverloadPolicy.family?,Separation.unequated,axioms,src.source,sentences]
    simp only [Signature.lookup_symbol]
    rfl
  · rw [Separation.eligible228,Separation.ordinary,axioms]; rfl
  · rw [Separation.unequated,axioms]; rfl

theorem absent : NoDomains sig := by
  have no {n : String} {d : SortDecl} (found : sig.sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    have mem := (src.declaredSort found).1
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩
  have absent : ∀ d, Sentence.symbol d ∈ sig.sentences → World.freeDecl d = false := by
    intro d mem
    apply Eq.mp (Bool.not_eq_true' _)
    exact List.all_eq_true.mp (show sig.sentences.all (fun
      | .symbol a => !World.freeDecl a
      | _ => true) = true by rw [sentences]; rfl) _ mem
  exact ⟨⟨⟨fun _ _ h => (no h).1⟩,absent⟩,fun _ _ h => (no h).2⟩

set_option maxRecDepth 4096 in
theorem realizes : P3 {standard with conventions := Separation.Laws} x := by
  have ok : Registry.accepts Registry.parameters x.readings = true := by decide +kernel
  obtain ⟨c,ext,admissible⟩ := (Registry.accepts_iff.mp ok).has_assignment
  refine src.realizes ext admissible ?_ ?_ inj
    (Backend.runtime_preserves sig c model absent (src.profile model).index inj)
    ?_ (fun _ _ _ h => h) Separation.Laws (separation c)
  · exact ⟨fun _ _ => ⟨(0:Nat),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial,fun _ _ _ h => False.elim h⟩
  · refine src.attributes (by rw [ext _ "constructors-unless-equated" (by decide)]; decide)
      (fun _ _ => by rw [unopposed,sentences]; rfl) (fun _ _ _ _ l r => l.symm.trans r)
      ?_ (fun _ _ l r => by rw [constructor l,constructor r]) (fun _ _ _ h => ?_)
    · intro f h
      rw [constructor h]
      refine ⟨⟨fun xs _ => ⟨value _ xs,rfl⟩,fun _ _ _ _ l r => l.symm.trans r⟩,?_⟩
      intro xs ys tx ty
      cases xs <;> cases ys <;> first | contradiction | exact fun _ _ _ => rfl
    · obtain ⟨_,_,_,bad,_⟩ := h
      exact False.elim (flat bad)
  · intro f mem r out
    simp [axioms] at mem
    subst f
    obtain rfl : s = r := Option.some.inj out
    exact fun _ _ _ _ _ h => h

end KoreLean.Models.Overload
