import KoreLean.Proofs.LibraryModel
import KoreLean.Rulings.Separation

namespace KoreLean.Models
open Builtin Builtin.Collections LibraryModel

def sort (n : String) := KSort.app n []
def head (n : String) : Head := ⟨n,[]⟩
def mark (n : String) : Pat := .app (head n) []
def request (ss : List Sentence) (start : Pat) (rs : Readings) : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",start,rs,[], .auto⟩

def domains := ["LIST.List","KVAR.KVar","FLOAT.Float"]
def keys := ["LIST.element","LIST.concat","IO.time","FFI.free","SUBSTITUTION.substOne"]

def simple : Sentence → Bool
  | .symbol d => !lawForm d && (hookName? d.attrs).all keys.contains && !hasUnit d.attrs &&
      !bare d.attrs "total" && !bare d.attrs "injective" &&
      (!bare d.attrs "functional" || bare d.attrs "constructor") &&
      (!constructorTerm d || bare d.attrs "constructor")
  | .sortDecl d => (hookName? d.attrs).all domains.contains &&
      (hookForm d.attrs || !d.hasDomainValues)
  | .ax f => !isRule f.body
  | _ => false

structure Source (sig : Signature) : Prop where
  source : sig = { Signature.ofSentences sig.sentences with
    writtenStart := (sig).writtenStart, writtenCensus := (sig).writtenCensus, predicateRequires := (sig).predicateRequires }
  checks : sig.sentences.all simple = true

namespace Source
theorem of_request {x : Request} (ok : x.signature.sentences.all simple = true) : Source x.signature :=
  ⟨by rw [Request.signature,Signature.ofModule]; simp [Signature.sentences_ofSentences],ok⟩

variable {sig : Signature} {c : Choice} {M : Model}

theorem aliases (a : Source sig) (d l r) : Sentence.aliasDecl d l r ∉ sig.sentences := by
  intro m
  have := List.all_eq_true.mp a.checks _ m
  contradiction

theorem lookup (a : Source sig) {n d} (hit : sig.symbols[n]? = some d) :
    d ∈ sig.declarations ∧ d.name = n := by
  rw [a.source] at hit
  obtain ⟨mem,name⟩ := Signature.symbol_origin hit
  rcases mem with mem|⟨l,r,mem⟩
  · exact ⟨Signature.mem_declarations.mpr mem,name⟩
  · exact False.elim (a.aliases d l r mem)

theorem symbol (a : Source sig) {d} (mem : d ∈ sig.declarations) :
    (hookName? d.attrs).all keys.contains = true ∧ hasUnit d.attrs = false ∧
    bare d.attrs "total" = false ∧ bare d.attrs "injective" = false ∧
    (bare d.attrs "functional" = true → bare d.attrs "constructor" = true) ∧
    (constructorTerm d = true → bare d.attrs "constructor" = true) := by
  have h := List.all_eq_true.mp a.checks _ (Signature.mem_declarations.mp mem)
  simp [simple] at h
  grind

theorem named (a : Source sig) {h ts s k} (n : Named sig h ts s k) : k ∈ keys := by
  obtain ⟨_,hd,eq⟩ := n
  simpa [eq] using (a.symbol hd.1).1

theorem declaredSort (a : Source sig) {n d} (hit : sig.sorts[n]? = some d) :
    Sentence.sortDecl d ∈ sig.sentences ∧ d.name = n := by
  rw [a.source] at hit
  exact Signature.sort_origin hit

theorem domain (a : Source sig) {s k} (hit : domainName? sig s = some k) : k ∈ domains := by
  match s with
  | .app n [] =>
    rw [domainName?] at hit
    obtain ⟨d,found,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
    have test := List.all_eq_true.mp a.checks _ (a.declaredSort found).1
    simpa [attr] using (Bool.and_eq_true_iff.mp test).1
  | .app _ (_::_) | .var _ => contradiction

theorem profile (a : Source sig) (M : Model) : LibraryProfile sig M where
  domain := fun dom => (by decide : ∀ k ∈ domains, k ∈ libraryDomains) _ (a.domain dom)
  keys := fun n => (by decide : ∀ k ∈ keys, k ∈ libraryKeys) _ (a.named n)
  noToken := by
    intro s
    match s with
    | .app n [] =>
      cases found : sig.sorts[n]? with
      | none => simp [Text.hookless,found]
      | some d =>
        have ok := List.all_eq_true.mp a.checks _ (a.declaredSort found).1
        simp [simple] at ok
        simp [Text.hookless,found]
        grind
    | .app _ (_::_) | .var _ => rfl
  bound := MInt.LiteralBound.absent <| by
    intro _ _ hit hk
    have test := List.all_eq_true.mp a.checks _ (a.declaredSort hit).1
    simp [simple,hk,domains] at test
  noWidth := by
    rintro _ _ _ ⟨_,_,_,_,_,_,_,hit,_,hk,_⟩
    have test := List.all_eq_true.mp a.checks _ (a.declaredSort hit).1
    simp [simple,hk,domains] at test
  index := fun _ _ found _ => a.lookup found
  ints := fun _ _ hit => False.elim ((by decide : integers.hook ∉ domains) (a.domain hit))
  texts := fun _ _ hit => False.elim ((by decide : strings.hook ∉ domains) (a.domain hit))

theorem hooks (a : Source sig) (inj : M.InjectionLaws sig)
    (active : LibraryProfile.Graphs sig c M) (fp : BinaryFloat.Laws sig c M)
    (obs : Sequence.Observers.Laws sig M) (lists : Rulings.ListLaw sig M) :
    Backend.runtime.hooks sig c M := by
  have h := a.profile M
  refine h.runtime active (h.withoutBytes (fun _ d => (by decide : Bytes.domain.hook ∉ domains)
    (a.domain d))) inj ⟨h.index,h.ints,h.interprets _ (by decide),?_,
      fun _ d => False.elim ((by decide : "SET.Set" ∉ domains) (a.domain d))⟩ fp ?_ obs lists
    ⟨h.index,h.ints,h.interprets _ (by decide),inj,fun _ g =>
      False.elim ((by decide : "RANGEMAP.RangeMap" ∉ domains) (a.domain g.domain)),fun _ d =>
      False.elim ((by decide : "RANGEMAP.RangeMap" ∉ domains) (a.domain d))⟩
    ⟨h.index,h.texts,fun _ _ d => False.elim ((by decide : "BUFFER.StringBuffer" ∉ domains) (a.domain d))⟩
  · intro k r known
    exact False.elim ((show k.tag ++ ".unit" ∉ keys by cases k <;> decide) (a.named known.empty))
  · intro _ _ _ _ n
    exact False.elim ((by decide : "SET.size" ∉ keys) (a.named n))

theorem flat (_a : Source sig) (no : sig.axioms = []) (M : Model) : M.InjectionLaws sig := by
  have off {x y} : ¬ Below sig x y := by
    intro lt
    induction lt with
    | edge e =>
      obtain ⟨_,mem,_⟩ := e
      rw [no] at mem
      contradiction
    | trans _ _ ih _ => exact ih
  exact ⟨fun _ _ e => False.elim (off e),fun _ _ e => False.elim (off e),
    fun _ _ _ e => False.elim (off e),fun _ _ e => False.elim (off e),
    fun _ _ _ e => False.elim (off e)⟩

theorem attributes (a : Source sig) (mode : c Point.constructorMeaning.key ≠ "constructors-for-sort")
    (mixed : ∀ f, isConstructor sig f → unopposed sig = false)
    (single : ∀ h xs y z, M.rel h xs y → M.rel h xs z → y = z)
    (ctor : ∀ f, isConstructor sig f → M.Functional f ∧ M.Injective f)
    (unique : ∀ f g, isConstructor sig f → isConstructor sig g → f.head.name = g.head.name)
    (apart : ∀ f g, isConstructor sig f → StrictCast sig g → f.result ≠ g.result) :
    AttributeLaws sig c M := by
  have plain {f g} (h : PlainCast sig f g) : isConstructor sig f := by
    obtain ⟨⟨d,decl,mark⟩,_⟩ := h
    exact ⟨d,decl,(a.symbol decl.1).2.2.2.2.2 (castScope_term mark)⟩
  exact {
    presentation := by
      intro active
      obtain ⟨f,mem,rule⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp active).1).2
      have ok := List.all_eq_true.mp a.checks _ (Signature.mem_axioms.mp mem)
      unfold plainRule at rule
      split at rule
      next eq => simp [simple,eq,isRule] at ok
      next => contradiction
    algebraic := Rulings.Algebra.absent (fun d mem => by
      have ok := List.all_eq_true.mp a.checks _ (Signature.mem_declarations.mp mem)
      simp [simple] at ok
      grind)
    functionBoundAt := fun _ f _ _ xs _ => single f.head xs
    totalBound := fun _ _ d hit => False.elim (Bool.false_ne_true ((a.symbol d.1).2.2.1.symm.trans hit))
    ctorTotal := fun d f hd h => (ctor f ⟨d,hd,(a.symbol hd.1).2.2.2.2.2 h⟩).1.1
    ctorCount := fun d f hd h _ => (ctor f ⟨d,hd,(a.symbol hd.1).2.2.2.2.2 h⟩).1
    functional := fun d f hd h _ => (ctor f ⟨d,hd,(a.symbol hd.1).2.2.2.2.1 h⟩).1
    uniqueOutput := fun _ _ d h => False.elim (Bool.false_ne_true ((a.symbol d.1).2.2.2.1.symm.trans h))
    injective := fun _ _ d h => False.elim (Bool.false_ne_true ((a.symbol d.1).2.2.2.1.symm.trans h))
    constructorTotal := fun _ f h => (ctor f h.raw).1.1
    monoAt := fun f h _ => (ctor f h.raw).2
    apartAt := fun f g l r _ _ ne same =>
      have left := l.elim ConstructorAt.raw plain
      False.elim (r.elim (fun right => ne (unique f g left right.raw)) (fun cast => apart f g left cast same))
    cover := fun f hf h => False.elim (h.elim mode (fun e => Bool.false_ne_true ((mixed f hf.raw).symm.trans e.2)))
    finite := fun _ _ h => False.elim (mode h) }

theorem realizes {x : Request} (a : Source x.signature)
    (ext : ExtendsReadings c x.readings) (admissible : Registry.Admissible Registry.parameters c)
    (sorted : M.Sorted x.signature) (attrs : AttributeLaws x.signature c M)
    (inj : M.InjectionLaws x.signature) (hooks : Backend.runtime.hooks x.signature c M)
    (facts : ∀ f ∈ x.signature.axioms, M.Satisfies x.signature f)
    (static : ∀ s x y, ¬ M.step s x y)
    (extra : Signature → Choice → Theory := fun _ _ _ => True) (more : extra x.signature c M := by trivial) :
    P3 {standard with conventions := extra} x := by
  refine ⟨M,c,fun _ => 50,ext,admissible,?_,?_,fun _ _ _ h => False.elim (static _ _ _ h)⟩
  · exact {
      sorted := sorted
      attributes := attrs
      sentences := fun f mem _ _ => EquationOrder.of_satisfies (facts f mem)
      aliases := fun d l r m => False.elim (a.aliases d l r m)
      units := Units.absent (fun _ mem => (a.symbol mem).2.1)
      injections := inj
      builtin := hooks
      extra := more }
  · intro _ r _ _ _ _ matched
    obtain ⟨f,mem,eq⟩ := List.mem_filterMap.mp matched.1
    have ok := List.all_eq_true.mp a.checks _ (Signature.mem_axioms.mp mem)
    simp [simple,isRule] at ok
    unfold ruleOf? at eq
    split at eq
    next hb => simp [hb] at ok
    next => contradiction

end Source
end KoreLean.Models
