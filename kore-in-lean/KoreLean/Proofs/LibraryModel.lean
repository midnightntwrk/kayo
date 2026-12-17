import KoreLean.Proofs.CollectionHooks
import KoreLean.Proofs.Generated.Finite
import KoreLean.Registry.Witness
import KoreLean.Builtins.Coherence

namespace KoreLean.LibraryModel
open Builtin

def standard := Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)

def symbol (name : String) (args : List KSort) (out : KSort) (key : String) : SymbolDecl :=
  ⟨name,[],args,out,true,[CellCollection.hook key]⟩

def plain (d : SymbolDecl) : Bool :=
  !bare d.attrs "function" && !hasAttr d.attrs "function" && !bare d.attrs "total" &&
    !bare d.attrs "constructor" && !bare d.attrs "functional" && !bare d.attrs "injective" &&
    (!hasUnit d.attrs && !bare d.attrs "cell") && !lawForm d

structure Fixture (sig : Signature) : Prop where
  source : sig = { Signature.ofSentences sig.sentences with
    writtenStart := (sig).writtenStart, writtenCensus := (sig).writtenCensus, predicateRequires := (sig).predicateRequires }
  aliases : ∀ d l r, Sentence.aliasDecl d l r ∉ sig.sentences
  symbols : sig.declarations.all plain = true
  sorts : ∀ d, Sentence.sortDecl d ∈ sig.sentences →
    d.hasDomainValues = false ∧
    (hookName? d.attrs = none ∨ ∃ k ∈ libraryDomains, hookName? d.attrs = some k)

namespace Fixture
variable {sig : Signature} {M : Model}

theorem symbol_origin (a : Fixture sig) {n d} (hit : sig.symbols[n]? = some d) :
    d ∈ sig.declarations ∧ d.name = n := by
  rw [a.source] at hit
  obtain ⟨mem,name⟩ := Signature.symbol_origin hit
  rcases mem with mem|⟨l,r,mem⟩
  · exact ⟨Signature.mem_declarations.mpr mem,name⟩
  · exact False.elim (a.aliases d l r mem)

theorem sort_origin (a : Fixture sig) {n d} (hit : sig.sorts[n]? = some d) :
    Sentence.sortDecl d ∈ sig.sentences ∧ d.name = n := by
  rw [a.source] at hit
  exact Signature.sort_origin hit

theorem domain (a : Fixture sig) {s k} (hit : domainName? sig s = some k) :
    ∃ d, Sentence.sortDecl d ∈ sig.sentences ∧ s = .app d.name [] ∧
      hookName? d.attrs = some k := by
  cases s with
  | var => contradiction
  | app n ts =>
    cases ts with
    | cons => contradiction
    | nil =>
      rw [domainName?] at hit
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some hit
      obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
      obtain ⟨src,rfl⟩ := a.sort_origin found
      exact ⟨d,src,rfl,attr⟩

theorem allowed (a : Fixture sig) {d k} (mem : Sentence.sortDecl d ∈ sig.sentences)
    (hit : hookName? d.attrs = some k) : k ∈ libraryDomains := by
  rcases (a.sorts d mem).2 with none|⟨_,ok,eq⟩
  · rw [none] at hit; contradiction
  · exact Option.some.inj (eq.symm.trans hit) ▸ ok

theorem profile (a : Fixture sig) (ints : Interprets integers sig M)
    (texts : Interprets strings sig M)
    (keys : ∀ {h ts s k}, Collections.Named sig h ts s k →
      k ∈ libraryKeys) :
    LibraryProfile sig M where
  domain := by
    intro s k hit
    obtain ⟨d,mem,_,eq⟩ := a.domain hit
    exact a.allowed mem eq
  keys := keys
  noToken := by
    intro s
    cases s with
    | var => rfl
    | app n ts =>
      cases ts with
      | cons => rfl
      | nil =>
        cases hit : sig.sorts[n]? with
        | none => simp [Text.hookless,hit]
        | some d => simp [Text.hookless,hit,(a.sorts d (a.sort_origin hit).1).1]
  bound := MInt.LiteralBound.absent <| by
    intro _ _ hit hk
    exact (by decide : "MINT.MInt" ∉ libraryDomains) (a.allowed (a.sort_origin hit).1 hk)
  noWidth := by
    rintro _ _ _ ⟨_,_,_,_,_,_,_,hit,_,hk,_⟩
    exact (by decide : "MINT.MInt" ∉ libraryDomains) (a.allowed (a.sort_origin hit).1 hk)
  index := fun _ _ h _ => a.symbol_origin h
  ints := ints
  texts := texts

def inactive (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => hookName? d.attrs != some Substitution.domain.hook
    | .symbol d => (hookName? d.attrs).all fun k => k != "LIST.concat" && !World.keys.contains k
    | _ => true

theorem quiet (a : Fixture sig) {c : Choice} (ok : inactive sig = true) :
    LibraryProfile.Graphs sig c M := by
  have off {h ts s k} (named : Collections.Named sig h ts s k) :
      k ≠ "LIST.concat" ∧ k ∉ World.keys := by
    obtain ⟨d,decl,eq⟩ := named
    have test := List.all_eq_true.mp ok _ (Signature.mem_declarations.mp decl.1)
    simpa [eq] using test
  refine ⟨Substitution.Laws.absent ?_,World.Laws.absent (fun d => (off d).2),
    fun _ _ _ d => False.elim ((off d).1 rfl)⟩
  intro s dom
  obtain ⟨d,mem,_,eq⟩ := a.domain dom
  have test := List.all_eq_true.mp ok _ mem
  simp [eq] at test

theorem marks (a : Fixture sig) {d} (mem : d ∈ sig.declarations) :
    bare d.attrs "function" = false ∧ hasAttr d.attrs "function" = false ∧
    bare d.attrs "total" = false ∧ bare d.attrs "constructor" = false ∧
    bare d.attrs "functional" = false ∧ bare d.attrs "injective" = false ∧
    hasUnit d.attrs = false ∧ bare d.attrs "cell" = false := by
  simpa [and_assoc] using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a.symbols d mem)).1

theorem noCell (a : Fixture sig) {f : Collections.Meet.Shape} {c mode}
    (cell : Collections.Cell sig c f mode) : False := by
  obtain ⟨_,_,_,_,⟨_,mem,_,mark⟩,_⟩ := cell.scope
  rw [(a.marks mem).2.2.2.2.2.2.2] at mark
  contradiction

theorem attributes (a : Fixture sig) (c : Choice)
    (ctor : ∀ d f, Declared sig d f → constructorTerm d = true → M.Functional f)
    (plain : ∀ f g, PlainCast sig f g → f.result = g.result → M.Disjoint f g) :
    AttributeLaws sig c M := by
  have no {f} : ¬ isConstructor sig f := by
    rintro ⟨_,hd,mark⟩
    rw [(a.marks hd.1).2.2.2.1] at mark
    contradiction
  exact {
    presentation := fun _ _ ctor => False.elim (no ctor.raw)
    algebraic := Rulings.Algebra.absent (fun d mem => by
      simpa only [Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a.symbols d mem)).2)
    functionBoundAt := by
      intro d f hd fn
      obtain ⟨h,g,_⟩ := a.marks hd.1
      simp [FunctionAt,h,g] at fn
    totalBound := fun _ _ hd h => False.elim (Bool.false_ne_true ((a.marks hd.1).2.2.1.symm.trans h))
    ctorTotal := fun d f hd h => (ctor d f hd h).1
    ctorCount := fun d f hd h _ => ctor d f hd h
    functional := fun _ _ hd h => False.elim (Bool.false_ne_true ((a.marks hd.1).2.2.2.2.1.symm.trans h))
    uniqueOutput := fun _ _ hd h => False.elim (Bool.false_ne_true ((a.marks hd.1).2.2.2.2.2.1.symm.trans h))
    injective := fun _ _ hd h => False.elim (Bool.false_ne_true ((a.marks hd.1).2.2.2.2.2.1.symm.trans h))
    constructorTotal := fun _ _ h => False.elim (no h.raw)
    monoAt := fun _ h => False.elim (no h.raw)
    apartAt := fun f g site _ _ _ _ same =>
      site.elim (fun h => False.elim (no h.raw)) (fun cast => plain f g cast same)
    cover := fun _ h => False.elim (no h.raw)
    finite := fun _ h => False.elim (no h.raw) }

theorem realizes {x : Request} (a : Fixture x.signature)
    (valid : Registry.Valid Registry.parameters x.readings)
    (sorted : M.Sorted x.signature)
    (ctor : ∀ d f, Declared x.signature d f → constructorTerm d = true → M.Functional f)
    (injections : M.InjectionLaws x.signature)
    (plain : ∀ f g, PlainCast x.signature f g → f.result = g.result → M.Disjoint f g)
    (facts : ∀ f ∈ x.signature.axioms, M.Satisfies x.signature f)
    (hooks : ∀ c, ExtendsReadings c x.readings → Backend.runtime.hooks x.signature c M)
    (none : x.signature.rules = []) (static : ∀ s x y, ¬ M.step s x y) :
    P3 standard x := by
  obtain ⟨c,ext,admissible⟩ := valid.has_assignment
  refine ⟨M,c,fun _ => 50,ext,admissible,?_,?_,fun _ _ _ h => False.elim (static _ _ _ h)⟩
  · exact {
      sorted := sorted
      attributes := a.attributes c ctor plain
      sentences := fun f mem _ _ => EquationOrder.of_satisfies (facts f mem)
      aliases := fun d l r mem => False.elim (a.aliases d l r mem)
      units := Units.absent (fun _ mem => (a.marks mem).2.2.2.2.2.2.1)
      injections := injections
      builtin := hooks c ext
      extra := trivial }
  · intro _ r _ _ _ _ matched
    have mem : r ∈ x.signature.rules := matched.1
    rw [none] at mem
    contradiction

end Fixture
end KoreLean.LibraryModel
