import KoreLean.Proofs.Primitive.Profile

namespace KoreLean.BooleanModel

open Builtin

abbrev keys := Primitive.Kind.boolean.keys
abbrev allowed := Primitive.allowed .boolean
abbrev keyOf := Primitive.keyOf

/-- Every sort in this model has a two-element carrier. Ordinary
    unmarked sorts may coexist with the Boolean sorts. -/
abbrev declarationShape := Primitive.declarationShape .boolean

structure Declarations (sig : Signature) : Prop where
  checked : declarationShape sig = true
  presents : ∃ V, sig.Presents V

namespace Declarations

variable {sig : Signature} {s : KSort} {c : Choice} {k : String} {h : Head}
  {ts : List KSort} {d : SymbolDecl} {f : Operation}

theorem primitive (a : Declarations sig) : Primitive.Declarations .boolean sig :=
  ⟨a.checked,a.presents⟩

theorem sort (a : Declarations sig) {n : String} {decl : SortDecl}
    (ok : sig.sorts[n]? = some decl) :
    (hookName? decl.attrs = none ∨ hookName? decl.attrs = some booleans.hook) ∧
      Text.hookless sig (.app n []) = false :=
  by simpa only [Primitive.Kind.marks,List.mem_cons,List.not_mem_nil,or_false] using a.primitive.sort ok

theorem only (a : Declarations sig) (found : domainName? sig s = some k) : k = booleans.hook :=
  by simpa [Primitive.Kind.marks] using a.primitive.only found

theorem absent (a : Declarations sig) (found : domainName? sig s = some k)
    (other : k ≠ booleans.hook) : False :=
  other (a.only found)

theorem noDomain (a : Declarations sig) (M : Model) (domain : Domain)
    (other : domain.hook ≠ booleans.hook) : Interprets domain sig M :=
  fun _ _ found => False.elim (a.absent found other)

theorem noToken (a : Declarations sig) (t : KSort) : Text.hookless sig t = false :=
  a.primitive.noToken t

theorem noWidth (a : Declarations sig) {w : Nat} (width : MInt.Width sig c s w) : False :=
  a.primitive.noWidth width

theorem noAlias (a : Declarations sig) (sym : SymbolDecl) (l r : Pat) :
    Sentence.aliasDecl sym l r ∉ sig.sentences :=
  a.primitive.noAlias sym l r

theorem index (a : Declarations sig) : HookIndex sig :=
  a.primitive.index

theorem marks (a : Declarations sig) (decl : Declared sig d f) :
    bare d.attrs "constructor" = false ∧ bare d.attrs "injective" = false ∧
      allowed d = true :=
  a.primitive.marks decl

theorem key (a : Declarations sig) (decl : Declared sig d f) (attr : hookName? d.attrs = some k) :
    keyOf sig f.head = some k :=
  a.primitive.key decl attr

theorem named (a : Declarations sig) (source : Collections.Named sig h ts s k) :
    keyOf sig h = some k :=
  a.primitive.named source

theorem supported (a : Declarations sig) (source : Collections.Named sig h ts s k) : k ∈ keys :=
  a.primitive.supported source

theorem noSubsort (a : Declarations sig) {formula : Formula} (mem : formula ∈ sig.axioms) :
    hasAttr formula.conventions "subsort" = false :=
  a.primitive.noSubsort mem

theorem noEdge (a : Declarations sig) {t : KSort} : ¬ Below sig s t :=
  a.primitive.noEdge

theorem injections (a : Declarations sig) (M : Model) : M.InjectionLaws sig :=
  a.primitive.injections M

end Declarations

/-- The decision procedure also checks that the text demands no
    assertions. Clients proving them separately can use Declarations. -/
def shape (sig : Signature) : Bool :=
  declarationShape sig && sig.axioms.all fun f => !asserted f

structure Ready (sig : Signature) : Prop extends Declarations sig where
  noAssertions : sig.axioms.all (fun f => !asserted f) = true

namespace Ready

variable {sig : Signature}

theorem of_shape (shapeOK : shape sig = true) (pr : ∃ V, sig.Presents V) : Ready sig :=
  ⟨⟨(Bool.and_eq_true_iff.mp shapeOK).1,pr⟩,(Bool.and_eq_true_iff.mp shapeOK).2⟩

theorem shapeOK (a : Ready sig) : shape sig = true :=
  Bool.and_eq_true_iff.mpr ⟨a.checked,a.noAssertions⟩

theorem axiomOK (a : Ready sig) {formula : Formula} (mem : formula ∈ sig.axioms) :
    asserted formula = false ∧ hasAttr formula.conventions "subsort" = false := by
  have mark := List.all_eq_true.mp a.noAssertions _ mem
  change (!asserted formula) = true at mark
  rw [Bool.not_eq_true'] at mark
  exact ⟨mark,a.toDeclarations.noSubsort mem⟩

end Ready
end KoreLean.BooleanModel
