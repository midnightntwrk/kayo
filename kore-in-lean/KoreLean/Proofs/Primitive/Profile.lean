import KoreLean.Theory
import KoreLean.Builtins.Coherence
import KoreLean.Builtins.Default
import KoreLean.Proofs.Scope

namespace KoreLean.Primitive

open Builtin

/-- The mixed profile keeps both token languages and adds comparisons.
    The single-domain profiles retain their smaller carriers. -/
inductive Kind where
  | boolean
  | integer
  | mixed

def Kind.marks : Kind → List (Option String)
  | .boolean => [none,some booleans.hook]
  | .integer => [none,some integers.hook]
  | .mixed => [none,some booleans.hook,some integers.hook]

def integerKeys : List String :=
  ["INT.add","INT.sub","INT.mul","INT.max","INT.min","INT.abs",
   "INT.not","INT.and","INT.or","INT.xor"]

def booleanKeys : List String :=
  ["BOOL.not","BOOL.and","BOOL.or","BOOL.xor","BOOL.ne","BOOL.eq","BOOL.implies",
   "BOOL.andThen","BOOL.orElse","KEQUAL.eq","KEQUAL.ne","KEQUAL.ite"]

def Kind.keys : Kind → List String
  | .integer => integerKeys
  | .boolean => booleanKeys
  | .mixed => integerKeys ++ booleanKeys ++
      ["INT.eq","INT.ne","INT.lt","INT.le","INT.gt","INT.ge"]

def allowed (kind : Kind) (d : SymbolDecl) : Bool :=
  match hookName? d.attrs with
  | none => true
  | some key => kind.keys.contains key

def keyOf (sig : Signature) (h : Head) : Option String :=
  (sig.symbols[h.name]?).bind fun d => hookName? d.attrs

/-- Ordinary unmarked sorts may share the chosen carrier. A hook on
    either spelling of the symbol declaration must be recognized. -/
def declarationShape (kind : Kind) (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d => decide (hookName? d.attrs ∈ kind.marks ∧
        Text.hookless sig (.app d.name []) = false)
    | .symbol d => !lawForm d && decide (bare d.attrs "constructor" = false ∧
        bare d.attrs "injective" = false ∧ allowed kind d = true)
    | .ax f => decide (hasAttr f.conventions "subsort" = false)
    | .aliasDecl .. => false
    | _ => true

structure Declarations (kind : Kind) (sig : Signature) : Prop where
  checked : declarationShape kind sig = true
  presents : ∃ V, sig.Presents V

namespace Declarations

variable {kind : Kind} {sig : Signature} {s : KSort} {c : Choice} {k : String} {h : Head}
  {ts : List KSort} {d : SymbolDecl} {f : Operation}

theorem sort (a : Declarations kind sig) {n : String} {decl : SortDecl}
    (ok : sig.sorts[n]? = some decl) :
    hookName? decl.attrs ∈ kind.marks ∧
      Text.hookless sig (.app n []) = false := by
  obtain ⟨_,pr⟩ := a.presents
  obtain ⟨mem,name⟩ := (pr.sort _ _).mp ok
  have check := a.checked
  unfold declarationShape at check
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp check _ ((pr.text _).mpr mem))

theorem only (a : Declarations kind sig) (found : domainName? sig s = some k) : some k ∈ kind.marks := by
  cases s with
  | var => contradiction
  | app n ts =>
    cases ts with
    | cons => contradiction
    | nil =>
      rw [domainName?] at found
      obtain ⟨decl,ok,rest⟩ := CheckedCall.bind_some found
      obtain ⟨_,key⟩ := CheckedCall.guard_some rest
      change hookName? decl.attrs = some k at key
      rw [← key]
      exact (a.sort ok).1

theorem absent (a : Declarations kind sig) (found : domainName? sig s = some k)
    (other : some k ∉ kind.marks) : False :=
  other (a.only found)

theorem noDomain (a : Declarations kind sig) (M : Model) (domain : Domain)
    (other : some domain.hook ∉ kind.marks) : Interprets domain sig M :=
  fun _ _ found => False.elim (a.absent found other)

theorem noToken (a : Declarations kind sig) (t : KSort) : Text.hookless sig t = false := by
  cases t with
  | var => rfl
  | app n ts =>
    cases ts with
    | cons => rfl
    | nil =>
      cases lookup : sig.sorts[n]? with
      | none => simp [Text.hookless,lookup]
      | some decl => exact (a.sort lookup).2

theorem noWidth (a : Declarations kind sig) {w : Nat} (width : MInt.Width sig c s w) : False := by
  obtain ⟨_,_,_,_,_,_,_,lookup,_,key,_⟩ := width
  have mark := (a.sort lookup).1
  rw [key] at mark
  exact (show some "MINT.MInt" ∉ kind.marks by cases kind <;> decide) mark

theorem noAlias (a : Declarations kind sig) (sym : SymbolDecl) (l r : Pat) :
    Sentence.aliasDecl sym l r ∉ sig.sentences := by
  intro mem
  have check := a.checked
  unfold declarationShape at check
  exact Bool.false_ne_true (List.all_eq_true.mp check _ mem)

theorem index (a : Declarations kind sig) : HookIndex sig := by
  intro n sym lookup _
  obtain ⟨_,pr⟩ := a.presents
  obtain ⟨source,eq⟩ := (pr.symbol _ _).mp lookup
  rcases source with mem | ⟨l,r,mem⟩
  · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr mem),eq⟩
  · exact False.elim (a.noAlias _ _ _ ((pr.text _).mpr mem))

theorem marks (a : Declarations kind sig) (decl : Declared sig d f) :
    bare d.attrs "constructor" = false ∧ bare d.attrs "injective" = false ∧
      allowed kind d = true := by
  have check := a.checked
  unfold declarationShape at check
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp check _ (Signature.mem_declarations.mp decl.1))).2

theorem formless (a : Declarations kind sig) : ∀ d ∈ sig.declarations, lawForm d = false := by
  intro d hd
  have h := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp a.checked _ (Signature.mem_declarations.mp hd))).1
  simpa only [Bool.not_eq_true'] using h

theorem units (a : Declarations kind sig) {M : Model} : Units.Holds sig M := Units.formless a.formless

theorem key (a : Declarations kind sig) (decl : Declared sig d f) (attr : hookName? d.attrs = some k) :
    keyOf sig f.head = some k := by
  obtain ⟨_,pr⟩ := a.presents
  have mem := (pr.text _).mp (Signature.mem_declarations.mp decl.1)
  have name := congrArg (fun o : Operation => o.head.name) decl.2.2.2
  have lookup := (pr.symbol f.head.name d).mpr ⟨.inl mem,name.symm⟩
  rw [keyOf,lookup]
  exact attr

theorem named (a : Declarations kind sig) (source : Collections.Named sig h ts s k) :
    keyOf sig h = some k := by
  obtain ⟨_,decl,attr⟩ := source
  exact a.key decl attr

theorem listed (a : Declarations kind sig) (decl : Declared sig d f)
    (attr : hookName? d.attrs = some k) : k ∈ kind.keys := by
  have check := (a.marks decl).2.2
  rw [allowed,attr] at check
  exact List.contains_iff_mem.mp check

theorem supported (a : Declarations kind sig) (source : Collections.Named sig h ts s k) :
    k ∈ kind.keys := by
  obtain ⟨_,decl,attr⟩ := source
  exact a.listed decl attr

theorem noSubsort (a : Declarations kind sig) {formula : Formula} (mem : formula ∈ sig.axioms) :
    hasAttr formula.conventions "subsort" = false := by
  have check := a.checked
  unfold declarationShape at check
  exact of_decide_eq_true (List.all_eq_true.mp check _ (Signature.mem_axioms.mp mem))

theorem noEdge (a : Declarations kind sig) {t : KSort} : ¬ Below sig s t := by
  intro edge
  induction edge with
  | trans _ _ ih _ => exact ih
  | edge edge =>
    obtain ⟨formula,mem,i,j,attr,_⟩ := edge
    have hit : hasAttr formula.conventions "subsort" = true := by
      unfold hasAttr
      exact List.any_eq_true.mpr ⟨_,attr,by simp⟩
    rw [a.noSubsort mem] at hit
    contradiction

theorem injections (a : Declarations kind sig) (M : Model) : M.InjectionLaws sig :=
  ⟨fun _ _ h => False.elim (a.noEdge h),
   fun _ _ h => False.elim (a.noEdge h),
   fun _ _ _ h => False.elim (a.noEdge h),
   fun _ _ h => False.elim (a.noEdge h),
   fun _ _ _ h => False.elim (a.noEdge h)⟩

end Declarations

end KoreLean.Primitive
