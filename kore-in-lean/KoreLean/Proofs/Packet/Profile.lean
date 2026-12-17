import KoreLean.Proofs.Generated.Finite
import KoreLean.Builtins.Coherence

/-! A monomorphic constructor signature with primitive data leaves.
    Operations have no hook and cannot produce scalar sorts. Scalar
    sorts explicitly use hooked-sort so they also count as token bases
    when the chosen readings require finite construction. -/
namespace KoreLean.PacketModel
open Builtin

def marks : List (Option String) :=
  [none, some integers.hook, some booleans.hook, some strings.hook]

def shape (sig : Signature) : Bool :=
  sig.sentences.all fun
    | .sortDecl d =>
      decide (hookName? d.attrs ∈ marks ∧ Text.hookless sig (.app d.name []) = false ∧
        (hookName? d.attrs = none ∨ d.hooked = true))
    | .symbol d =>
      decide (d.params = [] ∧ bare d.attrs "constructor" = true ∧
        hookName? d.attrs = none ∧ domainName? sig (d.operation []).result = none)
    | _ => true

structure Profile (sig : Signature) : Prop where
  presents : ∃ V, sig.Presents V
  clear : unopposed sig = true
  checked : shape sig = true

namespace Profile

variable {sig : Signature} {s : KSort} {key : String} {d : SymbolDecl}
  {op : Operation} {c : Choice}

theorem sort (a : Profile sig) {n : String} {decl : SortDecl}
    (lookup : sig.sorts[n]? = some decl) :
    hookName? decl.attrs ∈ marks ∧ Text.hookless sig (.app n []) = false ∧
      (hookName? decl.attrs = none ∨ decl.hooked = true) := by
  obtain ⟨_, pr⟩ := a.presents
  obtain ⟨mem, name⟩ := (pr.sort _ _).mp lookup
  have ok := a.checked
  unfold shape at ok
  rw [← name]
  exact of_decide_eq_true (List.all_eq_true.mp ok _ ((pr.text _).mpr mem))

theorem symbol (a : Profile sig) (mem : d ∈ sig.declarations) :
    d.params = [] ∧ bare d.attrs "constructor" = true ∧ hookName? d.attrs = none ∧
      domainName? sig (d.operation []).result = none := by
  have ok := a.checked
  unfold shape at ok
  exact of_decide_eq_true (List.all_eq_true.mp ok _ (Signature.mem_declarations.mp mem))

theorem constructors (a : Profile sig) : GeneratedModel.constructors sig = true :=
  List.all_eq_true.mpr fun _ mem => (a.symbol mem).2.1

theorem index (a : Profile sig) : HookIndex sig := by
  obtain ⟨_, pr⟩ := a.presents
  exact index_of_clear pr a.clear

theorem noHook (a : Profile sig) (decl : Declared sig d op)
    (hook : hookName? d.attrs = some key) : False := by
  rw [(a.symbol decl.1).2.2.1] at hook
  contradiction

theorem noNamed (a : Profile sig) {h : Head} {ts : List KSort}
    (named : Collections.Named sig h ts s key) : False := by
  obtain ⟨_, decl, hook⟩ := named
  exact a.noHook decl hook

theorem result (a : Profile sig) (ctor : isConstructor sig op) :
    domainName? sig op.result = none := by
  obtain ⟨symbol, decl, _⟩ := ctor
  obtain ⟨mono, _, _, output⟩ := a.symbol decl.1
  have arity := decl.2.1
  rw [mono] at arity
  have empty : op.head.sorts = [] := List.length_eq_zero_iff.mp arity
  have eq := decl.2.2.2
  rw [empty] at eq
  rw [eq]
  exact output

theorem domain (a : Profile sig) (found : domainName? sig s = some key) :
    some key ∈ marks ∧ ∃ decl : SortDecl, Sentence.sortDecl decl ∈ sig.sentences ∧
      decl.hooked = true ∧ s = .app decl.name [] := by
  cases s with
  | var => contradiction
  | app n ts =>
    cases ts with
    | cons => contradiction
    | nil =>
      rw [domainName?] at found
      obtain ⟨decl, lookup, rest⟩ := CheckedCall.bind_some found
      obtain ⟨_, hook⟩ := CheckedCall.guard_some rest
      change hookName? decl.attrs = some key at hook
      obtain ⟨_, pr⟩ := a.presents
      obtain ⟨mem, name⟩ := (pr.sort _ _).mp lookup
      obtain ⟨listed, _, marked⟩ := a.sort lookup
      rw [hook] at listed marked
      exact ⟨listed, decl, (pr.text _).mpr mem, marked.resolve_left (fun h => nomatch h),
        by rw [name]⟩

theorem absent (a : Profile sig) (found : domainName? sig s = some key)
    (other : some key ∉ marks) : False := other (a.domain found).1

theorem noToken (a : Profile sig) (t : KSort) : Text.hookless sig t = false := by
  cases t with
  | var => rfl
  | app n ts =>
    cases ts with
    | cons => rfl
    | nil =>
      cases lookup : sig.sorts[n]? with
      | none => simp [Text.hookless, lookup]
      | some decl => exact (a.sort lookup).2.1

theorem noWidth (a : Profile sig) {w : Nat} (width : MInt.Width sig c s w) : False := by
  obtain ⟨_, _, _, _, _, _, _, lookup, _, key, _⟩ := width
  have listed := (a.sort lookup).1
  rw [key] at listed
  exact (by decide : some "MINT.MInt" ∉ marks) listed

end Profile
end KoreLean.PacketModel
