import KoreLean.Proofs.Models.Base

namespace KoreLean.Models.Views
open Builtin Builtin.Collections LibraryModel

def src := sort "L"
def dst := sort "D"
def other := sort "R"
def lists (n e : String) : Sentence :=
  .sortDecl ⟨n,[],true,[CellCollection.hook "LIST.List",.app (head "element") [mark e]]⟩
def fn (k : String) (ts : List KSort) (s : KSort) : Sentence :=
  .symbol {symbol k ts s k with attrs := [mark "function",CellCollection.hook k]}
def ss : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],false,[]⟩,.sortDecl ⟨"SortK",[],false,[]⟩,
   .sortDecl ⟨"R",[],false,[]⟩, lists "L" "left",lists "D" "right",
   .symbol (symbol "left" [item] src "LIST.element"),
   .symbol (symbol "right" [item] dst "LIST.element"),
   .symbol (symbol "cat" [src,src] dst "LIST.concat"),
   .symbol ⟨"dotk",[],[],World.k,false,[]⟩,
   fn "IO.time" [] other,fn "FFI.free" [item] World.k]

def x := request ss (mark "dotk") [(declaredSort.key,"hook-carries"),
  (Point.constructorMeaning.key,"constructors-unless-equated")]
abbrev sig := x.signature
theorem sentences : sig.sentences = ss := by
  simp [x,sig,request,Request.signature,Signature.ofModule,Signature.sentences_ofSentences,
    Definition.scope,KModule.imports,ss,lists,fn]
theorem source : Source sig := Source.of_request (by rw [sentences]; rfl)

def pack (ps : List Pat) := Pat.app (head "list") ps

def eval : String → List Pat → Option Pat
  | "left",[v] | "right",[v] => some (pack [v])
  | "cat",[.app _ xs,.app _ ys] => some (pack (xs ++ ys))
  | "FFI.free",[_] | "dotk",[] => some (mark "dotk")
  | _,_ => none

def model : Model where
  Val := Pat
  carrier _ _ := True
  rel h vs z := eval h.name vs = some z
  token _ _ _ := False
  step _ _ _ := False

theorem names {h ts s k} (n : Named sig h ts s k) :
    (k = "LIST.element" ∧ (h.name = "left" ∨ h.name = "right")) ∨
    (k = "LIST.concat" ∧ h.name = "cat" ∧ ts = [src,src] ∧ s = dst) ∨
    (k = "IO.time" ∧ h.name = k) ∨ (k = "FFI.free" ∧ h.name = k ∧ ts = [item] ∧ s = World.k) := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := n
  simp [Signature.declarations,sentences,ss,lists,fn] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h ts s = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
    obtain ⟨rfl,rfl,rfl⟩ := Operation.mk.inj eq
  · exact .inl ⟨(Option.some.inj hk).symm,.inl rfl⟩
  · exact .inl ⟨(Option.some.inj hk).symm,.inr rfl⟩
  · exact .inr (.inl ⟨(Option.some.inj hk).symm,rfl,rfl,rfl⟩)
  · contradiction
  · have e : k = "IO.time" := (Option.some.inj hk).symm
    exact .inr (.inr (.inl ⟨e,e.symm⟩))
  · have e : k = "FFI.free" := (Option.some.inj hk).symm
    exact .inr (.inr (.inr ⟨e,e.symm,rfl,rfl⟩))

theorem world (c : Choice) : World.Laws sig c model where
  free := by
    intro _ _ _ _ _ _ _
    refine ⟨mark "dotk",trivial,?_⟩
    intro h t n _ _ _ a _ y
    rcases names n with ⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩|⟨_,eq,_⟩ <;> try contradiction
    change eval h.name [a] = some y ↔ _
    rw [eq]
    exact Option.some_inj
  empty := by
    intro _ _ h ts s k n mem _ _ off
    rcases names n with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,eq⟩|⟨rfl,_,rfl,rfl⟩
    · exact False.elim ((by decide : "LIST.element" ∉ World.keys) mem)
    · exact False.elim ((by decide : "LIST.concat" ∉ World.keys) mem)
    · intro vs _ z
      change eval h.name vs ≠ some z
      rw [eq]; intro bad; cases bad
    · contradiction
  unit := by
    intro _ _ h ts k n mem _ _ _ prof vs typed z
    rcases names n with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,eq,rfl,_⟩
    · exact False.elim ((by decide : "LIST.element" ∉ World.keys) mem)
    · exact False.elim ((by decide : "LIST.concat" ∉ World.keys) mem)
    · cases ts with
      | nil => contradiction
      | cons _ ts => cases ts with
        | nil => contradiction
        | cons _ ts => cases ts <;> contradiction
    · cases vs with
      | nil => contradiction
      | cons _ vs =>
        obtain ⟨_,tail⟩ := typed
        cases vs <;> try contradiction
        change eval h.name _ = _ ↔ _
        rw [eq]; rfl

def graph (s : KSort) : Sequence.Observers.Graph sig model s where
  pack := pack
  unit := fun _ n => False.elim ((by decide : "LIST.unit" ∉ keys) (source.named n))
  elem := by
    intro h n v _ z
    change eval h.name [v] = some z ↔ pack [v] = z
    rcases names n with ⟨_,a|a⟩|⟨bad,_⟩|⟨bad,_⟩|⟨bad,_⟩ <;> first | contradiction | rw [a]; exact Option.some.injEq .. |>.to_iff
  join := by
    intro h n
    rcases names n with ⟨bad,_⟩|⟨_,_,eq,rfl⟩|⟨bad,_⟩|⟨bad,_⟩ <;> contradiction
  push := fun _ n => False.elim ((by decide : "LIST.push" ∉ keys) (source.named n))
  make := fun _ _ n => False.elim ((by decide : "LIST.make" ∉ keys) (source.named n))
  size := fun _ _ n => False.elim ((by decide : "LIST.size" ∉ keys) (source.named n))
  range := fun _ _ _ n => False.elim ((by decide : "LIST.range" ∉ keys) (source.named n))
  get := fun _ _ n => False.elim ((by decide : "LIST.get" ∉ keys) (source.named n))

theorem cross : ListView.Cross sig model := by
  intro cat a b n _ _ _ _ _
  rcases names n with ⟨bad,_⟩|⟨_,eq,_⟩|⟨bad,_⟩|⟨bad,_⟩ <;> try contradiction
  refine ⟨graph a,graph b,fun xs ys _ z => ?_⟩
  change eval cat.name [pack xs,pack ys] = some z ↔ pack (xs ++ ys) = z
  rw [eq]
  exact ⟨Option.some.inj,congrArg some⟩

theorem listsHold : Rulings.ListLaw sig model := by
  intro s _ _
  refine ⟨pack [],trivial,fun _ _ n => False.elim ((by decide : "LIST.make" ∉ keys) (source.named n)),
    fun _ _ n => False.elim ((by decide : "LIST.make" ∉ keys) (source.named n)),?_⟩
  rintro h ⟨d,⟨mem,_⟩,hook⟩
  simp [Signature.declarations,sentences,ss,lists,fn] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> exfalso <;> revert hook <;> decide

theorem only {s k} (hit : domainName? sig s = some k) : k = "LIST.List" := by
  match s with
  | .app _ [] =>
    rw [domainName?] at hit
    obtain ⟨d,found,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
    have mem := (source.declaredSort found).1
    simp [sentences,ss,lists,fn] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact (Option.some.inj attr).symm
  | .app _ (_::_) | .var _ => contradiction

set_option maxRecDepth 4096
theorem active :
    World.domain sig = true ∧ World.writer sig = true ∧
    Named sig (head "IO.time") [] other "IO.time" ∧ World.functionHead sig (head "IO.time") = true ∧
    World.off sig "IO.time" [] other = true ∧
    Named sig (head "FFI.free") [item] World.k "FFI.free" ∧ World.functionHead sig (head "FFI.free") = true ∧
    World.unitProfile sig "FFI.free" [item] = true ∧
    Named sig (head "cat") [src,src] dst "LIST.concat" ∧ src ≠ dst ∧
    domainName? sig src = some "LIST.List" ∧ domainName? sig dst = some "LIST.List" ∧
    libraryElement sig .list src = true ∧ libraryElement sig .list dst = true := by
  refine ⟨?_,?_,named_sound ?_,?_,?_,named_sound ?_,?_,?_,named_sound ?_,?_ ,?_,?_,?_,?_⟩
  all_goals try rw [named,sentences]; rfl
  all_goals try rw [World.functionHead,source.source,sentences,head,Signature.lookup_symbol]; rfl
  all_goals try decide
  · apply List.any_eq_true.mpr
    refine ⟨lists "L" "left",by rw [sentences]; simp [ss],?_⟩
    rw [source.source,sentences]
    simp only [lists,domainName?,Signature.lookup_sort]
    rfl
  · rw [World.writer,Signature.declarations,sentences]; rfl
  · rw [World.off,other,sort,World.disconnected,source.source,sentences]
    simp only [Signature.lookup_sort,Signature.axioms,Signature.declarations,Signature.sentences_ofSentences]
    rfl
  all_goals rw [source.source,sentences]
  all_goals simp only [src,dst,sort,domainName?,libraryElement,element?,attributes?,Signature.lookup_sort,
    Option.any,named,Signature.sentences_ofSentences]
  all_goals rfl

theorem realizes : P3 standard x := by
  have ok : Registry.accepts Registry.parameters x.readings = true := by decide +kernel
  obtain ⟨c,ext,admissible⟩ := (Registry.accepts_iff.mp ok).has_assignment
  have no : sig.axioms = [] := by rw [Signature.axioms,sentences]; rfl
  have inj := source.flat no model
  have nc {f} : ¬ isConstructor sig f := by
    rintro ⟨d,hd,mark⟩
    have off : sig.declarations.all (fun d => !bare d.attrs "constructor") = true := by
      rw [Signature.declarations,sentences]; rfl
    exact Bool.false_ne_true ((Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp off _ hd.1)).symm.trans mark)
  refine source.realizes ext admissible ?_ ?_ inj ?_ (by simp [no]) (fun _ _ _ h => h)
  · exact ⟨fun _ _ => ⟨pack [],trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,
      fun _ _ _ h => False.elim h⟩
  · exact source.attributes (by rw [ext _ "constructors-unless-equated" (by decide)]; decide)
      (fun _ h => False.elim (nc h)) (fun _ _ _ _ l r => Option.some.inj (l.symm.trans r))
      (fun _ h => False.elim (nc h)) (fun _ _ h => False.elim (nc h)) (fun _ _ h => False.elim (nc h))
  · exact source.hooks inj ⟨Substitution.Laws.absent (fun _ h => nomatch only h),world c,cross⟩
      ((source.profile model).float (fun _ h => nomatch only h)) (fun s _ _ _ _ => ⟨graph s⟩) listsHold

end KoreLean.Models.Views
