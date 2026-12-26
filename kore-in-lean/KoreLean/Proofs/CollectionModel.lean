import KoreLean.Proofs.CollectionHooks
import KoreLean.Proofs.Generated.Finite
import KoreLean.Registry.Witness

/-! A one-element item carrier and its two-element powerset. Both fixtures
    include the unconditional idempotency sentence and a repeated singleton.
    The cell fixture has a distinct instance sort and both cell declarations. -/
namespace KoreLean.CollectionModel
open Builtin Builtin.Collections

def bag : KSort := .app "Bag" []
def key (cells : Bool) : KSort := if cells then .app "Cell" [] else item
def roles : Roles := ⟨bag, ⟨"empty",[]⟩, ⟨"singleton",[]⟩, ⟨"join",[]⟩⟩
def decl : SortDecl := ⟨"Bag", [], true, [CellCollection.hook "SET.Set",
  CellCollection.element "singleton", .app ⟨"unit",[]⟩ [.app roles.unit []],
  .app ⟨"concat",[]⟩ [.app roles.concat []]]⟩
def emptyD : SymbolDecl := ⟨"empty",[],[],bag,true,[CellCollection.hook "SET.unit"]⟩
def elemD (b : Bool) : SymbolDecl :=
  ⟨"singleton",[],[key b],bag,true,[CellCollection.hook "SET.element"]⟩
def joinD : SymbolDecl := ⟨"join",[],[bag,bag],bag,true,[CellCollection.hook "SET.concat"]⟩
def leaf (b : Bool) : SymbolDecl := ⟨"leaf",[],[],key b,false,[.app ⟨"cell",[]⟩ []]⟩
def wrap : SymbolDecl := ⟨"wrap",[],[bag],.app "Root" [],false,[.app ⟨"cell",[]⟩ []]⟩
def idem : Formula :=
  let x := Pat.var ⟨"K",bag,false⟩
  ⟨["R"],.cmp .eq bag (.var "R") (.app roles.concat [x,x]) x,[]⟩
def ss (b : Bool) : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],false,[]⟩, .sortDecl ⟨"Cell",[],false,[]⟩,
   .sortDecl ⟨"Root",[],false,[]⟩,.sortDecl decl, .symbol emptyD, .symbol (elemD b),
   .symbol joinD, .symbol (leaf b), .symbol wrap, .ax idem]
def request (b : Bool) : Request :=
  let e := Pat.app roles.elem [.app ⟨"leaf",[]⟩ []]
  ⟨⟨[],[⟨"M",ss b,[]⟩]⟩,"M",.app roles.concat [e,e],[(declaredSort.key,"hook-carries")],[], .auto⟩
abbrev sig (b : Bool) := (request b).signature

def combine (a b z : Bool) : Prop := (a && b) = false ∧ (a || b) = z
def model : Model where
  Val := Bool
  carrier s v := s = bag ∨ v = false
  rel h xs z :=
    if h = roles.elem then true = z
    else if h = roles.concat then ∃ a b, xs = [a,b] ∧ combine a b z
    else false = z
  token _ _ _ := False
  step _ _ _ := False

theorem overlap (z : model.Val) : ¬ model.rel roles.concat [true,true] z := by
  change ¬ (∃ a b, [true,true] = [a,b] ∧ combine a b z)
  simp [combine]

def pack (xs : Rows Bool) := !xs.isEmpty

theorem short {s : KSort} (ne : s ≠ bag) {xs : Rows Bool}
    (r : Ready .set (model.carrier s) xs) (v : Valid .set xs) :
    xs = [] ∨ xs = [(false,false)] := by
  have entry (a) (ha : a ∈ xs) : a = (false,false) :=
    Prod.ext ((r a ha).1.resolve_left ne) ((r a ha).2.1.resolve_left ne)
  cases xs with
  | nil => exact .inl rfl
  | cons a xs =>
    obtain rfl := entry a (.head _)
    cases xs with
    | nil => exact .inr rfl
    | cons b ys =>
      obtain rfl := entry b (.tail _ (.head _))
      simp [Valid] at v

private theorem join {xs ys : Rows Bool} (hx : xs = [] ∨ xs = [(false,false)])
    (hy : ys = [] ∨ ys = [(false,false)]) (z : Bool) :
    (∃ a b, [pack xs,pack ys] = [a,b] ∧ combine a b z) ↔
      Valid .set (xs ++ ys) ∧ pack (xs ++ ys) = z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [combine,pack,Valid]

def algebra : Algebra model .set roles where
  pack := pack
  permute := by
    intro _ xs ys _ _ perm
    have eq := perm.length_eq
    cases xs <;> cases ys <;> first | rfl | simp at eq
  unit := fun _ => Iff.rfl
  single := fun _ _ _ _ => Iff.rfl
  binding := fun e => nomatch e
  join := by
    intro xs ys rx ry vx vy z
    exact join (short (s := item) (by decide) rx vx) (short (s := item) (by decide) ry vy) z
  generated := by
    intro z _
    cases z
    · exact ⟨[],by simp [Ready],by simp [Valid],rfl⟩
    · refine ⟨[(false,false)], ?_, by exact .inr (by change ([false] : List Bool).Nodup; decide),rfl⟩
      intro e mem
      rw [List.mem_singleton.mp mem]
      exact ⟨.inr rfl,.inr rfl,fun _ => rfl⟩
  faithful := by
    intro xs ys rx vx ry vy eq
    rcases short (s := item) (by decide) rx vx with rfl|rfl <;>
      rcases short (s := item) (by decide) ry vy with rfl|rfl <;>
      first | exact ⟨.refl _,fun _ => rfl⟩ | contradiction

def cellSpec (s : KSort) (ne : s ≠ bag) : Meet.Spec model ⟨.set,roles,s,s⟩ := by
  have same (x : model.Val) : model.carrier s x ↔ model.carrier item x := by
    change (s = bag ∨ x = false) ↔ (item = bag ∨ x = false)
    rw [or_iff_right ne,or_iff_right (by decide : item ≠ bag)]
  have good (xs) : Meet.Good model ⟨.set,roles,s,s⟩ xs ↔
      Ready .set (model.carrier item) xs ∧ Valid .set xs := by
    simp only [Meet.Good,Meet.Entry,Ready,same]
    simp
    intro _
    constructor <;> intro h a b he
    · obtain ⟨ha,rfl⟩ := h a b he
      exact ⟨ha,ha,rfl⟩
    · exact ⟨(h a b he).1,(h a b he).2.2⟩
  exact {
    pack := algebra.pack
    permute := fun h xs ys g => algebra.permute h xs ys ((good xs).mp g).1 ((good xs).mp g).2
    unit := algebra.unit
    single := fun h x hx => algebra.single h x ((same x).mp hx)
    binding := fun e => nomatch e
    join := fun xs ys gx gy => algebra.join xs ys ((good xs).mp gx).1 ((good ys).mp gy).1
      ((good xs).mp gx).2 ((good ys).mp gy).2
    generated := by
      intro v hv
      obtain ⟨xs,r,g,eq⟩ := algebra.generated v hv
      exact ⟨xs,(good xs).mpr ⟨r,g⟩,eq⟩
    faithful := fun xs ys gx gy => algebra.faithful xs ys ((good xs).mp gx).1
      ((good xs).mp gx).2 ((good ys).mp gy).1 ((good ys).mp gy).2 }

variable (b : Bool)

theorem signature_eq : sig b = { Signature.ofSentences (ss b) with
    writtenStart := (sig b).writtenStart, writtenCensus := (sig b).writtenCensus, predicateRequires := (sig b).predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss]

theorem sentences : (sig b).sentences = ss b := by
  rw [signature_eq, Signature.sentences_ofSentences]

theorem declarations : (sig b).declarations = [emptyD,elemD b,joinD,leaf b,wrap] := by
  rw [Signature.declarations,sentences]; rfl

theorem symbol {n d} (hit : (sig b).symbols[n]? = some d) :
    d ∈ (sig b).declarations ∧ d.name = n := by
  rw [signature_eq] at hit
  obtain ⟨src, name⟩ := Signature.symbol_origin hit
  refine ⟨Signature.mem_declarations.mpr ?_, name⟩
  rw [sentences]
  rcases src with src | ⟨l,r,src⟩
  · exact src
  · simp [ss] at src

theorem sort {n d} (hit : (sig b).sorts[n]? = some d) :
    (hookName? d.attrs = none ∨ (d = decl ∧ n = "Bag")) ∧
    d.hasDomainValues = false := by
  rw [signature_eq] at hit
  obtain ⟨src, rfl⟩ := Signature.sort_origin hit
  simp [ss] at src
  rcases src with rfl|rfl|rfl|rfl <;> first | exact ⟨.inl rfl,by decide⟩ | exact ⟨.inr ⟨rfl,rfl⟩,by decide⟩

theorem domain {s k} (hit : domainName? (sig b) s = some k) :
    s = bag ∧ k = "SET.Set" := by
  cases s with
  | var => change (none : Option String) = some k at hit; cases hit
  | app n ts =>
    cases ts with
    | cons => change (none : Option String) = some k at hit; cases hit
    | nil =>
      rw [domainName?] at hit
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some hit
      obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
      change hookName? d.attrs = some k at attr
      rcases (sort b found).1 with absent | ⟨rfl,rfl⟩
      · rw [absent] at attr; cases attr
      · exact ⟨rfl,(Option.some.inj attr).symm⟩

theorem only : SetOnly (sig b) where
  domain hit := (domain b hit).2
  keys := by
    rintro _ _ _ k ⟨d,⟨mem,_⟩,hk⟩
    rw [declarations] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · change some "SET.unit" = some k at hk
      rw [← Option.some.inj hk]; decide
    · change some "SET.element" = some k at hk
      rw [← Option.some.inj hk]; decide
    · change some "SET.concat" = some k at hk
      rw [← Option.some.inj hk]; decide
    · change (none : Option String) = some k at hk; cases hk
    · change (none : Option String) = some k at hk; cases hk
  noToken := by
    intro s
    cases s with
    | var => rfl
    | app n ts =>
      cases ts with
      | cons => rfl
      | nil =>
        cases hit : (sig b).sorts[n]? with
        | none => simp [Text.hookless,hit]
        | some d => simp [Text.hookless, hit, (sort b hit).2]
  noFamily := by
    intro _ _ hit hk
    rcases (sort b hit).1 with no|⟨rfl,_⟩
    · rw [no] at hk; cases hk
    · exact (by decide : hookName? decl.attrs ≠ some "MINT.MInt") hk
  noWidth := by
    rintro _ _ _ ⟨_,_,_,_,_,_,_,hit,_,hk,_⟩
    rcases (sort b hit).1 with no|⟨rfl,_⟩
    · rw [no] at hk; cases hk
    · exact (by decide : hookName? decl.attrs ≠ some "MINT.MInt") hk
  index := fun _ _ found _ => symbol b found

theorem known {k r} (g : Known (sig b) k r) : k = .set ∧ r = roles := by
  obtain ⟨s,u,e,j⟩ := r
  obtain ⟨hs,hk⟩ := domain b g.domain
  change s = bag at hs
  subst s
  have set : k = .set := by cases k <;> first | rfl | contradiction
  obtain ⟨attrs,h,hu,he,hj⟩ := g.refs
  change attributes? (sig b) bag = some attrs at h
  rw [signature_eq,bag,attributes?,Signature.lookup_sort] at h
  have eq : decl.attrs = attrs := Option.some.inj h
  subst attrs
  have eu : roles.unit = u := Option.some.inj hu
  have ee : roles.elem = e := Option.some.inj he
  have ej : roles.concat = j := Option.some.inj hj
  subst u e j
  exact ⟨set,rfl⟩

theorem actualRoles (b : Bool) : Known (sig b) .set roles ∧
    Named (sig b) roles.elem [key b] bag "SET.element" := by
  have e : Named (sig b) roles.elem [key b] bag "SET.element" := by
    apply named_sound
    rw [named,sentences]
    cases b <;> rfl
  refine ⟨⟨?_,⟨decl.attrs,?_,rfl,rfl,rfl⟩,?_,⟨_,e⟩,?_,by decide⟩,e⟩
  · change domainName? (sig b) bag = some "SET.Set"
    rw [signature_eq,bag,domainName?,Signature.lookup_sort]
    rfl
  · change attributes? (sig b) bag = some decl.attrs
    rw [signature_eq,bag,attributes?,Signature.lookup_sort]
    rfl
  · apply named_sound
    rw [named,sentences]
    rfl
  · apply named_sound
    rw [named,sentences]
    rfl

theorem actualCell {c : Choice} (mode : c declaredSort.key = "hook-carries") :
    Cell (sig true) c ⟨.set,roles,key true,key true⟩ "hook-carries" := by
  refine ⟨.inr ⟨rfl,rfl,mode⟩,?_,(actualRoles true).2⟩
  apply (CellCollection.recognizes_iff _ _ _ _).mp
  rw [sortDecls,sentences,declarations]
  rfl

def operations (c : Choice) : Operations (sig b) c model .set roles where
  toAlgebra := algebra
  sizeWord := fun h => nomatch h
  sizeOverflow := fun h => nomatch h
  size := fun _ _ _ out => False.elim ((only b).absent out (by decide))
  member := fun _ _ _ out => False.elim ((only b).absent out (by decide))
  lookup := fun h => nomatch h
  missing := fun h => nomatch h
  get := fun h => nomatch h
  outOfBounds := fun h => nomatch h

theorem instanceSort {s} (e : Named (sig b) roles.elem [s] bag "SET.element") : s ≠ bag := by
  obtain ⟨d,⟨mem,len,_,eq⟩,_⟩ := e
  rw [declarations] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> try contradiction
  have h := congrArg Operation.args eq
  have same : [s] = [key b] := by cases b <;> exact h
  rw [(List.cons.inj same).1]
  cases b <;> decide

theorem collections {c : Choice} (mode : c declaredSort.key = "hook-carries") :
    Collections.Laws (sig b) c model where
  index := (only b).index
  bools := (only b).interprets _ model (by decide)
  ints := (only b).interprets _ model (by decide)
  singletonImage := fun _ _ _ dom => False.elim (by have := (domain b dom).2; contradiction)
  library := by
    intro k r g
    obtain ⟨rfl,rfl⟩ := known b g
    refine ⟨fun _ => ⟨operations b c⟩, ?_, ?_⟩
    · intro key val proof
      have same : val = key := (proof.kind.resolve_left (by intro h; contradiction)).2.1
      subst val
      exact ⟨cellSpec key (instanceSort b proof.elem)⟩
    · intro key val _ proof
      have impossible := (proof.kind.resolve_left (by intro h; contradiction)).2.2
      rw [mode] at impossible
      contradiction

theorem sorted : model.Sorted (sig b) where
  nonempty := fun _ _ => ⟨false,.inr rfl⟩
  symbols := by
    intro h args out profile _ xs _ z rel
    unfold Signature.profile? at profile
    obtain ⟨d,found,rest⟩ := CheckedCall.bind_some profile
    obtain ⟨_,eq⟩ := CheckedCall.guard_some rest
    obtain ⟨mem,name⟩ := symbol b found
    have result := (Prod.mk.inj (Option.some.inj eq)).2
    rw [declarations] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact .inl result.symm
    · exact .inl result.symm
    · exact .inl result.symm
    all_goals
      right
      change (if h = roles.elem then true = z else if h = roles.concat then
        ∃ a b, xs = [a,b] ∧ combine a b z else false = z) at rel
      split at rel
      · subst h; simp [leaf,wrap,roles] at name
      · split at rel
        · subst h; simp [leaf,wrap,roles] at name
        · exact rel.symm
  tokens := fun _ _ _ _ h => False.elim h
  steps := fun _ _ _ h => False.elim h

theorem flat {b : Bool} {s t : KSort} : ¬ Below (sig b) s t := by
  intro e
  induction e with
  | trans _ _ ih _ => exact ih
  | edge h =>
    obtain ⟨f,mem,_,_,attr,_⟩ := h
    have ax : (sig b).axioms = [idem] := by rw [Signature.axioms,sentences]; rfl
    rw [ax,List.mem_singleton] at mem
    subst f
    contradiction

theorem attributes (c : Choice) : AttributeLaws (sig b) c model := by
  have marks {d f} (declared : Declared (sig b) d f) :
      ¬ FunctionAt c d ∧ bare d.attrs "total" = false ∧ bare d.attrs "constructor" = false ∧
      bare d.attrs "functional" = false ∧ bare d.attrs "injective" = false := by
    have mem := declared.1
    rw [declarations] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨by rintro (h|⟨_,h⟩) <;> contradiction,rfl,rfl,rfl,rfl⟩
  have ctor {d f} (declared : Declared (sig b) d f) (mark : constructorTerm d = true) :
      model.Functional f := by
    obtain ⟨mem,_,_,eq⟩ := declared
    rw [declarations] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> try contradiction
    all_goals
      have name := congrArg Operation.head eq
      constructor
      · intro xs _
        refine ⟨false,?_⟩
        rw [name]
        rfl
      · intro xs _ y z hy hz
        rw [name] at hy hz
        exact (show false = y from hy).symm.trans hz
  have no {f} : ¬ isConstructor (sig b) f := by
    rintro ⟨d,hd,mark⟩
    rw [(marks hd).2.2.1] at mark
    contradiction
  exact {
    presentation := fun _ _ h => False.elim (no h.raw)
    algebraic := Rulings.Algebra.absent (by
      intro d mem
      rw [declarations] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl)
    functionBoundAt := fun _ _ hd h => False.elim ((marks hd).1 h)
    totalBound := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd).2.1.symm.trans h))
    ctorTotal := fun _ _ hd h => (ctor hd h).1
    ctorCount := fun _ _ hd h _ => ctor hd h
    functional := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd).2.2.2.1.symm.trans h))
    uniqueOutput := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd).2.2.2.2.symm.trans h))
    injective := fun _ _ hd h => False.elim (Bool.false_ne_true ((marks hd).2.2.2.2.symm.trans h))
    constructorTotal := fun _ _ h => False.elim (no h.raw)
    monoAt := fun _ h => False.elim (no h.raw)
    apartAt := fun _ _ site => False.elim (no (constructor_of_flat (fun _ _ => flat) site))
    cover := fun _ h => False.elim (no h.raw)
    finite := fun _ h => False.elim (no h.raw) }

theorem axioms : (sig b).axioms = [idem] := by rw [Signature.axioms,sentences]; rfl

theorem injections : model.InjectionLaws (sig b) := by
  have none {s t} : ¬ Below (sig b) s t := by
    intro e
    induction e with
    | trans _ _ ih _ => exact ih
    | edge h =>
      obtain ⟨f,mem,_,_,attr,_⟩ := h
      rw [axioms,List.mem_singleton] at mem
      subst f
      contradiction
  exact ⟨fun _ _ h => False.elim (none h), fun _ _ h => False.elim (none h),
    fun _ _ _ h => False.elim (none h), fun _ _ h => False.elim (none h),
    fun _ _ _ h => False.elim (none h)⟩

def standard := Backend.runtime.registryStandard Registry.parameters (fun _ _ => none)

theorem excluded : CellErratum.kept (sig b) idem = false := by
  unfold CellErratum.kept CellErratum.inspect CellErratum.plan subsortEdges
  rw [axioms, declarations, sentences]
  cases b <;> rfl

theorem realizes : P3 standard (request b) := by
  have valid : Registry.Valid Registry.parameters (request b).readings := by
    refine ⟨List.nodup_cons.mpr ⟨by simp, .nil⟩, ?_⟩
    intro kv mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨⟨declaredSort,none,["hook-carries","dedup","rest"],.fixed "hook-carries"⟩, .tail _ (.head _), rfl, .head _⟩
  obtain ⟨c,ext,admitChoice⟩ := valid.has_assignment
  have mode : c declaredSort.key = "hook-carries" := ext _ _ (.head _)
  refine ⟨model,c,fun _ => 50,ext,admitChoice,?_,?_,fun _ _ _ h => False.elim h⟩
  · change ModelsText standard (sig b) c (fun _ => 50) model
    refine {
      sorted := sorted b
      attributes := attributes b c
      sentences := ?_
      aliases := ?_
      units := Units.absent ?_
      injections := injections b
      builtin := (only b).runtime (injections b) (collections b mode)
      extra := trivial }
    · intro f mem _ kept
      rw [axioms,List.mem_singleton] at mem
      subst f
      rw [excluded] at kept
      contradiction
    · intro d l r mem
      rw [sentences] at mem
      simp [ss] at mem
    · intro d mem
      rw [declarations] at mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro _ r _ _ _ _ matched
    have mem : r ∈ (sig b).rules := matched.1
    rw [Signature.rules,axioms] at mem
    contradiction

theorem librarySet : P3 standard (request false) := realizes false
theorem cellSet : P3 standard (request true) := realizes true

end KoreLean.CollectionModel
