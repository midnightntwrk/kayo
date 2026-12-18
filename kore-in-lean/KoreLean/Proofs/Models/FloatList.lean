import KoreLean.Proofs.LibraryModel

namespace KoreLean.Models.FloatList
open Builtin Builtin.Collections LibraryModel
open Builtin.BinaryFloat (Data Graph)

def num : KSort := .app "N" []
def fp : KSort := .app "F" []
def seq : KSort := .app "L" []
def head (k : String) : Head := ⟨k,[]⟩
def op (k : String) (args : List KSort) (out : KSort) := Sentence.symbol (symbol k args out k)

def ss : List Sentence :=
  [.sortDecl ⟨"SortKItem",[],false,[]⟩,
   .sortDecl ⟨"N",[],true,[CellCollection.hook integers.hook]⟩,
   .sortDecl ⟨"F",[],true,[CellCollection.hook "FLOAT.Float"]⟩,
   .sortDecl ⟨"L",[],true,[CellCollection.hook "LIST.List",
     .app ⟨"element",[]⟩ [.app (head "LIST.element") []]]⟩,
   op "LIST.element" [item] seq, op "LIST.size" [seq] num, op "LIST.get" [seq,num] item,
   op "FLOAT.rat2float" [num,num,num,num] fp, op "FLOAT.int2float" [num,num,num] fp]

def request : Request :=
  ⟨⟨[],[⟨"M",ss,[]⟩]⟩,"M",
    .app (head "FLOAT.int2float") [.dv num "0",.dv num "53",.dv num "11"],
    [(BinaryFloat.zeroSign.key,"written-sign")],[], .auto⟩
abbrev sig := request.signature

theorem source : sig = { Signature.ofSentences ss with
    writtenStart := (sig).writtenStart, writtenCensus := (sig).writtenCensus, predicateRequires := (sig).predicateRequires } := by
  simp [sig,request,Request.signature,Signature.ofModule,Definition.scope,KModule.imports,ss,op]

theorem sentences : sig.sentences = ss := by rw [source,Signature.sentences_ofSentences]

theorem fixture : Fixture sig where
  source := by rw [sentences,source]
  aliases := by simp [sentences,ss,op]
  symbols := by rw [Signature.declarations,sentences]; rfl
  sorts := by
    intro d mem
    simp [sentences,ss,op] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨by decide,.inl rfl⟩
    · exact ⟨by decide,.inr ⟨integers.hook,by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"FLOAT.Float",by decide,rfl⟩⟩
    · exact ⟨by decide,.inr ⟨"LIST.List",by decide,rfl⟩⟩

theorem domains {s k} (hit : domainName? sig s = some k) :
    (s = num ∧ k = integers.hook) ∨ (s = fp ∧ k = "FLOAT.Float") ∨
    (s = seq ∧ k = "LIST.List") := by
  obtain ⟨d,mem,rfl,hk⟩ := fixture.domain hit
  simp [sentences,ss,op] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> try contradiction
  · exact .inl ⟨rfl,(Option.some.inj hk).symm⟩
  · exact .inr (.inl ⟨rfl,(Option.some.inj hk).symm⟩)
  · exact .inr (.inr ⟨rfl,(Option.some.inj hk).symm⟩)

def profiles : List (String × List KSort × KSort) :=
  [("LIST.element",[item],seq), ("LIST.size",[seq],num), ("LIST.get",[seq,num],item),
   ("FLOAT.rat2float",[num,num,num,num],fp), ("FLOAT.int2float",[num,num,num],fp)]

theorem names {h ts s k} (named : Named sig h ts s k) :
    h = head k ∧ (k,ts,s) ∈ profiles := by
  obtain ⟨d,⟨mem,len,_,eq⟩,hk⟩ := named
  simp [Signature.declarations,sentences,ss,op] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals
    have nil : h.sorts = [] := List.length_eq_zero_iff.mp len
    change Operation.mk h ts s = SymbolDecl.operation _ h.sorts at eq
    rw [nil] at eq
    simp only [show ∀ n a s k, hookName? (symbol n a s k).attrs = some k from fun _ _ _ _ => rfl,
      Option.some.injEq] at hk
    subst k
    simp only [SymbolDecl.operation,Operation.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨rfl,by decide⟩

/-- A singleton item carrier makes length a faithful list representation.
    The Float fragment observes the target precision of both conversions. -/
def rel (h : Head) (vs : List Int) (z : Int) : Prop :=
  match h.name,vs with
  | "LIST.element",[_] => 1 = z
  | "LIST.size",[n] => n = z
  | "LIST.get",[_,_] => 0 = z
  | "FLOAT.int2float",[_,p,e] => 0 < p ∧ 0 < e ∧ (p.toNat : Int) = z
  | "FLOAT.rat2float",[_,_,p,_] => (p.toNat : Int) = z
  | _,_ => False

def model : Model where
  Val := Int
  carrier s z := s = item → z = 0
  rel := rel
  token s t z := (s = num ∧ intToken? t = some z) ∨
    (s = fp ∧ ∃ f raw, BinaryFloat.lexical t = some (f,raw) ∧ (f.p : Int) = z)
  step _ _ _ := False

def numbers : Representation integers model num where
  encode x := x
  injective _ _ eq := eq
  carrier z := ⟨fun _ => ⟨z,rfl⟩,fun _ h => nomatch h⟩
  tokens := by
    intro t _ z
    change _ ↔ ∃ i : Int, intToken? t = some i ∧ i = z
    simp [model,num,fp]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩

theorem profile : LibraryProfile sig model := by
  apply fixture.profile
  · intro _ _ hit
    rcases domains hit with ⟨rfl,_⟩|⟨_,bad⟩|⟨_,bad⟩ <;> first | contradiction | exact ⟨numbers⟩
  · intro _ _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · intro h ts s k named
    have mem := (names named).2
    simp [profiles] at mem
    rcases mem with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide

theorem observers : Sequence.Observers.Laws sig model := by
  intro s dom _ _ _
  rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨rfl,_⟩ <;> try contradiction
  refine ⟨{
    pack := fun xs => (xs.length : Int)
    unit := fun _ n => False.elim (profile.unnamed n (by decide))
    elem := ?_
    join := fun _ n => False.elim ((by decide : ¬ _ = true) (Named.inSource n))
    push := fun _ n => False.elim (profile.unnamed n (by decide))
    make := fun _ _ n => False.elim (profile.unnamed n (by decide))
    size := ?_
    range := fun _ _ _ n => False.elim (profile.unnamed n (by decide))
    get := ?_ }⟩
  · intro h n x _ z
    rw [(names n).1]
    exact Iff.rfl
  · intro h t n out ri xs _ z
    rcases domains out with ⟨rfl,_⟩|⟨_,bad⟩|⟨_,bad⟩ <;> try contradiction
    rw [(names n).1,Representation.unique Bytes.intCodec ri numbers]
    exact Iff.rfl
  · intro h t n out ri xs typed i x hx z
    rw [(names n).1,typed x (List.mem_of_getElem? hx) rfl]
    exact Iff.rfl

theorem lists : Rulings.ListLaw sig model := by
  intro s dom _
  rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨rfl,_⟩ <;> try contradiction
  refine ⟨(0 : Int),?_,?_,?_,?_⟩
  · intro h; contradiction
  · exact fun _ _ n => False.elim (profile.unnamed n (by decide))
  · exact fun _ _ n => False.elim (profile.unnamed n (by decide))
  rintro h ⟨d,⟨mem,_⟩,hook⟩
  simp [Signature.declarations,sentences,ss,op] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> exfalso <;> revert hook <;> decide

open BinaryFloat

def interpretation (c : Choice) : Interpretation sig c model where
  describes _ x v := (x.precision : Int) = v
  token := by
    rintro s _ dom t x ⟨f,raw,read,h⟩
    rcases domains dom with ⟨_,bad⟩|⟨rfl,_⟩|⟨_,bad⟩ <;> try contradiction
    refine ⟨(f.p : Int),?_,?_⟩
    · cases raw with
      | nan => subst x; rfl
      | infinity => rw [h.2]; rfl
      | scaled => rcases h.2.2.2 with ⟨_,rfl⟩|⟨_,_,_,_,rfl⟩ <;> rfl
      | decimal =>
        rcases h.2 with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,_,_,rfl⟩ <;> rfl
    · intro z
      simp [model,fp,num,read]
  ints := profile.ints
  bools := profile.interprets _ (by decide)
  texts := profile.texts
  nans _ f v := (f.p : Int) = v
  identity := by
    intro observed
    rw [observesLiterals, Signature.axioms, sentences] at observed
    simp only [Bool.or_eq_true,beq_iff_eq] at observed
    rcases observed with (hit|hit)|hit
    · exact False.elim ((by decide : ¬ _) (domains hit))
    · exact False.elim ((by decide : ¬ _) (domains hit))
    · contradiction
  classes := by
    intro observed
    rw [observesLiterals, Signature.axioms, sentences] at observed
    simp only [Bool.or_eq_true,beq_iff_eq] at observed
    rcases observed with (hit|hit)|hit
    · exact False.elim ((by decide : ¬ _) (domains hit))
    · exact False.elim ((by decide : ¬ _) (domains hit))
    · contradiction

theorem integer {c x v} (rep : (interpretation c).rep num x v) :
    ∃ n, x = .int n ∧ (n : Int) = v := by
  cases x with
  | int n =>
    obtain ⟨_,ri,eq⟩ := rep
    rw [Representation.unique Bytes.intCodec ri numbers] at eq
    exact ⟨n,rfl,eq⟩
  | _ => rw [Interpretation.rep] at rep
         have hit := rep.1
         rcases domains hit with ⟨_,bad⟩|⟨bad,_⟩|⟨bad,_⟩ <;> contradiction

theorem input {c s x v} (rep : (interpretation c).rep s x v)
    (ne : s ≠ fp) (notNum : s ≠ num) : False := by
  cases x <;> rw [Interpretation.rep] at rep <;>
    rcases domains rep.1 with ⟨rfl,_⟩|⟨rfl,_⟩|⟨_,bad⟩ <;> contradiction

theorem floats (c : Choice) : BinaryFloat.Laws sig c model := by
  refine ⟨profile.index,interpretation c,?_⟩
  intro h ts out key named xs result graph vs args v rep
  obtain ⟨rfl,mem⟩ := names named
  simp [profiles] at mem
  rcases mem with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · cases args with | cons x _ => exact False.elim (input x (by decide) (by decide))
  · cases args with | cons x _ => exact False.elim (input x (by decide) (by decide))
  · cases args with | cons x _ => exact False.elim (input x (by decide) (by decide))
  · cases args with | cons a args =>
    cases args with | cons b args =>
    cases args with | cons d args =>
    cases args with | cons e args =>
    cases args
    obtain ⟨n,rfl,rfl⟩ := integer a
    obtain ⟨m,rfl,rfl⟩ := integer b
    obtain ⟨p,rfl,rfl⟩ := integer d
    obtain ⟨q,rfl,rfl⟩ := integer e
    generalize hk : "FLOAT.rat2float" = k at graph
    cases graph with
    | special g => cases g
    | unnamed g => cases g
    | conversionOf g =>
      cases g with
      | rational _ _ _ _ _ _ _ ratio =>
        cases ratio <;> exact fun _ => iff_of_eq (congrArg (· = _) rep.2)
  · cases args with | cons a args =>
    cases args with | cons b args =>
    cases args with | cons d args =>
    cases args
    obtain ⟨n,rfl,rfl⟩ := integer a
    obtain ⟨p,rfl,rfl⟩ := integer b
    obtain ⟨q,rfl,rfl⟩ := integer d
    generalize hk : "FLOAT.int2float" = k at graph
    have write {x : FPNumber} (hp : 1 < p) (hq : 1 < q) (precision : x.precision = p.toNat)
        (image : (interpretation c).rep fp (.fp x) v) :
        Settles (interpretation c) fp (head "FLOAT.int2float") [n,p,q] v (.fp x) := by
      intro z
      change (0 < p ∧ 0 < q ∧ (p.toNat : Int) = z) ↔ v = z
      have eq : (x.precision : Int) = v := image.2
      rw [precision] at eq
      rw [eq,and_iff_right (show 0 < p by omega),and_iff_right (show 0 < q by omega)]
      rfl
    cases graph with
    | special g => cases g with
      | integer _ _ hp hq _ => exact write hp hq rfl rep
    | conversionOf g => cases g
    | integer _ _ _ hp hq r =>
      obtain ⟨_,_,_,rfl⟩ := r
      exact write hp hq rfl rep
    | unnamed g => cases g with
      | round _ _ bad => contradiction
      | integer _ _ _ bad _ =>
        intro z
        change ¬ (0 < p ∧ 0 < q ∧ (p.toNat : Int) = z)
        omega
      | roundField _ _ bad => exact False.elim (bad rfl)

theorem flat {a b : KSort} : ¬ Below sig a b := by
  intro below
  induction below with
  | edge e =>
    obtain ⟨_,mem,_⟩ := e
    rw [Signature.axioms,sentences] at mem
    contradiction
  | trans _ _ ih _ => exact ih

theorem injections : model.InjectionLaws sig := by
  have no {a b : KSort} : ¬ Below sig a b := flat
  exact ⟨fun _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e),fun _ _ e => False.elim (no e),
    fun _ _ _ e => False.elim (no e)⟩

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model := by
  refine profile.runtime (fixture.quiet (by rw [Fixture.inactive,sentences]; rfl)) (profile.withoutBytes (by
    intro _ hit
    rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction))
    injections ?_ (floats c) ?_ observers lists ?_ ?_
  · refine ⟨profile.index,profile.ints,profile.interprets _ (by decide),?_,fun _ dom => False.elim (by
      rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction)⟩
    intro k r known
    have mem := (names known.empty).2
    cases k <;> simp [profiles, Kind.tag] at mem
  · exact fun _ _ _ _ named => False.elim ((by decide : ¬ _ = true) (Named.inSource named))
  · refine ⟨profile.index,profile.ints,profile.interprets _ (by decide),injections,?_,?_⟩
    · intro r known
      rcases domains known.domain with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
    · intro _ hit
      rcases domains hit with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
  · refine ⟨profile.index,profile.texts,?_⟩
    intro _ _ dom
    rcases domains dom with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction

theorem sorted : model.Sorted sig where
  nonempty := fun _ _ => ⟨(0 : Int),fun _ => rfl⟩
  symbols := by
    intro h args out prof _ vs _ z hit eq
    subst out
    unfold Signature.profile? at prof
    obtain ⟨d,found,rest⟩ := CheckedCall.bind_some prof
    obtain ⟨_,eq⟩ := CheckedCall.guard_some rest
    obtain ⟨mem,name⟩ := fixture.symbol_origin found
    simp [Signature.declarations,sentences,ss,op] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> have out := (Prod.mk.inj (Option.some.inj eq)).2 <;> simp [symbol,KSort.subst,num,seq,fp,item] at out
    change rel h vs z at hit
    unfold rel at hit
    rw [← name] at hit
    split at hit <;> first | exact hit.symm | contradiction | simp_all [symbol]
  tokens := by
    rintro s _ _ _ (⟨rfl,_⟩|⟨rfl,_⟩) eq <;> contradiction
  steps := fun _ _ _ h => False.elim h

theorem declared :
    libraryElement sig .list seq = true ∧
    Named sig (head "LIST.size") [seq] num "LIST.size" ∧
    Named sig (head "LIST.get") [seq,num] item "LIST.get" ∧
    Named sig (head "FLOAT.int2float") [num,num,num] fp "FLOAT.int2float" ∧
    Named sig (head "FLOAT.rat2float") [num,num,num,num] fp "FLOAT.rat2float" := by
  refine ⟨?_,named_sound ?_,named_sound ?_,named_sound ?_,named_sound ?_⟩
  · rw [libraryElement,element?,source,seq,attributes?,Signature.lookup_sort]
    simp only [Option.any, named,Signature.sentences_ofSentences]
    rfl
  all_goals rw [named,sentences]; rfl

set_option maxRecDepth 4096 in
theorem realizes : P3 standard request := by
  refine fixture.realizes (Registry.accepts_iff.mp ?_) sorted ?_ injections
    (fun _ _ ⟨_,_,_,_,e,_⟩ => False.elim (flat e)) ?_
    (fun c _ => hooks c) ?_ (fun _ _ _ h => h)
  · decide +kernel
  · rintro d f ⟨mem,_⟩ mark
    simp [Signature.declarations,sentences,ss,op] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> contradiction
  · intro f mem
    rw [Signature.axioms,sentences] at mem
    contradiction
  · rw [Signature.rules,Signature.axioms,sentences]; rfl

end KoreLean.Models.FloatList
