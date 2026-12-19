import KoreLean.Proofs.Generated.Runtime
import KoreLean.Proofs.Models.Base
import KoreLean.Rulings.Structural

/-! Three active presentations over natural numbers. In the frozen example
    f advances by two, so f(a) = c and f(b) is outside the constants.
    In the recursive example the constructors are zero and successor,
    and the algebraic operation is maximum. The third has an inert unit and a family consisting
    entirely of functions alongside the recursive constructor. -/

namespace KoreLean.Models.AnywhereAlgebra
open Models Rulings Builtin

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev standard := Structural.standard LibraryModel.standard
def defaults := Registry.executionDefaults Registry.parameters

theorem legal : Registry.Valid Registry.parameters defaults := by
  have sub (ps : Registry.Table) : ((Registry.executionDefaults ps).map Prod.fst).Sublist
      (ps.map fun p => p.point.key) := by
    induction ps with
    | nil => exact .slnil
    | cons p ps ih =>
      simp only [Registry.executionDefaults,List.filterMap_cons,List.map_cons]
      cases p.decision <;> cases p.policy? <;> first | exact .cons_cons _ ih | exact .cons _ ih
  refine ⟨Registry.distinct_keys.sublist (sub _),?_⟩
  intro kv mem
  obtain ⟨p,hp,found⟩ := List.mem_filterMap.mp mem
  have ok : Registry.parameters.all (fun q => match q.decision with
    | .fixed v => q.alternatives.contains v
    | _ => true) = true := by decide +kernel
  have good := List.all_eq_true.mp ok p hp
  refine ⟨p,hp,?_⟩
  cases e : p.decision <;> simp only [e] at found good
  · cases Option.some.inj found
    exact ⟨rfl,List.mem_append_left _ (List.contains_iff_mem.mp good)⟩
  all_goals
    cases h : p.policy? with
    | none => simp [h] at found
    | some v =>
      simp only [h,Option.map_some] at found
      cases Option.some.inj found
      exact ⟨rfl,List.mem_append_right _ (by simp [h])⟩

def S := sort "SortS"
def T := sort "SortT"
def R := KSort.var "R"
def x : Var := ⟨"X0",S,false⟩
def y : Var := ⟨"Y0",S,false⟩
def arg := Pat.var ⟨"K0",S,false⟩
def a := mark "Lbla"
def b := mark "Lblb"
def c := mark "Lblc"
def bad := mark "Lblbad"
def app (n : String) (p : Pat) := Pat.app (head n) [p]
def st := app "Lblst"
def f := app "Lblf"
def ctor := [mark "constructor"]

def one (s : KSort) (p : Pat) : Formula :=
  let v : Var := ⟨"Val",s,false⟩
  ⟨["R"],.bind .ex R v (.cmp .eq s R (.var v) p),[mark "functional"]⟩

def mono (s : KSort) (op : Pat → Pat) : Formula :=
  ⟨[],.bin .imp s (.bin .conj s (op (.var x)) (op (.var y)))
    (op (.bin .conj S (.var x) (.var y))),ctor⟩

def apart (s : KSort) (p q : Pat) : Formula :=
  ⟨[],.un .neg s (.bin .conj s p q),ctor⟩

def coverS : Formula := ⟨[],.bin .disj S a (.bin .disj S b (.bin .disj S c
  (.bin .disj S (.bind .ex S x (f (.var x))) (.bot S)))),ctor⟩
def coverT : Formula := ⟨[],.bin .disj T (.bind .ex T x (st (.var x)))
  (.bin .disj T bad (.bot T)),ctor⟩
def equation : Formula := ⟨["R"],.bin .imp R
  (.bin .conj R (.top R) (.bin .conj R (.cmp .mem S R (.var x) a) (.top R)))
  (.cmp .eq S R (f (.var x)) (.bin .conj S c (.top S))),[mark "anywhere"]⟩

inductive Example where
  | anywhere
  | recursive
  | extended
  deriving DecidableEq

open Example

def input : Example → KSort
  | anywhere => S
  | recursive | extended => T

def inert : SymbolDecl :=
  ⟨"Lblst",[],[T],T,false,[mark "constructor",.app (head "unit") [mark "empty"]]⟩

def syms : Example → List SymbolDecl
  | anywhere => [⟨"Lbla",[],[],S,false,ctor⟩,⟨"Lblb",[],[],S,false,ctor⟩,
    ⟨"Lblc",[],[],S,false,ctor⟩,⟨"Lblf",[],[S],S,false,[mark "anywhere"]⟩,
    ⟨"Lblst",[],[S],T,false,ctor⟩,⟨"Lblbad",[],[],T,false,ctor⟩]
  | recursive => [⟨"Lblst",[],[T],T,false,ctor⟩,⟨"Lblbad",[],[],T,false,ctor⟩,
    ⟨"join",[],[T,T],T,false,[mark "function",mark "comm",mark "assoc",mark "idem"]⟩]

  | extended => [inert,⟨"Lblbad",[],[],T,false,ctor⟩,
    ⟨"empty",[],[],S,false,[mark "function"]⟩,
    ⟨"p",[],[T],T,false,[mark "function",mark "anywhere"]⟩,
    ⟨"q",[],[T],T,false,[mark "function",mark "anywhere"]⟩]

def rule (e : Example) : Formula :=
  ⟨[],.bin .rewrites T (st (if e = anywhere then a else bad)) bad,[]⟩

def laws : Example → List Formula
  | anywhere => [one S a,one S b,one S c,one S (f arg),one T (st arg),one T bad,
    mono S f,mono T st,apart S a b,apart S a c,apart S b c,apart T (st (.var x)) bad,
    coverS,coverT,rule anywhere,equation]
  | recursive => [rule recursive]
  | extended => [rule extended,⟨[],.top T,[.app (head "symbol-overload") [mark "q",mark "p"]]⟩]

def source (e : Example) :=
  (if e ≠ recursive then [Sentence.sortDecl ⟨"SortS",[],false,[]⟩] else []) ++
    [.sortDecl ⟨"SortT",[],false,[]⟩] ++ (syms e).map Sentence.symbol ++ (laws e).map Sentence.ax

def exampleRequest (e : Example) : Request :=
  let name := if e = anywhere then "C5787-ANYWHERE2-T818-ROOT-CLASS-APART" else "HEIGHT"
  ⟨⟨[],[⟨name,source e,[]⟩]⟩,name,if e = anywhere then st (f b) else st (st bad),defaults,[], .auto⟩
abbrev sig (e : Example) := (exampleRequest e).signature

variable (e : Example)
theorem sentences : (sig e).sentences = source e := by
  cases e <;> simp [sig,exampleRequest,Request.signature,Signature.ofModule,
    Signature.sentences_ofSentences,Definition.scope,KModule.imports,source,syms,laws]
theorem declarations : (sig e).declarations = syms e := by
  rw [Signature.declarations,sentences]
  cases e <;> rfl
theorem axioms : (sig e).axioms = laws e := by
  rw [Signature.axioms,sentences]
  cases e <;> rfl

def value (h : Head) (xs : List Nat) : Nat :=
  if h.name == "Lblb" then 1 else if h.name == "Lblc" then 2 else
  if h.name == "Lblf" then xs.headD 0 + 2 else if h.name == "Lblst" then xs.headD 0 + 1 else
  if h.name == "join" then max (xs.headD 0) (xs.tail.headD 0) else 0

abbrev Steps := KSort → Nat → Nat → Prop
def model (edges : Steps) : Model where
  Val := Nat
  carrier _ _ := True
  rel h xs z := z = value h xs
  token _ _ _ := False
  step := edges

variable (edges : Steps)
theorem written (g : Formula) (mem : g ∈ (sig e).axioms) (yes : asserted g = true) :
    (model edges).Satisfies (sig e) g := by
  rw [axioms] at mem
  cases e
  case extended =>
    simp [laws] at mem
    rcases mem with rfl|rfl
    · contradiction
    · intro _ _ _ _ _ _ _ hz
      exact hz
  case recursive =>
    simp [laws] at mem
    subst g
    contradiction
  intro _ _ σ _ ρ _ z _
  simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | contradiction | simp [one,mono,apart,coverS,coverT,equation,f,st,app,a,b,c,bad,
    mark,head,x,y,arg,Model.denote,Model.denoteArgs,Model.binary,Model.unary,Model.compareRegion,
    Model.quantify,Valuation.put,SameRegion,Head.subst,model,value]

  all_goals try exact ⟨_,fun _ => Iff.rfl⟩
  all_goals try omega
  · intro h k
    exact ⟨_,⟨rfl,Nat.add_right_cancel (k.symm.trans h)⟩,k⟩
  · intro h k
    exact ⟨_,⟨rfl,Nat.add_right_cancel (k.symm.trans h)⟩,k⟩
  · change Nat at z
    exact show z = 0 ∨ z = 1 ∨ z = 2 ∨ ∃ v, z = v + 2 from by
      by_cases small : z < 2
      · omega
      · exact .inr (.inr (.inr ⟨z-2,by omega⟩))

theorem flat {i j} : ¬ Below (sig e) i j := by
  intro h
  induction h with
  | trans _ _ ih _ => exact ih
  | edge h =>
    obtain ⟨g,mem,_,_,attr,_⟩ := h
    have no : (sig e).axioms.all (fun u => !hasAttr u.conventions "subsort") = true := by
      rw [axioms]; cases e <;> rfl
    have hit : hasAttr g.conventions "subsort" = true := List.any_eq_true.mpr ⟨_,attr,by simp⟩
    have off := List.all_eq_true.mp no g mem
    simp [hit] at off

theorem aliases (d l r) : Sentence.aliasDecl d l r ∉ (sig e).sentences := by
  rw [sentences]
  cases e <;> simp [source,syms,laws]

theorem origin : sig e = { Signature.ofSentences (sig e).sentences with
    writtenStart := (sig e).writtenStart, writtenCensus := (sig e).writtenCensus, predicateRequires := (sig e).predicateRequires } := by
  rw [sig,Request.signature,Signature.ofModule]; simp [Signature.sentences_ofSentences]

theorem lookup {n d} (hit : (sig e).symbols[n]? = some d) :
    d ∈ (sig e).declarations ∧ d.name = n := by
  rw [origin] at hit
  obtain ⟨src,name⟩ := Signature.symbol_origin hit
  rcases src with sym|⟨l,r,mem⟩
  · exact ⟨Signature.mem_declarations.mpr sym,name⟩
  · exact False.elim (aliases e d l r mem)

theorem absent : NoDomains (sig e) := by
  have no {n : String} {d : SortDecl} (hit : (sig e).sorts[n]? = some d) :
      hookName? d.attrs = none ∧ d.hasDomainValues = false := by
    rw [origin] at hit
    have mem := (Signature.sort_origin hit).1
    rw [sentences] at mem
    cases e <;> simp [source,syms,laws] at mem
    all_goals first | subst d; exact ⟨rfl,rfl⟩ | rcases mem with rfl|rfl <;> exact ⟨rfl,rfl⟩
  have absent : ∀ d, Sentence.symbol d ∈ (sig e).sentences → World.freeDecl d = false := by
    intro d mem
    apply Eq.mp (Bool.not_eq_true' _)
    exact List.all_eq_true.mp (show (sig e).sentences.all (fun
      | .symbol a => !World.freeDecl a
      | _ => true) = true by rw [sentences]; cases e <;> rfl) _ mem
  exact ⟨⟨⟨fun _ _ h => (no h).1⟩,absent⟩,fun _ _ h => (no h).2⟩

theorem params {d} (mem : d ∈ (sig e).declarations) : d.params = [] := by
  have all : (syms e).all (fun d => d.params.isEmpty) = true := by cases e <;> rfl
  rw [declarations] at mem
  exact List.isEmpty_iff.mp (List.all_eq_true.mp all d mem)

theorem operation {d op} (decl : Declared (sig e) d op) : op = d.operation [] := by
  have len := decl.2.1
  rw [params e decl.1] at len
  exact decl.2.2.2.trans (by rw [List.length_eq_zero_iff.mp len])

theorem profiled {op : Operation}
    (prof : (sig e).profile? op.head = some (op.args,op.result)) :
    ∃ d, (sig e).symbols[op.head.name]? = some d ∧ Declared (sig e) d op := by
  unfold Signature.profile? at prof
  obtain ⟨d,found,rest⟩ := CheckedCall.bind_some prof
  obtain ⟨len,eq⟩ := CheckedCall.guard_some rest
  obtain ⟨mem,name⟩ := lookup e found
  have arity := (eq_of_beq len).symm
  refine ⟨d,found,mem,arity,by rw [params e mem] at arity; rw [List.length_eq_zero_iff.mp arity]; rfl,?_⟩
  obtain ⟨args,out⟩ := Prod.mk.inj (Option.some.inj eq)
  cases op with
  | mk h ts s =>
    change d.name = h.name at name
    dsimp only at args out
    subst ts s
    simp only [SymbolDecl.operation,KSort.substList_map,name]

def baseOp : Operation := ⟨head "Lblbad",[],T⟩
def nodeOp : Operation := ⟨head "Lblst",[input e],T⟩
def constructors := [baseOp,nodeOp e,⟨head "Lbla",[],S⟩,⟨head "Lblb",[],S⟩,⟨head "Lblc",[],S⟩]

theorem listed {d op} (dec : Declared (sig e) d op) (mark : bare d.attrs "constructor" = true) :
    op ∈ constructors e := by
  have all : ∀ d ∈ syms e, bare d.attrs "constructor" = true → d.operation [] ∈ constructors e := by
    cases e <;> simp [syms,constructors] <;> decide +kernel
  rw [operation e dec]
  exact all _ ((declarations e) ▸ dec.1) mark

theorem injective {op} (mem : op ∈ constructors e) : (model edges).Injective op := by
  intro xs ys tx ty z l r
  simp only [constructors,List.mem_cons,List.not_mem_nil,or_false] at mem
  have len := (GeneratedModel.typed_iff.mp tx).1
  have other := (GeneratedModel.typed_iff.mp ty).1
  rcases mem with rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact (List.length_eq_zero_iff.mp len.symm).trans (List.length_eq_zero_iff.mp other.symm).symm
    | obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp len.symm
      obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp other.symm
      change Nat at i j
      have same : i + 1 = j + 1 := l.symm.trans r
      rw [Nat.add_right_cancel same]

theorem disjoint {u v : Operation} (hu : u ∈ constructors e) (hv : v ∈ constructors e)
    (ne : u.head.name ≠ v.head.name) (same : u.result = v.result) :
    (model edges).Disjoint u v := by
  rintro z ⟨xs,_,l⟩ ⟨ys,_,r⟩
  have eq := l.symm.trans r
  simp only [constructors,List.mem_cons,List.not_mem_nil,or_false] at hu hv
  rcases hu with rfl|rfl|rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ne rfl | exact (by decide : S ≠ T) same | exact (by decide : T ≠ S) same | simp [value,head,nodeOp,baseOp] at eq


theorem gens : Generation.production (sig e) baseOp ∧ Generation.production (sig e) (nodeOp e) ∧
    Presentation.produces (sig e) baseOp ∧ Presentation.produces (sig e) (nodeOp e) := by
  let d : SymbolDecl := ⟨"Lblbad",[],[],T,false,ctor⟩
  let n : SymbolDecl := ⟨"Lblst",[],[input e],T,false,if e = extended then inert.attrs else ctor⟩
  have hd : d ∈ (sig e).declarations := by rw [declarations]; cases e <;> decide +kernel
  have hn : n ∈ (sig e).declarations := by rw [declarations]; cases e <;> decide +kernel
  refine ⟨⟨d,⟨hd,rfl,rfl,rfl⟩,rfl⟩,⟨n,⟨hn,rfl,rfl,?_⟩,?_⟩,
    ⟨d,hd,rfl,rfl⟩,⟨n,hn,?_,rfl⟩⟩
  all_goals cases e <;> rfl

theorem finite {gen : Operation → Prop} {covered : KSort → Bool}
    (zero : gen baseOp) (succ : gen (nodeOp e)) (outside : covered S ≠ true) :
    Included ((model edges).carrier T)
      ((model edges).Generated gen (fun t _ => covered t ≠ true) T) := by
  intro v _ P leaf step
  change Nat at v
  induction v with
  | zero => exact step baseOp zero [] trivial (by simp [baseOp]) (0:Nat) rfl
  | succ v ih =>
    refine step (nodeOp e) succ [v] ⟨trivial,trivial⟩ ?_ (v+1) rfl
    intro pair hp
    obtain rfl := List.mem_singleton.mp hp
    cases e
    · exact leaf S v outside
    · exact ih trivial
    · exact ih trivial

theorem onlyT {s} (complete : Anywhere.completeAt (sig e) s = true)
    {d} (mem : d ∈ (sig e).declarations) (gen : stableConstructor d = true) (out : d.result = s) : s = T := by
  have result : d.result = S ∨ d.result = T := by
    rw [declarations] at mem
    have all : (syms e).all (fun u => decide (u.result = S ∨ u.result = T)) = true := by
      cases e <;> rfl
    exact of_decide_eq_true (List.all_eq_true.mp all d mem)
  rcases result with hs|ht
  · subst s
    rw [hs] at complete
    cases e
    · rw [Anywhere.completeAt,axioms,declarations] at complete
      contradiction
    · rw [declarations] at mem
      simp [syms] at mem
      rcases mem with rfl|rfl|rfl <;> exact False.elim ((by decide : T ≠ S) hs)
    · rw [declarations] at mem
      simp [syms] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | exact False.elim ((by decide : T ≠ S) hs)
  · exact out.symm.trans ht

theorem structuralSort {s} (cov : Generation.covered (sig e) s = true) : s = T := by
  obtain ⟨h,yes⟩ := Bool.and_eq_true_iff.mp cov
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp yes
  have out := eq_of_beq (Bool.and_eq_true_iff.mp test).2
  refine onlyT e (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1 mem (Bool.and_eq_true_iff.mp test).1 ?_
  rw [params e mem] at out
  have ground : d.result.ground = true := by
    have all : (syms e).all (fun u => u.result.ground) = true := by cases e <;> rfl
    rw [declarations] at mem
    exact List.all_eq_true.mp all d mem
  simpa only [SymbolDecl.operation,KSort.subst_ground _ _ ground] using out

theorem generation (ch : Choice) : Generation.Laws (sig e) ch (model edges) where
  cover := by
    intro _ _ s cov v _
    rw [structuralSort e cov]
    change Nat at v
    cases v with
    | zero => exact .inr ⟨baseOp,(gens e).1,rfl,[],trivial,rfl⟩
    | succ v => exact .inr ⟨nodeOp e,(gens e).2.1,rfl,[v],⟨trivial,trivial⟩,rfl⟩
  finite := by
    intro _ _ _ s cov
    rw [structuralSort e cov]
    exact finite e edges (gens e).1 (gens e).2.1 (fun h => (by decide : S ≠ T) (structuralSort e h))
  instances := by
    intro _ _ u v hu hv fu fv ne same
    have item {op : Operation} (prof : (sig e).profile? op.head = some (op.args,op.result))
        (free : Generation.free (sig e) op.head = true) :
        op ∈ constructors e ∧ op.head.sorts = [] := by
      obtain ⟨d,found,decl⟩ := profiled e prof
      unfold Generation.free at free
      rw [found] at free
      simp only [Option.any_some,Bool.and_eq_true] at free
      exact ⟨listed e decl free.1.1.1.2,by rw [operation e decl]; rfl⟩
    obtain ⟨lu,us⟩ := item hu fu
    obtain ⟨lv,vs⟩ := item hv fv
    exact disjoint e edges lu lv (fun eq => ne (by
      have he : ∀ h k : Head, h.name = k.name → h.sorts = k.sorts → h = k := by
        rintro ⟨_,_⟩ ⟨_,_⟩; simp; exact And.intro
      exact he _ _ eq (us.trans vs.symm))) same

def rank (s : KSort) (v : Nat) := if s == T then v+1 else 0

def height (ch : Choice) : Presentation.Height (sig e) ch (model edges) where
  rank := rank
  cast := fun _ _ _ h => False.elim (flat e h)
  node := by
    intro d mem mark xs z typed rel pair hp
    rw [declarations] at mem
    cases e <;> simp only [syms,List.mem_cons,List.not_mem_nil,or_false] at mem
    case' anywhere => rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    case' recursive => rcases mem with rfl|rfl|rfl
    case' extended => rcases mem with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact False.elim (Bool.false_ne_true mark) | exact False.elim (List.not_mem_nil hp) | skip
    all_goals
      obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (GeneratedModel.typed_iff.mp typed).1.symm
      obtain rfl := List.mem_singleton.mp hp
      change Nat at z v
      change z = v + 1 at rel
      subst z
      first | exact Nat.zero_lt_succ _ | exact Nat.lt_succ_self _


theorem rootNames {u v : Operation} (ok : Anywhere.apart (sig e) u.head.name v.head.name = true)
    (hu : (sig e).profile? u.head = some (u.args,u.result))
    (hv : (sig e).profile? v.head = some (v.args,v.result)) (same : u.result = v.result) :
    u.head.name = "Lblf" ∧ (v.head.name = "Lbla" ∨ v.head.name = "Lblb") := by
  obtain ⟨d,_,decl⟩ := profiled e hu
  obtain ⟨g,_,other⟩ := profiled e hv
  rw [operation e decl,operation e other] at ok same ⊢
  have tests : (syms e).all (fun p => (syms e).all fun q => decide
      (Anywhere.apart (sig e) p.name q.name = true →
        (p.operation []).result = (q.operation []).result →
        p.name = "Lblf" ∧ (q.name = "Lbla" ∨ q.name = "Lblb"))) = true := by
    simp only [Anywhere.apart,declarations,axioms]
    cases e <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp tests d ((declarations e) ▸ decl.1)) g ((declarations e) ▸ other.1)) ok same

theorem presentation (ch : Choice) : Presentation.Laws (sig e) ch (model edges) where
  height := fun _ _ _ _ => ⟨height e edges ch⟩
  finite := by
    intro _ _ s cov
    obtain ⟨all,hit⟩ := Bool.and_eq_true_iff.mp cov
    obtain ⟨d,mem,yes⟩ := List.any_eq_true.mp hit
    have complete := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1).1).1
    rw [onlyT e complete mem (Bool.and_eq_true_iff.mp yes).1 (eq_of_beq (Bool.and_eq_true_iff.mp yes).2)]
    refine finite e edges (gens e).2.2.1 (gens e).2.2.2 ?_
    cases e
    · intro yes
      have no : Anywhere.completeAt (sig anywhere) S = false := by
        rw [Anywhere.completeAt,declarations,axioms]; rfl
      simp [Presentation.covered,no] at yes
    · simp [Presentation.covered,declarations,syms,T,S,sort]
    · have off : (OverloadPolicy.edges (sig extended)).isEmpty = false := by
        rw [OverloadPolicy.edges,axioms]; rfl
      simp [Presentation.covered,off]
  trivialClass := by
    intro _ d _ decl site
    have off : (sig e).declarations.all (fun u => !Anywhere.trivialClass (sig e) u) = true := by
      simp only [Anywhere.trivialClass,Anywhere.identity,Anywhere.namedValue,declarations,axioms]
      cases e <;> decide +kernel
    have no := List.all_eq_true.mp off d decl.1
    simp [site] at no
  roots := by
    intro _ u v ok hu hv same
    obtain ⟨left,right⟩ := rootNames e ok hu hv same
    rintro z ⟨xs,_,l⟩ ⟨ys,_,r⟩
    have eq := l.symm.trans r
    rcases right with h|h <;> simp [value,left,h] at eq

def join := head "join"

theorem binary {s h k} (ok : Algebra.marked (sig e) s h k = true) : h = join := by
  obtain ⟨d,mem,yes⟩ := List.any_eq_true.mp ok
  have dec : Declared (sig e) d ⟨h,[s,s],s⟩ := by
    have check := (Bool.and_eq_true_iff.mp yes).1
    unfold Separation.opOK at check
    unfold Declared
    exact of_decide_eq_true check
  have eq := operation e dec
  have len : (d.operation []).args.length = 2 := congrArg (fun op => op.args.length) eq.symm
  have all : (syms e).all (fun u => decide ((u.operation []).args.length = 2 →
      (u.operation []).head = join)) = true := by cases e <;> decide +kernel
  exact (congrArg Operation.head eq).trans (of_decide_eq_true
    (List.all_eq_true.mp all d ((declarations e) ▸ mem)) len)

theorem joined (ρ : Valuation (model edges)) (p q : Pat) (z : Nat) :
    (model edges).denotes ρ (Algebra.cell join p q) z ↔
    ∃ i j : Nat, (model edges).denotes ρ p i ∧ (model edges).denotes ρ q j ∧ z = max i j :=
  Model.app_binary

theorem algebraic : Algebra.Laws (sig e) (model edges) where
  comm := by
    intro s h ok ρ _ p q _ _
    rw [binary e ok]
    funext z
    change Nat at z
    apply propext
    rw [joined,joined]
    exact ⟨fun ⟨i,j,l,r,eq⟩ => ⟨j,i,r,l,eq.trans (Nat.max_comm _ _)⟩,
      fun ⟨i,j,l,r,eq⟩ => ⟨j,i,r,l,eq.trans (Nat.max_comm _ _)⟩⟩
  assoc := by
    intro s h ok ρ _ p q r _ _ _
    rw [binary e ok]
    funext z
    change Nat at z
    apply propext
    simp only [joined]
    constructor
    · rintro ⟨_,k,⟨i,j,l,m,rfl⟩,n,rfl⟩
      exact ⟨i,_,l,⟨j,k,m,n,rfl⟩,Nat.max_assoc i j k⟩
    · rintro ⟨i,_,l,⟨j,k,m,n,rfl⟩,rfl⟩
      exact ⟨_,k,⟨i,j,l,m,rfl⟩,n,(Nat.max_assoc i j k).symm⟩
  idem := by
    rintro s h ok ρ _ p _ ⟨v,one⟩ _
    rw [binary e ok]
    funext z
    change Nat at z
    apply propext
    rw [joined]
    constructor
    · rintro ⟨i,j,l,r,rfl⟩
      have eq : i = j := ((one i).mp l).trans ((one j).mp r).symm
      rw [eq,Nat.max_self]
      exact r
    · intro h
      exact ⟨z,z,h,h,(Nat.max_self _).symm⟩

theorem attributes (ch : Choice) (mode : ch Point.constructorMeaning.key = "constructors-unless-equated") :
    AttributeLaws (sig e) ch (model edges) := by
  have full (op) : (model edges).Functional op :=
    ⟨fun xs _ => ⟨_,rfl⟩,fun _ _ _ _ l r => l.trans r.symm⟩
  have none : ∀ d ∈ (sig e).declarations, bare d.attrs "injective" = false := by
    rw [declarations]; cases e <;> simp [syms] <;> decide
  have opposed : unopposed (sig e) = false := by rw [unopposed,sentences]; cases e <;> rfl
  have noBelow : ∀ i j, ¬ Below (sig e) i j := fun _ _ => flat e
  refine {
    presentation := fun _ _ _ => presentation e edges ch
    algebraic := algebraic e edges
    functionBoundAt := fun _ op _ _ => (full op).2
    totalBound := fun _ op _ _ _ => (full op).1
    ctorTotal := fun _ op _ _ => (full op).1
    ctorCount := fun _ op _ _ _ => full op
    functional := fun _ op _ _ _ => full op
    uniqueOutput := fun _ op _ _ _ => full op
    injective := fun _ _ dec mark => False.elim (Bool.false_ne_true ((none _ dec.1).symm.trans mark))
    constructorTotal := fun _ op _ => (full op).1
    monoAt := fun _ ⟨_,dec,mark,_⟩ _ => injective e edges (listed e dec mark)
    apartAt := ?_
    cover := by intro _ _ h; simp [mode,opposed] at h
    finite := by intro _ _ h; simp [mode] at h }
  intro u v l r _ _ ne same
  obtain ⟨_,du,mu⟩ := constructor_of_flat noBelow l
  obtain ⟨_,dv,mv⟩ := r.constructor noBelow
  exact disjoint e edges (listed e du mu) (listed e dv mv) ne same


theorem text (ch : Choice) (mode : ch Point.constructorMeaning.key = "constructors-unless-equated") :
    ModelsText standard (sig e) ch (fun _ => 50) (model edges) := by
  have inj : (model edges).InjectionLaws (sig e) :=
    ⟨fun _ _ h => False.elim (flat e h),fun _ _ h => False.elim (flat e h),
     fun _ _ _ h => False.elim (flat e h),fun _ _ h => False.elim (flat e h),
     fun _ _ _ h => False.elim (flat e h)⟩
  have index : HookIndex (sig e) := fun _ _ hit _ => lookup e hit
  have sep : Separation.Laws (sig e) ch (model edges) := by
    refine ⟨fun _ _ _ h => False.elim (flat e h),fun _ _ h => False.elim (flat e h),?_⟩
    intro d _ _ _ dec _ mark _ loose
    have mem := dec.1
    rw [declarations] at mem
    cases e
    · have off : (sig anywhere).axioms.any (fun g => hasOverload g.conventions) = false := by
        rw [axioms]; rfl
      simp [Separation.looseMember,off] at loose
    · simp [syms] at mem
      rcases mem with rfl|rfl|rfl <;> contradiction
    · simp [syms] at mem
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> first | contradiction | skip
      all_goals
        have hp : OverloadPolicy.family? (sig extended) "p" = none := by
          rw [OverloadPolicy.family?,axioms,origin,sentences]
          simp only [Signature.lookup_symbol]
          rfl
        have hq : OverloadPolicy.family? (sig extended) "q" = none := by
          rw [OverloadPolicy.family?,axioms,origin,sentences]
          simp only [Signature.lookup_symbol]
          rfl
        simp [Separation.looseMember,hp,hq] at loose
  exact {
    sorted := ⟨fun _ _ => ⟨(0:Nat),trivial⟩,fun _ _ _ _ _ _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
    sentences := fun g mem yes _ => EquationOrder.of_satisfies (written e edges g mem yes)
    aliases := fun d l r mem => False.elim (aliases e d l r mem)
    attributes := attributes e edges ch mode
    units := by
      intro _ mem
      have empty : Units.laws (sig e) = [] := by rw [Units.laws,declarations]; cases e <;> rfl
      rw [empty] at mem
      contradiction
    injections := inj
    builtin := Backend.runtime_preserves _ _ _ (absent e) index inj
    extra := ⟨trivial,{
      images := HookImages.absent (fun d _ => (absent e).impossible d)
      family := fun _ _ sub => False.elim (flat e sub)
      cycle := fun _ _ sub => False.elim (flat e sub)
      terms := fun _ _ sub => False.elim (flat e sub)
      localCover := by
        intro _ _ _ _ site
        have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp site).1).2
        rw [declarations] at all
        cases e <;> contradiction
      lookup := fun _ dom => False.elim ((absent e).impossible dom)
      partialMake := fun _ _ _ _ _ dom => False.elim ((absent e).impossible dom)
      generation := generation e edges ch
      separation := sep
      algebra := algebraic e edges
      conditional := fun _ _ _ _ _ _ _ _ _ _ dom => False.elim ((absent e).impossible dom) }⟩ }

theorem conditions :
    Presentation.active (sig e) = true ∧ Presentation.free (sig e) = true ∧
    (e ≠ extended → Presentation.covered (sig e) T = true) ∧
    (Point.finiteTerms.key,"generated") ∈ defaults ∧
    (Point.anywhereApart.key,"congruence-apart") ∈ defaults ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ defaults := by
  refine ⟨?_,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · simp only [Presentation.active,unopposed,Presentation.plainSorts,sentences,axioms]
    cases e <;> rfl
  · simp only [Presentation.free,Presentation.functionFamilies,Presentation.unambiguous,Presentation.proper,Presentation.freeShape,
      Presentation.inertUnit,Presentation.edges,OverloadPolicy.edges,axioms,declarations]
    cases e <;> rfl
  · intro orig
    simp only [Presentation.covered,Anywhere.completeAt,Presentation.unambiguous,Presentation.edges,
      OverloadPolicy.edges,axioms,declarations]
    cases e <;> first | contradiction | rfl

theorem active (orig : e ≠ extended) :
    Presentation.active (sig e) = true ∧ Presentation.free (sig e) = true ∧
    Presentation.covered (sig e) T = true ∧
    (Point.finiteTerms.key,"generated") ∈ defaults ∧
    (Point.anywhereApart.key,"congruence-apart") ∈ defaults ∧
    (Point.constructorMeaning.key,"constructors-unless-equated") ∈ defaults := by
  obtain ⟨on,free,cov,rest⟩ := conditions e
  exact ⟨on,free,cov orig,rest⟩

theorem realizes : P3 standard (exampleRequest e) := by
  obtain ⟨ch,ext,admissible⟩ := legal.has_assignment
  let w : Frame := ⟨standard,sig e,ch,model (fun _ _ _ => False),fun _ => 50⟩
  have static : GeneratedModel.staticRules (sig e) = true := by
    rw [GeneratedModel.staticRules,Signature.rules,axioms]
    cases e <;> rfl
  exact Frame.maximal_model (w := w) (GeneratedModel.static_iff.mp static) rfl rfl ext admissible
    (text e w.Transition ch (ext _ _ (conditions e).2.2.2.2.2))

theorem anywhere_root_class_apart_model : P3 standard (exampleRequest anywhere) ∧
    Anywhere.apart (sig anywhere) "Lblf" "Lbla" = true ∧
    Presentation.covered (sig anywhere) S = false ∧
    value (head "Lblf") [0] = 2 ∧ value (head "Lblf") [1] = 3 := by
  refine ⟨realizes anywhere,?_,?_,rfl,rfl⟩
  · rw [Anywhere.apart,axioms,declarations]; rfl
  · have off : Anywhere.completeAt (sig anywhere) S = false := by
      rw [Anywhere.completeAt,declarations,axioms]; rfl
    simp [Presentation.covered,off]

theorem recursiveLaws : P3 standard (exampleRequest recursive) ∧
    Algebra.marked (sig recursive) T join "comm" = true ∧
    Algebra.marked (sig recursive) T join "assoc" = true ∧
    Algebra.marked (sig recursive) T join "idem" = true ∧
    ∀ n, rank T n < rank T (value (head "Lblst") [n]) := by
  refine ⟨realizes recursive,?_,?_,?_,fun n => Nat.lt_succ_self (n+1)⟩
  all_goals simp only [Algebra.marked,Separation.opOK,declarations]; decide +kernel

theorem extendedLaws : P3 standard (exampleRequest extended) ∧
    Presentation.active (sig extended) = true ∧ Presentation.free (sig extended) = true ∧
    OverloadPolicy.edges (sig extended) = [("p","q")] ∧
    Presentation.inertConstructor (sig extended) inert = true ∧
    inert ∈ (sig extended).declarations ∧
    (Point.overload.key,"overload-equal") ∈ defaults ∧
    (Point.uncovered.key,"meet-closed-family") ∈ defaults := by
  refine ⟨realizes extended,(conditions extended).1,(conditions extended).2.1,?_,?_,?_,
    by decide +kernel,by decide +kernel⟩
  all_goals simp only [Presentation.inertConstructor,Presentation.freeShape,Presentation.inertUnit,
    Presentation.edges,OverloadPolicy.edges,axioms,declarations]; decide +kernel

end KoreLean.Models.AnywhereAlgebra
