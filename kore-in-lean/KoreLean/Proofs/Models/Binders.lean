import KoreLean.Proofs.Models.Base
import KoreLean.Proofs.Packet.Substitution

namespace KoreLean.Models.Binders
open Builtin Collections LibraryModel Substitution

def v := sort "V"
def mid := sort "E"
def body := sort "B"
def lam : SymbolDecl := ⟨"lam",[],[v,v],body,false,[mark "constructor",mark "binder"]⟩
def castDecl : SymbolDecl := ⟨"inj",["A","B"],[.var "A"],.var "B",false,[mark "sortInjection"]⟩
def sub : SymbolDecl := ⟨"sub",["S"],[body,item,item],body,true,
  [mark "function",CellCollection.hook one]⟩
def operation := sub.operation [body]
def edge (a b : KSort) : Formula :=
  let r := KSort.var "R"
  let x : Var := ⟨"X",b,false⟩
  ⟨["R"],.bind .ex r x (.cmp .eq b r (.var x)
    (.app (injection a b).head [.var ⟨"Y",a,false⟩])),[.app ⟨"subsort",[a,b]⟩ []]⟩
def ss : List Sentence :=
  [.sortDecl ⟨"V",[],true,[CellCollection.hook domain.hook]⟩,.sortDecl ⟨"B",[],false,[]⟩,
   .sortDecl ⟨"E",[],false,[]⟩,.sortDecl ⟨"SortKItem",[],false,[]⟩,
   .symbol lam,.symbol castDecl,.symbol sub,
   .ax (edge v mid),.ax (edge mid item),.ax (edge v item)]
def rs : Readings := [("substitution-variable-position","variable-last"),
  ("binder-middle-variable-position","variable-last"),("substitution-uncovered-argument","uncovered-no-value"),
  (Point.constructorMeaning.key,"constructors-unless-equated"),(Point.cardinality.key,"one-value")]
def lit (n : String) := Pat.dv v n
def absTerm (x y : String) := Pat.app (head "lam") [lit x,lit y]
def up (n : String) := Pat.app (injection v item).head [lit n]
def args (x : String) := [absTerm x "x",up "y",up "x"]
def x := request ss (.app operation.head (args "z")) rs
abbrev sig := x.signature

theorem sentences : sig.sentences = ss := by
  simp [sig,x,request,Request.signature,Signature.ofModule,Signature.sentences_ofSentences,
    Definition.scope,KModule.imports,ss]
theorem src : Source sig := Source.of_request (by rw [sentences]; rfl)
theorem axioms : sig.axioms = [edge v mid,edge mid item,edge v item] := by
  rw [Signature.axioms,sentences]; rfl
theorem decls : sig.declarations = [lam,castDecl,sub] := by rw [Signature.declarations,sentences]; rfl

def Pair (a b : KSort) : Prop := (a = v ∧ b = mid) ∨ (a = mid ∧ b = item) ∨ (a = v ∧ b = item)

theorem below {a b} (h : Below sig a b) : Pair a b := by
  induction h with
  | edge h =>
    obtain ⟨f,mem,s,t,atEdge,σ,_,rfl,rfl⟩ := h
    simp [axioms] at mem
    rcases mem with rfl|rfl|rfl <;> simp [edge,Formula.conventions,simplificationAttr] at atEdge
    all_goals obtain ⟨rfl,rfl⟩ := atEdge
    all_goals unfold Pair; first | exact .inl ⟨rfl,rfl⟩ | exact .inr (.inl ⟨rfl,rfl⟩) | exact .inr (.inr ⟨rfl,rfl⟩)
  | trans _ _ l r =>
    rcases l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases r with ⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩ <;> first | contradiction | exact .inr (.inr ⟨rfl,rfl⟩)

theorem belowEdge {a b} (h : Pair a b) : Below sig a b := by
  refine .edge ⟨edge a b,?_,a,b,.head _,(fun _ => v),?_,?_,?_⟩
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [axioms]
  · intro _ _
    rw [src.source,sentences,Signature.sortOK,v,sort,KSort.fold,Signature.lookup_sort]; rfl
  all_goals rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem edgeOfCast {a b} (h : writtenCast sig a b = true) : Pair a b := by
  simp [writtenCast,axioms,edge,injection] at h
  unfold Pair
  grind

def replace (x y u k : Pat) := if x == y || y != k then y else u

def eval : Head → List Pat → Option Pat
  | ⟨"inj",[_,b]⟩,[p] => if b == v then none else some p
  | ⟨"lam",[]⟩,ps => some (.app (head "lam") ps)
  | ⟨"sub",[_]⟩,[.app _ [x,y],u,k] => some (.app (head "lam") [x,replace x y u k])
  | _,_ => none

def model : Model where
  Val := Pat
  carrier s z := s = v → ∃ n, valid n = true ∧ lit n = z
  rel h xs z := eval h xs = some z
  token s n z := s = v ∧ valid n = true ∧ lit n = z
  step _ _ _ := False

theorem sorted : model.Sorted sig where
  nonempty := fun _ _ => ⟨lit "x",fun _ => ⟨"x",rfl,rfl⟩⟩
  tokens := fun _ t _ _ h _ => ⟨t,h.2⟩
  steps := fun _ _ _ h => False.elim h
  symbols := by
    rintro ⟨n,ts⟩ us _ prof _ xs _ z hit rfl
    unfold Signature.profile? at prof
    obtain ⟨d,found,rest⟩ := CheckedCall.bind_some prof
    obtain ⟨len,out⟩ := CheckedCall.guard_some rest
    have ⟨mem,name⟩ := src.lookup found
    change d.name = n at name
    subst n
    simp [decls] at mem
    rcases mem with rfl|rfl|rfl
    · have f : body = v := (Prod.mk.inj (Option.some.inj out)).2
      contradiction
    · change (2 == ts.length) = true at len
      have ⟨a,b,e⟩ : ∃ a b, ts = [a,b] := by
        match ts with
        | [a,b] => exact ⟨a,b,rfl⟩
        | [] | [_] | _::_::_::_ => simp at len
      subst ts
      have e : b = v := (Prod.mk.inj (Option.some.inj out)).2
      subst b
      change eval ⟨"inj",[a,v]⟩ xs = some z at hit
      simp [eval] at hit
      split at hit <;> simp_all
    · have f : body = v := (Prod.mk.inj (Option.some.inj out)).2
      contradiction

theorem cast {a b} (h : Pair a b) (p z : model.Val) :
    model.rel (injection a b).head [p] z ↔ p = z := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨Option.some.inj,congrArg some⟩

theorem castEq {a b p z} (h : Below sig a b) : model.Cast a b p z ↔ p = z := by
  have ne : a ≠ b := by
    rcases below h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  simp [Model.Cast,ne,cast (below h)]

theorem oneArg {a xs} (ty : model.TypedArgs [a] xs) : ∃ x, xs = [x] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨_,tail⟩ := ty
    cases xs <;> first | contradiction | exact ⟨x,rfl⟩

theorem ctor {f} (h : isConstructor sig f) : f = lam.operation [] := by
  obtain ⟨d,⟨mem,len,_,eq⟩,mark⟩ := h
  simp [decls] at mem
  rcases mem with rfl|rfl|rfl <;> first | contradiction | rwa [List.length_eq_zero_iff.mp len] at eq

theorem apartBody {a b} (h : Below sig a b) : (lam.operation []).result ≠ b := by
  rcases below h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem injections : model.InjectionLaws sig where
  written := by
    intro a b lt _
    constructor
    · intro xs ty
      obtain ⟨p,rfl⟩ := oneArg ty
      exact ⟨p,(cast (below lt) p p).mpr rfl⟩
    · intro _ _ _ _ l r
      exact Option.some.inj (l.symm.trans r)
  mono := by
    intro a b lt _ xs ys tx ty z l r
    obtain ⟨p,rfl⟩ := oneArg tx
    obtain ⟨q,rfl⟩ := oneArg ty
    rw [(cast (below lt) p z).mp l,(cast (below lt) q z).mp r]
  triangle := by
    intro a b c l r _ _ _ _ x z _
    simp [cast (below l),cast (below r),cast (below (.trans l r))]
  apartCtor := by
    rintro a b lt _ _ f out ⟨⟨d,hd,m,_⟩,_⟩ _
    exact False.elim (apartBody lt ((ctor ⟨d,hd,m⟩) ▸ out))
  overlap := by
    intro a b c l r _ p q z hp hq left right
    rw [castEq l] at left
    rw [castEq r] at right
    subst p q
    have cmp : a = b ∨ Below sig a b ∨ Below sig b a := by
      rcases below l with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases below r with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;>
        first | contradiction | exact .inl rfl | exact .inr (.inl (belowEdge (.inl ⟨rfl,rfl⟩))) |
          exact .inr (.inr (belowEdge (.inl ⟨rfl,rfl⟩)))
    rcases cmp with rfl|ab|ba
    · exact ⟨_,z,.inl rfl,.inl rfl,hp,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,z,.inl rfl,.inr ab,hp,.inl ⟨rfl,rfl⟩,(castEq ab).mpr rfl⟩
    · exact ⟨_,z,.inr ba,.inl rfl,hq,(castEq ba).mpr rfl,.inl ⟨rfl,rfl⟩⟩

theorem only {s k} (hit : domainName? sig s = some k) : s = v ∧ k = domain.hook := by
  match s with
  | .app _ [] =>
    rw [domainName?] at hit
    obtain ⟨_,found,rest⟩ := CheckedCall.bind_some hit
    obtain ⟨_,attr⟩ := CheckedCall.guard_some rest
    obtain ⟨mem,rfl⟩ := src.declaredSort found
    simp [sentences,ss] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> first | contradiction | exact ⟨rfl,(Option.some.inj attr).symm⟩
  | .app _ (_::_) | .var _ => contradiction

theorem dom : domainName? sig v = some domain.hook := by
  rw [src.source,sentences,v,sort,domainName?,Signature.lookup_sort]; rfl

def representation : Representation domain model v where
  encode t := lit t.val
  injective := by
    intro x y eq
    exact Subtype.ext (Pat.dv.inj eq).2
  carrier := fun z => ⟨fun h => by
    obtain ⟨n,hn,eq⟩ := h rfl
    exact ⟨⟨n,hn⟩,eq⟩, fun ⟨t,eq⟩ _ => ⟨_,t.property,eq⟩⟩
  tokens := by
    intro t _ z
    change (v = v ∧ valid t = true ∧ lit t = z) ↔ ∃ a : {s // valid s}, t = a.val ∧ lit a.val = z
    exact ⟨fun h => ⟨⟨t,h.2.1⟩,rfl,h.2.2⟩,fun ⟨a,e,h⟩ => e ▸ ⟨rfl,a.property,h⟩⟩

theorem names {h ts s k} (n : Named sig h ts s k) (len : h.sorts = [s]) :
    h = operation.head ∧ ts = [body,item,item] ∧ s = body ∧ k = one := by
  obtain ⟨d,⟨mem,_,_,eq⟩,hk⟩ := n
  simp [decls] at mem
  rcases mem with rfl|rfl|rfl <;> try contradiction
  change Operation.mk h ts s = sub.operation h.sorts at eq
  rw [len] at eq
  have e : s = body := (Operation.mk.inj eq).2.2
  subst s
  exact ⟨(Operation.mk.inj eq).1,(Operation.mk.inj eq).2.1,rfl,(Option.some.inj hk).symm⟩

theorem onlyKey {h ts s k} (n : Named sig h ts s k) : k = one := by
  obtain ⟨d,⟨mem,_⟩,hk⟩ := n
  simp [decls] at mem
  rcases mem with rfl|rfl|rfl <;> first | contradiction | exact (Option.some.inj hk).symm

abbrev read (r : Readings) := walk? r sig (edges sig)
abbrev Checked (s : KSort) (p : Pat) := sig.result? p = some s ∧ p.every (P1.nodeOK sig []) = true

theorem shape {r p w s} (ok : read r p = some w) (ty : Checked s p) :
    (s = v ∧ ∃ n, valid n = true ∧ p = lit n) ∨
    (s = body ∧ ∃ u t, p = .app (head "lam") [u,t] ∧ Checked v u ∧ Checked v t ∧
      (read r u).isSome ∧ (read r t).isSome) ∨
    (∃ a q, Pair a s ∧ p = .app (injection a s).head [q] ∧ canonical p ∧
      Checked a q ∧ (read r q).isSome) := by
  cases p with
  | dv s' t =>
    have eq : s' = s := Option.some.inj ty.1
    subst s'
    simp only [read,walk?,Pat.fold,walkNode,List.mapM_nil,pure_bind] at ok
    split at ok
    next h =>
      obtain ⟨d,val⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨rfl,_⟩ := only (eq_of_beq d)
      exact .inl ⟨rfl,t,val,rfl⟩
    next =>
      cases e : domainName? sig s with
      | none => rw [e] at ok; contradiction
      | some k =>
        have t := (only e).2
        subst k
        rw [e] at ok
        contradiction
  | app h ps =>
    obtain ⟨ts,prof,_,args,kids⟩ := P1.checked_app ty.2 ty.1
    rw [read,walk?,Pat.fold,walkNode] at ok
    obtain ⟨cs,children,ok⟩ := CheckedCall.bind_some ok
    dsimp only at ok
    split at ok
    next a b q _ _ =>
      obtain ⟨yes,_⟩ := CheckedCall.guard_some ok
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨⟨⟨⟨can,_⟩,_⟩,wr⟩,pf⟩ := yes
      rw [pf] at prof
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj prof)
      refine .inr (.inr ⟨a,q,edgeOfCast wr,rfl,can,⟨(P1.checked_args_cons args).1,kids _ (.head _)⟩,?_⟩)
      change (read r q :: []).mapM id = _ at children
      cases hit : read r q <;> simp [hit] at children ⊢
    next n _ _ =>
      obtain ⟨d,found,ok⟩ := CheckedCall.bind_some ok
      obtain ⟨yes,_⟩ := CheckedCall.guard_some ok
      have ⟨mem,name⟩ := src.lookup found
      simp only [Bool.and_eq_true] at yes
      have mark := yes.1.1.1.1.1
      simp [decls] at mem
      rcases mem with rfl|rfl|rfl <;> try contradiction
      subst n
      simp [Signature.profile?,found] at prof
      change some ([v,v],body) = some (ts,s) at prof
      cases prof
      match ps with
      | [u,t] =>
        obtain ⟨uTy,tail⟩ := P1.checked_args_cons args
        refine .inr (.inl ⟨rfl,u,t,rfl,⟨uTy,kids _ (.head _)⟩,
          ⟨(P1.checked_args_cons tail).1,kids _ (.tail _ (.head _))⟩,?_⟩)
        change [read r u,read r t].mapM id = _ at children
        cases hu : read r u <;> cases ht : read r t <;> simp [hu,ht] at children ⊢
      | [] | [_] | _::_::_::_ => simp [P1.argumentsOK] at args
    next => contradiction
  | _ => simp [read,walk?,Pat.fold,walkNode] at ok

theorem variableTerm {r p} (ok : (read r p).isSome) (ty : Checked v p) :
    ∃ n, valid n = true ∧ p = lit n := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  rcases shape hit ty with ⟨_,h⟩|⟨bad,_⟩|⟨_,_,⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩,_⟩ <;> first | contradiction | exact h

theorem itemTerm {r p} (ok : (read r p).isSome) (ty : Checked item p) :
    ∃ n, valid n = true ∧ p = up n := by
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp ok
  rcases shape hit ty with ⟨bad,_⟩|⟨bad,_⟩|⟨a,q,pair,rfl,can,qt,child⟩ <;> try contradiction
  rcases pair with ⟨_,bad⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · contradiction
  · obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp child
    rcases shape h qt with ⟨bad,_⟩|⟨bad,_⟩|⟨_,_,_,rfl,_⟩ <;> contradiction
  · obtain ⟨n,hn,rfl⟩ := variableTerm child qt
    exact ⟨n,hn,rfl⟩

theorem binderTerm {r p w} (ok : read r p = some w) (ty : Checked body p) :
    ∃ x y, valid x = true ∧ valid y = true ∧ p = absTerm x y := by
  rcases shape ok ty with ⟨bad,_⟩|⟨_,u,t,rfl,ut,tt,hu,ht⟩|⟨_,_,⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩,_⟩ <;> try contradiction
  obtain ⟨x,hx,rfl⟩ := variableTerm hu ut
  obtain ⟨y,hy,rfl⟩ := variableTerm ht tt
  exact ⟨x,y,hx,hy,rfl⟩

theorem entryTerms {r k z e} (ok : entry? r sig (edges sig) (k,z) = some e)
    (kt : Checked item k) (zt : Checked item z) :
    ∃ u l, valid u = true ∧ valid l = true ∧ z = up u ∧ k = up l ∧ e = ⟨(v,l),up u,[(v,u)]⟩ := by
  unfold entry? at ok
  dsimp only at ok
  split at ok
  next =>
    obtain ⟨_,rest⟩ := CheckedCall.guard_some ok
    obtain ⟨w,h,rest⟩ := CheckedCall.bind_some rest
    obtain ⟨t,ht,out⟩ := CheckedCall.bind_some rest
    obtain ⟨l,hl,eq⟩ := itemTerm (Option.isSome_iff_exists.mpr ⟨w,h⟩) kt
    obtain ⟨u,hu,rfl⟩ := itemTerm (Option.isSome_iff_exists.mpr ⟨t,ht⟩) zt
    unfold up at eq
    cases eq
    refine ⟨u,_,hu,hl,rfl,rfl,?_⟩
    have test : kvar sig v u = true := by simp [kvar,dom,hu]
    simp only [up,lit,injection,walk?,Pat.fold,Pat.foldList,walkNode,List.mapM_cons,List.mapM_nil,
      pure_bind,test,ite_true,beq_self_eq_true,Bool.true_and] at ht
    obtain ⟨_,_,rest⟩ := CheckedCall.bind_some ht
    obtain ⟨_,eq⟩ := CheckedCall.guard_some rest
    cases eq
    cases out
    rfl
  next => contradiction

def binding (x y : String) := binder (head "lam") (v,x) [] (occurrence (edges sig) (v,y) v (lit y))

theorem lamFound : sig.symbols["lam"]? = some lam := by
  rw [src.source,sentences,Signature.lookup_symbol]; rfl

theorem lamWalk {r x y w} (hx : valid x) (hy : valid y)
    (ok : read r (absTerm x y) = some w) : w = binding x y := by
  have tx : kvar sig v x = true := by simp [kvar,dom,hx]
  have ty : kvar sig v y = true := by simp [kvar,dom,hy]
  simp only [read,absTerm,head,lit,walk?,Pat.fold,Pat.foldList,walkNode,List.mapM_cons,
    List.mapM_nil,id_eq,pure_bind,tx,ty,ite_true,lamFound] at ok
  obtain ⟨_,out⟩ := CheckedCall.guard_some ok
  change (do guard (kvar sig v x = true); pure (binding x y)) = some w at out
  obtain ⟨_,out⟩ := CheckedCall.guard_some out
  exact (Option.some.inj out).symm

theorem action (x y u l : String) :
    (binding x y).apply [⟨(v,l),up u,[(v,u)]⟩] [] =
      if x == y || y != l then .term (absTerm x y)
      else if u == x then .capture else .term (absTerm x u) := by
  by_cases xy : x = y
  · subst y
    simp [binding,binder,occurrence,wrap,absTerm,lit]
  by_cases yl : y = l
  · subst l
    by_cases ux : u = x
    · subst u; simp [binding,binder,occurrence,wrap,up,lit,injection,place,show v ≠ item by decide,xy,Ne.symm xy]
    · simp [binding,binder,occurrence,wrap,absTerm,up,lit,injection,place,show v ≠ item by decide,xy,Ne.symm xy,ux]
  · simp [binding,binder,occurrence,wrap,absTerm,lit,xy,Ne.symm xy,yl,Ne.symm yl]

variable {ρ : Valuation model}
theorem variableValue {n} (ok : valid n) : Value model ρ (lit n) (lit n) := by
  intro y
  rw [lit,Model.denotes,Model.denote,KSort.subst_id]
  exact ⟨fun h => h.2.2,fun h => ⟨rfl,ok,h⟩⟩

theorem itemValue {n} (ok : valid n) : Value model ρ (up n) (lit n) :=
  fun z => ((variableValue ok).unary _ z).trans (cast (.inr (.inr ⟨rfl,rfl⟩)) _ _)

theorem binderValue {x y} (hx : valid x) (hy : valid y) : Value model ρ (absTerm x y) (absTerm x y) :=
  fun z => ((variableValue hx).binary (variableValue hy) _ z).trans ⟨Option.some.inj,congrArg some⟩

theorem meaning {x y u l} (hx : valid x) (hy : valid y) (hu : valid u) (hl : valid l) :
    Effect model ρ operation.head [absTerm x y,up u,up l]
      ((binding x y).apply [⟨(v,l),up u,[(v,u)]⟩] []) := by
  have tuple : ∀ ys, model.denoteArgs KSort.var ρ [absTerm x y,up u,up l] ys ↔
      ys = [absTerm x y,lit u,lit l] := by
    intro ys
    simp only [Model.denoteArgs]
    constructor
    · rintro ⟨i,_,rfl,hi,j,_,rfl,hj,k,_,rfl,hk,rfl⟩
      rw [← (binderValue (ρ := ρ) hx hy i).mp hi,← (itemValue (ρ := ρ) hu j).mp hj,
        ← (itemValue (ρ := ρ) hl k).mp hk]
      rfl
    · rintro rfl
      exact ⟨_,_,rfl,(binderValue hx hy _).mpr rfl,_,_,rfl,(itemValue hu _).mpr rfl,
        _,_,rfl,(itemValue hl _).mpr rfl,rfl⟩
  have rel : ∀ z, model.rel operation.head [absTerm x y,lit u,lit l] z ↔
      z = (if x == y || y != l then absTerm x y else absTerm x u) := by
    intro z
    change Pat at z
    change some (Pat.app (head "lam") [lit x,replace (lit x) (lit y) (lit u) (lit l)]) = some z ↔ _
    simp [replace,lit,absTerm]
    split <;> exact eq_comm
  rw [action]
  split
  next h =>
    rw [ite_eq_left h] at rel
    exact ⟨_,tuple,_,rel,fun p eq z => by cases eq; exact (binderValue hx hy z).trans eq_comm⟩
  next h =>
    rw [ite_eq_right h] at rel
    split
    · exact ⟨_,tuple,_,rel,fun p eq => by contradiction⟩
    · exact ⟨_,tuple,_,rel,fun p eq z => by cases eq; exact (binderValue hx hu z).trans eq_comm⟩

theorem subst (c : Choice) : Substitution.Laws sig c model where
  tokens := by
    intro s _ hit
    rw [(only hit).1]
    exact ⟨representation⟩
  substitution := by
    intro _ _ _ h ts s k named ps ok profile r _ answer g _ ρ
    simp only [ready,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨len,_⟩,_⟩,_⟩,nodes⟩ := ok
    obtain ⟨rfl,rfl,rfl,key⟩ := names named len
    cases g with
    | single p z =>
      simp only [List.map_cons,List.cons.injEq,List.all_cons,Bool.and_eq_true] at profile nodes
      obtain ⟨x,y,hx,hy,rfl⟩ := binderTerm p ⟨profile.1,nodes.1⟩
      obtain ⟨u,l,hu,hl,rfl,rfl,rfl⟩ :=
        entryTerms z ⟨profile.2.2.1,nodes.2.2.1⟩ ⟨profile.2.1,nodes.2.1⟩
      rw [lamWalk hx hy p]
      exact meaning hx hy hu hl
    | unusedKey test _ =>
      unfold unused at test
      split at test
      next =>
        simp only [Bool.and_eq_true,beq_iff_eq] at test
        have bad := edgeOfCast test.1.1.1.2
        rcases bad with ⟨_,bad⟩|⟨_,bad⟩|⟨_,bad⟩ <;> contradiction
      next => contradiction
    | wrong bad ok =>
      simp only [List.map_cons,List.cons.injEq,List.all_cons,Bool.and_eq_true] at profile nodes
      obtain ⟨l,_,rfl⟩ := itemTerm ok ⟨profile.2.2.1,nodes.2.2.1⟩
      have mem : v ∈ variables sig := by
        rw [variables,sentences]
        exact List.mem_filterMap.mpr ⟨.sortDecl ⟨"V",[],true,[CellCollection.hook domain.hook]⟩,
          .head _,by change (if domainName? sig v == some domain.hook then some v else none) = _; rw [dom]; rfl⟩
      rw [up,injection,apart] at bad
      have no := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bad).2 v mem
      rw [edges,axioms] at no
      contradiction

theorem satisfied {a b} (pair : Pair a b) : model.Satisfies sig (edge a b) := by
  intro s out σ _ ρ _ z hz
  obtain rfl : KSort.var "R" = s := Option.some.inj out
  have ga : a.subst σ = a := by rcases pair with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> rfl
  have gb : b.subst σ = b := by rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  let y : Var := ⟨"Y",a,false⟩
  refine ⟨ρ.elem y,?_,hz,?_⟩
  · rw [gb]
    intro eq
    rcases pair with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> contradiction
  · intro w
    rw [Model.app_unary]
    have eq : (injection a b).head.subst σ = (injection a b).head := by
      simp [injection,Head.subst,KSort.substList,ga,gb]
    rw [eq]
    simp [Model.denote,Valuation.put,y,cast pair]
    exact eq_comm

theorem attributes {c : Choice} (ext : ExtendsReadings c rs) : AttributeLaws sig c model := by
  refine src.attributes (by rw [ext _ "constructors-unless-equated" (by decide)]; decide)
    (fun _ _ => by rw [unopposed,sentences]; rfl)
    (fun _ _ _ _ l r => Option.some.inj (l.symm.trans r)) ?_
    (fun _ _ l r => by rw [ctor l,ctor r]) ?_
  · intro f h
    rw [ctor h]
    refine ⟨⟨fun xs _ => ⟨Pat.app (head "lam") xs,rfl⟩,
      fun _ _ _ _ l r => Option.some.inj (l.symm.trans r)⟩,?_⟩
    intro xs ys _ _ z l r
    exact (Pat.app.inj (Option.some.inj (l.trans r.symm))).2
  · rintro f _ site ⟨_,_,_,lt,_,_,rfl⟩
    rw [ctor site]
    exact apartBody lt

theorem hooks (c : Choice) : Backend.runtime.hooks sig c model :=
  src.hooks injections ⟨subst c,World.Laws.absent (fun n h =>
    (by decide : one ∉ World.keys) ((onlyKey n) ▸ h)),fun _ _ _ n => nomatch onlyKey n⟩
    ((src.profile model).float (fun _ h => nomatch (only h).2))
    (fun _ h => nomatch (only h).2) (fun _ h => nomatch (only h).2)

set_option maxRecDepth 4096 in
theorem realizes : P3 standard x := by
  have ok : Registry.accepts Registry.parameters rs = true := by decide +kernel
  obtain ⟨c,ext,admissible⟩ := (Registry.accepts_iff.mp ok).has_assignment
  refine src.realizes (x := x) ext admissible sorted (attributes ext) injections (hooks c) ?_ (fun _ _ _ h => h)
  intro f mem
  simp [axioms] at mem
  rcases mem with rfl|rfl|rfl
  · exact satisfied (.inl ⟨rfl,rfl⟩)
  · exact satisfied (.inr (.inl ⟨rfl,rfl⟩))
  · exact satisfied (.inr (.inr ⟨rfl,rfl⟩))

theorem named : Named sig operation.head [body,item,item] body one :=
  ⟨sub,⟨by simp [decls],rfl,by
    change sig.sortOK [] body && true = true
    rw [src.source,sentences,Signature.sortOK,body,sort,KSort.fold,Signature.lookup_sort]; rfl,rfl⟩,rfl⟩

theorem readyCall (n : String) :
    ready sig operation.head body (args n) = true ∧
    (args n).map sig.result? = [body,item,item].map some := by
  rw [src.source,sentences]
  simp only [ready,operation,sub,SymbolDecl.operation,args,absTerm,up,lit,injection,head,
    Pat.every,Pat.fold,Pat.foldList,List.all_cons,List.all_nil,List.map_cons,P1.nodeOK,Pat.localSorts,
    Pat.annotatedSort?,Signature.profile?,Signature.result?,Signature.sortOK,P1.argumentsOK,
    item,body,v,sort,KSort.fold,KSort.foldList,Signature.lookup_sort,Signature.lookup_symbol,
    uniqueInjection,edges,Signature.axioms,Signature.declarations,Signature.sentences_ofSentences]
  exact ⟨rfl,rfl⟩

theorem readsUp {n} (h : valid n) :
    read rs (up n) = some (occurrence (edges sig) (v,n) item (up n)) := by
  have t : kvar sig v n = true := by simp [kvar,dom,h]
  have castOK : sig.profile? (injection v item).head = some ([v],item) := by
    rw [Signature.profile?,src.source,sentences,injection,Signature.lookup_symbol]; rfl
  simp only [read,up,lit,injection,walk?,Pat.fold,Pat.foldList,walkNode,List.mapM_cons,List.mapM_nil,
    pure_bind,t,ite_true,beq_self_eq_true,Bool.true_and]
  rw [show sig.profile? ⟨"inj",[v,item]⟩ = _ from castOK,edges,writtenCast,axioms]
  rfl

theorem active {n} (hn : valid n) (fresh : "y" ≠ n) :
    Graph rs sig (edges sig) body one [body,item,item] (args n)
      (.term (absTerm n (if n == "x" then "x" else "y"))) := by
  have h : read rs (absTerm n "x") = some (binding n "x") := by
    have t : kvar sig v n = true := by simp [kvar,dom,hn]
    have u : kvar sig v "x" = true := by rw [kvar,dom]; rfl
    simp only [read,absTerm,head,lit,walk?,Pat.fold,Pat.foldList,walkNode,List.mapM_cons,
      List.mapM_nil,id_eq,pure_bind,t,u,ite_true,lamFound,decls]
    change (do guard (kvar sig v n = true); pure (binding n "x")) = some _
    rw [t]; rfl
  have e : entry? rs sig (edges sig) (up "x",up "y") = some ⟨(v,"x"),up "y",[(v,"y")]⟩ := by
    have first := readsUp (n := "x") rfl
    have second := readsUp (n := "y") rfl
    unfold read up lit injection at first second
    simp only [entry?,up,injection,lit,first,second,kvar,dom]
    rfl
  have g := Graph.single (s := body) h e
  rw [action] at g
  split <;> rename_i eq <;> simp [eq,fresh] at g <;> exact g

theorem coherent (n : String) (ok : valid n) (ρ : Valuation model) :
    model.denotes ρ (up n) = model.denotes ρ
      (.app (injection mid item).head [.app (injection v mid).head [lit n]]) := by
  funext z
  apply propext
  have f : Value model ρ (.app (injection v mid).head [lit n]) (lit n) :=
    fun j => ((variableValue ok).unary _ j).trans (cast (.inl ⟨rfl,rfl⟩) _ _)
  exact (itemValue ok z).trans ((f.unary _ z).trans (cast (.inr (.inl ⟨rfl,rfl⟩)) _ _)).symm

end KoreLean.Models.Binders
