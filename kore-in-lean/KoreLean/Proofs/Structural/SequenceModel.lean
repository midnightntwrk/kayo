import KoreLean.Proofs.Structural.FreeFacts
import KoreLean.Proofs.Diagnostic.Unwritten

namespace KoreLean.Rulings.FreePart
open Builtin Collections

variable {q : FreePart} {x : Request}

def writableValue (q : FreePart) (s : KSort) (z : Nat) :=
  (s = q.list → z ≠ 0) ∧ (s = q.mid → z ≠ (if q.direct then q.target else q.embed 0)) ∧ (s = q.state → z ≠ q.target)

theorem token (h : Checked q x) (s : KSort) (a : Nat) (hit : ∃ t, q.model.token s t a) :
    q.writableValue s a := by
  have p : q.plain s = true := by
    obtain ⟨t,⟨rfl,_⟩|⟨flag,_⟩⟩ := hit
    · exact h.numFree
    · have f := h.flagFree
      rw [flag] at f
      exact f
  simp [plain] at p
  simp [writableValue,p]

theorem embed_ne {a : Nat} (nz : a ≠ 0) : q.embed a ≠ q.embed 0 := by
  unfold embed
  split <;> cases q.direct <;> simp_all

theorem step (h : Checked q x) (f : Operation)
    (write : ∃ d, Declared x.signature d f ∧ f.head ≠ ⟨q.make,[]⟩)
    (xs : List Nat) (typed : q.model.TypedArgs f.args xs)
    (kids : ∀ pair ∈ f.args.zip xs, q.writableValue pair.1 pair.2)
    (z : Nat) (rel : q.model.rel f.head xs z) : q.writableValue f.result z := by
  obtain ⟨d,decl,key⟩ := write
  obtain ⟨name,args,out⟩ := op h decl
  obtain ⟨_,_,_,_,mk,_,_,state,mid,list⟩ := marksOf h decl.1
  have length := len typed
  change q.output f.head.name xs = some z at rel
  rw [name] at rel
  rw [args] at length kids
  rw [out]
  refine ⟨?_,?_⟩
  · intro same
    rcases list same with e|⟨mem,one⟩|⟨nil,one,_⟩
    · have nil := List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [(mk e).1]; rfl))
      exact False.elim (key (by rw [← name.trans e, ← nil]))
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (length.trans one)
      cases Option.some.inj rel
      rw [elem h mem,Held.pack]
      exact Nat.succ_ne_zero _
    · rw [nil] at length
      obtain rfl := List.length_eq_zero_iff.mp length
      cases Option.some.inj rel
      simp [tag,one]
  have middle : d.result = q.mid → z ≠ (if q.direct then q.target else q.embed 0) := by
    intro same
    rcases mid same with ⟨n,⟨sib,l⟩|⟨di,sib,l⟩⟩|⟨l,base⟩
    · rw [l] at length kids
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp length
      cases Option.some.inj rel
      rw [n,inner_eq h]
      cases di : q.direct <;> simpa [target,sib,di] using (show q.embed a ≠ q.embed 0 from embed_ne ((kids (q.list,a) (.head _)).1 rfl))
    · rw [l] at length kids
      obtain ⟨a,b,rfl⟩ := two length
      obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp sib
      simp [output,n,h.im] at rel
      intro same
      simp [di,target,eq,← rel] at same
      exact (kids (q.list,a) (.head _)).1 rfl (Held.inject same).1
    · rw [l] at length
      obtain rfl := List.length_eq_zero_iff.mp length
      cases Option.some.inj rel
      by_cases di : q.direct = true
      · simp [di,tag,base (.inr di),Ne.symm (target_ne h)]
      · by_cases small : q.flag.isSome = true
        · simp [tag,base (.inl small),embed,small,di]
        · unfold tag; split <;> simp [embed,di,small]
  refine ⟨middle,?_⟩
  · intro same
    by_cases di : q.direct = true
    · simpa [di] using middle (same.trans (directFacts h di).1.symm)
    have no : q.sibling = none := by
      have ok := h.sibling
      cases e : q.sibling <;> simp_all
    simp only [target,no,ite_eq_right di]
    rcases state same (Bool.eq_false_iff.mpr di) with ⟨n,l⟩|l
    · rw [l] at length kids
      obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp length
      cases Option.some.inj rel
      rw [n,unary,ite_eq_left (by rfl)]
      have diff := (kids (q.mid,a) (.head _)).2.1 rfl
      rw [ite_eq_right di] at diff
      exact fun e => diff (Nat.succ.inj e)
    · rw [l] at length
      obtain rfl := List.length_eq_zero_iff.mp length
      cases Option.some.inj rel
      unfold tag embed
      split <;> split <;> simp

theorem excludes (h : Checked q x) :
    ¬ q.model.Generated (fun f => ∃ d, Declared x.signature d f ∧
      f.head ≠ ⟨q.make,[]⟩) (fun s a => ∃ t, q.model.token s t a)
        q.state q.target := by
  intro built
  exact (built q.writableValue (token h) (step h)).2.2 rfl rfl

theorem witness (priority : Choice → Formula → Option Nat) (rules : Judgments) (valid : P1.Answerable x)
    (s id p call) (ok : (find? x s id (Unwritten.holder s) p call).isSome = true) :
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).FreeFinal x id "empty" (Unwritten.holder s) p call := by
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨yes,eq⟩ := Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp found).2
  obtain ⟨h,ty,_,rfl,rfl⟩ := checked valid yes
  obtain ⟨c,ext,legal⟩ := (Registry.accepts_iff.mp h.accepts).has_assignment
  refine ⟨_,realizes priority h ext legal,q.state,h.ty,q.val,val_sorted,(0:Nat),q.target,
    ?_,?_,?_,⟨q.make,[]⟩,_,eq_of_beq eq,excludes h⟩
  · change Stated _ _ _ _ _
    rw [ty]
    refine .inr (.inl ⟨rfl,rfl,fun _ => by decide,h.list,⟨_,_,h.make,h.num⟩,?_⟩)
    exact fun _ _ k dom ri b _ z => made h k dom ri 0 (by decide) b z
  · apply wrap_denote h
    simp [frame,Model.denote,Unwritten.holder,Valuation.put]
  · refine ⟨⟨(0:Nat),?_,.cons ⟨rfl,rfl,rfl⟩ (.refl _)⟩,?_⟩
    · rw [h.start]; exact (left h _ _ _).mpr rfl
    · rintro r ⟨σ,ρ,hm,_⟩
      have mem : r ∈ x.signature.rules := hm.1
      rw [h.rules] at mem
      cases List.mem_singleton.mp mem
      exact target_ne h ((left h σ ρ _).mp hm.2.2.2.2)

end KoreLean.Rulings.FreePart

namespace KoreLean.Rulings.FreeSequence
open Builtin Collections

variable {x : Request} {q : FreeSequence} {c : Choice}

structure Checked (q : FreeSequence) (x : Request) : Prop where
  start : x.start = q.rule.lhs
  rules : x.signature.rules = [q.rule]
  ty : x.signature.result? x.start = some q.state
  ground : q.state.ground = true
  input : q.input.ground = true
  si : q.state ≠ item
  sk : q.state ≠ World.k
  sn : q.state ≠ q.input
  nk : q.input ≠ World.k
  ws : q.wrap ≠ q.start
  wa : q.wrap ≠ q.arg
  wf : q.wrap ≠ q.free
  wi : q.wrap ≠ "inj"
  sa : q.start ≠ q.arg
  af : q.arg ≠ q.free
  sf : q.start ≠ q.free
  fi : q.free ≠ "inj"
  all : x.signature.sentences.all q.profile = true
  marked : q.constructors.all (mark x.signature) = true
  opposed : unopposed x.signature = false
  ctor : (Point.constructorMeaning.key,"constructors-unless-equated") ∈ x.readings
  accepts : Registry.accepts Registry.parameters x.readings = true
  ok : x.signature.sortOK [] World.k = true
  named : Named x.signature ⟨q.free,[]⟩ [q.input] World.k "FFI.free"
  fn : World.functionHead x.signature ⟨q.free,[]⟩ = true
  writer : World.writer x.signature = false
  presents : ∃ V, x.signature.Presents V

theorem checked (valid : P1.Answerable x) {s id p call}
    (yes : q.checks x s id (Unwritten.holder s) p call = true) :
    Checked q x ∧ s = World.k ∧ id = ffiFree ∧ p = Loose.app q.wrap (.var (Unwritten.holder s)) ∧
      call = q.call := by
  unfold checks at yes
  obtain ⟨rfl,_,id',shape,site,a,b,d,e,f,g,i,j,k,l,m,n,o,r,t,u,w,y,z,A,B,C,D,E,F,G⟩ :=
    of_decide_eq_true yes
  exact ⟨⟨a,b,d,e,f,g,i,j,k,l,m,n,o,r,t,u,w,y,z,A,B,C,D,named_sound E,F,G,_,valid.1.requestPresents x⟩,
    rfl,id',shape,site⟩

def active (q : FreeSequence) (h : Head) :=
  h.name = q.start ∨ h.name = q.arg ∨ h.name = q.wrap ∨ h.name = q.free ∨
    h = (injection q.input item).head

def output (q : FreeSequence) (n : String) := n == q.wrap

/-- Only the state carrier needs two points. The initial constant denotes
    false and the wrapper denotes true. The sole sequence element can be
    reached through the free operation, which is excluded from the writers. -/
abbrev model (q : FreeSequence) : Model where
  Val := Bool
  carrier s z := z = false ∨ s = q.state
  rel h _ z := q.active h ∧ q.output h.name = z
  token _ _ _ := False
  step s a b := s = q.state ∧ a = false ∧ b = true

theorem noAlias (h : Checked q x) (d l r) : Sentence.aliasDecl d l r ∉ x.signature.sentences :=
  fun mem => Bool.false_ne_true (List.all_eq_true.mp h.all _ mem)

theorem lookup (h : Checked q x) {n d} (found : x.signature.symbols[n]? = some d) :
    d ∈ x.signature.declarations ∧ d.name = n := by
  obtain ⟨_,pr⟩ := h.presents
  obtain ⟨source,name⟩ := (pr.symbol _ _).mp found
  rcases source with sym | ⟨l,r,alias⟩
  · exact ⟨Signature.mem_declarations.mpr ((pr.text _).mpr sym),name⟩
  · exact False.elim (noAlias h _ _ _ ((pr.text _).mpr alias))

theorem index (h : Checked q x) : HookIndex x.signature := fun _ _ ok _ => lookup h ok

theorem sentence (h : Checked q x) {f : Formula} (mem : f ∈ x.signature.axioms) :
    hasOverload f.conventions = false ∧
    (subPairs f).all (fun p => p == (q.input,item) && q.input != item) = true ∧
    (asserted f = true → q.law f.body = true) :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_axioms.mp mem))

theorem edge (h : Checked q x) {a b} (below : Below x.signature a b) :
    a = q.input ∧ b = item ∧ q.input ≠ item := by
  induction below with
  | trans _ _ l r => exact ⟨l.1,r.2⟩
  | edge e =>
    obtain ⟨f,mem,s,t,attr,σ,_,rfl,rfl⟩ := e
    have pair : (s,t) ∈ subPairs f := List.mem_filterMap.mpr ⟨_,attr,rfl⟩
    have check := List.all_eq_true.mp (sentence h mem).2.1 _ pair
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Prod.mk.injEq] at check
    obtain ⟨⟨rfl,rfl⟩,ne⟩ := check
    exact ⟨KSort.subst_ground σ _ h.input,rfl,ne⟩

theorem allowed (h : Checked q x) {d} (mem : d ∈ x.signature.declarations) : q.Allowed d :=
  of_decide_eq_true (List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem))

abbrev Required (q : FreeSequence) (d : SymbolDecl) :=
  bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true ∨
  d.name = q.wrap ∨ d.name = q.start ∨ d.name = q.arg ∨ bare d.attrs "total" = true ∨
  bare d.attrs "functional" = true ∨ constructorTerm d = true

theorem member (h : Checked q x) {d} (mem : d ∈ x.signature.declarations)
    (req : q.Required d) : d.params = [] ∧ d.operation [] ∈ q.constructors := by
  obtain ⟨nil,test⟩ := (allowed h mem).2.2.2.2.1 req
  obtain ⟨op,m,eq⟩ := List.any_eq_true.mp test
  exact ⟨nil,(of_decide_eq_true eq).symm ▸ m⟩

theorem shape (h : Checked q x) {d f} (decl : Declared x.signature d f)
    (req : q.Required d) : f ∈ q.constructors := by
  obtain ⟨nil,m⟩ := member h decl.1 req
  have empty := List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [nil]; rfl))
  rw [decl.2.2.2,empty]
  exact m

theorem marked (h : Checked q x) {f} (m : f ∈ q.constructors) :
    ∃ d, Declared x.signature d f ∧ stableConstructor d = true := by
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.marked _ m)
  simp only [Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at test
  obtain ⟨⟨nil,rfl⟩,ctor⟩ := test
  exact ⟨d,⟨mem,by rw [nil]; rfl,rfl,rfl⟩,ctor⟩

theorem sorted (h : Checked q x) : q.model.Sorted x.signature where
  nonempty := fun _ _ => ⟨false,.inl rfl⟩
  steps := by rintro _ _ _ ⟨rfl,rfl,rfl⟩; exact ⟨.inl rfl,.inr rfl⟩
  tokens := fun _ _ _ _ bad => False.elim bad
  symbols := by
    rintro g ts s found _ _ _ _ ⟨_,rfl⟩
    by_cases eq : g.name = q.wrap
    · unfold Signature.profile? at found
      obtain ⟨d,ok,rest⟩ := CheckedCall.bind_some found
      obtain ⟨_,out⟩ := CheckedCall.guard_some rest
      obtain ⟨mem,name⟩ := lookup h ok
      have same := (allowed h mem).2.2.2.1 (name.trans eq)
      exact .inr ((Prod.mk.inj (Option.some.inj out)).2.symm.trans
        (by rw [same,KSort.subst_ground _ _ h.ground]))
    · exact .inl (by simp [output,eq])

theorem singleton {s} (ne : q.state ≠ s) {a} (aTy : q.model.carrier s a) : a = false :=
  aTy.resolve_right (Ne.symm ne)

theorem injective {s g t} (ne : q.state ≠ s) : q.model.Injective ⟨g,[s],t⟩ := by
  intro xs ys tx ty _ _ _
  have only (vs) (typed : q.model.TypedArgs [s] vs) : vs = [false] := by
    match vs with
    | [a] => rw [singleton ne typed.1]
    | [] => contradiction
    | _::_::_ => exact False.elim typed.2
  exact (only _ tx).trans (only _ ty).symm

theorem outside (h : Checked q x) {f} (mem : f ∈ q.constructors) (ne : q.input ≠ item) :
    f.result ≠ item := by
  simp [constructors] at mem
  rcases mem with rfl|rfl|rfl <;> first | exact h.si | exact ne

theorem injections (h : Checked q x) : q.model.InjectionLaws x.signature where
  written := by
    intro a b sub _
    obtain ⟨rfl,rfl,_⟩ := edge h sub
    exact ⟨fun _ _ => ⟨_,.inr (.inr (.inr (.inr rfl))),rfl⟩,
      fun _ _ _ _ u v => u.2.symm.trans v.2⟩
  mono := by
    intro a b sub _
    obtain ⟨rfl,rfl,_⟩ := edge h sub
    exact injective h.sn
  triangle := by
    intro _ _ _ ab bc
    obtain ⟨_,eq,ne⟩ := edge h ab
    exact False.elim (ne ((edge h bc).1.symm.trans eq))
  apartCtor := by
    rintro a b sub _ _ f out ⟨⟨d,decl,mark,_⟩,_⟩
    exact False.elim (outside h (shape h decl (.inl mark)) (edge h sub).2.2 (out.trans (edge h sub).2.1))
  overlap := by
    intro a b t at' bt _ u v _ hu hv _ _
    obtain ⟨rfl,_,_⟩ := edge h at'
    have eq := (edge h bt).1
    subst b
    exact ⟨_,u,.inl rfl,.inl rfl,hu,.inl ⟨rfl,rfl⟩,
      .inl ⟨rfl,(singleton h.sn hu).trans (singleton h.sn hv).symm⟩⟩

theorem freeOnly (h : Checked q x) {g ts t k} (key : Named x.signature g ts t k) :
    k = "FFI.free" ∧ g.name = q.free ∧ t = World.k := by
  obtain ⟨d,decl,hook⟩ := key
  have n : g.name = d.name := congrArg (fun op : Operation => op.head.name) decl.2.2.2
  have r : t = d.result.subst (KSort.inst d.params g.sorts) := congrArg Operation.result decl.2.2.2
  rcases (allowed h decl.1).2.2.1 with none|⟨someKey,name,_,out⟩
  · rw [none] at hook; contradiction
  · exact ⟨Option.some.inj (hook.symm.trans someKey),n.trans name,r.trans (by rw [out]; rfl)⟩

theorem frees (h : Checked q x) : World.Frees x.signature c q.model false := by
  intro g t key _ _ _ a _ y
  have name := (freeOnly h key).2.1
  change q.active g ∧ q.output g.name = y ↔ _
  simp [active,name,output,beq_eq_false_iff_ne.mpr (Ne.symm h.wf)]

theorem world (h : Checked q x) : World.Laws x.signature c q.model where
  free := fun _ _ _ _ _ _ _ => ⟨false,.inl rfl,frees h⟩
  empty := by
    intro _ _ _ _ _ _ n _ _ _ bad
    obtain ⟨rfl,_,rfl⟩ := freeOnly h n
    simp [World.off,World.worldKeys] at bad
  unit := by intro _ on; rw [h.writer] at on; contradiction

theorem sorts (h : Checked q x) {n : String} {d : SortDecl} (found : x.signature.sorts[n]? = some d) :
    hookName? d.attrs = none ∧ d.hasDomainValues = false := by
  obtain ⟨_,pr⟩ := h.presents
  exact of_decide_eq_true (List.all_eq_true.mp h.all _ ((pr.text _).mpr ((pr.sort _ _).mp found).1))

theorem plain (h : Checked q x) : NoSortHooks x.signature :=
  ⟨fun _ _ found => (sorts h found).1⟩

theorem runtime (h : Checked q x) : Backend.runtime.hooks x.signature c q.model := by
  have a := plain h
  have i := index h
  have tokens : Text.TokenLaws x.signature c q.model := by
    apply Text.TokenLaws.of_absent i (a.interprets _ _) (a.interprets _ _)
    intro s
    match s with
    | .app n [] =>
      cases found : x.signature.sorts[n]? with
      | some d => simp [Text.hookless,found,(sorts h found).2]
      | none => simp [Text.hookless,found]
    | .app _ (_::_) | .var _ => rfl
  have cli : Backend.cli.hooks x.signature c q.model :=
    ⟨⟨a.pluginWithTokens i (injections h) tokens,a.equality⟩,Backend.arithmetic_preserves a i⟩
  have main : Backend.collections.hooks x.signature c q.model :=
    ⟨cli,a.more i,a.sequence i,a.order i⟩
  exact ⟨⟨⟨⟨⟨⟨main,a.octets i⟩,a.radix i⟩,a.wordBytes i⟩,a.buffer i⟩,a.lists⟩,
    a.json i,world h,fun _ _ _ _ _ dom => False.elim (a.impossible dom),
    fun _ _ _ dom => False.elim (a.impossible dom)⟩

end KoreLean.Rulings.FreeSequence

namespace KoreLean.Rulings.FreeSequence
open Builtin Collections

variable {x : Request} {q : FreeSequence} {c : Choice}

def raw (d : SymbolDecl) : Operation := ⟨⟨d.name,[]⟩,d.args,d.result⟩

theorem raw_eq (d : SymbolDecl) (nil : d.params = []) : d.operation [] = raw d := by
  have id : KSort.inst [] [] = KSort.var := rfl
  simp only [SymbolDecl.operation,nil,id,← KSort.substList_map,KSort.substList_id,KSort.subst_id,raw]

theorem raw_ctor (h : Checked q x) {d} (mem : d ∈ x.signature.declarations)
    (mark : bare d.attrs "constructor" = true) : raw d ∈ q.constructors := by
  obtain ⟨nil,m⟩ := member h mem (.inl mark)
  rwa [raw_eq d nil] at m

theorem classified (h : Checked q x) {s} (m : ∃ d ∈ x.signature.declarations,
    stableConstructor d = true ∧ d.result = s) : s = q.state ∨ s = q.input := by
  obtain ⟨d,mem,stable,rfl⟩ := m
  have hit := raw_ctor h mem (Bool.and_eq_true_iff.mp stable).1
  simp [constructors,raw] at hit
  rcases hit with ⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩ <;> simp [e]

theorem basic (h : Checked q x) {s} (ok : s = q.state ∨ s = q.input)
    {P : KSort → Region q.model.Val} (base : P World.k false)
    (step : ∀ f ∈ q.constructors, ∀ xs, q.model.TypedArgs f.args xs →
      (∀ pair ∈ f.args.zip xs, P pair.1 pair.2) → Included (q.model.rel f.head xs) (P f.result)) :
    Included (q.model.carrier s) (P s) := by
  intro z tz
  rcases ok with rfl|rfl
  · cases z with
    | false =>
      exact step _ (.head _) [] trivial (by simp) false ⟨.inl rfl,beq_eq_false_iff_ne.mpr (Ne.symm h.ws)⟩
    | true =>
      exact step _ (.tail _ (.tail _ (.head _))) [false] ⟨.inl rfl,trivial⟩
        (by simpa using base) true ⟨.inr (.inr (.inl rfl)),by simp [output]⟩
  · rw [singleton h.sn tz]
    exact step _ (.tail _ (.head _)) [] trivial (by simp) false
      ⟨.inr (.inl rfl),beq_eq_false_iff_ne.mpr (Ne.symm h.wa)⟩

theorem finite (h : Checked q x) {covered : KSort → Bool} {gen : Operation → Prop}
    (only : ∀ s, covered s = true → s = q.state ∨ s = q.input)
    (includeAll : ∀ f ∈ q.constructors, gen f) {s} (ok : covered s = true) :
    Included (q.model.carrier s) (q.model.Generated gen (fun t _ => covered t ≠ true) s) := by
  intro z tz P base step
  have off : covered World.k ≠ true := by
    intro yes
    exact (only _ yes).elim (Ne.symm h.sk) (Ne.symm h.nk)
  exact basic h (only _ ok) (base _ false off) (fun f m => step f (includeAll f m)) z tz

theorem disjoint (h : Checked q x) {f g} (mf : f ∈ q.constructors) (mg : g ∈ q.constructors)
    (ne : f.head ≠ g.head) (same : f.result = g.result) : q.model.Disjoint f g := by
  rintro _ ⟨_,_,_,left⟩ ⟨_,_,_,right⟩
  have eq := left.trans right.symm
  simp only [constructors,List.mem_cons,List.not_mem_nil,or_false] at mf mg
  rcases mf with rfl|rfl|rfl <;> rcases mg with rfl|rfl|rfl <;>
    simp [h.sn,Ne.symm h.sn,output,h.ws,Ne.symm h.ws] at ne same eq

theorem profiled (h : Checked q x) {f : Operation}
    (pf : x.signature.profile? f.head = some (f.args,f.result))
    (free : Generation.free x.signature f.head = true) : f ∈ q.constructors := by
  obtain ⟨d,found,test⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp free).1
  obtain ⟨mem,name⟩ := lookup h found
  have mark := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp test).1).1).2
  obtain ⟨nil,hit⟩ := member h mem (.inl mark)
  unfold Signature.profile? at pf
  rw [found] at pf
  obtain ⟨arity,rest⟩ := CheckedCall.guard_some pf
  simp [nil] at arity
  have eq := Prod.mk.inj (Option.some.inj rest)
  have op : d.operation [] = f := by
    rw [← List.length_eq_zero_iff.mp arity.symm]
    simp only [SymbolDecl.operation,← KSort.substList_map,name,eq]
  exact op ▸ hit

theorem generation (h : Checked q x) : Generation.Laws x.signature c q.model := by
  have only (s) (ok : Generation.covered x.signature s = true) : s = q.state ∨ s = q.input := by
    obtain ⟨d,mem,m⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨stable,eq⟩ := Bool.and_eq_true_iff.mp m
    have nil := (member h mem (.inl (Bool.and_eq_true_iff.mp stable).1)).1
    refine classified h ⟨d,mem,stable,?_⟩
    simpa [nil,raw_eq d nil,raw] using eq
  have gen (f) (m : f ∈ q.constructors) : Generation.production x.signature f := by
    obtain ⟨d,decl,mk⟩ := marked h m
    exact ⟨d,decl,Bool.or_eq_true_iff.mpr (.inl mk)⟩
  refine ⟨?_,fun _ _ _ _ ok => finite h only gen ok,?_⟩
  · intro _ _ s ok
    let P : KSort → Region q.model.Val := fun t z =>
      t = World.k ∨ ∃ f, Generation.production x.signature f ∧ f.result = t ∧ q.model.Produces f z
    have all : Included (q.model.carrier s) (P s) :=
      basic h (only _ ok) (.inl rfl) (fun f m xs ty _ z rel => .inr ⟨f,gen f m,rfl,xs,ty,rel⟩)
    intro z tz
    rcases all z tz with eq|hit
    · exact False.elim ((only s ok).elim (fun a => h.sk (a.symm.trans eq)) (fun a => h.nk (a.symm.trans eq)))
    · exact .inr hit
  · intro _ _ f g a b i j
    exact disjoint h (profiled h a i) (profiled h b j)

theorem presentation (h : Checked q x) : Presentation.Holds x.signature c q.model := by
  intro _ _ _
  constructor
  · intro _ _ _ _
    refine ⟨fun s _ => if s = q.state then 1 else 0,?_,?_⟩
    · intro d mem stable xs z _ _ p pair
      have hit := raw_ctor h mem (Bool.and_eq_true_iff.mp stable).1
      simp [constructors,raw] at hit
      rcases hit with ⟨_,args,_⟩|⟨_,args,_⟩|⟨_,args,out⟩
      · simp [args] at pair
      · simp [args] at pair
      · have k := (List.of_mem_zip pair).1
        simp [args] at k
        simp [k,out,Ne.symm h.sk]
    · intro _ a b sub _ _ _ _
      obtain ⟨rfl,rfl,_⟩ := edge h sub
      simp [Ne.symm h.sn]
  · intro _ _ _ ok
    refine finite h (fun _ hit => ?_) (fun f m => ?_) ok
    · obtain ⟨d,mem,yes⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).2
      exact classified h ⟨d,mem,(Bool.and_eq_true_iff.mp yes).1,eq_of_beq (Bool.and_eq_true_iff.mp yes).2⟩
    · obtain ⟨d,decl,stable⟩ := marked h m
      have nil := (member h decl.1 (.inl (Bool.and_eq_true_iff.mp stable).1)).1
      have empty := List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [nil]; rfl))
      exact ⟨d,decl.1,stable,by rw [decl.2.2.2,empty,raw_eq d nil]; rfl⟩
  · intro _ d f decl trivial
    simp [Anywhere.trivialClass,(allowed h decl.1).2.1] at trivial
  · intro _ _ _ apart
    unfold Anywhere.apart at apart
    have off (d) (mem : d ∈ x.signature.declarations) := (allowed h mem).2.1
    simp only [Bool.and_eq_true,List.any_eq_true] at apart
    grind

theorem attributes (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    AttributeLaws x.signature c q.model := by
  have single (f : Operation) : q.model.SingleValued f :=
    fun _ _ _ _ a b => a.2.symm.trans b.2
  have one {d f} (decl : Declared x.signature d f) (req : q.Required d) : q.model.Functional f := by
    refine ⟨?_,single f⟩
    intro xs _
    have m := shape h decl req
    refine ⟨_,?_,rfl⟩
    simp [constructors] at m
    rcases m with rfl|rfl|rfl <;> simp [active]
  have mono {f} (m : f ∈ q.constructors) : q.model.Injective f := by
    simp [constructors] at m
    rcases m with rfl|rfl|rfl
    · intro xs ys a b; cases xs <;> cases ys <;> first | contradiction | exact fun _ _ _ => rfl
    · intro xs ys a b; cases xs <;> cases ys <;> first | contradiction | exact fun _ _ _ => rfl
    · exact injective h.sk
  have count := ext _ _ h.ctor
  refine {
    presentation := presentation h
    algebraic := Algebra.absent (fun _ m => (allowed h m).1)
    functionBoundAt := fun _ f _ _ => single f
    totalBound := fun _ _ d m _ => (one d (by unfold Required; grind)).1
    ctorTotal := fun _ _ d m => (one d (by unfold Required; grind)).1
    ctorCount := fun _ _ d m _ => one d (by unfold Required; grind)
    functional := fun _ _ d m _ => one d (by unfold Required; grind)
    uniqueOutput := fun _ _ d m _ => one d (.inr (.inl m))
    injective := fun _ _ decl mark _ => mono (shape h decl (.inr (.inl mark)))
    constructorTotal := fun _ _ ⟨_,d,m,_⟩ => (one d (.inl m)).1
    monoAt := fun _ ⟨_,decl,mark,_⟩ _ => mono (shape h decl (.inl mark))
    apartAt := ?_
    cover := by intro _ _ ok; simp [count,h.opposed] at ok
    finite := by intro _ _ ok; simp [count] at ok }
  intro f g first second _ _ ne same
  have mf : f ∈ q.constructors := by
    rcases first with ⟨_,decl,m,_⟩|⟨⟨_,decl,scope⟩,_⟩
    · exact shape h decl (.inl m)
    · simp only [castScope,Bool.and_eq_true] at scope
      exact shape h decl (by unfold Required; grind)
  rcases second with ⟨_,decl,m,_⟩|⟨_,a,b,sub,_,_,rfl⟩
  · exact disjoint h mf (shape h decl (.inl m)) (fun eq => ne (congrArg Head.name eq)) same
  · exact False.elim (outside h mf (edge h sub).2.2 (same.trans (edge h sub).2.1))

end KoreLean.Rulings.FreeSequence
