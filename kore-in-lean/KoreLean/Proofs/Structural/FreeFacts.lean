import KoreLean.Proofs.Structural.FreeModel

namespace KoreLean.Rulings

abbrev Structural.deployed (priority : Choice → Formula → Option Nat) :=
  Structural.standard (Split.std Registry.parameters priority)

namespace FreePart
open Builtin Collections

variable {q : FreePart} {x : Request} {c : Choice}

theorem shape (h : Checked q x) {d f} (decl : Declared x.signature d f)
    (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
    (f.head.name = q.inner ∧ (f.args.length = 1 ∨ f.args.length = 2 ∧ q.direct = true) ∧ f.result = q.mid ∧ q.flag.isSome = false) ∨
    (f.args = [] ∧ f.result = q.mid ∧ q.base = some f.head.name) ∨
    (f.head.name = q.key ∧ f.args.length = 1 ∧ f.result = item) := by
  obtain ⟨a,b,e⟩ := op h decl
  rw [a,b,e]
  exact (marksOf h decl.1).2.2.2.2.2.1 mark

theorem len {ts vs} (ht : q.model.TypedArgs ts vs) : vs.length = ts.length := by
  induction ts generalizing vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons _ _ ih =>
    cases vs with
    | nil => contradiction
    | cons => exact congrArg Nat.succ (ih ht.2)

theorem two {vs : List Nat} (l : vs.length = 2) : ∃ a b, vs = [a,b] := by
  match vs with
  | a::b::cs => simp at l; exact ⟨a,b,by simp [l]⟩
  | [] | [_] => simp at l

theorem apart_base (h : Checked q x) {xs : List Nat} {n : String}
    (l : xs.length = 1 ∨ xs.length = 2 ∧ q.direct = true) (wide : q.flag.isSome = false)
    (base : q.base = some n) : q.output q.inner xs ≠ some (q.tag n) := by
  have diff : q.direct = true → q.second ≠ some n := fun di => base ▸ (directFacts h di).2.1
  rcases l with l|l
  · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp l
    simp [output,inner_eq h,embed,wide]
    split
    next di => simp [tag,diff di]
    next => unfold tag; split <;> omega
  · obtain ⟨a,b,rfl⟩ := two l.1
    simp [output,h.im,tag,diff l.2]

theorem attributes (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    AttributeLaws x.signature c q.model := by
  have count := ext _ _ h.ctor
  have single (f : Operation) : q.model.SingleValued f :=
    fun _ _ _ _ a b => Option.some.inj (Eq.trans (Eq.symm a) b)
  have one {d f} (decl : Declared x.signature d f)
      (why : bare d.attrs "total" = true ∨ constructorTerm d = true ∨
        bare d.attrs "functional" = true ∨ bare d.attrs "injective" = true ∨
        bare d.attrs "constructor" = true) : q.model.Functional f := by
    refine ⟨?_,single f⟩
    intro xs typed
    change ∃ y, q.output f.head.name xs = some y
    match xs with
    | [a,b] =>
      by_cases same : f.head.name = q.make
      · obtain ⟨_,_,no,t,g⟩ := (marksOf h decl.1).2.2.2.2.1 ((op h decl).1.symm.trans same)
        simp [no,t,g] at why
        have two : 2 = f.args.length := len typed
        rcases shape h decl why.symm with ⟨eq,_⟩|⟨bad,_⟩|⟨_,bad,_⟩
        · exact False.elim (h.im (eq.symm.trans same))
        all_goals simp [bad] at two
      · simp [output,same]; split <;> simp
    | [] | [_] | _::_::_::_ => exact ⟨_,rfl⟩
  have mono {d f} (decl : Declared x.signature d f)
      (mark : bare d.attrs "constructor" = true ∨ bare d.attrs "injective" = true) :
      q.model.Injective f := by
    intro xs ys hx hy z ax ay
    have eq : q.output f.head.name xs = q.output f.head.name ys := Eq.trans ax (Eq.symm ay)
    rcases shape h decl mark with ⟨tag,l,_,wide⟩|⟨l,_⟩|⟨tag,l,_⟩
    · rcases l with l|⟨l,_⟩
      · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ((len hx).trans l)
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ((len hy).trans l)
        cases di : q.direct <;> simp [output,tag,inner_eq h,embed,wide,di] at eq <;> rw [eq]
      · obtain ⟨a,b,rfl⟩ := two ((len hx).trans l)
        obtain ⟨i,j,rfl⟩ := two ((len hy).trans l)
        simp [output,tag,h.im] at eq
        obtain ⟨rfl,rfl⟩ := Held.inject eq
        rfl
    · rw [List.length_eq_zero_iff.mp ((len hx).trans (by rw [l]; rfl)),
        List.length_eq_zero_iff.mp ((len hy).trans (by rw [l]; rfl))]
    · obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ((len hx).trans l)
      obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp ((len hy).trans l)
      simp [output,tag,ident h.key] at eq
      rw [eq]
  refine {
    presentation := fun on => False.elim (Presentation.domain_excluded h.presents on h.num)
    algebraic := Algebra.absent (fun _ m => (marksOf h m).1)
    functionBoundAt := fun _ f _ _ => single f
    totalBound := fun _ _ d m _ => (one d (.inl m)).1
    ctorTotal := fun _ _ d m => (one d (.inr (.inl m))).1
    ctorCount := fun _ _ d m _ => one d (.inr (.inl m))
    functional := fun _ _ d m _ => one d (.inr (.inr (.inl m)))
    uniqueOutput := fun _ _ d m _ => one d (.inr (.inr (.inr (.inl m))))
    injective := fun _ _ decl mark _ => mono decl (.inr mark)
    constructorTotal := fun _ _ ⟨_,d,m,_⟩ => (one d (.inr (.inr (.inr (.inr m))))).1
    monoAt := fun _ ⟨_,decl,mark,_⟩ _ => mono decl (.inl mark)
    apartAt := ?_
    cover := by intro _ _ ok; simp [count,h.opposed] at ok
    finite := by intro _ _ ok; simp [count] at ok }
  rintro f g first site _ _ ne same z ⟨xs,hx,a⟩ ⟨ys,hy,b⟩
  obtain ⟨_,df,mf⟩ := constructor_of_flat (fun _ _ => noBelow h) first
  obtain ⟨_,dg,mg⟩ := site.constructor fun _ _ => noBelow h
  have eq : q.output f.head.name xs = q.output g.head.name ys := Eq.trans a (Eq.symm b)
  have diff : item ≠ q.mid := by have t := h.itemFree; simp [plain] at t; exact t.1.2
  rcases shape h df (.inl mf) with ⟨i,l,u,wide⟩|⟨l,u,i⟩|⟨i,l,u⟩ <;>
    rcases shape h dg (.inl mg) with ⟨j,r,v,wide'⟩|⟨r,v,j⟩|⟨j,r,v⟩ <;>
    simp [u,v,diff,Ne.symm diff] at same
  · exact ne (i.trans j.symm)
  · rw [i,List.length_eq_zero_iff.mp ((len hy).trans (by rw [r]; rfl))] at eq
    exact apart_base h (by rw [len hx]; exact l) wide j eq
  · rw [j,List.length_eq_zero_iff.mp ((len hx).trans (by rw [l]; rfl))] at eq
    exact apart_base h (by rw [len hy]; exact r) wide' i eq.symm
  · exact ne (Option.some.inj (i.symm.trans j))
  · exact ne (i.trans j.symm)

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model)
    (sorted : ρ.Sorted x.signature σ) (p : Pat) (ok : q.law x.signature p = true)
    (z : Nat) (inside : q.model.carrier (p.annotatedSort?.getD item |>.subst σ) z) :
    q.model.denote σ ρ p z := by
  unfold law at ok
  split at ok <;> try simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
  next v _ _ _ g =>
    obtain ⟨⟨rfl,off⟩,rfl⟩ := ok
    refine ⟨q.tag g.name,?_,inside,fun y => ?_⟩
    · intro _; unfold tag; split <;> decide
    · rw [Model.app_nullary]
      simp [Model.denote,off,Valuation.put,output,Head.subst]
      exact eq_comm
  next v _ _ _ g a =>
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl,off⟩,el⟩,ne⟩,gv⟩,ga⟩,nr⟩,rfl⟩,good⟩ := ok
    refine ⟨q.unary g.name (ρ.elem a),?_,inside,fun y => ?_⟩
    · rw [KSort.subst_ground _ _ gv]
      apply typedUnary h nr
      have ty := (sorted a (by rw [KSort.subst_ground _ _ ga]; exact good)).1
      rw [KSort.subst_ground _ _ ga] at ty
      exact ty
    · rw [Model.app_unary]
      simp [Model.denote,off,el,ne,Valuation.put,Head.subst,output]
      exact eq_comm
  next =>
    refine ⟨inside,?_⟩
    rintro ⟨a,b⟩
    have e := (Model.app_nullary.mp a).trans (Model.app_nullary.mp b).symm
    simp only [Head.subst,output,Option.some.injEq,tag] at e
    rename_i aHead bHead
    by_cases left : q.second = some aHead.name <;> by_cases right : q.second = some bHead.name <;> simp [left,right,beq_eq_false_iff_ne.mpr] at ok e <;> try contradiction
  next =>
    refine ⟨inside,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,_,rel⟩ := Model.app_unary.mp b
    have e := (Model.app_nullary.mp a).trans rel.symm
    simp only [Head.subst,output,Option.some.injEq] at e
    rcases Bool.or_eq_true_iff.mp ok with first|second
    · simp at first
      simp [tag,first,unary] at e
    · cases di : q.direct <;> simp [di] at second
      · simp [second,inner_eq h,embed,tag,di] at e
        split at e <;> omega
      · simp [second,inner_eq h,embed,tag,di] at e
  next =>
    obtain ⟨⟨⟨⟨id,second⟩,third⟩,rfl⟩,rfl⟩ := ok
    refine ⟨inside,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,hu,lu⟩ := Model.app_unary.mp a
    obtain ⟨v,hv,lv⟩ := Model.app_unary.mp b
    simp only [Head.subst,output,second,Option.some.injEq] at lu lv
    have eq : u = v := by
      have e := lu.trans lv.symm
      rcases Bool.or_eq_true_iff.mp id with id|inner
      · simpa [ident id] using e
      · simp at inner
        cases di : q.direct <;> simpa [inner,inner_eq h,embed,di] using e
    subst v
    exact Model.app_unary.mpr ⟨u,⟨hu,hv⟩,by simp [Head.subst,output,third,lu]⟩
  next =>
    obtain ⟨⟨⟨⟨⟨⟨off,el⟩,rfl⟩,tag'⟩,zero⟩,one⟩,di⟩ := ok
    cases z with
    | zero => exact .inr (.inl (Model.app_nullary.mpr (by simp [output,tag,Head.subst,zero])))
    | succ n =>
      cases n with
      | zero => exact .inr (.inr (.inl (Model.app_nullary.mpr (by simp [output,tag,Head.subst,one]))))
      | succ m =>
        refine .inl ⟨m,?_,Model.app_unary.mpr ⟨m,?_,?_⟩⟩
        · simp [carrier,small,off]
        · simp [Model.denote,el,Valuation.put]
        · simp [Head.subst,output,tag',inner_eq h,embed,off,di]
  next =>
    obtain ⟨⟨⟨⟨el,rfl⟩,id⟩,wide⟩,ground⟩ := ok
    refine .inl ⟨z,?_,Model.app_unary.mpr ⟨z,?_,?_⟩⟩
    · rw [KSort.subst_ground σ _ ground]; exact fun e => nomatch wide.symm.trans e
    · simp [Model.denote,el,Valuation.put]
    · simp [Head.subst,output,ident id]
  next =>
    obtain ⟨⟨⟨⟨⟨el,rfl⟩,head⟩,di⟩,off⟩,zero⟩ := ok
    cases z with
    | zero => exact .inl (Model.app_nullary.mpr (by simp [output,tag,Head.subst,zero]))
    | succ n =>
      refine .inr (.inl ⟨n,?_,Model.app_unary.mpr ⟨n,?_,?_⟩⟩)
      · simp [carrier,small,off]
      · simp [Model.denote,el,Valuation.put]
      · simp [Head.subst,output,head,inner_eq h,embed,off,di]
  next v _ _ _ g a b =>
    obtain ⟨⟨⟨⟨⟨⟨⟨head,rfl⟩,off⟩,ea⟩,eb⟩,na⟩,nb⟩,wide⟩ := ok
    refine ⟨Held.pair (ρ.elem a) (ρ.elem b) + 1,?_,by simp [carrier,small,wide],fun y => ?_⟩
    · simp [carrier,small,wide]
    · rw [Model.app_binary]
      simp [Model.denote,off,ea,eb,na,nb,head,Valuation.put,Head.subst,output,h.im]
      exact eq_comm
  next =>
    obtain ⟨head,zero⟩ := ok
    refine ⟨inside,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨_,_,_,_,eq⟩ := Model.app_binary.mp b
    have hz := Model.app_nullary.mp a
    simp [Head.subst,output,head,h.im,tag,zero] at hz eq
    omega
  next =>
    obtain ⟨⟨⟨⟨⟨⟨head,second⟩,third⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := ok
    refine ⟨inside,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨u,v,hu,hv,lu⟩ := Model.app_binary.mp a
    obtain ⟨i,j,hi,hj,li⟩ := Model.app_binary.mp b
    simp [Head.subst,output,head,second,h.im] at lu li
    obtain ⟨rfl,rfl⟩ := Held.inject (Nat.succ.inj (lu.trans li.symm))
    exact Model.app_binary.mpr ⟨u,v,⟨hu,hi⟩,⟨hv,hj⟩,by
      simpa [Head.subst,output,third,h.im] using lu⟩
  next =>
    obtain ⟨⟨⟨⟨⟨⟨⟨ex,ey⟩,ne⟩,rfl⟩,rfl⟩,head⟩,zero⟩,wide⟩ := ok
    cases z with
    | zero => exact .inl (Model.app_nullary.mpr (by simp [Head.subst,output,tag,zero]))
    | succ n =>
      obtain ⟨a,b,rfl⟩ := Held.onto n
      refine .inr (.inl ⟨a,?_,b,?_,Model.app_binary.mpr ⟨a,b,?_,?_,?_⟩⟩)
      · simp [carrier,small,wide]
      · simp [carrier,small,wide]
      · simp [Model.denote,ex,Valuation.put,ne]
      · simp [Model.denote,ey,Valuation.put]
      · simp [Head.subst,output,head,h.im]
  next => contradiction

theorem noFamily (h : Checked q x) {name reading : String} :
    Separation.looseMember x.signature name reading ≠ true := by
  intro member
  simp only [Separation.looseMember,Bool.and_eq_true] at member
  obtain ⟨f,mem,mark⟩ := List.any_eq_true.mp member.1.1.1
  rw [(sentence h mem).2.1] at mark
  contradiction

theorem structural (h : Checked q x) : Structural.Laws x.signature c q.model := by
  have blocked : Generation.plain x.signature ≠ true := by
    intro plain
    have dom := h.num
    generalize q.num = input at dom
    match input with
    | .app n [] =>
      rw [domainName?] at dom
      obtain ⟨d,found,rest⟩ := CheckedCall.bind_some dom
      obtain ⟨_,hook⟩ := CheckedCall.guard_some rest
      obtain ⟨_,pr⟩ := h.presents
      have mem := ((pr.sort _ _).mp found).1
      have clean := List.all_eq_true.mp plain _ ((pr.text _).mpr mem)
      change (!d.hooked && !hookForm d.attrs && !d.hasDomainValues) = true at clean
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at clean
      have empty : hookStrings d.attrs = [] := by simpa [hookForm] using clean.1.2
      change hookName? d.attrs = some "INT.Int" at hook
      rw [hookName?,empty] at hook
      contradiction
    | .app _ (_::_) | .var _ => contradiction
  have data : Collapse.LocalCover x.signature c q.model := by
    intro _ s d mem site
    simp only [Collapse.sole,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at site
    obtain ⟨⟨⟨⟨⟨⟨mark,rfl⟩,_⟩,_⟩,e,other,eq,off⟩,_⟩,_⟩ := site
    have src := List.all_eq_true.mp h.all _ (Signature.mem_declarations.mp mem)
    have closed := (Bool.and_eq_true_iff.mp src).2
    simp only [(Bool.and_eq_true_iff.mp mark).1,Bool.not_true,Bool.false_or] at closed
    have stable := List.all_eq_true.mp closed e other
    simp [eq] at stable
    simp [stable] at off
  have images : HookImages.Laws x.signature c q.model := by
    apply HookImages.unnamed
    intro d m k key test
    have ok := (isolated h).allowed d m k key
    simp only [List.mem_cons,List.not_mem_nil,or_false] at test
    rcases test with rfl|rfl <;> revert ok <;> decide
  refine ⟨images,fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),
    fun _ _ sub => False.elim (noBelow h sub),data,fun _ dom => False.elim ((isolated h).impossible dom (by decide)),
    (isolated h).partialMake c,
    ⟨fun p => False.elim (blocked p),fun p => False.elim (blocked p),fun p => False.elim (blocked p)⟩,
    ⟨fun _ _ _ below => False.elim (noBelow h below),fun _ _ below => False.elim (noBelow h below),
      fun _ _ _ _ _ _ _ _ member => False.elim (noFamily h member)⟩,
    Algebra.absent (fun _ m => (marksOf h m).1), ?_⟩
  intro _ _ d _ _ _ _ _ decl hook
  have info := (marksOf h decl.1).2.2.2.1
  simp [hook] at info

variable (priority : Choice → Formula → Option Nat)

theorem text (h : Checked q x) (ext : ExtendsReadings c x.readings) :
    ModelsText (Structural.deployed priority) x.signature c (fun _ => 50) q.model where
  sorted := sorted h
  sentences := by
    intro f mem active _
    apply EquationOrder.of_satisfies
    intro s result σ _ ρ typed z inside
    have pat := (sentence h mem).2.2 active
    apply fact h σ ρ typed _ pat
    have eq : f.body.annotatedSort? = some s := by
      cases e : f.body <;> rw [e] at result pat <;> first | exact result | contradiction
    rw [eq]; exact inside
  aliases := fun d l r mem => False.elim (noAlias h d l r mem)
  attributes := attributes h ext
  units := Units.formless (fun _ mem => (marksOf h mem).1)
  injections := injections h _
  builtin := (isolated h).runtime (index h) (injections h _) (mint h) (floats h)
  extra := ⟨trivial,structural h⟩

noncomputable def frame (q : FreePart) (x : Request) (c : Choice) : Frame :=
  ⟨Structural.deployed priority,x.signature,c,q.model,fun _ => 50⟩

theorem left (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model) (z : Nat) :
    q.model.denote σ ρ q.rule.lhs z ↔ z = 0 := by
  change q.model.denote σ ρ (.app ⟨q.start,[]⟩ []) z ↔ z = 0
  rw [Model.app_nullary]
  simp [Head.subst,output,tag,h.first]
  exact eq_comm

theorem wrap_denote (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model)
    {p} (hit : q.model.denote σ ρ p (0:Nat)) : q.model.denote σ ρ (q.wrap p) q.target := by
  have inner : q.model.denote σ ρ (app q.inner p) (q.embed 0) :=
    Model.app_unary.mpr ⟨(0:Nat),hit,by simp [Head.subst,output,inner_eq h]⟩
  unfold wrap target
  split
  next t sib =>
    have someInt := h.sibling
    simp [sib] at someInt
    obtain ⟨n,lit⟩ := Option.isSome_iff_exists.mp someInt.2
    have fixed : q.num.subst σ = q.num := by
      have dom := h.num
      generalize q.num = s at *
      match s with
      | .app _ [] => rfl
      | .app _ (_::_) | .var _ => contradiction
    exact Model.app_binary.mpr ⟨(0:Nat),Loose.encode n,hit,.inl ⟨fixed,n,lit,rfl⟩,
      by simp [Head.subst,output,h.im,sib,lit]⟩
  rename_i nil
  rw [nil]
  split
  · exact inner
  · exact Model.app_unary.mpr ⟨q.embed 0,inner,by simp [Head.subst,output,unary]⟩

theorem right (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model) :
    q.model.denote σ ρ q.rule.rhs q.target := by
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h.literal
  have fixed : q.num.subst σ = q.num := by
    have dom := h.num
    generalize q.num = s at *
    match s with
    | .app _ [] => rfl
    | .app _ (_::_) | .var _ => contradiction
  have call : q.model.denote σ ρ q.call (0:Nat) := by
    refine Model.app_binary.mpr
      ⟨Loose.encode 0,Loose.encode i,?_,Model.app_unary.mpr ⟨Loose.encode i,?_,?_⟩,?_⟩
    · exact .inl ⟨fixed,0,h.count,rfl⟩
    · exact .inl ⟨fixed,i,hi,rfl⟩
    · simp [Head.subst,output,ident h.key]
    · simp [Head.subst,output,Loose.decode_encode,Sequence.makeWindow,Held.pack]
  exact wrap_denote h σ ρ call

noncomputable def val (q : FreePart) : Valuation q.model :=
  ⟨fun _ => (0:Nat),fun _ _ => False⟩

theorem val_sorted : q.val.Sorted x.signature KSort.var :=
  fun _ _ => ⟨fun _ => by change (0:Nat) ≤ 1; decide,fun _ bad => False.elim bad⟩

theorem realizes (h : Checked q x) (ext : ExtendsReadings c x.readings)
    (allowed : Registry.Admissible Registry.parameters c) :
    (frame priority q x c).Realizes (Structural.deployed priority) x := by
  have only {r : Rule} (mem : r ∈ (frame priority q x c).sig.rules) : r = q.rule := by
    change r ∈ x.signature.rules at mem
    rw [h.rules] at mem; exact List.mem_singleton.mp mem
  refine ⟨rfl,rfl,ext,allowed,text priority h ext,?_,?_⟩
  · intro s r a σ ρ _ hm _
    obtain rfl := (only hm.1).symm
    have eq : q.state.subst σ = s := hm.2.2.1
    rw [KSort.subst_ground σ _ h.ground] at eq
    exact ⟨_,⟨eq.symm,(left h _ _ _).mp hm.2.2.2.2,rfl⟩,right h _ _⟩
  · rintro _ a b ⟨rfl,rfl,rfl⟩
    have matched : (frame priority q x c).MatchAt q.state q.rule KSort.var q.val (0:Nat) :=
      ⟨by change q.rule ∈ x.signature.rules; simp [h.rules],
        fun _ mem => False.elim (List.not_mem_nil mem),KSort.subst_id _,val_sorted,
        (left h _ _ _).mpr rfl⟩
    have hit := right h KSort.var q.val
    have pre : beforeEnsures q.rule.post q.rule.rhs = q.rule.rhs := by
      cases sib : q.sibling <;> cases di : q.direct <;> simp [sib,rule,wrap,di,app,Loose.app,beforeEnsures]
    refine ⟨q.rule,KSort.var,q.val,⟨⟨KSort.var,q.val,matched,.inr ⟨_,by rw [pre]; exact hit⟩⟩,?_⟩,matched,hit⟩
    rintro r lt ⟨_,_,hm,_⟩
    rw [only hm.1] at lt
    exact (Int.lt_irrefl _) lt

theorem model_exists (h : Checked q x) : P3 (Structural.deployed priority) x := by
  obtain ⟨_,ext,legal⟩ := (Registry.accepts_iff.mp h.accepts).has_assignment
  exact Frame.hasModel (realizes priority h ext legal)

end FreePart
end KoreLean.Rulings
