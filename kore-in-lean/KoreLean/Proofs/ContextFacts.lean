import KoreLean.Proofs.WrittenFacts
import KoreLean.Proofs.ContextMeet

namespace KoreLean.Exec.Context

private theorem subPairs_iff {f : Formula} {a b : KSort} :
    (a, b) ∈ subPairs f ↔ Pat.app ⟨"subsort", [a, b]⟩ [] ∈ f.conventions := by
  rw [subPairs, List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, eq⟩
    split at eq <;> subst_vars
    · cases Option.some.inj eq
      exact hp
    · contradiction
  · exact fun hp => ⟨_, hp, rfl⟩

variable {x : Request} {host : Builtin.Host} {a b : KSort}

theorem subsorts_iff :
    (a, b) ∈ (make x host).info.subsorts ↔
      ∃ f ∈ x.signature.axioms, Pat.app ⟨"subsort", [a, b]⟩ [] ∈ f.conventions := by
  change (a, b) ∈ (x.signature.axioms.flatMap subPairs).eraseDups ↔ _
  simp only [List.mem_eraseDups, List.mem_flatMap, subPairs_iff]

def GroundEdges (ctx : Context) : Prop :=
  ctx.info.subsorts.all (fun e => e.1.ground && e.2.ground) = true

private theorem GroundEdges.ends (fixed : GroundEdges (make x host))
    (edge : (a, b) ∈ (make x host).info.subsorts) : a.ground = true ∧ b.ground = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp fixed _ edge)

/-- Every subsort attribute contributes an edge. The chosen definition
    parameters may be nonempty, provided the endpoints themselves are closed. -/
theorem edge_iff (valid : P1.Answerable x) (fixed : GroundEdges (make x host)) :
    (a, b) ∈ (make x host).info.subsorts ↔ SubsortEdge x.signature a b := by
  constructor
  · intro edge
    obtain ⟨f, source, attr⟩ := subsorts_iff.mp edge
    obtain ⟨t, _, good⟩ := valid.start_sort
    obtain ⟨ga, gb⟩ := fixed.ends edge
    let σ : SortEnv := fun _ => t
    exact ⟨f, source, a, b, attr, σ, fun _ _ => good,
      (KSort.subst_ground σ a ga).symm, (KSort.subst_ground σ b gb).symm⟩
  · rintro ⟨f, source, s, t, attr, σ, _, rfl, rfl⟩
    have edge : (s, t) ∈ (make x host).info.subsorts :=
      subsorts_iff.mpr ⟨f, source, attr⟩
    obtain ⟨gs, gt⟩ := fixed.ends edge
    rw [KSort.subst_ground σ s gs, KSort.subst_ground σ t gt]
    exact edge

theorem lower_iff (valid : P1.Answerable x) (fixed : GroundEdges (make x host)) :
    a ∈ lower (make x host).info.subsorts b ↔ LeSort x.signature a b := by
  rw [mem_lower_iff]
  constructor
  · intro path
    induction path with
    | refl => exact .inl rfl
    | cons edge _ ih =>
      have first := Below.edge ((edge_iff valid fixed).mp edge)
      rcases ih with eq | later
      · exact .inr (eq ▸ first)
      · exact .inr (.trans first later)
  · rintro (rfl | path)
    · exact .refl _
    · induction path with
      | edge h => exact .cons ((edge_iff valid fixed).mpr h) (.refl _)
      | trans _ _ left right => exact left.trans right

theorem strictlyBelow_sound (valid : P1.Answerable x)
    (yes : (make x host).strictlyBelow a b = true) : Below x.signature a b := by
  simp only [strictlyBelow, isDescendant, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    Std.HashSet.contains_iff_mem, List.contains_iff_mem] at yes
  rcases yes with ⟨ground, edge | ⟨ne, path⟩⟩
  · exact .edge ((edge_iff (host := host) (a := a) (b := b) valid ground).mp (List.contains_iff_mem.mp
      (Std.HashSet.mem_ofList.mp edge)))
  · exact ((lower_iff (host := host) valid ground).mp path).resolve_left ne

theorem directInjection_sound {std : Standard} {w : Frame} (valid : P1.Answerable x) (hw : w.Realizes std x)
    {op : Operation} (typed : Written.Profiled x.signature op)
    (yes : (make x host).directInjection op.head = true) :
    w.M.Injective op := by
  have shape : uniqueInjection x.signature = true ∧ ∃ s t, op.head = (injection s t).head ∧
      Below x.signature s t ∧
      x.signature.profile? (injection s t).head = some ([s],t) := by
    unfold directInjection at yes
    split at yes
    next s t eq =>
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      exact ⟨yes.2,s,t,eq,strictlyBelow_sound valid yes.1.1,yes.1.2⟩
    next => contradiction
  obtain ⟨unique,s,t,eq,below,prof⟩ := shape
  have ip : Written.Profiled x.signature (injection s t) := by
    refine ⟨prof,?_⟩
    rw [← eq]
    exact typed.2
  have same := typed.unique ip eq
  have laws := hw.2.2.2.text.injections
  rw [hw.2.1] at laws
  rw [same]
  exact laws.mono _ _ below unique

private theorem composeFunctional {M : Model} {sig : Signature} {c : KSort}
    (laws : M.InjectionLaws sig) (unique : uniqueInjection sig = true) (sorted : M.Sorted sig)
    (ab : Below sig a b) (bc : Below sig b c) (ab' : a ≠ b) (bc' : b ≠ c) (ac : a ≠ c)
    (p : Written.Profiled sig (injection a b))
    (left : M.Functional (injection a b)) (right : M.Functional (injection b c)) :
    M.Functional (injection a c) := by
  constructor <;> intro xs tx <;> cases xs with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | cons => exact False.elim tx.2
    | nil =>
      have tri := laws.triangle a b c ab bc unique ab' bc' ac x
      have middle := sorted.symbols _ _ _ p.1 p.2 [x] tx
      first
      | obtain ⟨y,xy⟩ := left.1 [x] tx
        obtain ⟨z,yz⟩ := right.1 [y] ⟨middle y xy, trivial⟩
        exact ⟨z,(tri z tx.1).mpr ⟨y,xy,yz⟩⟩
      | intro z z' xz xz'
        obtain ⟨y,xy,yz⟩ := (tri z tx.1).mp xz
        obtain ⟨y',xy',yz'⟩ := (tri z' tx.1).mp xz'
        obtain rfl := left.2 [x] tx y y' xy xy'
        exact right.2 [y] ⟨middle y xy, trivial⟩ z z' yz yz'

theorem composite_sound {std : Standard} {w : Frame} (valid : P1.Answerable x)
    (hw : w.Realizes std x) {op : Operation} (typed : Written.Profiled x.signature op)
    (yes : (make x host).composite op.head = true) : w.M.Functional op := by
  unfold composite at yes
  split at yes
  next a c eq =>
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.contains_iff_mem] at yes
    obtain ⟨⟨⟨⟨ground,unique⟩,ac⟩,profile⟩,path⟩ := yes
    have ip : Written.Profiled x.signature (injection a c) :=
      ⟨profile, by have g := typed.2; rw [eq] at g; exact g⟩
    rw [typed.unique ip eq]
    have text := hw.2.2.2.text
    rw [hw.2.1] at text
    suffices a = c ∨ Below x.signature a c ∧ w.M.Functional (injection a c) from
      (this.resolve_left ac).2
    clear typed eq ac profile ip
    rw [mem_lower_iff] at path
    induction path with
    | refl => exact .inl rfl
    | @cons a b c edge _ ih =>
      obtain ⟨src,ok⟩ := List.mem_filter.mp edge
      simp only [Bool.and_eq_true, bne_iff_ne, Std.HashSet.contains_iff_mem, beq_iff_eq] at ok
      obtain ⟨⟨⟨ne, written⟩, prof⟩, sorts⟩ := ok
      have first := Below.edge ((edge_iff (host := host) valid ground).mp src)
      have p : Written.Profiled x.signature (injection a b) := ⟨prof,sorts⟩
      have single := ((Written.Indexed.of_frame valid hw).functional written).apply p
      rcases ih with rfl | ⟨second, later⟩
      · exact .inr ⟨first,single⟩
      by_cases bc : b = c
      · subst c; exact .inr ⟨first,single⟩
      by_cases ac : a = c
      · exact .inl ac
      exact .inr ⟨.trans first second, composeFunctional text.injections unique text.sorted
        first second ne bc ac p single later⟩
  next => contradiction

theorem commonLower_sound (valid : P1.Answerable x) {ss : List KSort}
    (found : (make x host).commonLower a b = some ss) :
    GroundEdges (make x host) ∧
      ∀ t, t ∈ ss ↔ LeSort x.signature t a ∧ LeSort x.signature t b := by
  unfold commonLower at found
  obtain ⟨all, result⟩ := Written.after_guard found
  have fixed : GroundEdges (make x host) := all
  refine ⟨fixed, ?_⟩
  have eq : ((make x host).info.belowTable.list a).filter
      ((make x host).isDescendant b) = ss := Option.some.inj result
  intro t
  rw [← eq, List.mem_filter, Reach.ReachTable.mem_list_iff, isDescendant, descendants,
    List.contains_iff_mem, lower_iff valid fixed, lower_iff valid fixed]

end KoreLean.Exec.Context

namespace KoreLean.Exec.Context

variable {x : Request} {host : Builtin.Host} {std : Standard} {w : Frame} {op : Operation}

private theorem laws (hw : w.Realizes std x) : AttributeLaws x.signature w.choice w.M := by
  rw [← hw.2.1]
  exact hw.2.2.2.text.attributes

theorem functionMark_sound {d : SymbolDecl} {rs : Readings} {c : Choice}
    (extendsRs : ExtendsReadings c rs) (check : functionMark rs d = true) : FunctionAt c d := by
  simp only [functionMark, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at check
  rcases check with bareMark | ⟨choice, named⟩
  · exact .inl bareMark
  · exact .inr ⟨extendsRs.of_selected choice, named⟩

theorem constructorMark_sound {d : SymbolDecl} {rs : Readings} {c : Choice}
    (ext : ExtendsReadings c rs) (ok : constructorMark rs d = true) :
    bare d.attrs "constructor" = true ∧ ¬ FunctionAt c d := by
  rcases Bool.or_eq_true_iff.mp ok with stable|exactForm
  · exact stableConstructor.sound stable c
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at exactForm
  exact ⟨exactForm.1.1,by simp [FunctionAt,exactForm.1.2,ext.of_selected exactForm.2]⟩

theorem constructorHead_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (ok : (make x host).constructorHead op.head = true) :
    ConstructorAt x.signature w.choice op := by
  obtain ⟨d,hit,mark⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨d,plain_declared valid typed hit,constructorMark_sound hw.2.2.1 mark⟩

theorem paired_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (check : (make x host).paired op.head = true) : w.M.Functional op := by
  obtain ⟨d, found, both⟩ := (Option.any_eq_true _ _).mp check
  obtain ⟨totalMark, fn⟩ := Bool.and_eq_true_iff.mp both
  exact (laws hw).totalFunction (plain_declared valid typed found)
    (functionMark_sound hw.2.2.1 fn) totalMark

/-- A written sentence or a path of functional legs supplies evidence.
    The declaration tests each need their own explicit reading. -/
theorem functional_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op)
    (check : (make x host).functional op.head = true) : w.M.Functional op := by
  rw [hw.2.1] at typed
  simp only [functional, otherFunctional, Bool.or_eq_true, Bool.and_eq_true, Std.HashSet.contains_iff_mem, beq_iff_eq] at check
  rcases check with both | ((((written | path) | ⟨mark, choice⟩) | unique) | ⟨choice, term⟩)
  · exact paired_sound (host := host) valid hw typed both
  · exact ((Written.Indexed.of_frame valid hw).functional written).apply typed
  · exact composite_sound (host := host) valid hw typed path
  · obtain ⟨d, decl, attr⟩ := marked_declared valid typed mark
    exact (laws hw).functional d op decl attr (hw.2.2.1.of_selected choice)
  · obtain ⟨d, hit, test⟩ := (Option.any_eq_true _ _).mp unique
    obtain ⟨attr, choice⟩ := Bool.and_eq_true_iff.mp test
    exact (laws hw).uniqueOutput d op (plain_declared valid typed hit) attr
      (hw.2.2.1.of_selected (eq_of_beq choice))
  · obtain ⟨d, found, ctor⟩ := (Option.any_eq_true _ _).mp term
    exact (laws hw).ctorCount d op (plain_declared valid typed found) ctor
      (hw.2.2.1.of_selected choice)

/-- The function mark alone contributes only an upper bound. -/
theorem singleValued_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op)
    (check : ((make x host).functional op.head || (make x host).isFunction op.head) = true) :
    w.M.SingleValued op := by
  cases Bool.or_eq_true_iff.mp check with
  | inl full => exact (functional_sound valid hw typed full).2
  | inr mark =>
    rw [hw.2.1] at typed
    obtain ⟨d, found, attr⟩ := (Option.any_eq_true _ _).mp mark
    exact (laws hw).functionBoundAt d op (plain_declared valid typed found)
      (functionMark_sound hw.2.2.1 attr)

theorem total_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op)
    (check : (make x host).total op.head = true) :
    w.M.Total op := by
  simp only [total, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at check
  rcases check with (((both | other) | term) | ⟨rigid, mark⟩) | ⟨choice, mark⟩
  · rw [hw.2.1] at typed
    exact (paired_sound (host := host) valid hw typed both).1
  · exact (functional_sound (host := host) valid hw typed (Bool.or_eq_true_iff.mpr (.inr other))).1
  · rw [hw.2.1] at typed
    obtain ⟨d, found, ctor⟩ := (Option.any_eq_true _ _).mp term
    exact (laws hw).ctorTotal d op (plain_declared valid typed found) ctor
  · rw [hw.2.1] at typed
    exact (laws hw).constructorTotal (rigid_sound hw rigid) op
      (constructorHead_sound valid hw typed mark)
  · rw [hw.2.1] at typed
    obtain ⟨d, decl, attr⟩ := marked_declared valid typed mark
    exact (laws hw).totalBound d op decl attr (.inr (hw.2.2.1.of_selected choice))

/-- A positive read of the selected t396 declaration entails absence
    from either position of every written overload edge. -/
theorem defaultConstructor_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (ok : (make x host).defaultConstructor op.head = true) :
    ConstructorAt x.signature w.choice op ∧ NoConfusionAt x.signature w.choice op ∧ OrdinaryConstructor x.signature op := by
  unfold defaultConstructor ordinary at ok
  obtain ⟨mode,decl⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨found,clear⟩ := Bool.and_eq_true_iff.mp decl
  obtain ⟨d,hit,mark⟩ := (Option.any_eq_true _ _).mp found
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at mark
  have source := plain_declared valid typed hit
  have eligible := constructorMark_sound hw.2.2.1 mark.1
  suffices normal : OrdinaryConstructor x.signature op from
    ⟨⟨d,source,eligible⟩, .inr (.inl ⟨hw.2.2.1.of_selected (eq_of_beq mode),normal⟩), normal⟩
  refine ⟨⟨d,source,eligible.1,mark.2⟩, ?_⟩
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at clear
  intro other
  constructor
  · intro edge
    exact (clear _ ((overloadEdges (host := host)).mpr edge)).1 rfl
  · intro edge
    exact (clear _ ((overloadEdges (host := host)).mpr edge)).2 rfl

theorem freeConstructor_cases (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (ok : (make x host).freeConstructor op.head = true) :
    ConstructorAt x.signature w.choice op ∧
    ((w.choice Point.constructorMeaning.key = "constructors-unless-equated" ∧
      OrdinaryConstructor x.signature op) ∨ UncoveredConstructor x.signature w.choice op) := by
  rcases Bool.or_eq_true_iff.mp ok with ordinary | family
  · obtain ⟨ctor, _, normal⟩ := defaultConstructor_sound valid hw typed ordinary
    exact ⟨ctor,.inl ⟨hw.2.2.1.of_selected (eq_of_beq (Bool.and_eq_true_iff.mp ordinary).1),normal⟩⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at family
  obtain ⟨⟨⟨_, ctor⟩, covered⟩, pick⟩ := family
  obtain ⟨reading, resolved, leaf⟩ := (Option.any_eq_true _ _).mp pick
  refine ⟨constructorHead_sound valid hw typed ctor, .inr ⟨hw.2.2.1.of_selected covered, ?_⟩⟩
  rw [hw.2.2.1.of_selected resolved]
  exact leaf

theorem familyMember_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (ok : (make x host).familyMember op.head = true) :
    ConstructorAt x.signature w.choice op ∧ FamilyMember x.signature w.choice op := by
  simp only [familyMember, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨_, ctor⟩, covered⟩, pick⟩ := ok
  obtain ⟨r, resolved, test⟩ := (Option.any_eq_true _ _).mp pick
  refine ⟨constructorHead_sound valid hw typed ctor, hw.2.2.1.of_selected covered, ?_⟩
  rw [hw.2.2.1.of_selected resolved]
  exact test

theorem uncoveredMember_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled x.signature op)
    (ok : (make x host).uncoveredMember op.head = true) :
    ConstructorAt x.signature w.choice op ∧ UncoveredMember x.signature w.choice op := by
  simp only [uncoveredMember, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨_, ctor⟩, covered⟩, pick⟩ := ok
  obtain ⟨r, resolved, test⟩ := (Option.any_eq_true _ _).mp pick
  refine ⟨constructorHead_sound valid hw typed ctor, hw.2.2.1.of_selected covered, ?_⟩
  rw [hw.2.2.1.of_selected resolved]
  exact test

private theorem comparison_sound (hw : w.Realizes std x)
    (check : ((make x host).info.rigid || (make x host).info.uncontested) = true) :
    rigidAt x.signature w.choice ∨ uncontested x.signature = true :=
  (Bool.or_eq_true_iff.mp check).imp (rigid_sound hw) id

theorem injectiveEvidence_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op)
    (check : (make x host).injectiveEvidence op.head = true) : w.M.Injective op := by
  rw [hw.2.1] at typed
  simp only [injectiveEvidence, injectiveMark, Bool.or_eq_true, Std.HashSet.contains_iff_mem] at check
  rcases check with (((((cast | written) | rigid) | localDecl) | marked) | member) | unit
  · exact directInjection_sound (host := host) valid hw typed cast
  · exact ((Written.Indexed.of_frame valid hw).injective written).apply typed
  · obtain ⟨both,free⟩ := Bool.and_eq_true_iff.mp rigid
    obtain ⟨mode,mark⟩ := Bool.and_eq_true_iff.mp both
    exact (laws hw).monoAt op (constructorHead_sound valid hw typed mark)
      (.inl (.inl (.inr ⟨comparison_sound hw mode,free⟩)))
  · obtain ⟨ctor,localLaw⟩ := freeConstructor_cases valid hw typed localDecl
    exact (laws hw).monoAt op ctor (.inl (.inr localLaw))
  · obtain ⟨d, decl, ok⟩ := declaredWith_declared (host := host) valid typed marked
    obtain ⟨attr, enabled⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨reading, found, test⟩ := (Option.any_eq_true _ _).mp enabled
    apply (laws hw).injective d op decl attr
    rw [hw.2.2.1.of_selected found]
    exact test
  · obtain ⟨ctor, uncovered⟩ := uncoveredMember_sound valid hw typed member
    exact (laws hw).monoAt op ctor (.inr (.inl uncovered))
  · obtain ⟨mode,test⟩ := Bool.and_eq_true_iff.mp unit
    obtain ⟨d,dec,site⟩ := declaredWith_declared (host := host) valid typed test
    have mark : stableConstructor d = true := by
      simp only [Presentation.inertConstructor,Bool.and_eq_true] at site
      exact site.1.1.1.1.1.2
    exact (laws hw).monoAt op ⟨d,dec,stableConstructor.sound mark _⟩
      (.inr (.inr ⟨hw.2.2.1.of_selected (eq_of_beq mode),d,dec,site⟩))

theorem injectiveOn_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op) {ps qs}
    (check : (make x host).injectiveOn op.head ps qs = true) : w.M.InjectiveOn op ps qs := by
  rcases Bool.or_eq_true_iff.mp check with full|restricted
  · intro _ _ _ xs ys _ _
    exact injectiveEvidence_sound valid hw typed full xs ys
  · rw [hw.2.1] at typed
    obtain ⟨both,r⟩ := Bool.and_eq_true_iff.mp restricted
    obtain ⟨identity,l⟩ := Bool.and_eq_true_iff.mp both
    simp only [identityMono,Bool.and_eq_true,beq_iff_eq] at identity
    obtain ⟨⟨⟨⟨_,mode⟩,on⟩,witness⟩,test⟩ := identity
    obtain ⟨e,mem,yes⟩ := List.any_eq_true.mp witness
    obtain ⟨stable,params⟩ := Bool.and_eq_true_iff.mp yes
    have dec : Declared x.signature e (e.operation []) :=
      ⟨mem,by simp [SymbolDecl.operation,List.isEmpty_iff.mp params],rfl,rfl⟩
    obtain ⟨d,decl,site⟩ := declaredWith_declared (host := host) valid typed test
    exact ((laws hw).presentation on _ ⟨e,dec,stableConstructor.sound stable _⟩).identity_injective
      (hw.2.2.1.of_selected mode) decl site ps qs l r

theorem injective_sound (valid : P1.Answerable x) (hw : w.Realizes std x)
    (typed : Written.Profiled w.sig op)
    (check : (make x host).injective op.head = true) : w.M.Injective op :=
  injectiveEvidence_sound (host := host) valid hw typed (Bool.and_eq_true_iff.mp check).1

theorem constructors_disjoint (valid : P1.Answerable x) (hw : w.Realizes std x)
    {a b : Operation} (left : Written.Profiled w.sig a) (right : Written.Profiled w.sig b)
    (same : a.result = b.result)
    (ne : a.head.name ≠ b.head.name)
    (check : ((make x host).rigidMono a.head && (make x host).rigidMono b.head) = true) :
    w.M.Disjoint a b := by
  rw [hw.2.1] at left right
  simp only [rigidMono, Bool.and_eq_true] at check
  obtain ⟨⟨⟨modeA,l⟩,freeA⟩,⟨⟨modeB,r⟩,freeB⟩⟩ := check
  exact (laws hw).separation a b (.inr ⟨comparison_sound hw modeA,freeA⟩)
    (.inr ⟨comparison_sound hw modeB,freeB⟩) (constructorHead_sound valid hw left l)
    (constructorHead_sound valid hw right r) ne same

end KoreLean.Exec.Context
