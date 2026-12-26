import KoreLean.Proofs.Packet
import KoreLean.Proofs.Structural.Deployed
import KoreLean.Proofs.Generated.TokenDecision

namespace KoreLean.ModelCheck
open Builtin Rulings

variable {sig : Signature} {V : Sentence → Prop} {c : Choice} {M : Model}

private theorem structural (clear : unopposed sig = true)
    (images : HookImages.Laws sig c M) (lookup : Collapse.Lookup sig M)
    (partialMake : PartialMake sig c M) (conditional : Conditional.Laws sig c M)
    (localCover : Collapse.LocalCover sig c M) (generation : Generation.Laws sig c M) :
    Structural.Laws sig c M where
  images := images
  family := fun _ _ edge => False.elim (unopposed_no_below clear edge)
  cycle := fun _ _ edge => False.elim (unopposed_no_below clear edge)
  terms := fun _ _ edge => False.elim (unopposed_no_below clear edge)
  localCover := localCover
  lookup := lookup
  partialMake := partialMake
  generation := generation
  separation := {
    apart := fun _ _ _ edge => False.elim (unopposed_no_below clear edge)
    covered := fun _ _ edge => False.elim (unopposed_no_below clear edge)
    loose := by
      intro _ _ _ _ _ _ _ _ loose
      unfold Separation.looseMember at loose
      simp only [Bool.and_eq_true] at loose
      obtain ⟨f,mem,hit⟩ := List.any_eq_true.mp loose.1.1.1
      have no := List.all_eq_true.mp clear _ (Signature.axiom_occurs mem)
      simp [hit] at no }
  algebra := Algebra.of_clear clear
  conditional := conditional

private theorem inert (clear : unopposed sig = true) (off : NoSortHooks sig)
    (localCover : Collapse.LocalCover sig c M) (generation : Generation.Laws sig c M) :
    Structural.Laws sig c M :=
  structural clear (HookImages.absent fun h _ => off.impossible h)
    (fun _ dom => False.elim (off.impossible dom))
    (fun _ _ _ _ _ dom => False.elim (off.impossible dom))
    (fun _ _ _ _ _ _ _ _ _ _ dom => False.elim (off.impossible dom)) localCover generation

private theorem production (clear : unopposed sig = true) {f : Operation}
    (gen : isGenerator sig c f) : Generation.production sig f := by
  rcases gen with ctor | ⟨_,_,edge,_⟩
  · obtain ⟨d,decl,mark⟩ := ctor.raw
    have ok := List.all_eq_true.mp clear _ (Signature.mem_declarations.mp decl.1)
    have stable : stableConstructor d = true := by
      simpa [mark] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
    exact ⟨d,decl,Bool.or_eq_true_iff.mpr (.inl stable)⟩
  · exact False.elim (unopposed_no_below clear edge)

private theorem constructorCover (clear : unopposed sig = true)
    (ctors : GeneratedModel.constructors sig = true) : Collapse.LocalCover sig c M := by
  intro _ _ _ _ sole
  unfold Collapse.sole at sole
  simp only [Bool.and_eq_true] at sole
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp sole.1.1.2
  have ok := List.all_eq_true.mp clear _ (Signature.mem_declarations.mp mem)
  have mark := List.all_eq_true.mp ctors d mem
  have stable : stableConstructor d = true := by
    simpa [mark] using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2
  simp [stable] at test

private theorem generation (clear : unopposed sig = true)
    (cover : ∀ s, M.NoJunk s (isGenerator sig c) (tokenBase sig M s))
    (finite : ∀ s, Included (M.carrier s) (M.Generated (isGenerator sig c) (tokenBase sig M) s))
    (apart : ∀ f g : Operation, f.head ≠ g.head → M.Disjoint f g) :
    Generation.Laws sig c M := by
  have noToken (plain : Generation.plain sig = true) {s z} (base : tokenBase sig M s z) : False := by
    obtain ⟨_,mem,d,rfl,hooked,_⟩ := base
    have off := List.all_eq_true.mp plain _ mem
    simp [hooked] at off
  constructor
  · intro plain _ s _ v hv
    rcases cover s v hv with base | ⟨f,gen,eq,prod⟩
    · exact False.elim (noToken plain base)
    · exact .inr ⟨f,production clear gen,eq,prod⟩
  · intro plain _ _ s _ v hv P _ step
    exact finite s v hv P (fun _ _ base => False.elim (noToken plain base))
      (fun f gen => step f (production clear gen))
  · exact fun _ _ f g _ _ _ _ ne _ => apart f g ne

private theorem finiteLaws (clear : unopposed sig = true) (off : NoSortHooks sig)
    (ctors : GeneratedModel.constructors sig = true)
    (R : KSort → TermModel.Term → TermModel.Term → Prop) :
    Structural.Laws sig c (GeneratedModel.algebra sig R) := by
  apply inert clear off (constructorCover clear ctors)
  apply generation clear (GeneratedModel.cover sig R clear) (GeneratedModel.generated sig R clear)
  rintro f g ne v ⟨xs,_,hx⟩ ⟨ys,_,hy⟩
  change v = TermModel.Term.node f.head xs at hx
  change v = TermModel.Term.node g.head ys at hy
  exact ne (TermModel.Term.node.inj (hx.symm.trans hy)).1

private theorem packetLaws (a : PacketModel.Profile sig) (R : PacketModel.Steps) :
    Structural.Laws sig c (PacketModel.algebra sig R) :=
  structural a.clear
    ⟨fun _ _ _ _ named => False.elim (a.noNamed named),
     fun _ _ _ _ _ _ named => False.elim (a.noNamed named)⟩
    (fun _ dom => False.elim (a.absent dom (by decide)))
    (fun _ _ _ _ named => False.elim (a.noNamed named))
    (fun _ _ _ _ _ _ _ _ decl key => False.elim (a.noHook decl key))
    (constructorCover a.clear a.constructors)
    (generation a.clear (PacketModel.cover a) (PacketModel.generated a) PacketModel.disjointHeads)

private theorem freeDecl (pr : sig.Presents V) (clear : unopposed sig = true)
    {h : Head} (free : Generation.free sig h = true) :
    ∃ d ∈ sig.declarations, sig.symbols[h.name]? = some d ∧ bare d.attrs "constructor" = true := by
  obtain ⟨d,found,test⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp free).1
  simp only [Bool.and_eq_true] at test
  rcases ((pr.symbol _ _).mp found).1 with mem | ⟨l,r,mem⟩
  · exact ⟨d,Signature.mem_declarations.mpr ((pr.text _).mpr mem),found,test.1.1.2⟩
  · exact False.elim (unopposed_no_alias clear d l r ((pr.text _).mpr mem))

private theorem uncovered (none : SingletonModel.noConstructors sig = true)
    {s} (hit : Generation.covered sig s = true) : False := by
  obtain ⟨d,mem,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hit).2
  have no := List.all_eq_true.mp none d mem
  simp [stableConstructor,(Bool.not_eq_true' _).mp no] at test

private theorem noCover (none : SingletonModel.noConstructors sig = true) :
    Collapse.LocalCover sig c M := by
  intro _ _ d mem sole
  have no := List.all_eq_true.mp none d mem
  simp [Collapse.sole,stableConstructor,(Bool.not_eq_true' _).mp no] at sole

private theorem noGeneration (pr : sig.Presents V) (clear : unopposed sig = true)
    (none : SingletonModel.noConstructors sig = true) : Generation.Laws sig c M where
  cover := fun _ _ _ hit => False.elim (uncovered none hit)
  finite := fun _ _ _ _ hit => False.elim (uncovered none hit)
  instances := by
    intro _ _ _ _ _ _ free
    obtain ⟨d,mem,_,mark⟩ := freeDecl pr clear free
    have no := List.all_eq_true.mp none d mem
    simp [mark] at no

private theorem monoFree (pr : sig.Presents V) (clear : unopposed sig = true)
    (mono : GeneratedModel.monomorphic sig = true) {f : Operation}
    (profile : sig.profile? f.head = some (f.args,f.result))
    (free : Generation.free sig f.head = true) :
    isConstructor sig f ∧ f.head.sorts = [] := by
  obtain ⟨d,mem,lookup,mark⟩ := freeDecl pr clear free
  have params := List.isEmpty_iff.mp (List.all_eq_true.mp mono d mem)
  have arity : d.params.length = f.head.sorts.length := by
    apply Classical.byContradiction
    intro ne
    simp [Signature.profile?,lookup,guard,ne] at profile
    contradiction
  have empty : f.head.sorts = [] := List.length_eq_zero_iff.mp (by rw [← arity, params]; rfl)
  have name := ((pr.symbol _ _).mp lookup).2
  refine ⟨⟨d,⟨mem,arity.symm,by rw [empty]; rfl,?_⟩,mark⟩,empty⟩
  cases f with
  | mk h ts s =>
    cases h with
    | mk n us =>
      simp only at name empty
      subst us
      simp [Signature.profile?,lookup,params,guard] at profile
      simp [SymbolDecl.operation,name,params,profile.1.symm,profile.2.symm,KSort.substList_map]

private theorem singletonLaws (pr : sig.Presents V) (clear : unopposed sig = true)
    (off : NoSortHooks sig) (mono : GeneratedModel.monomorphic sig = true)
    (one : SingletonModel.Unique sig) (shallow : c Point.finiteTerms.key = "one-step")
    (R : KSort → Unit → Unit → Prop) : Structural.Laws sig c (SingletonModel.algebra R) := by
  apply inert clear off (fun _ _ _ _ _ _ _ => trivial)
  constructor
  · intro _ _ s covered z _
    obtain ⟨d,mem,test⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp covered).2
    have params := List.isEmpty_iff.mp (List.all_eq_true.mp mono d mem)
    simp only [Bool.and_eq_true,params,List.length_nil,List.replicate_zero,beq_iff_eq] at test
    let f := d.operation []
    have decl : Declared sig d f := ⟨mem,by rw [params]; rfl,rfl,rfl⟩
    exact .inr ⟨f,⟨d,decl,Bool.or_eq_true_iff.mpr (.inl test.1)⟩,test.2,
      List.replicate f.args.length (),GeneratedModel.typed_iff.mpr
      ⟨List.length_replicate.symm,fun _ _ => trivial⟩,trivial⟩
  · intro _ _ generated
    simp [shallow] at generated
  · intro _ _ f g pf pg ff fg ne same
    obtain ⟨a,ha⟩ := monoFree pr clear mono pf ff
    obtain ⟨b,hb⟩ := monoFree pr clear mono pg fg
    exact False.elim (ne (by
      have eq := one f g a b same
      rw [show f.head = ⟨f.head.name,f.head.sorts⟩ from rfl, eq, ha, ← hb]))

variable {x : Request} {p : Choice → Formula → Option Nat}

theorem constructor_deployed (guarded : noDomains x.signature = true)
    (ok : SingletonModel.supports x = true ∨ GeneratedModel.supports x = true)
    (h : P3 (baseP p) x) : P3 (Structural.deployed p) x := by
  obtain ⟨_,c,_,ext,law⟩ := h
  let std := Structural.deployed p
  rcases ok with shallow | finite
  · obtain ⟨pass,clear,static,fragment⟩ := of_decide_eq_true shallow
    have valid := ((P1.refusal_none x).mp pass).1
    have pr := valid.requestPresents x
    have off := (noDomains_sound pr guarded).toNoSortHooks
    let w := SingletonModel.base std x.signature c
    have hooks := Backend.runtime_preserves.hooks (x := x) valid clear guarded c w.maximal.M
    rcases fragment with none | ⟨reading,mono,unique⟩
    · obtain ⟨one,free⟩ := SingletonModel.without_constructors c none
      exact SingletonModel.model_of_clear clear one free ext law.readings static hooks
        ⟨trivial,inert clear off (noCover none) (noGeneration pr clear none)⟩
    · have one := SingletonModel.unique_sound mono unique
      have read := ext _ _ reading
      exact SingletonModel.model clear one read ext law.readings static hooks
        ⟨trivial,singletonLaws pr clear off mono one read w.Transition⟩
  · obtain ⟨pass,clear,ctors,seed,static⟩ := of_decide_eq_true finite
    have valid := ((P1.refusal_none x).mp pass).1
    have pr := valid.requestPresents x
    let w := GeneratedModel.base std x.signature c
    exact GeneratedModel.model valid clear ctors (GeneratedModel.seeds_sound pr seed) ext law.readings
      ((GeneratedModel.static_iff (w := w)).mp static)
      (Backend.runtime_preserves.hooks (x := x) valid clear guarded c w.maximal.M)
      ⟨trivial,finiteLaws clear (noDomains_sound pr guarded).toNoSortHooks ctors w.Transition⟩

theorem packet_deployed (ok : PacketModel.supports x = true)
    (h : P3 (baseP p) x) : P3 (Structural.deployed p) x := by
  obtain ⟨_,c,_,ext,law⟩ := h
  have hw := PacketModel.realizes (ps := Registry.parameters) p ok ext law.readings
  let w := PacketModel.base (baseP p) x.signature c
  exact liftP3 p ⟨w.maximal.M,c,w.unstated,ext,hw.2.2.2,
    packetLaws (PacketModel.supported ok).2.1 w.Transition⟩

theorem token_deployed (ok : TokenModel.supports Registry.parameters x = true)
    (h : P3 (baseP p) x) : P3 (Structural.deployed p) x := by
  obtain ⟨_,c,_,ext,law⟩ := h
  have sat := Registry.satisfiable_iff.mpr
    (show ∃ a, ExtendsReadings a x.readings ∧ Registry.Admissible Registry.parameters a from
      ⟨c,ext,law.readings⟩)
  obtain ⟨assign,allow⟩ := Registry.completion_correct sat
  obtain ⟨valid,clear,static,hooks,free⟩ := TokenModel.supported ok
  have hw := TokenModel.realizes p valid.1 clear static hooks free assign allow (TokenModel.fresh_ok _)
  apply liftP3
  refine ⟨_,_,_,assign,hw.2.2.2,inert clear hooks.toNoSortHooks ?_ ?_⟩
  · rcases (of_decide_eq_true ok).2.2.2.2 with none | inactive
    · exact noCover none
    · exact fun mode => False.elim (inactive.2 mode)
  · rcases (of_decide_eq_true ok).2.2.2.2 with none | inactive
    · exact noGeneration (valid.1.requestPresents x) clear none
    · have no : ¬ Generation.generates (Registry.completion Registry.parameters x.readings) :=
        fun gen => gen.elim inactive.2 inactive.1
      exact ⟨fun _ gen => False.elim (no gen),fun _ gen => False.elim (no gen),
        fun _ gen => False.elim (no gen)⟩

end KoreLean.ModelCheck
