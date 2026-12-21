import KoreLean.Proofs.Structural.SequenceModel
import KoreLean.Proofs.Generated.PlainRuntime
import KoreLean.Proofs.Diagnostic.Unwritten

namespace KoreLean.Rulings.FreeSequence
open Builtin Collections

variable {x : Request} {q : FreeSequence} {c : Choice}

theorem structural (h : Checked q x) : Structural.Laws x.signature c q.model := by
  have data : Collapse.LocalCover x.signature c q.model := by
    intro _ _ _ _ site
    have all := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp site).1).2
    have marked := List.all_eq_true.mp h.marked ⟨⟨q.wrap,[]⟩,[World.k],q.state⟩
      (by simp [constructors])
    obtain ⟨d,mem,good⟩ := List.any_eq_true.mp marked
    simp only [Bool.and_eq_true,decide_eq_true_eq] at good
    have nil := List.all_eq_true.mp all d mem
    simp [good.2] at nil
    have args := congrArg Operation.args good.1.2
    simp [SymbolDecl.operation,nil] at args
  have acyclic : CyclicCast.Laws x.signature q.model := by
    intro _ _ a b
    exact False.elim ((edge h a).2.2 ((edge h a).1.symm.trans (edge h b).2.1))
  have families : Family.Laws x.signature c q.model := by
    intro a s sub _ _ _ p g ts us test
    simp only [Family.site,Bool.and_eq_true] at test
    obtain ⟨d,m,prod⟩ := List.any_eq_true.mp test.1.1.1.2
    simp only [Bool.and_eq_true,Bool.or_eq_true] at prod
    have dec : Declared x.signature d ⟨p,ts,s⟩ := by unfold Declared; exact of_decide_eq_true prod.1.1.1.1.1.1.1
    have req : q.Required d := by
      rcases prod.1.2 with term|anywhere
      · unfold Required; grind
      · rw [(allowed h m).2.1] at anywhere; contradiction
    exact False.elim (outside h (shape h dec req) (edge h sub).2.2 (edge h sub).2.1)
  refine ⟨HookImages.absent (fun d _ => (plain h).impossible d),families,acyclic,fun _ _ _ dom => False.elim ((plain h).impossible dom),data,fun _ dom => False.elim ((plain h).impossible dom),
    fun _ _ _ _ _ dom => False.elim ((plain h).impossible dom),
    generation h,⟨?_,?_,?_⟩,Algebra.absent (fun _ m => (allowed h m).1),?_⟩
  · intro _ a b sub _ _ d f decl out scope
    have req : q.Required d := by
      rcases scope with ord|⟨ctor,_⟩
      · simp only [Separation.ordinary,Bool.and_eq_true] at ord
        unfold Required; grind
      · exact .inl ctor
    exact False.elim (outside h (shape h decl req) (edge h sub).2.2 (out.trans (edge h sub).2.1))
  · intro a b sub p g both _ decl
    simp only [Separation.twoMembers,Bool.and_eq_true] at both
    exact False.elim (outside h (shape h decl (.inl both.1.2)) (edge h sub).2.2 (edge h sub).2.1)
  · intro _ _ _ _ decl _ on
    rw [(allowed h decl.1).2.1] at on
    contradiction
  · intro _ _ _ _ _ _ _ _ _ _ dom
    exact False.elim ((plain h).impossible dom)

theorem fact (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model)
    (sorted : ρ.Sorted x.signature σ) (p : Pat) (ok : q.law p = true)
    (z : Bool) (inside : q.model.carrier (p.annotatedSort?.getD item |>.subst σ) z) :
    q.model.denote σ ρ p z := by
  have start : q.output q.start = false := beq_eq_false_iff_ne.mpr (Ne.symm h.ws)
  have arg : q.output q.arg = false := beq_eq_false_iff_ne.mpr (Ne.symm h.wa)
  have wrap : q.output q.wrap = true := by simp [output]
  unfold law at ok
  split at ok <;> try simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',bne_iff_ne] at ok
  next v _ _ _ g =>
    obtain ⟨⟨⟨rfl,off⟩,rfl⟩,names⟩ := ok
    refine ⟨false,.inl rfl,inside,fun y => ?_⟩
    rw [Model.app_nullary]
    rcases Bool.or_eq_true_iff.mp names with a|b
    · simp [model,Model.denote,off,Valuation.put,Head.subst,active,eq_of_beq a,start]
    · simp [model,Model.denote,off,Valuation.put,Head.subst,active,eq_of_beq b,arg]
  next v _ _ _ g u =>
    obtain ⟨⟨⟨⟨⟨rfl,off⟩,rfl⟩,el⟩,ne⟩,names⟩ := ok
    have live : q.active (g.subst σ) := by
      rcases Bool.or_eq_true_iff.mp names with a|b
      · exact .inr (.inr (.inl (eq_of_beq (Bool.and_eq_true_iff.mp a).1)))
      · right; right; right; right
        rw [eq_of_beq b]
        simp [injection,Head.subst,KSort.substList,KSort.subst_ground σ _ h.input,item,KSort.subst]
    refine ⟨q.output g.name,?_,inside,fun y => ?_⟩
    · rcases Bool.or_eq_true_iff.mp names with a|b
      · right; rw [eq_of_beq (Bool.and_eq_true_iff.mp a).2,KSort.subst_ground σ _ h.ground]
      · left; rw [eq_of_beq b]; exact beq_eq_false_iff_ne.mpr (Ne.symm h.wi)
    · rw [Model.app_unary]
      simp [model,Model.denote,off,el,ne,Valuation.put,live]
      exact eq_comm
  next =>
    obtain ⟨a,b⟩ := ok
    refine ⟨inside,?_⟩
    rintro ⟨l,r⟩
    obtain ⟨_,_,_,eq⟩ := Model.app_unary.mp r
    have bad := (Model.app_nullary.mp l).2.trans eq.symm
    simp [Head.subst,a,b,start,wrap] at bad
  next =>
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨head,rfl⟩,rfl⟩,rfl⟩,rfl⟩,ex⟩,ey⟩,tx⟩,ty⟩ := ok
    have uniq (v : Var) (t : v.ty = World.k) : ρ.elem v = false := by
      have typed : x.signature.sortOK [] (v.ty.subst σ) = true := by rw [t]; exact h.ok
      have good := (sorted v typed).1
      rw [t] at good
      exact singleton h.sk good
    refine ⟨inside,?_⟩
    rintro ⟨l,_⟩
    obtain ⟨_,_,rel⟩ := Model.app_unary.mp l
    exact Model.app_unary.mpr ⟨false,⟨(Model.elem_iff ex).mpr (uniq _ tx).symm,
      (Model.elem_iff ey).mpr (uniq _ ty).symm⟩,rel⟩
  next =>
    obtain ⟨a,b⟩ := ok
    simp only [Pat.annotatedSort?,Option.getD,b,KSort.subst_ground σ _ h.input] at inside
    rw [singleton h.sn inside]
    left
    exact Model.app_nullary.mpr ⟨.inr (.inl a),by simp [Head.subst,a,arg]⟩
  next =>
    obtain ⟨⟨⟨a,b⟩,el⟩,rfl⟩ := ok
    cases z with
    | false => exact .inl (Model.app_nullary.mpr ⟨.inl a,by simp [Head.subst,a,start]⟩)
    | true =>
      refine .inr (.inl ⟨false,.inl rfl,Model.app_unary.mpr ⟨false,?_,.inr (.inr (.inl b)),?_⟩⟩)
      · simp [Model.denote,el,Valuation.put]
      · simp [Head.subst,b,wrap]
  next => contradiction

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
  units := Units.formless (fun _ mem => (allowed h mem).1)
  injections := injections h
  builtin := runtime h
  extra := ⟨trivial,structural h⟩

def frame (q : FreeSequence) (x : Request) (c : Choice) : Frame :=
  ⟨Structural.deployed priority,x.signature,c,q.model,fun _ => 50⟩

def val (q : FreeSequence) : Valuation q.model := ⟨fun _ => false,fun _ _ => False⟩

theorem val_sorted : q.val.Sorted x.signature KSort.var :=
  fun _ _ => ⟨.inl rfl,fun _ bad => False.elim bad⟩

theorem left (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model) (z : Bool) :
    q.model.denote σ ρ q.rule.lhs z ↔ z = false := by
  change q.model.denote σ ρ (.app ⟨q.start,[]⟩ []) z ↔ z = false
  rw [Model.app_nullary]
  exact ⟨fun hit => hit.2.symm.trans (beq_eq_false_iff_ne.mpr (Ne.symm h.ws)),
    fun eq => ⟨.inl rfl,(beq_eq_false_iff_ne.mpr (Ne.symm h.ws)).trans eq.symm⟩⟩

theorem right (h : Checked q x) (σ : SortEnv) (ρ : Valuation q.model) :
    q.model.denote σ ρ q.rule.rhs true :=
  Model.app_unary.mpr ⟨false,Model.app_unary.mpr ⟨false,
    Model.app_nullary.mpr ⟨.inr (.inl rfl),beq_eq_false_iff_ne.mpr (Ne.symm h.wa)⟩,
    .inr (.inr (.inr (.inl rfl))),beq_eq_false_iff_ne.mpr (Ne.symm h.wf)⟩,
    .inr (.inr (.inl rfl)),by simp [Head.subst,output]⟩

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
    have matched : (frame priority q x c).MatchAt q.state q.rule KSort.var q.val false :=
      ⟨by change q.rule ∈ x.signature.rules; simp [h.rules],
        fun _ mem => False.elim (List.not_mem_nil mem),KSort.subst_id _,val_sorted,
        (left h _ _ _).mpr rfl⟩
    have hit := right h KSort.var q.val
    refine ⟨q.rule,KSort.var,q.val,⟨⟨KSort.var,q.val,matched,.inr ⟨_,hit⟩⟩,?_⟩,matched,hit⟩
    rintro r lt ⟨_,_,hm,_⟩
    rw [only hm.1] at lt
    exact (Int.lt_irrefl _) lt

theorem model_exists (h : Checked q x) : P3 (Structural.deployed priority) x := by
  obtain ⟨_,ext,legal⟩ := (Registry.accepts_iff.mp h.accepts).has_assignment
  exact Frame.hasModel (realizes priority h ext legal)

theorem excludes (h : Checked q x) :
    ¬ q.model.Generated (fun f => ∃ d, Declared x.signature d f ∧ f.head ≠ ⟨q.free,[]⟩)
      (fun s a => ∃ t, q.model.token s t a) q.state true := by
  intro built
  let P : KSort → Region q.model.Val := fun s z => s ≠ World.k ∧ z = false
  suffices P q.state true from (by decide : true ≠ false) this.2
  apply built P (fun _ _ hit => False.elim hit.choose_spec)
  rintro f ⟨d,decl,ne⟩ xs ty kids _ ⟨active,rfl⟩
  have name : f.head.name = d.name := congrArg (fun op : Operation => op.head.name) decl.2.2.2
  have known (req : q.Required d) : P f.result (q.output f.head.name) := by
    have m := shape h decl req
    simp [constructors] at m
    rcases m with rfl|rfl|rfl
    · exact ⟨h.sk,beq_eq_false_iff_ne.mpr (Ne.symm h.ws)⟩
    · exact ⟨h.nk,beq_eq_false_iff_ne.mpr (Ne.symm h.wa)⟩
    · cases xs with
      | nil => contradiction
      | cons a as' => exact False.elim ((kids (World.k,a) (.head _)).1 rfl)
  rcases active with start|arg|wrap|free|inj
  · exact known (by unfold Required; grind)
  · exact known (by unfold Required; grind)
  · exact known (by unfold Required; grind)
  · have nil := (allowed h decl.1).2.2.2.2.2.1 (name.symm.trans free)
    have empty := List.length_eq_zero_iff.mp (decl.2.1.trans (by rw [nil]; rfl))
    exact False.elim (ne (by rw [← free,← empty]))
  · have ni : d.name = "inj" := name.symm.trans (congrArg Head.name inj)
    have out : f.result = item := by
      rw [decl.2.2.2,inj]
      exact (allowed h decl.1).2.2.2.2.2.2 ni
    rw [inj,out]
    exact ⟨by decide,beq_eq_false_iff_ne.mpr (Ne.symm h.wi)⟩

theorem witness (rules : Judgments) (valid : P1.Answerable x)
    (s id p call) (ok : (find? x s id (Unwritten.holder s) p call).isSome = true) :
    (catalogueFor Backend.runtime (Structural.deployed priority) rules).FreeFinal x id "empty"
      (Unwritten.holder s) p call := by
  obtain ⟨q,found⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨h,rfl,rfl,rfl,rfl⟩ := checked valid (Option.filter_eq_some_iff.mp found).2
  obtain ⟨c,ext,legal⟩ := (Registry.accepts_iff.mp h.accepts).has_assignment
  refine ⟨_,realizes priority h ext legal,q.state,h.ty,q.val,val_sorted,false,true,
    ?_,?_,?_,⟨q.free,[]⟩,_,rfl,excludes h⟩
  · exact .inr (.inr ⟨rfl,rfl,rfl,.inl rfl,⟨_,_,h.named,rfl,h.fn⟩,frees h⟩)
  · exact Model.app_unary.mpr ⟨false,by simp [frame,Model.denote,Unwritten.holder,Valuation.put],
      .inr (.inr (.inl rfl)),by simp [Head.subst,output]⟩
  · refine ⟨⟨false,?_,.cons ⟨rfl,rfl,rfl⟩ (.refl _)⟩,?_⟩
    · rw [h.start]; exact (left h _ _ _).mpr rfl
    · rintro r ⟨σ,ρ,hm,_⟩
      have mem : r ∈ x.signature.rules := hm.1
      rw [h.rules] at mem
      cases List.mem_singleton.mp mem
      exact (by decide : true ≠ false) ((left h σ ρ _).mp hm.2.2.2.2)

end KoreLean.Rulings.FreeSequence

namespace KoreLean.Backend
open Rulings

variable (priority : Choice → Formula → Option Nat)

theorem deployed_support : runtime.Supports (Structural.deployed priority) := fun _ _ _ h => h

/-- The unwritable end this backend reads holds wherever its finals do. -/
theorem detect_sound (rules : Rulings.Judgments) :
    Exec.Detector.Sound (Rulings.catalogueFor runtime (Structural.deployed priority) rules) detect := by
  have laws := deployed_support priority
  intro x hx fs e held found
  have valid := (P1.Spec.answerable_iff x).mpr hx
  have hooks : ∀ w : Frame, w.Realizes (Structural.deployed priority) x → conversions.hooks x.signature w.choice w.M :=
    fun w hw => laws.laws hw
  refine Rulings.Unwritten.detect_sound
    (compare := (Builtin.Equality.reader (cache x)).compare x.signature x.readings) rfl
    (fun s id p call hits => hits.elim (FreePart.witness priority rules valid s id p call)
      (FreeSequence.witness priority rules valid s id p call))
    (fun w hw => (hooks w hw).2.2.1)
    (fun w hw => (hooks w hw).1.2) (fun w hw => (hooks w hw).1.1.1.1.1.1.2.1.basic.ints)
    (fun w hw ρ hρ => ?_)
    (fun w hw ρ hρ p nodes lives => by
      have typed : ρ.Sorted x.signature KSort.var := by rw [← hw.2.1]; exact hρ
      exact (runtime_sound.basis laws valid w hw).inhabited ρ typed p nodes lives)
    held found
  have sorted := hw.2.2.2.text.sorted
  rw [hw.2.1] at sorted hρ
  exact Builtin.Equality.reader_sound (cache x) x.signature x.readings w.choice hw.2.2.1 w.M sorted
    (reader_laws valid hw (hooks w hw).1.1.1.1.1.1.1) ρ hρ

theorem judged (rules : Rulings.Judgments) :
    Obligations.T3 (Rulings.catalogueFor runtime (Structural.deployed priority) rules)
      (fun x => Exec.judge detect runtime.host x) :=
  Rulings.t3_judged runtime_sound (deployed_support priority) rules (detect_sound priority rules)

end KoreLean.Backend
