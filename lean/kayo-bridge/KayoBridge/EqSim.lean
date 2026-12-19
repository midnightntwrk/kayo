import KayoBridge.EqDispatch
import KayoBridge.RuleOutcome

namespace KayoBridge
open KoreLean KayoSpec RuleOutcome

namespace KoreModel
open KoreRuleSet
variable (M : KoreModel) (k : KoreRuleSet)

def pick (m : String) (t s h : Pat) : Picker → Pat
  | .rule i _ => M.apply ("LblR'" ++ m ++ "'" ++ toString i) [t,s,h,intDV 0]
  | .pick a b => M.op "LblPickStep" [pick m t s h a, pick m t s h b]

def next (t s h : Pat) :=
  M.apply ("LblMStep'" ++ k.machine) [M.pick k.machine t s h k.picker, strDV k.machine,t,s,h]

def raw (p q : Pat) := ∃ t s h, p = cfg k.machine t s h ∧ q = M.next k t s h

def model := M.logic (fun ty p q => ty = sortCfg ∧ M.raw k p q)

def projected := k.projectSteps (M.raw k)

variable (σ : SortEnv) (ρ : Valuation (M.model k))

theorem denotes_app (f : String) (ps xs : List Pat)
    (args : ∀ vs, (M.model k).denoteArgs σ ρ ps vs ↔ vs = xs) (z : Pat) :
    (M.model k).denote σ ρ (ctor f ps) z ↔ z = M.apply f xs := by
  change (∃ vs, (M.model k).denoteArgs σ ρ ps vs ∧ z = M.apply f vs) ↔ _
  exact ⟨fun ⟨_, a, b⟩ => b.trans (congrArg _ ((args _).mp a)),
    fun h => ⟨_, (args _).mpr rfl, h⟩⟩

theorem denotes_pick (a : Picker) (z : (M.model k).Val) :
    (M.model k).denote σ ρ (call k.machine (.var tapeVar) (.var stateVar) (.var hookVar) a) z ↔
      z = M.pick k.machine (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) a := by
  induction a generalizing z with
  | rule i fire =>
    refine M.denotes_app k σ ρ _ _ _ ?_ z
    intro vs
    simp [KoreLean.Model.denoteArgs, KoreLean.Model.denote, tapeVar, stateVar, hookVar, intDV,
      KSort.subst, KSort.substList, model, logic]
  | pick a b ha hb =>
    refine M.denotes_app k σ ρ "LblPickStep" _ [_, _] ?_ z
    intro vs
    simp [KoreLean.Model.denoteArgs, ha, hb]
    constructor
    · rintro ⟨_, _, rfl, rfl, _, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨_, _, rfl, rfl, _, rfl, rfl⟩

theorem denotes_lhs (z : Pat) :
    (M.model k).denote σ ρ k.emitted.lhs z ↔
      z = cfg k.machine (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) := by
  refine M.denotes_app k σ ρ "LblMCfg" _ [strDV k.machine, _, _, _] ?_ z
  intro vs
  simp [KoreLean.Model.denoteArgs, KoreLean.Model.denote, tapeVar, stateVar, hookVar, strDV,
    KSort.subst, KSort.substList, model, logic]

theorem denotes_rhs (z : Pat) :
    (M.model k).denote σ ρ k.emitted.rhs z ↔
      z = M.next k (ρ.elem tapeVar) (ρ.elem stateVar) (ρ.elem hookVar) := by
  unfold next
  refine M.denotes_app k σ ρ _ _ _ ?_ z
  intro vs
  simp only [args, KoreLean.Model.denoteArgs, denotes_pick]
  simp [KoreLean.Model.denote, tapeVar, stateVar, hookVar, strDV,
    KSort.subst, KSort.substList, model, logic]

theorem exact_rewrite (p q : Pat) :
    (M.model k).step sortCfg p q ↔ ∃ η : Valuation (M.model k),
      (M.model k).denotes η k.emitted.lhs p ∧ (M.model k).denotes η k.emitted.rhs q := by
  constructor
  · rintro ⟨_,t,s,h,rfl,rfl⟩
    exact ⟨⟨fun x => if x = tapeVar then t else if x = stateVar then s else h, fun _ _ => False⟩,
      (M.denotes_lhs k _ _ _).mpr rfl, (M.denotes_rhs k _ _ _).mpr rfl⟩
  · rintro ⟨η, l, r⟩
    exact ⟨rfl, _, _, _, (M.denotes_lhs k _ η _).mp l, (M.denotes_rhs k _ η _).mp r⟩

theorem rewrite_sound : (M.model k).Satisfies k.request.signature k.emitted.formula := by
  intro _ _ τ _ η _ p _
  refine ⟨trivial, fun l => ⟨_, ⟨rfl, _, _, _, (M.denotes_lhs k τ η p).mp l, rfl⟩,
    (M.denotes_rhs k τ η _).mpr rfl⟩⟩

end KoreModel

variable {S E : Type} [ToKore S] [ToKore E] {M : KoreModel} {k : KoreRuleSet}
  {eqs : EmittedEqSet} {step : S → S → Prop}

structure Layout (S : Type) where
  tapes : S → Pat
  state : S → Pat

def Layout.output (l : Layout S) : KayoRule (S × Option E) → Pat
  | .ok (u, ev) => stepOk (l.tapes u) (l.state u) (toKore ev)
  | .propNone => stepStuck
  | .refused c => abort (ctor "LblRefused" [strDV c])
  | .timeout => abort (ctor "LblRefused" [strDV "timeout"])

structure StepEquations (M : KoreModel) (k : KoreRuleSet) : Prop where
  ok : ∀ t' s' e t s h,
    M.apply ("LblMStep'" ++ k.machine) [stepOk t' s' e, strDV k.machine, t,s,h] =
      cfg k.machine t' s' h
  stuck : ∀ t s h,
    M.apply ("LblMStep'" ++ k.machine) [stepStuck, strDV k.machine, t,s,h] = k.halt t s h
  error : ∀ x t s h,
    M.apply ("LblMStep'" ++ k.machine) [abort x, strDV k.machine, t,s,h] = ctor "LblMErr" [abort x]

theorem EqSound.dispatch (sound : EqSound M eqs)
    (mem : mstep ("LblMStep'" ++ k.machine) ∈ eqs) : StepEquations M k :=
  ⟨fun t' s' e => mstep_0_eq sound mem t' s' e (strDV k.machine),
   mstep_1_eq sound mem (strDV k.machine),
   fun x => mstep_2_eq sound mem x (strDV k.machine)⟩

structure EquationProof (step : S → S → Prop) (k : KoreRuleSet) (eqs : EmittedEqSet)
    (l : Layout S) (eval : S → KayoRule (S × Option E)) : Prop where
  encode : ∀ s, toKore s = cfg k.machine (l.tapes s) (l.state s) hooksNil
  spec : ∀ s u, step s u ↔ ∃ e, eval s = .ok (u, e)
  reduce : ∀ {N}, EqSound N eqs → ∀ s,
    N.pick k.machine (l.tapes s) (l.state s) hooksNil k.picker = l.output (eval s)
  dispatch : mstep ("LblMStep'" ++ k.machine) ∈ eqs

structure EqVerifiedSimulation (M : KoreModel) (eqs : EmittedEqSet)
    (step : S → S → Prop) (k : KoreRuleSet) : Prop
    extends VerifiedSimulation step toKore (M.projected k) where
  equations : EqSound M eqs
  rewrite : (M.model k).Satisfies k.request.signature k.emitted.formula
  exactSteps : ∀ p q, (M.model k).step sortCfg p q ↔ ∃ η : Valuation (M.model k),
    (M.model k).denotes η k.emitted.lhs p ∧ (M.model k).denotes η k.emitted.rhs q

variable {l : Layout S} {eval : S → KayoRule (S × Option E)}

theorem eqSound_determines_picker (proof : EquationProof step k eqs l eval)
    (sound : EqSound M eqs) (s : S) (q : Pat) :
    KoreStep (M.projected k) (toKore s) q ↔ ∃ u, q = toKore u ∧ step s u := by
  have laws := sound.dispatch proof.dispatch
  have config (u : S) : k.Config (toKore u) := ⟨_, _, proof.encode u⟩
  rw [KoreModel.projected, KoreRuleSet.projectSteps_iff]
  constructor
  · rintro ⟨_, ⟨a,b,hq⟩, t,v,h,src,dst⟩
    rw [proof.encode] at src
    obtain ⟨rfl,rfl,rfl⟩ := cfg_inj.mp src
    rw [KoreModel.next, proof.reduce sound] at dst
    cases he : eval s with
    | ok pair =>
      obtain ⟨u, ev⟩ := pair
      rw [he, Layout.output, laws.ok, ← proof.encode] at dst
      exact ⟨_, dst, (proof.spec s _).mpr ⟨_, he⟩⟩
    | propNone =>
      rw [he, Layout.output, laws.stuck] at dst
      exact False.elim ((by decide : "LblMHalt" ≠ "LblMCfg") (ctor_inj.mp (dst.symm.trans hq)).1)
    | refused | timeout =>
      rw [he, Layout.output, laws.error] at dst
      exact False.elim ((by decide : "LblMErr" ≠ "LblMCfg") (ctor_inj.mp (dst.symm.trans hq)).1)
  · rintro ⟨u, rfl, edge⟩
    obtain ⟨ev, he⟩ := (proof.spec s u).mp edge
    refine ⟨config s, config u, _, _, _, proof.encode s, ?_⟩
    rw [KoreModel.next, proof.reduce sound, he, Layout.output, laws.ok, ← proof.encode]

theorem EquationProof.verified (proof : EquationProof step k eqs l eval)
    (sound : EqSound M eqs) : EqVerifiedSimulation M eqs step k where
  forward := fun {_ u} edge => (eqSound_determines_picker proof sound _ _).mpr ⟨u, rfl, edge⟩
  backward := fun {_ _} => (eqSound_determines_picker proof sound _ _).mp
  equations := sound
  rewrite := M.rewrite_sound k
  exactSteps := M.exact_rewrite k

def KoreModel.withInput (N : KoreModel) (rules : KoreRuleSet) (layout : Layout S)
    (input : S → S → Prop) : KoreRuleSet :=
  rules.projectSteps fun p q =>
    N.raw rules p q ∨ ∃ a b, p = toKore a ∧ q = toKore b ∧
      N.pick rules.machine (layout.tapes a) (layout.state a) hooksNil rules.picker = stepStuck ∧
      input a b

theorem EquationProof.withInput [Faithful S] (proof : EquationProof step k eqs l eval)
    (sound : EqSound M eqs) (input : S → S → Prop) :
    VerifiedSimulation (fun a b => step a b ∨ eval a = .propNone ∧ input a b)
      toKore (M.withInput k l input) := by
  have config (a : S) : k.Config (toKore a) := ⟨_, _, proof.encode a⟩
  have stuck (a : S) :
      M.pick k.machine (l.tapes a) (l.state a) hooksNil k.picker = stepStuck ↔ eval a = .propNone := by
    rw [proof.reduce sound]
    cases eval a with
    | ok v => cases v; simp [Layout.output, stepOk, stepStuck, ctor_inj]
    | _ => simp [Layout.output, abort, stepStuck, ctor_inj]
  constructor
  · intro a b edge
    apply (k.projectSteps_iff _ _ _).mpr
    refine ⟨config _, config _, ?_⟩
    rcases edge with e | ⟨none, hit⟩
    · exact .inl ((k.projectSteps_iff _ _ _).mp ((proof.verified sound).forward e)).2.2
    · exact .inr ⟨a, b, rfl, rfl, (stuck a).mpr none, hit⟩
  · intro a q edge
    obtain ⟨src, dst, raw | ⟨b, u, eq, rfl, no, hit⟩⟩ := (k.projectSteps_iff _ _ _).mp edge
    · obtain ⟨u, eq, h⟩ := (proof.verified sound).backward
        ((k.projectSteps_iff _ _ _).mpr ⟨src, dst, raw⟩)
      exact ⟨u, eq, .inl h⟩
    · obtain rfl := toKore_inj eq
      exact ⟨u, rfl, .inr ⟨(stuck _).mp no, hit⟩⟩

theorem EqVerifiedSimulation.lift (sim : EqVerifiedSimulation M eqs step k)
    (old : ForwardSim step toKore k) {s : S} {p : Pat}
    (run : KoreStar (M.projected k) (toKore s) p) : KoreStar k (toKore s) p := by
  obtain ⟨_, rfl, path⟩ := sim.star.mp run
  exact forward_sim_star old path

namespace KoreModel

variable (M : KoreModel) (k : KoreRuleSet) (R : KSort → Pat → Pat → Prop)

theorem rewrite_required (sat : (M.logic R).Satisfies k.request.signature k.emitted.formula)
    (p q : Pat) (edge : M.raw k p q) : R sortCfg p q := by
  obtain ⟨t,s,h,rfl,rfl⟩ := edge
  let η : Valuation (M.logic R) :=
    ⟨fun x => if x = KoreRuleSet.tapeVar then t else if x = KoreRuleSet.stateVar then s else h,
      fun _ _ => False⟩
  have holds := sat sortCfg rfl KSort.var (fun _ hm => False.elim (List.not_mem_nil hm)) η
    (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) (cfg k.machine t s h) trivial
  let ν : Valuation (M.model k) := ⟨η.elem, η.sets⟩
  have static := k.static k.emitted ((k.rule_mem _).mpr rfl)
  have l : (M.logic R).denotes η k.emitted.lhs (cfg k.machine t s h) :=
    (congrFun (KoreLean.Model.final_independent (M := M.model k) R KSort.var ν k.emitted.lhs static.1) (cfg k.machine t s h)).mpr
      ((M.denotes_lhs k _ ν _).mpr rfl)
  obtain ⟨z, edge, out⟩ := holds.2 l
  have r := (congrFun (KoreLean.Model.final_independent (M := M.model k) R KSort.var ν k.emitted.rhs static.2.1) z).mp out
  have e : z = M.next k t s h := (M.denotes_rhs k KSort.var ν z).mp r
  exact e ▸ edge

end KoreModel

theorem EqVerifiedSimulation.of_deterministic_rewrite (sim : EqVerifiedSimulation M eqs step k)
    {R : KSort → Pat → Pat → Prop}
    (sat : (M.logic R).Satisfies k.request.signature k.emitted.formula)
    (det : Deterministic (R sortCfg)) :
    VerifiedSimulation step toKore (k.projectSteps (R sortCfg)) := by
  constructor
  · intro a b e
    obtain ⟨hp,hq,edge⟩ := (k.projectSteps_iff _ _ _).mp (sim.forward e)
    exact (k.projectSteps_iff _ _ _).mpr ⟨hp, hq, M.rewrite_required k R sat _ _ edge⟩
  · intro a q e
    obtain ⟨hp,hq,edge⟩ := (k.projectSteps_iff _ _ _).mp e
    obtain ⟨t,s,h⟩ := hp
    have raw : M.raw k (toKore a) (M.next k t s hooksNil) := ⟨_, _, _, h, rfl⟩
    have eq := det edge (M.rewrite_required k R sat _ _ raw)
    exact sim.backward ((k.projectSteps_iff _ _ _).mpr ⟨⟨_, _, h⟩, hq, eq.symm ▸ raw⟩)

end KayoBridge
