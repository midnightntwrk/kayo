import examples.GeneralSimExamples
import KayoBridge.EqSim
import examples.TokenBankEqs
import examples.DisjointStepperEqs
import examples.GuardedEqs
import examples.Sm83CoroutineEqs
import examples.UtxoEqs

namespace KayoBridge.GeneralSimExamples
open KoreLean KayoSpec Reference RuleOutcome KoreModel

variable {M : KoreModel}

theorem co_u64 (n : Int) : coerceInt (valInt 3 n) = valInt 3 n := rfl

@[simp] theorem num0 : number (valInt 6 0) = 0 := number_int 6 0
@[simp] theorem num1 : number (valInt 6 1) = 1 := number_int 6 1
@[simp] theorem num2 : number (valInt 6 2) = 2 := number_int 6 2
@[simp] theorem num50 : number (valInt 6 50) = 50 := number_int 6 50
@[simp] theorem num100 : number (valInt 6 100) = 100 := number_int 6 100

namespace TokenBank

def layout : Layout TokenBankCfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

theorem picker (sound : EqSound M emittedEqs) (h : __KayoHooks) (s : TokenBankCfg) :
    M.pick rules.machine (layout.tapes s) (layout.state s) hooksNil rules.picker =
      layout.output (TokenBank_step_fn h s) := by
  obtain ⟨⟨a,b,g⟩,⟨⟩⟩ := s
  simp only [TokenBank_step_fn, dispatch_last, reduction, transfer]
  change M.op "LblR'TokenBank'0" [fieldCons "alice" (valInt 3 a.toNat)
    (fieldCons "bob" (valInt 3 b.toNat) (fieldCons "gas" (valInt 3 g.toNat) fieldNil)),
    valUnit, hooksNil, intDV 0] = _
  rw [r_tokenbank_0_0_eq sound]
  have ha := UInt64.toNat_lt a
  have hg := UInt64.toNat_lt g
  by_cases pa : a.toNat > 0
  · by_cases pg : g.toNat ≥ 2
    · simp only [number_int, num0, num1, num2, pa, pg, decide_true, wr_7_0_eq sound, wr_6_0_eq sound, add, width_int, limit,
        sub, show ¬a.toNat < 1 by omega, show ¬g.toNat < 2 by omega, ite_false, co_u64, and_self, ite_true]
      by_cases ov : b.toNat + 1 > 18446744073709551615
      · rw [ite_eq_left ov, ite_eq_left ov]
        exact rf_5_0_eq sound _ _ _ _ _ _
      · rw [ite_eq_right ov, ite_eq_right ov, co_u64, rf_5_1_eq sound]
        · simp [Layout.output, layout, toKore, encodeOption, optNone, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show a.toNat - 1 < 2^64 by omega),
            Nat.mod_eq_of_lt (show b.toNat + 1 < 2^64 by omega), Nat.mod_eq_of_lt (show g.toNat - 2 < 2^64 by omega)]
        · simp [abort, valInt, ctor_inj]
    · simp [pa, pg, wr_7_0_eq sound, wr_6_1_eq sound, Layout.output]
  · simp [pa, wr_7_1_eq sound, Layout.output]

theorem proof (h : __KayoHooks) :
    EquationProof (TokenBankStepRel h) rules emittedEqs layout (TokenBank_step_fn h) where
  encode := fun _ => rfl
  spec := spec h
  reduce := fun sound => picker sound h
  dispatch := by left

theorem verified (sound : EqSound M emittedEqs) (h : __KayoHooks) :
    EqVerifiedSimulation M emittedEqs (TokenBankStepRel h) rules :=
  (proof h).verified sound

theorem term_verified (h : __KayoHooks) :
    EqVerifiedSimulation (termModel emittedEqs) emittedEqs (TokenBankStepRel h) rules :=
  verified term_sound h

theorem verified_supply (sound : EqSound M emittedEqs) (s : TokenBankCfg) {p : Pat}
    (run : KoreStar (M.projected rules) (toKore s) p) :
    ∃ u : TokenBankCfg, p = toKore u ∧
      u.tapes.alice.toNat + u.tapes.bob.toNat = s.tapes.alice.toNat + s.tapes.bob.toNat ∧
      u.tapes.gas ≤ s.tapes.gas :=
  supply s ((verified sound .empty).lift (simulation .empty).forward run)

end TokenBank

namespace Utxo

def layout : Layout UtxoCfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

theorem picker (sound : EqSound M emittedEqs) (h : __KayoHooks) (s : UtxoCfg) :
    M.pick rules.machine (layout.tapes s) (layout.state s) hooksNil rules.picker =
      layout.output (Utxo_step_fn h s) := by
  obtain ⟨⟨a,b⟩,mode⟩ := s
  simp only [Utxo_step_fn, dispatch_last, reduction]
  change M.op "LblR'Utxo'0" [fieldCons "paid" (valInt 3 b.toNat)
    (fieldCons "unspent" (valInt 3 a.toNat) fieldNil), toKore mode, hooksNil, intDV 0] = _
  cases mode with
  | Available =>
    simp only [toKore, r_utxo_0_0_eq sound, redeem, number_int, num0]
    by_cases pa : a.toNat > 0
    · by_cases pb : b = 0
      · subst b
        have := a.toNat_lt
        simp [pa, show number (valInt 3 0) = 0 from number_int 3 0, wr_5_0_eq sound, wr_4_0_eq sound, add, width_int, limit,
          show ¬18446744073709551615 < a.toNat by omega, rf_3_0_eq sound]
        rfl
      · have nz : b.toNat ≠ 0 := fun e => pb (UInt64.toNat_inj.mp e)
        simp [pa, pb, nz, wr_5_0_eq sound, wr_4_1_eq sound, Layout.output]
    · simp [pa, wr_5_1_eq sound, Layout.output]
  | Spent =>
    apply r_utxo_0_1_eq sound
    intro _ _ _ _ eq
    exact (by decide : valCtor "Utxo" "Available" listNil ≠ toKore UtxoState.Spent)
      (List.cons.inj (List.cons.inj eq).2).1

theorem proof (h : __KayoHooks) :
    EquationProof (UtxoStepRel h) rules emittedEqs layout (Utxo_step_fn h) where
  encode := fun _ => rfl
  spec := spec h
  reduce := fun sound => picker sound h
  dispatch := by left

theorem verified (sound : EqSound M emittedEqs) (h : __KayoHooks) :
    EqVerifiedSimulation M emittedEqs (UtxoStepRel h) rules :=
  (proof h).verified sound

theorem term_verified (h : __KayoHooks) :
    EqVerifiedSimulation (termModel emittedEqs) emittedEqs (UtxoStepRel h) rules :=
  verified term_sound h

theorem verified_conservation (sound : EqSound M emittedEqs) (s : UtxoCfg) {p : Pat} (run : KoreStar (M.projected rules) (toKore s) p) :
    ∃ u, p = toKore u ∧ value u = value s :=
  conservation s ((verified sound .empty).lift (simulation .empty).forward run)

end Utxo

namespace DisjointStepper

def layout : Layout DisjointStepperCfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

theorem picker (sound : EqSound M emittedEqs) (h : __KayoHooks) (s : DisjointStepperCfg) :
    M.pick rules.machine (layout.tapes s) (layout.state s) hooksNil rules.picker =
      layout.output (DisjointStepper_step_fn h s) := by
  have pickMem : pickstep ∈ emittedEqs := by right; right; right; right; right; right; right; right; right; left
  obtain ⟨⟨a,b,f⟩,⟨⟩⟩ := s
  simp only [DisjointStepper_step_fn, dispatch_last, left_eq, right_eq, left, right]
  let xs := [fieldCons "fuel" (valInt 3 f.toNat) (fieldCons "x" (valInt 3 a.toNat)
    (fieldCons "y" (valInt 3 b.toNat) fieldNil)), valUnit, hooksNil, intDV 0]
  change M.op "LblPickStep" [M.op "LblR'DisjointStepper'0" xs, M.op "LblR'DisjointStepper'1" xs] = _
  unfold xs
  rw [r_disjointstepper_0_0_eq sound, r_disjointstepper_1_0_eq sound]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hf := f.toNat_lt
  by_cases pf : f.toNat > 0
  · simp only [number_int, num0, pf, decide_true, wr_7_0_eq sound, wr_15_0_eq sound, true_and]
    by_cases gt : a.toNat > b.toNat
    · have bound : ¬18446744073709551615 < b.toNat + 1 := by omega
      simp [gt, wr_6_0_eq sound, add, width_int, limit, sub, show ¬a.toNat < 1 by omega, show ¬f.toNat < 1 by omega, bound, co_u64, rf_5_0_eq sound, pickstep_1_eq sound pickMem,
        kayoDispatch, Layout.output, layout, toKore, encodeOption, optNone, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show a.toNat - 1 < 2^64 by omega),
        Nat.mod_eq_of_lt (show b.toNat + 1 < 2^64 by omega),
        Nat.mod_eq_of_lt (show f.toNat - 1 < 2^64 by omega)]
    · simp only [gt, decide_false, wr_6_1_eq sound, pickstep_0_eq sound pickMem, ite_false, kayoDispatch]
      by_cases lt : a.toNat < b.toNat
      · have bound : ¬18446744073709551615 < a.toNat + 1 := by omega
        simp [lt, wr_14_0_eq sound, add, width_int, limit, sub, show ¬b.toNat < 1 by omega, show ¬f.toNat < 1 by omega, bound, co_u64, rf_13_0_eq sound, Layout.output, layout,
          toKore, encodeOption, optNone, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (show a.toNat + 1 < 2^64 by omega),
          Nat.mod_eq_of_lt (show b.toNat - 1 < 2^64 by omega),
          Nat.mod_eq_of_lt (show f.toNat - 1 < 2^64 by omega)]
      · simp [lt, wr_14_1_eq sound, Layout.output]
  · simp [pf, wr_7_1_eq sound, wr_15_1_eq sound, pickstep_0_eq sound pickMem, kayoDispatch, Layout.output]

theorem proof (h : __KayoHooks) :
    EquationProof (DisjointStepperStepRel h) rules emittedEqs layout (DisjointStepper_step_fn h) where
  encode := fun _ => rfl
  spec := spec h
  reduce := fun sound => picker sound h
  dispatch := by left

theorem verified (sound : EqSound M emittedEqs) (h : __KayoHooks) :
    EqVerifiedSimulation M emittedEqs (DisjointStepperStepRel h) rules :=
  (proof h).verified sound

theorem term_verified (h : __KayoHooks) :
    EqVerifiedSimulation (termModel emittedEqs) emittedEqs (DisjointStepperStepRel h) rules :=
  verified term_sound h

theorem verified_conservation (sound : EqSound M emittedEqs) (s : DisjointStepperCfg) {p : Pat} (run : KoreStar (M.projected rules) (toKore s) p) :
    ∃ u, p = toKore u ∧ safe s u :=
  conservation s ((verified sound .empty).lift (simulation .empty).forward run)

end DisjointStepper

namespace Guarded

def layout : Layout GuardedCfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

theorem picker (sound : EqSound M emittedEqs) (h : __KayoHooks) (s : GuardedCfg) :
    M.pick rules.machine (layout.tapes s) (layout.state s) hooksNil rules.picker =
      layout.output (Guarded_step_fn h s) := by
  have pickMem : pickstep ∈ emittedEqs := by right; right; right; right; right; right; right; right; right; left
  obtain ⟨⟨x,done⟩,⟨⟩⟩ := s
  simp only [Guarded_step_fn, dispatch_last, bad_eq, good_eq, bad, good]
  let xs := [fieldCons "done" (valBool done) (fieldCons "x" (valInt 3 x.toNat) fieldNil),
    valUnit, hooksNil, intDV 0]
  change M.op "LblPickStep" [M.op "LblR'Guarded'0" xs, M.op "LblR'Guarded'1" xs] = _
  unfold xs
  cases done
  · rw [r_guarded_0_0_eq sound, r_guarded_1_0_eq sound, we_5_0_eq sound]
    by_cases gt : x.toNat > 50
    · simp only [number_int, num50, gt, decide_true, wr_4_0_eq sound, add, width_int, limit, num100,
        true_and, ite_true]
      by_cases ov : x.toNat + 100 > 18446744073709551615
      · rw [ite_eq_left ov, ite_eq_left ov]
        change M.op "LblPickStep" [M.op "LblRf'3" [_, abort (ctor "LblRefused" [strDV "int-overflow"]), _, _, _], _] = _
        rw [rf_3_0_eq sound, pickstep_2_eq sound pickMem]
        rfl
      · rw [ite_eq_right ov, ite_eq_right ov, co_u64, rf_3_1_eq sound, pickstep_1_eq sound pickMem]
        · simp [kayoDispatch, Layout.output, layout, toKore, encodeOption, optSome,
            Nat.mod_eq_of_lt (show x.toNat + 100 < 2^64 by omega)]
        · simp [abort, valInt, ctor_inj]
    · have le := Nat.le_of_not_gt gt
      simp [gt, le, wr_4_1_eq sound, pickstep_0_eq sound pickMem, wr_11_0_eq sound, we_10_0_eq sound,
        add, width_int, limit, show ¬18446744073709551615 < x.toNat + 1 by omega, co_u64, rf_9_0_eq sound,
        kayoDispatch, Layout.output, layout, toKore, encodeOption, optSome,
        Nat.mod_eq_of_lt (show x.toNat + 1 < 2^64 by omega)]
  · rw [r_guarded_0_1_eq sound, r_guarded_1_1_eq sound, pickstep_0_eq sound pickMem]
    · rfl
    all_goals
      intro _ _ _ _ eq
      exact bool_clash (field_inj.mp (List.cons.inj eq).1).1.symm

theorem proof (h : __KayoHooks) :
    EquationProof (GuardedStepRel h) rules emittedEqs layout (Guarded_step_fn h) where
  encode := fun _ => rfl
  spec := spec h
  reduce := fun sound => picker sound h
  dispatch := by left

theorem verified (sound : EqSound M emittedEqs) (h : __KayoHooks) :
    EqVerifiedSimulation M emittedEqs (GuardedStepRel h) rules :=
  (proof h).verified sound

theorem term_verified (h : __KayoHooks) :
    EqVerifiedSimulation (termModel emittedEqs) emittedEqs (GuardedStepRel h) rules :=
  verified term_sound h

theorem verified_atomic (sound : EqSound M emittedEqs) (s : GuardedCfg) {p : Pat} (run : KoreStar (M.projected rules) (toKore s) p) :
    ∃ u, p = toKore u ∧ committed s u :=
  atomic s ((verified sound .empty).lift (simulation .empty).forward run)

end Guarded

namespace Sm83Coroutine

def layout : Layout Sm83CoroutineCfg := ⟨fun s => toKore s.tapes, fun s => toKore s.state⟩

theorem string_dv {a b : String} : strDV a = strDV b ↔ a = b :=
  ⟨fun h => toKore_inj (α := String) (congrArg (fun p => ctor "LblVStr" [p]) h), congrArg _⟩

theorem wrapped (a : UInt8) (h : Pat) :
    coerceInt (wrap [ctor "LblLCons" [valInt 0 a.toNat, ctor "LblLCons" [valInt 6 1, listNil]], h]) =
      valInt 0 (a + 1).toNat := by
  change valInt 0 ((number (valInt 0 a.toNat) + number (valInt 6 1)) % 256 : Nat) = _
  rw [number_int, num1, UInt8.toNat_add]
  rfl

set_option maxHeartbeats 1000000 in
theorem picker (sound : EqSound M emittedEqs) (h : __KayoHooks) (s : Sm83CoroutineCfg) :
    M.pick rules.machine (layout.tapes s) (layout.state s) hooksNil rules.picker =
      layout.output (Sm83Coroutine_step_fn h s) := by
  have pickMem : pickstep ∈ emittedEqs := by right; right; right; right; right; right; right; right; left
  obtain ⟨⟨ops,a,b⟩,mode⟩ := s
  simp only [Sm83Coroutine_step_fn, dispatch_last, request_eq, increment_eq, halt_eq]
  let xs := [fieldCons "a" (valInt 0 a.toNat) (fieldCons "b" (valInt 0 b.toNat)
    (fieldCons "ops" (ctor "LblVList" [encodeList toKore ops]) fieldNil)), toKore mode, hooksNil, intDV 0]
  change M.op "LblPickStep" [M.op "LblR'Sm83Coroutine'0" xs,
    M.op "LblPickStep" [M.op "LblR'Sm83Coroutine'2" xs, M.op "LblR'Sm83Coroutine'3" xs]] = _
  unfold xs
  cases mode
  case' Running =>
    rcases ops with _ | ⟨_ | _ | _, _⟩
    all_goals
      simp only [toKore, encodeList, requestJoy, increment, halt, kayoDispatch,
        r_sm83coroutine_0_0_eq sound, r_sm83coroutine_2_0_eq sound, r_sm83coroutine_3_0_eq sound,
        ss_3_0_eq sound, wrapped, rf_4_0_eq sound, rf_15_0_eq sound, rf_18_0_eq sound,
        pickstep_1_eq sound pickMem]
      try rfl
  all_goals
    try rw [r_sm83coroutine_0_1_eq sound]
    try rw [r_sm83coroutine_2_1_eq sound]
    try rw [r_sm83coroutine_3_1_eq sound]
  all_goals
    simp [toKore, field_inj, listCons, listNil, valCtor, valCtorS, ctor_inj, string_dv, pickstep_0_eq sound pickMem]

  all_goals first | rfl | rcases ops with _ | ⟨_ | _ | _, _⟩ <;> rfl

theorem proof (h : __KayoHooks) :
    EquationProof (Sm83CoroutineStepRel h) rules emittedEqs layout (Sm83Coroutine_step_fn h) where
  encode := fun _ => rfl
  spec := spec h
  reduce := fun sound => picker sound h
  dispatch := by left

theorem verified (sound : EqSound M emittedEqs) (h : __KayoHooks) :
    EqVerifiedSimulation M emittedEqs (Sm83CoroutineStepRel h) rules :=
  (proof h).verified sound

theorem term_verified (h : __KayoHooks) :
    EqVerifiedSimulation (termModel emittedEqs) emittedEqs (Sm83CoroutineStepRel h) rules :=
  verified term_sound h

theorem verified_safety (sound : EqSound M emittedEqs) (s : Sm83CoroutineCfg) {p : Pat} (run : KoreStar (M.projected rules) (toKore s) p) :
    ∃ u : Sm83CoroutineCfg, p = toKore u ∧
      u.tapes.b = s.tapes.b ∧ u.tapes.ops.length ≤ s.tapes.ops.length :=
  safety s ((verified sound .empty).lift (simulation .empty).forward run)

end Sm83Coroutine

open TokenBank

def inertRules : KoreRuleSet := ⟨"TokenBank", .rule 0 fun _ _ => False⟩

theorem inert_baseline : inertRules.request = TokenBank.rules.request ∧
    inertRules.symbols = TokenBank.rules.symbols ∧ ModelRuleSound inertRules :=
  ⟨rfl, rfl, model_rule_sound inertRules (fun _ _ _ h => False.elim h)⟩

def inertModel : KoreModel :=
  ⟨fun f xs => if f = "LblR'TokenBank'0" then stepStuck else (termModel emittedEqs).op f xs⟩

theorem inert_raw (p q : Pat) : inertModel.raw TokenBank.rules p q ↔ inertRules.raw p q := by
  have stuck (t s h : Pat) : inertModel.next TokenBank.rules t s h = inertRules.halt t s h := by
    exact mstep_1_eq term_sound (by left) (strDV "TokenBank") t s h
  simp only [KoreModel.raw, stuck]
  simp [KoreRuleSet.raw, KoreRuleSet.output, inertRules, TokenBank.rules,
    Picker.select]

def sourceBank : TokenBankCfg := ⟨⟨1, 0, 2⟩, ()⟩
def targetBank : TokenBankCfg := ⟨⟨0, 1, 0⟩, ()⟩

theorem accepted : TokenBankStepRel .empty sourceBank targetBank :=
  (TokenBank.spec _ _ _).mpr ⟨none, rfl⟩

theorem inert_rejects :
    KoreStep TokenBank.rules (toKore sourceBank) (toKore targetBank) ∧
    ¬ KoreStep (inertModel.projected TokenBank.rules) (toKore sourceBank) (toKore targetBank) := by
  refine ⟨(TokenBank.simulation .empty).forward accepted, ?_⟩
  rw [KoreModel.projected, KoreRuleSet.projectSteps_iff, inert_raw]
  intro h
  exact (inertRules.projected.mpr h).2.2

theorem inert_picker_refuted : ¬ EqSound inertModel TokenBank.emittedEqs :=
  fun sound => inert_rejects.2 ((verified sound .empty).forward accepted)

theorem rewrite_alone_permits_extra_steps :
    let N := termModel TokenBank.emittedEqs
    let R := fun (_ : KSort) (_ _ : Pat) => True
    EqSound N emittedEqs ∧
    (N.logic R).Satisfies rules.request.signature rules.emitted.formula ∧
    ¬ BackwardSim (TokenBankStepRel .empty) toKore (rules.projectSteps (R sortCfg)) := by
  intro N R
  refine ⟨term_sound, ?_, ?_⟩
  · intro _ _ σ _ η _ p _
    let ν : Valuation (N.model rules) := ⟨η.elem, η.sets⟩
    have static := rules.static rules.emitted ((rules.rule_mem _).mpr rfl)
    refine ⟨trivial, fun _ => ⟨N.next rules (η.elem KoreRuleSet.tapeVar) (η.elem KoreRuleSet.stateVar) (η.elem KoreRuleSet.hookVar), trivial, ?_⟩⟩
    exact (congrFun (KoreLean.Model.final_independent (M := N.model rules) R σ ν
      rules.emitted.rhs static.2.1) _).mpr ((N.denotes_rhs rules σ ν _).mpr rfl)
  · intro back
    have edge : KoreStep (rules.projectSteps (R sortCfg)) (toKore sourceBank) (toKore sourceBank) :=
      (rules.projectSteps_iff _ _ _).mpr ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, trivial⟩
    obtain ⟨u,eq,step⟩ := back edge
    obtain rfl := toKore_inj eq
    obtain ⟨e,he⟩ := (spec .empty _ _).mp step
    have real : TokenBank_step_fn .empty sourceBank = .ok (targetBank, none) := rfl
    rw [real] at he
    exact (by decide : targetBank.tapes.alice ≠ sourceBank.tapes.alice)
      (congrArg (fun c : TokenBankCfg => c.tapes.alice) (Prod.mk.inj (KayoRule.ok.inj he)).1)

end KayoBridge.GeneralSimExamples
