import KayoBridge.Reference
import KayoBridge.RuleSim

namespace KayoBridge.GeneralSimExamples
open KoreLean KayoSpec Reference

section
variable {S E : Type} [ToKore S]

def result : KayoRule (S × Option E) → RuleResult → Prop
  | .ok (s, _), z => z = .ok (toKore s)
  | .propNone, _ => False
  | .refused code, z => z = .error code
  | .timeout, z => z = .error "timeout"

def branch (index : Nat) (eval : S → KayoRule (S × Option E)) : Picker :=
  .rule index fun p z => ∃ s, p = toKore s ∧ result (eval s) z

def Matches (a : Picker) (eval : S → KayoRule (S × Option E)) : Prop :=
  ∀ s z, a.select (toKore s) z ↔ result (eval s) z

theorem match_rule [Faithful S] {eval generated : S → KayoRule (S × Option E)}
    (i : Nat) (eq : ∀ s, generated s = eval s) : Matches (branch i eval) generated := by
  intro s z
  simp [branch, Picker.select, eq]

theorem Matches.pick {a b : Picker} {f g : S → KayoRule (S × Option E)}
    (ha : Matches a f) (hb : Matches b g) :
    Matches (.pick a b) (fun s => kayoDispatch (f s) (fun _ => g s)) := by
  intro s z
  simp only [Picker.select, ha s, hb s]
  cases f s <;> simp [result, kayoDispatch]

theorem dispatch_last {α : Type} (r : KayoRule α) :
    kayoDispatch r (fun _ => .propNone) = r := by cases r <;> rfl

structure Simulation (step : S → S → Prop) (k : KoreRuleSet) : Prop where
  forward : ForwardSim step toKore k
  backward : BackwardSim step toKore k

theorem single_rule [Faithful S] (i : Nat) (eval : S → KayoRule (S × Option E)) :
    (branch i eval).Single := by
  rintro p x y ⟨s, rfl, hx⟩ ⟨u, eq, hy⟩
  obtain rfl := toKore_inj eq
  cases h : eval s <;> simp [h, result] at hx hy
  all_goals exact hx.trans hy.symm

structure EmittedSim (step : S → S → Prop) (k : KoreRuleSet) : Prop extends Simulation step k where
  sound : ModelRuleSound k
  config : ∀ s : S, k.Config (toKore s)
  total : ∀ s : S, ∃ q, k.raw (toKore s) q

theorem EmittedSim.normal_form {step : S → S → Prop} {k : KoreRuleSet} (sim : EmittedSim step k)
    {s u : S} (run : Star step s u) (done : Terminal step u) :
    ∃ q, k.raw (toKore u) q ∧ ∀ p, Star k.raw (toKore s) p ∧ Terminal k.raw p ↔ p = q :=
  kore_raw_final sim.sound sim.forward sim.backward run done (sim.config u) (sim.total u)

theorem Matches.total {k : KoreRuleSet} {eval : S → KayoRule (S × Option E)}
    (matchesEval : Matches k.picker eval) (cfgs : ∀ s : S, k.Config (toKore s)) (a : S) :
    ∃ q, k.raw (toKore a) q := by
  obtain ⟨t, s, src⟩ := cfgs a
  have eq (z) := matchesEval a z
  rw [src] at eq
  cases hit : eval a with
  | ok pair =>
    obtain ⟨b, e⟩ := pair
    obtain ⟨x, y, dst⟩ := cfgs b
    exact ⟨toKore b, t, s, hooksNil, src, .inl ⟨x, y, dst, (eq _).mpr (by rw [hit]; rfl)⟩⟩
  | propNone =>
    refine ⟨_, t, s, hooksNil, src, .inr (.inr ⟨rfl, ?_⟩)⟩
    simp [eq, hit, result]
  | refused code =>
    exact ⟨_, t, s, hooksNil, src, .inr (.inl ⟨code, rfl, (eq _).mpr (by rw [hit]; rfl)⟩)⟩
  | timeout =>
    exact ⟨_, t, s, hooksNil, src, .inr (.inl ⟨"timeout", rfl, (eq _).mpr (by rw [hit]; rfl)⟩)⟩

theorem simulate {k : KoreRuleSet} {step : S → S → Prop}
    {eval : S → KayoRule (S × Option E)}
    (one : k.picker.Single) (cfgs : ∀ s : S, k.Config (toKore s))
    (matchEval : Matches k.picker eval)
    (spec : ∀ s u, step s u ↔ ∃ e, eval s = .ok (u, e)) : EmittedSim step k := by
  refine ⟨?_, model_rule_sound k one, cfgs, matchEval.total cfgs⟩
  constructor
  · intro s u edge
    obtain ⟨e, hit⟩ := (spec s u).mp edge
    exact ⟨cfgs s, cfgs u, (matchEval s _).mpr (by rw [hit]; rfl)⟩
  · rintro s p ⟨_, _, fire⟩
    have h := (matchEval s _).mp fire
    cases eq : eval s with
    | ok pair =>
      obtain ⟨u, e⟩ := pair
      rw [eq] at h
      exact ⟨u, Except.ok.inj h, (spec s u).mpr ⟨e, eq⟩⟩
    | _ => simp [eq, result] at h

end

theorem field_inj {name : String} {x y xs ys : Pat} :
    fieldCons name x xs = fieldCons name y ys ↔ x = y ∧ xs = ys := by
  simp [fieldCons, ctor_inj]

instance : Faithful TokenBankCfg where
  injective := by
    rintro ⟨⟨a,b,g⟩, _⟩ ⟨⟨x,y,f⟩, _⟩
    change cfg _ (fieldCons _ (toKore a) (fieldCons _ (toKore b) (fieldCons _ (toKore g) fieldNil))) (toKore ()) hooksNil =
      cfg _ (fieldCons _ (toKore x) (fieldCons _ (toKore y) (fieldCons _ (toKore f) fieldNil))) (toKore ()) hooksNil → _
    simp [cfg_inj, field_inj] <;> grind

instance : Faithful DisjointStepperCfg where
  injective := by
    rintro ⟨⟨a,b,g⟩, _⟩ ⟨⟨x,y,f⟩, _⟩
    change cfg _ (fieldCons _ (toKore g) (fieldCons _ (toKore a) (fieldCons _ (toKore b) fieldNil))) (toKore ()) hooksNil =
      cfg _ (fieldCons _ (toKore f) (fieldCons _ (toKore x) (fieldCons _ (toKore y) fieldNil))) (toKore ()) hooksNil → _
    simp [cfg_inj, field_inj] <;> grind

instance : Faithful GuardedCfg where
  injective := by
    rintro ⟨⟨a,b⟩, _⟩ ⟨⟨x,y⟩, _⟩
    change cfg _ (fieldCons _ (toKore b) (fieldCons _ (toKore a) fieldNil)) (toKore ()) hooksNil =
      cfg _ (fieldCons _ (toKore y) (fieldCons _ (toKore x) fieldNil)) (toKore ()) hooksNil → _
    simp [cfg_inj, field_inj] <;> grind

instance : Faithful UtxoState where
  injective := by intro a b; cases a <;> cases b <;> simp <;> decide

instance : Faithful UtxoCfg where
  injective := by
    rintro ⟨⟨a,b⟩, s⟩ ⟨⟨x,y⟩, t⟩
    change cfg _ (fieldCons _ (toKore b) (fieldCons _ (toKore a) fieldNil)) (toKore s) hooksNil =
      cfg _ (fieldCons _ (toKore y) (fieldCons _ (toKore x) fieldNil)) (toKore t) hooksNil → _
    simp [cfg_inj, field_inj] <;> grind

instance : Faithful Reg where
  injective := by intro a b; cases a <;> cases b <;> simp <;> decide

instance : Faithful Op where
  injective := by
    intro a b
    cases a <;> (try rename_i x; cases x) <;> cases b <;> (try rename_i y; cases y) <;> simp <;> decide

instance : Faithful Sm83CoroutineState where
  injective := by
    intro a b
    cases a <;> (try rename_i x; cases x) <;> cases b <;> (try rename_i y; cases y) <;> simp <;> decide

instance : Faithful Sm83CoroutineCfg where
  injective := by
    rintro ⟨⟨ops,a,b⟩, s⟩ ⟨⟨ops',x,y⟩, t⟩
    change cfg _ (fieldCons _ (toKore a) (fieldCons _ (toKore b)
      (fieldCons _ (toKore ops) fieldNil))) (toKore s) hooksNil =
      cfg _ (fieldCons _ (toKore x) (fieldCons _ (toKore y)
      (fieldCons _ (toKore ops') fieldNil))) (toKore t) hooksNil → _
    simp [cfg_inj, field_inj]
    grind

namespace TokenBank

def transfer (s : TokenBankCfg) : KayoRule (TokenBankCfg × Option Unit) :=
  let a := s.tapes.alice.toNat
  let b := s.tapes.bob.toNat
  let g := s.tapes.gas.toNat
  if a > 0 ∧ g ≥ 2 then
    if b + 1 > 18446744073709551615 then .refused "int-overflow"
    else .ok (⟨⟨.ofNat (a - 1), .ofNat (b + 1), .ofNat (g - 2)⟩, ()⟩, none)
  else .propNone

def rules : KoreRuleSet := ⟨"TokenBank", branch 0 transfer⟩

theorem reduction (h : __KayoHooks) (s : TokenBankCfg) :
    TokenBank_rule_transfer_one_0 h s = transfer s := by
  simp [TokenBank_rule_transfer_one_0, transfer, Bind.bind, Pure.pure, KayoLift.kLift,
    KayoInt.kSub, KayoInt.kAdd, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  by_cases ha : 0 < s.tapes.alice.toNat
  · by_cases hg : 2 ≤ s.tapes.gas.toNat
    · simp [ha, hg, Nat.ne_of_gt ha, Nat.not_lt.mpr hg]
      by_cases ov : 18446744073709551615 < s.tapes.bob.toNat + 1 <;> simp [ov]
    · simp [hg, ha]
  · simp [ha]

theorem spec (h : __KayoHooks) (s u : TokenBankCfg) :
    TokenBankStepRel h s u ↔ ∃ e, TokenBank_step_fn h s = .ok (u, e) :=
  exists_congr fun _ => ⟨TokenBank_step_complete, TokenBank_step_sound⟩

theorem single : rules.picker.Single :=
  single_rule 0 transfer

theorem simulation (h : __KayoHooks) : EmittedSim (TokenBankStepRel h) rules := by
  apply simulate single (fun s => ⟨toKore s.tapes, toKore s.state, rfl⟩) _ (spec h)
  intro s z
  simp only [TokenBank_step_fn, dispatch_last]
  exact match_rule 0 (reduction h) s z

theorem preserved (h : __KayoHooks) (s : TokenBankCfg) :
    Preserved (TokenBankStepRel h) (fun u =>
      u.tapes.alice.toNat + u.tapes.bob.toNat = s.tapes.alice.toNat + s.tapes.bob.toNat ∧
      u.tapes.gas ≤ s.tapes.gas) := by
  intro a b edge inv
  obtain ⟨e, hit⟩ := (spec h a b).mp edge
  simp only [TokenBank_step_fn, dispatch_last, reduction, transfer] at hit
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  have := UInt64.toNat_lt a.tapes.alice
  have := UInt64.toNat_lt a.tapes.gas
  simp only [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at *
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem supply (s : TokenBankCfg) {p : Pat}
    (run : KoreStar rules (toKore s) p) :
    ∃ u : TokenBankCfg, p = toKore u ∧
      u.tapes.alice.toNat + u.tapes.bob.toNat = s.tapes.alice.toNat + s.tapes.bob.toNat ∧
      u.tapes.gas ≤ s.tapes.gas :=
  kore_invariant_transfer (simulation .empty).backward (preserved .empty s) ⟨rfl, UInt64.le_refl _⟩ run

end TokenBank

namespace DisjointStepper

def left (s : DisjointStepperCfg) : KayoRule (DisjointStepperCfg × Option Unit) :=
  let a := s.tapes.x.toNat
  let b := s.tapes.y.toNat
  let f := s.tapes.fuel.toNat
  if f > 0 ∧ a > b then
    .ok (⟨⟨.ofNat (a - 1), .ofNat (b + 1), .ofNat (f - 1)⟩, ()⟩, none)
  else .propNone

def right (s : DisjointStepperCfg) : KayoRule (DisjointStepperCfg × Option Unit) :=
  let a := s.tapes.x.toNat
  let b := s.tapes.y.toNat
  let f := s.tapes.fuel.toNat
  if f > 0 ∧ a < b then
    .ok (⟨⟨.ofNat (a + 1), .ofNat (b - 1), .ofNat (f - 1)⟩, ()⟩, none)
  else .propNone

def rules : KoreRuleSet := ⟨"DisjointStepper", .pick (branch 0 left) (branch 1 right)⟩

theorem left_eq (h : __KayoHooks) (s : DisjointStepperCfg) :
    DisjointStepper_rule_transfer_left_0 h s = left s := by
  simp [DisjointStepper_rule_transfer_left_0, left, Bind.bind, Pure.pure, KayoLift.kLift,
    KayoInt.kSub, KayoInt.kAdd, UInt64.lt_iff_toNat_lt]
  by_cases hf : 0 < s.tapes.fuel.toNat
  · by_cases hx : s.tapes.y.toNat < s.tapes.x.toNat
    · have := UInt64.toNat_lt s.tapes.x
      simp [hf, hx, Nat.ne_of_gt hf, show s.tapes.x.toNat ≠ 0 by omega,
        show ¬18446744073709551615 < s.tapes.y.toNat + 1 by omega]
    · simp [hx, hf]
  · simp [hf]

theorem right_eq (h : __KayoHooks) (s : DisjointStepperCfg) :
    DisjointStepper_rule_transfer_right_1 h s = right s := by
  simp [DisjointStepper_rule_transfer_right_1, right, Bind.bind, Pure.pure, KayoLift.kLift,
    KayoInt.kSub, KayoInt.kAdd, UInt64.lt_iff_toNat_lt]
  by_cases hf : 0 < s.tapes.fuel.toNat
  · by_cases hy : s.tapes.x.toNat < s.tapes.y.toNat
    · have := UInt64.toNat_lt s.tapes.y
      simp [hf, hy, Nat.ne_of_gt hf, show s.tapes.y.toNat ≠ 0 by omega,
        show ¬18446744073709551615 < s.tapes.x.toNat + 1 by omega]
    · simp [hy, hf]
  · simp [hf]

theorem spec (h : __KayoHooks) (s u : DisjointStepperCfg) :
    DisjointStepperStepRel h s u ↔ ∃ e, DisjointStepper_step_fn h s = .ok (u, e) :=
  exists_congr fun _ => ⟨DisjointStepper_step_complete, DisjointStepper_step_sound⟩

theorem single : rules.picker.Single :=
  (single_rule 0 left).pick (single_rule 1 right)

theorem simulation (h : __KayoHooks) : EmittedSim (DisjointStepperStepRel h) rules := by
  apply simulate single (fun s => ⟨toKore s.tapes, toKore s.state, rfl⟩) _ (spec h)
  intro s z
  simp only [DisjointStepper_step_fn, dispatch_last]
  exact ((match_rule 0 (left_eq h)).pick (match_rule 1 (right_eq h))) s z

def safe (s u : DisjointStepperCfg) :=
  u.tapes.x.toNat + u.tapes.y.toNat = s.tapes.x.toNat + s.tapes.y.toNat ∧
  u.tapes.fuel ≤ s.tapes.fuel

theorem preserved (h : __KayoHooks) (s : DisjointStepperCfg) :
    Preserved (DisjointStepperStepRel h) (safe s) := by
  intro a b edge inv
  obtain ⟨e, hit⟩ := (spec h a b).mp edge
  simp only [DisjointStepper_step_fn, dispatch_last, kayoDispatch_ok, left_eq, right_eq] at hit
  have := UInt64.toNat_lt a.tapes.x
  have := UInt64.toNat_lt a.tapes.y
  have := UInt64.toNat_lt a.tapes.fuel
  rcases hit with hit | ⟨_, hit⟩
  · simp only [left] at hit
    split at hit <;> try contradiction
    cases hit
    simp only [safe, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at *
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [right] at hit
    split at hit <;> try contradiction
    cases hit
    simp only [safe, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat'] at *
    repeat rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem conservation (s : DisjointStepperCfg) {p : Pat} (run : KoreStar rules (toKore s) p) :
    ∃ u, p = toKore u ∧ safe s u :=
  kore_invariant_transfer (simulation .empty).backward (preserved .empty s)
    ⟨rfl, UInt64.le_refl _⟩ run

end DisjointStepper

namespace Guarded

def bad (s : GuardedCfg) : KayoRule (GuardedCfg × Option Ev) :=
  let x := s.tapes.x.toNat
  if s.tapes.done = false ∧ x > 50 then
    if x + 100 > 18446744073709551615 then .refused "int-overflow"
    else .ok (⟨⟨.ofNat (x + 100), true⟩, ()⟩, some .Leaked)
  else .propNone

def good (s : GuardedCfg) : KayoRule (GuardedCfg × Option Ev) :=
  let x := s.tapes.x.toNat
  if s.tapes.done = false ∧ x ≤ 50 then
    .ok (⟨⟨.ofNat (x + 1), true⟩, ()⟩, some .Committed)
  else .propNone

def rules : KoreRuleSet := ⟨"Guarded", .pick (branch 0 bad) (branch 1 good)⟩

theorem bad_eq (h : __KayoHooks) (s : GuardedCfg) : Guarded_rule_bad_branch_0 h s = bad s := by
  simp [Guarded_rule_bad_branch_0, bad, Bind.bind, Pure.pure, KayoLift.kLift,
    KayoInt.kAdd, UInt64.lt_iff_toNat_lt]
  by_cases ov : 18446744073709551615 < s.tapes.x.toNat + 100 <;>
    cases s.tapes.done <;> simp [ov]

theorem good_eq (h : __KayoHooks) (s : GuardedCfg) : Guarded_rule_good_branch_1 h s = good s := by
  simp [Guarded_rule_good_branch_1, good, Bind.bind, Pure.pure, KayoLift.kLift,
    KayoInt.kAdd, UInt64.le_iff_toNat_le]
  by_cases hx : s.tapes.x.toNat ≤ 50
  · simp [hx, show ¬18446744073709551615 < s.tapes.x.toNat + 1 by omega]
  · simp [hx]

theorem spec (h : __KayoHooks) (s u : GuardedCfg) :
    GuardedStepRel h s u ↔ ∃ e, Guarded_step_fn h s = .ok (u, e) :=
  exists_congr fun _ => ⟨Guarded_step_complete, Guarded_step_sound⟩

theorem single : rules.picker.Single :=
  (single_rule 0 bad).pick (single_rule 1 good)

theorem simulation (h : __KayoHooks) : EmittedSim (GuardedStepRel h) rules := by
  apply simulate single (fun s => ⟨toKore s.tapes, toKore s.state, rfl⟩) _ (spec h)
  intro s z
  simp only [Guarded_step_fn, dispatch_last]
  exact ((match_rule 0 (bad_eq h)).pick (match_rule 1 (good_eq h))) s z

def committed (s u : GuardedCfg) : Prop :=
  u = s ∨ (s.tapes.done = false ∧ u.tapes.done = true ∧
    u.tapes.x.toNat = s.tapes.x.toNat + if s.tapes.x.toNat > 50 then 100 else 1)

theorem preserved (h : __KayoHooks) (s : GuardedCfg) :
    Preserved (GuardedStepRel h) (committed s) := by
  intro a b edge inv
  obtain ⟨e, hit⟩ := (spec h a b).mp edge
  simp only [Guarded_step_fn, dispatch_last, kayoDispatch_ok, bad_eq, good_eq] at hit
  right
  rcases hit with hit | ⟨_, hit⟩
  · simp only [bad] at hit
    split at hit <;> try contradiction
    next g =>
      split at hit <;> try contradiction
      cases hit
      rcases inv with rfl | ⟨_, eq, _⟩
      · simp only [g.1, g.2, ite_true, UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega)]
        simp
      · simp [g.1] at eq
  · simp only [good] at hit
    split at hit <;> try contradiction
    next g =>
      cases hit
      rcases inv with rfl | ⟨_, eq, _⟩
      · simp only [g.1, ite_eq_right (Nat.not_lt.mpr g.2), UInt64.toNat_ofNat']
        rw [Nat.mod_eq_of_lt (by omega)]
        simp
      · simp [g.1] at eq

theorem atomic (s : GuardedCfg) {p : Pat} (run : KoreStar rules (toKore s) p) :
    ∃ u, p = toKore u ∧ committed s u :=
  kore_invariant_transfer (simulation .empty).backward (preserved .empty s) (.inl rfl) run

end Guarded

namespace Utxo

def redeem : UtxoCfg → KayoRule (UtxoCfg × Option Unit)
  | ⟨⟨a, b⟩, .Available⟩ =>
    if a.toNat > 0 ∧ b = 0 then .ok (⟨⟨0, a⟩, .Spent⟩, none) else .propNone
  | _ => .propNone

def rules : KoreRuleSet := ⟨"Utxo", branch 0 redeem⟩

theorem reduction (h : __KayoHooks) (s : UtxoCfg) : Utxo_rule_redeem_0 h s = redeem s := by
  rcases s with ⟨⟨a, b⟩, _ | _⟩
  · simp [Utxo_rule_redeem_0, redeem, Bind.bind, Pure.pure, KayoLift.kLift,
      KayoInt.kAdd, UInt64.lt_iff_toNat_lt]
    by_cases hb : b = 0
    · subst b
      have := UInt64.toNat_lt a
      simp [show ¬18446744073709551615 < a.toNat by omega]
    · simp [hb]
  · rfl

theorem spec (h : __KayoHooks) (s u : UtxoCfg) :
    UtxoStepRel h s u ↔ ∃ e, Utxo_step_fn h s = .ok (u, e) :=
  exists_congr fun _ => ⟨Utxo_step_complete, Utxo_step_sound⟩

theorem single : rules.picker.Single :=
  single_rule 0 redeem

theorem simulation (h : __KayoHooks) : EmittedSim (UtxoStepRel h) rules := by
  apply simulate single (fun s => ⟨toKore s.tapes, toKore s.state, rfl⟩) _ (spec h)
  intro s z
  simp only [Utxo_step_fn, dispatch_last]
  exact match_rule 0 (reduction h) s z

def value (s : UtxoCfg) := s.tapes.unspent.toNat + s.tapes.paid.toNat

theorem preserved (h : __KayoHooks) (s : UtxoCfg) :
    Preserved (UtxoStepRel h) (fun u => value u = value s) := by
  rintro ⟨⟨a, b⟩, mode⟩ u edge inv
  obtain ⟨e, hit⟩ := (spec h _ _).mp edge
  simp only [Utxo_step_fn, dispatch_last, reduction] at hit
  cases mode <;> simp [redeem] at hit
  split at hit <;> try contradiction
  next g =>
    cases hit
    simpa [value, g.2] using inv

theorem conservation (s : UtxoCfg) {p : Pat} (run : KoreStar rules (toKore s) p) :
    ∃ u, p = toKore u ∧ value u = value s :=
  kore_invariant_transfer (simulation .empty).backward (preserved .empty s) rfl run

end Utxo

namespace Sm83Coroutine

abbrev OutcomeStep := KayoRule (Sm83CoroutineCfg × Option Unit)

def requestJoy : Sm83CoroutineCfg → OutcomeStep
  | ⟨⟨.ReadJoy r :: ops, a, b⟩, .Running⟩ =>
    .ok (⟨⟨ops, a, b⟩, .WaitingJoypad r⟩, none)
  | _ => .propNone

def increment : Sm83CoroutineCfg → OutcomeStep
  | ⟨⟨.IncA :: ops, a, b⟩, .Running⟩ => .ok (⟨⟨ops, a + 1, b⟩, .Running⟩, none)
  | _ => .propNone

def halt : Sm83CoroutineCfg → OutcomeStep
  | ⟨⟨.Halt :: ops, a, b⟩, .Running⟩ => .ok (⟨⟨ops, a, b⟩, .Halted⟩, none)
  | _ => .propNone

def rules : KoreRuleSet :=
  ⟨"Sm83Coroutine", .pick (branch 0 requestJoy) (.pick (branch 2 increment) (branch 3 halt))⟩

theorem request_eq (h : __KayoHooks) (s : Sm83CoroutineCfg) :
    Sm83Coroutine_rule_req_joypad_0 h s = requestJoy s := by
  rcases s with ⟨⟨_ | ⟨_ | _ | _, _⟩, _, _⟩, _ | _ | _⟩ <;> rfl

theorem increment_eq (h : __KayoHooks) (s : Sm83CoroutineCfg) :
    Sm83Coroutine_rule_inc_a_2 h s = increment s := by
  rcases s with ⟨⟨_ | ⟨_ | _ | _, _⟩, _, _⟩, _ | _ | _⟩ <;> rfl

theorem halt_eq (h : __KayoHooks) (s : Sm83CoroutineCfg) :
    Sm83Coroutine_rule_halt_cpu_3 h s = halt s := by
  rcases s with ⟨⟨_ | ⟨_ | _ | _, _⟩, _, _⟩, _ | _ | _⟩ <;> rfl

theorem spec (h : __KayoHooks) (s u : Sm83CoroutineCfg) :
    Sm83CoroutineStepRel h s u ↔ ∃ e, Sm83Coroutine_step_fn h s = .ok (u, e) :=
  exists_congr fun _ => ⟨Sm83Coroutine_step_complete, Sm83Coroutine_step_sound⟩

theorem single : rules.picker.Single :=
  (single_rule 0 requestJoy).pick ((single_rule 2 increment).pick (single_rule 3 halt))

theorem simulation (h : __KayoHooks) : EmittedSim (Sm83CoroutineStepRel h) rules := by
  apply simulate single (fun s => ⟨toKore s.tapes, toKore s.state, rfl⟩) _ (spec h)
  intro s z
  simp only [Sm83Coroutine_step_fn, dispatch_last]
  exact ((match_rule 0 (request_eq h)).pick
    ((match_rule 2 (increment_eq h)).pick (match_rule 3 (halt_eq h)))) s z

theorem consumes (h : __KayoHooks) {s u : Sm83CoroutineCfg} (edge : Sm83CoroutineStepRel h s u) :
    u.tapes.b = s.tapes.b ∧ u.tapes.ops.length + 1 = s.tapes.ops.length ∧ s.state = .Running := by
  obtain ⟨e, hit⟩ := (spec h _ _).mp edge
  rcases s with ⟨⟨_ | ⟨_ | _ | _, _⟩, _, _⟩, _ | _ | _⟩ <;>
    cases hit <;> exact ⟨rfl, rfl, rfl⟩

theorem safety (s : Sm83CoroutineCfg) {p : Pat} (run : KoreStar rules (toKore s) p) :
    ∃ u : Sm83CoroutineCfg, p = toKore u ∧
      u.tapes.b = s.tapes.b ∧ u.tapes.ops.length ≤ s.tapes.ops.length := by
  refine kore_invariant_transfer (simulation .empty).backward ?_ ⟨rfl, Nat.le_refl _⟩ run
  intro a b e inv
  obtain ⟨eq, size, _⟩ := consumes _ e
  exact ⟨eq.trans inv.1, by omega⟩

def resume (buttons : UInt8) : Sm83CoroutineCfg → OutcomeStep
  | ⟨⟨ops, _, b⟩, .WaitingJoypad .A⟩ => .ok (⟨⟨ops, buttons, b⟩, .Running⟩, none)
  | ⟨⟨ops, a, _⟩, .WaitingJoypad .B⟩ => .ok (⟨⟨ops, a, buttons⟩, .Running⟩, none)
  | _ => .propNone

theorem resume_eq (h : __KayoHooks) (buttons : UInt8) (s : Sm83CoroutineCfg) :
    Sm83Coroutine_rule_recv_joypad_1 h s buttons = resume buttons s := by
  rcases s with ⟨_, _ | ⟨_ | _⟩ | _⟩ <;> rfl

def handled (h : __KayoHooks) (s u : Sm83CoroutineCfg) : Prop :=
  Sm83CoroutineStepRel h s u ∨ ∃ buttons e, Sm83Coroutine_rule_recv_joypad_1 h s buttons = .ok (u, e)

def withJoypad : KoreRuleSet :=
  ⟨rules.machine, .pick rules.picker (.rule 1 fun p z => ∃ buttons, (branch 1 (resume buttons)).select p z)⟩

theorem handled_simulation (h : __KayoHooks) : Simulation (handled h) withJoypad := by
  have reply (a : Sm83CoroutineCfg) (q : Pat) :
      (∃ buttons, (branch 1 (resume buttons)).select (toKore a) (.ok q)) ↔
      ∃ u, q = toKore u ∧ ∃ buttons e, Sm83Coroutine_rule_recv_joypad_1 h a buttons = .ok (u, e) := by
    simp only [branch, Picker.select, toKore_inj_iff, exists_eq_left', resume_eq]
    constructor
    · rintro ⟨buttons, hit⟩
      cases eq : resume buttons a with
      | ok pair =>
        obtain ⟨u, e⟩ := pair
        rw [eq] at hit
        exact ⟨u, Except.ok.inj hit, buttons, e, eq⟩
      | _ => simp [eq, result] at hit
    · rintro ⟨u, rfl, buttons, e, hit⟩
      exact ⟨buttons, by rw [hit]; rfl⟩
  constructor
  · rintro a b (e | ⟨buttons, ev, hit⟩)
    · have fire := (simulation h).forward e
      exact ⟨fire.1, fire.2.1, .inl fire.2.2⟩
    · refine ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, .inr ⟨?_, (reply a _).mpr ⟨b, rfl, buttons, ev, hit⟩⟩⟩
      rw [resume_eq] at hit
      rcases a with ⟨_, _ | ⟨_ | _⟩ | _⟩ <;> try contradiction
      all_goals simp [rules, branch, Picker.select, requestJoy, increment, halt, result]
  · rintro a q ⟨hp, hq, fire⟩
    rcases fire with auto | ⟨_, input⟩
    · obtain ⟨u, rfl, e⟩ := (simulation h).backward ⟨hp, hq, auto⟩
      exact ⟨u, rfl, .inl e⟩
    · obtain ⟨u, rfl, e⟩ := (reply a q).mp input
      exact ⟨u, rfl, .inr e⟩

def work (s : Sm83CoroutineCfg) :=
  2 * s.tapes.ops.length + match s.state with | .WaitingJoypad _ => 1 | _ => 0

theorem decreasing (h : __KayoHooks) : TerminatesBy (handled h) work := by
  rintro a b (auto | ⟨buttons, e, hit⟩)
  · obtain ⟨_, length, mode⟩ := consumes h auto
    unfold work
    rw [mode]
    cases b.state <;> simp <;> omega
  · rw [resume_eq] at hit
    rcases a with ⟨_, _ | ⟨_ | _⟩ | _⟩ <;> cases hit <;> simp [work]

theorem handled_safety (s : Sm83CoroutineCfg) {p : Pat}
    (run : KoreStar withJoypad (toKore s) p) :
    ∃ u : Sm83CoroutineCfg, p = toKore u ∧ work u ≤ work s := by
  refine kore_invariant_transfer (handled_simulation .empty).backward ?_ (Nat.le_refl _) run
  exact fun _ _ e inv => Nat.le_trans (Nat.le_of_lt (decreasing _ e)) inv

end Sm83Coroutine
end KayoBridge.GeneralSimExamples
