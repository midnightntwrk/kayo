module
public import Sm83Spec.Types

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.Sm83Spec
inductive CpuEvent where
  | Tick : (cycles : UInt64) → CpuEvent
def __kayo_canon_CpuEvent (x : CpuEvent) : String :=
  match x with
  | .Tick a0 => "ctor_struct(CpuEvent::Tick{" ++ String.intercalate ", " [("cycles: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon CpuEvent := ⟨__kayo_canon_CpuEvent⟩
instance : Repr CpuEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_CpuEvent (x y : CpuEvent) : Bool :=
  match x, y with
  | .Tick a0, .Tick b0 => (a0 == b0)
instance : BEq CpuEvent := ⟨__kayo_eq_CpuEvent⟩
def __kayo_lt_CpuEvent (x y : CpuEvent) : Bool :=
  match x, y with
  | .Tick a0, .Tick b0 => (KayoKeyOrd.kLt a0 b0)
instance : KayoKeyOrd CpuEvent := ⟨__kayo_lt_CpuEvent⟩
inductive Op where
  | Nop : Op
  | Ld : (dst : UInt8) → (src : UInt8) → Op
  | Add : (src : UInt8) → Op
def __kayo_canon_Op (x : Op) : String :=
  match x with
  | .Nop => "ctor(Op::Nop" ++ String.intercalate ", " [] ++ ")"
  | .Ld a0 a1 => "ctor_struct(Op::Ld{" ++ String.intercalate ", " [("dst: " ++ (KayoCanon.kCanon a0)), ("src: " ++ (KayoCanon.kCanon a1))] ++ "})"
  | .Add a0 => "ctor_struct(Op::Add{" ++ String.intercalate ", " [("src: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon Op := ⟨__kayo_canon_Op⟩
instance : Repr Op where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Op (x y : Op) : Bool :=
  match x, y with
  | .Nop, .Nop => true
  | .Ld a0 a1, .Ld b0 b1 => (a0 == b0) && (a1 == b1)
  | .Add a0, .Add b0 => (a0 == b0)
  | _, _ => false
instance : BEq Op := ⟨__kayo_eq_Op⟩
def __kayo_tag_Op : Op → Nat
  | .Nop => 0
  | .Ld _ _ => 1
  | .Add _ => 2
def __kayo_lt_Op (x y : Op) : Bool :=
  match x, y with
  | .Nop, .Nop => false
  | .Ld a0 a1, .Ld b0 b1 => (if (a0 == b0) then (KayoKeyOrd.kLt a1 b1) else (KayoKeyOrd.kLt a0 b0))
  | .Add a0, .Add b0 => (KayoKeyOrd.kLt a0 b0)
  | x', y' => __kayo_tag_Op x' < __kayo_tag_Op y'
instance : KayoKeyOrd Op := ⟨__kayo_lt_Op⟩
def __kayo_fn_read_reg (r : UInt8) (a : UInt8) (b : UInt8) : UInt8 :=
  (if (r == (0 : UInt8)) then a else b)
def __kayo_fn_sm83_op_decode (raw : UInt8) : (Option Op) :=
  Id.run ((match raw with | 0 => (pure (Option.some Op.Nop)) | _ => (let __k_next_4 : Unit → Id _ := fun _ => (let __k_next_0 : Unit → Id _ := fun _ => (match raw with | _ => (pure Option.none)); (let __k_bf_1 := (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 6) (2^2 - 1)); (let __k_bf_2 := (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 3) (2^3 - 1)); (let __k_bf_3 := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 0) (2^3 - 1))); (if __k_bf_1 == 2 then (if __k_bf_2 == 0 then (let src := __k_bf_3; (pure (Option.some (Op.Add src)))) else (__k_next_0 ())) else (__k_next_0 ())))))); (let __k_bf_5 := (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 6) (2^2 - 1)); (let __k_bf_6 := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 3) (2^3 - 1))); (let __k_bf_7 := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 0) (2^3 - 1))); (if __k_bf_5 == 1 then (let dst := __k_bf_6; (let src := __k_bf_7; (pure (Option.some (Op.Ld dst src))))) else (__k_next_4 ()))))))) : Id (Option Op))
def __kayo_fn_sm83_op_encode (val : Op) : UInt8 :=
  Id.run ((match val with | (Op.Nop ) => (pure (0 : UInt8)) | (Op.Ld (dst := dst) (src := src) ..) => (pure (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd (1 : UInt8) (3 : UInt8)) (KayoInt.kToNat (6 : UInt8))) (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd dst (7 : UInt8)) (KayoInt.kToNat (3 : UInt8))) (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd src (7 : UInt8)) (KayoInt.kToNat (0 : UInt8))) (0 : UInt8))))) | (Op.Add (src := src) ..) => (pure (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd (2 : UInt8) (3 : UInt8)) (KayoInt.kToNat (6 : UInt8))) (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd (0 : UInt8) (7 : UInt8)) (KayoInt.kToNat (3 : UInt8))) (KayoInt.kBitOr (KayoInt.kShl (KayoInt.kBitAnd src (7 : UInt8)) (KayoInt.kToNat (0 : UInt8))) (0 : UInt8)))))) : Id UInt8)

theorem sm83_op_encode_decode_canonical (raw : UInt8) (val : Op) (h : __kayo_fn_sm83_op_decode raw = some val) :
    __kayo_fn_sm83_op_encode val = raw := by
  have allBytes : ∀ i : Fin 256,
      (match __kayo_fn_sm83_op_decode (UInt8.ofFin i) with
       | some v => __kayo_fn_sm83_op_encode v == UInt8.ofFin i
       | none => true) = true := by decide +kernel
  have ok := allBytes raw.toFin
  change (match __kayo_fn_sm83_op_decode raw with
    | some v => __kayo_fn_sm83_op_encode v == raw
    | none => true) = true at ok
  rw [h] at ok
  exact eq_of_beq ok

namespace sm83_op
deriving instance DecidableEq for Op
end sm83_op

def sm83_op_well_formed (val : Op) : Prop :=
  match val with
  | (Op.Nop) => True
  | (Op.Ld (dst := v0) (src := v1)) => v0.toNat < 8 ∧ v1.toNat < 8
  | (Op.Add (src := v0)) => v0.toNat < 8

theorem sm83_op_decode_encode_roundtrip (val : Op) (fits : sm83_op_well_formed val) :
    __kayo_fn_sm83_op_decode (__kayo_fn_sm83_op_encode val) = some val := by
  match val with
  | (Op.Nop) => rfl
  | (Op.Ld (dst := v0) (src := v1)) =>
    have check : ∀ (i0 : Fin 8) (i1 : Fin 8), let x : Op := (Op.Ld (dst := (UInt8.ofNat i0.val)) (src := (UInt8.ofNat i1.val)));
      __kayo_fn_sm83_op_decode (__kayo_fn_sm83_op_encode x) = some x := by decide +kernel
    simpa using check ⟨v0.toNat, fits.1⟩ ⟨v1.toNat, fits.2⟩
  | (Op.Add (src := v0)) =>
    have check : ∀ (i0 : Fin 8), let x : Op := (Op.Add (src := (UInt8.ofNat i0.val)));
      __kayo_fn_sm83_op_decode (__kayo_fn_sm83_op_encode x) = some x := by decide +kernel
    simpa using check ⟨v0.toNat, fits⟩

structure Sm83Tapes where
  a : UInt8
  b : UInt8
  pc : UInt16
  rom : (List UInt8)
  deriving Repr, BEq

instance : KayoCanon Sm83Tapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"a: {KayoCanon.kCanon x.a}", s!"b: {KayoCanon.kCanon x.b}", s!"pc: {KayoCanon.kCanon x.pc}", s!"rom: {KayoCanon.kCanon x.rom}"]}})"

instance : KayoKeyOrd Sm83Tapes where
  kLt a b := (if a.a == b.a then (if a.b == b.b then (if a.pc == b.pc then (KayoKeyOrd.kLt a.rom b.rom) else (KayoKeyOrd.kLt a.pc b.pc)) else (KayoKeyOrd.kLt a.b b.b)) else (KayoKeyOrd.kLt a.a b.a))

instance : HasSm83Regs Sm83Tapes where
  get s := { a := s.a, b := s.b, pc := s.pc }
  set s g := { s with a := g.a, b := g.b, pc := g.pc }

abbrev Sm83State := Unit

structure Sm83Cfg where
  tapes : Sm83Tapes
  state : Sm83State
  deriving Repr, BEq

instance : KayoKeyOrd Sm83Cfg where
  kLt a b := if a.tapes == b.tapes then KayoKeyOrd.kLt a.state b.state else KayoKeyOrd.kLt a.tapes b.tapes

structure Sm83StepRec where
  tapes : Sm83Tapes
  state : Sm83State
  event : Option CpuEvent
  deriving Repr, BEq

instance : KayoCanon Sm83StepRec where
  kCanon s := s!"step(Sm83, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

instance : KayoKeyOrd Sm83StepRec where
  kLt a b := if a.tapes == b.tapes then (if a.state == b.state then KayoKeyOrd.kLt a.event b.event else KayoKeyOrd.kLt a.state b.state) else KayoKeyOrd.kLt a.tapes b.tapes

def Sm83_rule_exec_step_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83Cfg) : KayoRule (Sm83Cfg × Option CpuEvent) :=
  (let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; let pc := __kayo_cfg.tapes.pc; let rom := __kayo_cfg.tapes.rom; (match __kayo_cfg.tapes.rom with | __k_lh_14 :: __k_lt_15 => (let raw := __k_lh_14; (let rest := __k_lt_15; (let p := __kayo_cfg.tapes.pc; (let av := __kayo_cfg.tapes.a; (let bv := __kayo_cfg.tapes.b; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_1); (let op := __k_wl_0; (do let __k_wev_2 ← (do let __k_cf_3 ← (match op with | (Op.Nop ) => (pure (4 : UInt64)) | (Op.Ld ..) => (pure (4 : UInt64)) | (Op.Add ..) => (pure (8 : UInt64))); pure (CpuEvent.Tick __k_cf_3)); (do let __k_nt_4 ← (do let __k_scrut_6 ← (do let __k_tr_5 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_5); (match __k_scrut_6 with | (Op.Nop ) => (pure av) | (Op.Ld (dst := 0) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | (Op.Ld (dst := _) (src := _) ..) => (pure av) | (Op.Add (src := src) ..) => (do let __k_w0_7 ← (pure av); let __k_w1_8 ← (pure (__kayo_fn_read_reg src av bv)); pure (kayoWrapAddU8 __k_w0_7 __k_w1_8)))); let __k_nt_9 ← (do let __k_scrut_11 ← (do let __k_tr_10 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_10); (match __k_scrut_11 with | (Op.Ld (dst := 1) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | _ => (pure bv))); let __k_nt_12 ← (KayoLift.kLift (KayoInt.kAdd p (1 : UInt16))); let __k_nt_13 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with a := __k_nt_4, b := __k_nt_9, pc := __k_nt_12, rom := __k_nt_13 }, state := __kayo_cfg.state }, (Option.some __k_wev_2))))))))))) | [] => KayoRule.propNone))

inductive Sm83Label where
  | auto

inductive Sm83Step (hooks : __KayoHooks) : Sm83Cfg → Sm83Label → KayoStepOut Sm83Cfg CpuEvent → Prop where
  | rule_exec_step_0 {c c' : Sm83Cfg} {ev : Option CpuEvent} (hit : Sm83_rule_exec_step_0 hooks c = .ok (c', ev)) : Sm83Step hooks c .auto (.ok c' ev)
  | rule_exec_step_0_refused {c : Sm83Cfg} {code : String} (hit : Sm83_rule_exec_step_0 hooks c = .refused code) : Sm83Step hooks c .auto (.refused code)
  | rule_exec_step_0_timeout {c : Sm83Cfg} (hit : Sm83_rule_exec_step_0 hooks c = .timeout) : Sm83Step hooks c .auto .timeout

def Sm83_step_fn (hooks : __KayoHooks) (c : Sm83Cfg) : KayoRule (Sm83Cfg × Option CpuEvent) :=
  (kayoDispatch (Sm83_rule_exec_step_0 hooks c) (fun _ => KayoRule.propNone))

def Sm83_eval_label (hooks : __KayoHooks) (c : Sm83Cfg) : Sm83Label → KayoRule (Sm83Cfg × Option CpuEvent)
  | .auto => Sm83_step_fn hooks c

def Sm83AutoStep (hooks : __KayoHooks) (c : Sm83Cfg) (ev : Option CpuEvent) (c' : Sm83Cfg) : Prop :=
  Sm83Step hooks c .auto (.ok c' ev)

def Sm83HandledStep (hooks : __KayoHooks) (c : Sm83Cfg) (ev : Option CpuEvent) (c' : Sm83Cfg) : Prop :=
  ∃ lbl, Sm83Step hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : Sm83Cfg} {ev ev₁ ev₂ : Option CpuEvent} {code : String}

theorem Sm83_step_sound (h : Sm83_step_fn hooks c = .ok (c', ev)) : Sm83AutoStep hooks c ev c' := by
  unfold Sm83_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0 hit
  cases h

theorem Sm83_step_complete (h : Sm83AutoStep hooks c ev c') : Sm83_step_fn hooks c = .ok (c', ev) := by
  unfold Sm83_step_fn
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem Sm83_step_refused_sound (h : Sm83_step_fn hooks c = .refused code) : Sm83Step hooks c .auto (.refused code) := by
  unfold Sm83_step_fn at h
  rcases kayoDispatch_refused.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0_refused hit
  cases h

theorem Sm83_step_refused_complete (h : Sm83Step hooks c .auto (.refused code)) : Sm83_step_fn hooks c = .refused code := by
  unfold Sm83_step_fn
  cases h with
  | rule_exec_step_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))

theorem Sm83_step_timeout_sound (h : Sm83_step_fn hooks c = .timeout) : Sm83Step hooks c .auto .timeout := by
  unfold Sm83_step_fn at h
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0_timeout hit
  cases h

theorem Sm83_step_timeout_complete (h : Sm83Step hooks c .auto .timeout) : Sm83_step_fn hooks c = .timeout := by
  unfold Sm83_step_fn
  cases h with
  | rule_exec_step_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))

theorem Sm83_labeled_step_sound {lbl : Sm83Label} {out : KayoStepOut Sm83Cfg CpuEvent}
    (h : Sm83_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout) : Sm83Step hooks c lbl out := by
  cases lbl with
  | auto =>
    cases out with
    | ok c' ev => exact Sm83_step_sound h
    | refused code => exact Sm83_step_refused_sound h
    | timeout => exact Sm83_step_timeout_sound h

theorem Sm83_labeled_step_complete {lbl : Sm83Label} {out : KayoStepOut Sm83Cfg CpuEvent}
    (h : Sm83Step hooks c lbl out) :
    Sm83_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold Sm83_eval_label
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_exec_step_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_exec_step_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))

theorem Sm83_step_deterministic (a : Sm83AutoStep hooks c ev₁ c₁) (b : Sm83AutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((Sm83_step_complete a).symm.trans (Sm83_step_complete b)))

theorem Sm83_labeled_deterministic {lbl : Sm83Label} {out₁ out₂ : KayoStepOut Sm83Cfg CpuEvent}
    (a : Sm83Step hooks c lbl out₁) (b : Sm83Step hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (Sm83_labeled_step_complete a).symm.trans (Sm83_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all

def Sm83StepRel (hooks : __KayoHooks) (c c' : Sm83Cfg) : Prop := ∃ ev, Sm83AutoStep hooks c ev c'

def Sm83HandledStepRel (hooks : __KayoHooks) (c c' : Sm83Cfg) : Prop := ∃ ev, Sm83HandledStep hooks c ev c'

theorem Sm83_deterministic (hooks : __KayoHooks) : Deterministic (Sm83StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (Sm83_step_deterministic h k).1

abbrev Sm83Star (hooks : __KayoHooks) := Star (Sm83StepRel hooks)
abbrev Sm83Preserved (hooks : __KayoHooks) := Preserved (Sm83StepRel hooks)
abbrev Sm83Progress (hooks : __KayoHooks) := Progress (Sm83StepRel hooks)
abbrev Sm83HandledStar (hooks : __KayoHooks) := Star (Sm83HandledStepRel hooks)
abbrev Sm83HandledPreserved (hooks : __KayoHooks) := Preserved (Sm83HandledStepRel hooks)
end

def Sm83_init_trace (tapes : Sm83Tapes) : List Sm83StepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def Sm83_step_exec (hooks : __KayoHooks) (c : Sm83Cfg) : Outcome (Option (Sm83Cfg × Option CpuEvent)) :=
  match Sm83_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def Sm83_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List Sm83StepRec) (handler : Sm83Cfg → Outcome (Option (Sm83Cfg × Option CpuEvent))) : Outcome (List Sm83StepRec) :=
  kayoRunLoop (fun r => { tapes := r.tapes, state := r.state }) (fun c ev => { tapes := c.tapes, state := c.state, event := ev }) (Sm83_step_exec __kayo_hooks) handler n tr

def Sm83_run_with (__kayo_hooks : __KayoHooks) (tapes : Sm83Tapes) (handler : Sm83Cfg → Outcome (Option (Sm83Cfg × Option CpuEvent))) : Outcome (List Sm83StepRec) :=
  Sm83_run_loop __kayo_hooks 200000 (Sm83_init_trace tapes) handler

def Sm83_resume (__kayo_hooks : __KayoHooks) (tr : List Sm83StepRec) : Outcome (List Sm83StepRec) :=
  Sm83_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def Sm83Trace (hooks : __KayoHooks) : List Sm83StepRec → Prop :=
  KayoTrace (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (Sm83Step hooks)

def Sm83Run (hooks : __KayoHooks) : List Sm83StepRec → Prop :=
  KayoRun (fun r => r.state = () ∧ r.event = Option.none)
    (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (Sm83Step hooks)

theorem Sm83_step_exec_sound (hooks : __KayoHooks) (c nxt : Sm83Cfg) (ev : Option CpuEvent)
    (h : Sm83_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, Sm83Step hooks c lbl (.ok nxt ev) := by
  unfold Sm83_step_exec at h
  cases h_fn : Sm83_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, Sm83_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem Sm83_run_with_sound (hooks : __KayoHooks) (tapes : Sm83Tapes)
    (handler : Sm83Cfg → Outcome (Option (Sm83Cfg × Option CpuEvent)))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, Sm83Step hooks c lbl (.ok nxt ev))
    {tr : List Sm83StepRec}
    (h_run : Sm83_run_with hooks tapes handler = .ok tr) :
    Sm83Run hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    (Sm83_step_exec_sound hooks) h_handler
    200000 (Sm83_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run

structure ZkSm83Tapes where
  a : UInt8
  b : UInt8
  pc : UInt16
  rom : (List UInt8)
  deriving Repr, BEq

instance : KayoCanon ZkSm83Tapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"a: {KayoCanon.kCanon x.a}", s!"b: {KayoCanon.kCanon x.b}", s!"pc: {KayoCanon.kCanon x.pc}", s!"rom: {KayoCanon.kCanon x.rom}"]}})"

instance : KayoKeyOrd ZkSm83Tapes where
  kLt a b := (if a.a == b.a then (if a.b == b.b then (if a.pc == b.pc then (KayoKeyOrd.kLt a.rom b.rom) else (KayoKeyOrd.kLt a.pc b.pc)) else (KayoKeyOrd.kLt a.b b.b)) else (KayoKeyOrd.kLt a.a b.a))

instance : HasSm83Regs ZkSm83Tapes where
  get s := { a := s.a, b := s.b, pc := s.pc }
  set s g := { s with a := g.a, b := g.b, pc := g.pc }

abbrev ZkSm83State := Unit

structure ZkSm83Cfg where
  tapes : ZkSm83Tapes
  state : ZkSm83State
  deriving Repr, BEq

instance : KayoKeyOrd ZkSm83Cfg where
  kLt a b := if a.tapes == b.tapes then KayoKeyOrd.kLt a.state b.state else KayoKeyOrd.kLt a.tapes b.tapes

structure ZkSm83StepRec where
  tapes : ZkSm83Tapes
  state : ZkSm83State
  event : Option CpuEvent
  deriving Repr, BEq

instance : KayoCanon ZkSm83StepRec where
  kCanon s := s!"step(ZkSm83, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

instance : KayoKeyOrd ZkSm83StepRec where
  kLt a b := if a.tapes == b.tapes then (if a.state == b.state then KayoKeyOrd.kLt a.event b.event else KayoKeyOrd.kLt a.state b.state) else KayoKeyOrd.kLt a.tapes b.tapes

def ZkSm83_rule_exec_step_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : ZkSm83Cfg) : KayoRule (ZkSm83Cfg × Option CpuEvent) :=
  (let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; let pc := __kayo_cfg.tapes.pc; let rom := __kayo_cfg.tapes.rom; (match __kayo_cfg.tapes.rom with | __k_lh_14 :: __k_lt_15 => (let raw := __k_lh_14; (let rest := __k_lt_15; (let p := __kayo_cfg.tapes.pc; (let av := __kayo_cfg.tapes.a; (let bv := __kayo_cfg.tapes.b; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_1); (let op := __k_wl_0; (do let __k_wev_2 ← (do let __k_cf_3 ← (match op with | (Op.Nop ) => (pure (1 : UInt64)) | (Op.Ld ..) => (pure (2 : UInt64)) | (Op.Add ..) => (pure (2 : UInt64))); pure (CpuEvent.Tick __k_cf_3)); (do let __k_nt_4 ← (do let __k_scrut_6 ← (do let __k_tr_5 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_5); (match __k_scrut_6 with | (Op.Nop ) => (pure av) | (Op.Ld (dst := 0) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | (Op.Ld (dst := _) (src := _) ..) => (pure av) | (Op.Add (src := src) ..) => (do let __k_w0_7 ← (pure av); let __k_w1_8 ← (pure (__kayo_fn_read_reg src av bv)); pure (kayoWrapAddU8 __k_w0_7 __k_w1_8)))); let __k_nt_9 ← (do let __k_scrut_11 ← (do let __k_tr_10 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_10); (match __k_scrut_11 with | (Op.Ld (dst := 1) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | _ => (pure bv))); let __k_nt_12 ← (KayoLift.kLift (KayoInt.kAdd p (1 : UInt16))); let __k_nt_13 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with a := __k_nt_4, b := __k_nt_9, pc := __k_nt_12, rom := __k_nt_13 }, state := __kayo_cfg.state }, (Option.some __k_wev_2))))))))))) | [] => KayoRule.propNone))

inductive ZkSm83Label where
  | auto

inductive ZkSm83Step (hooks : __KayoHooks) : ZkSm83Cfg → ZkSm83Label → KayoStepOut ZkSm83Cfg CpuEvent → Prop where
  | rule_exec_step_0 {c c' : ZkSm83Cfg} {ev : Option CpuEvent} (hit : ZkSm83_rule_exec_step_0 hooks c = .ok (c', ev)) : ZkSm83Step hooks c .auto (.ok c' ev)
  | rule_exec_step_0_refused {c : ZkSm83Cfg} {code : String} (hit : ZkSm83_rule_exec_step_0 hooks c = .refused code) : ZkSm83Step hooks c .auto (.refused code)
  | rule_exec_step_0_timeout {c : ZkSm83Cfg} (hit : ZkSm83_rule_exec_step_0 hooks c = .timeout) : ZkSm83Step hooks c .auto .timeout

def ZkSm83_step_fn (hooks : __KayoHooks) (c : ZkSm83Cfg) : KayoRule (ZkSm83Cfg × Option CpuEvent) :=
  (kayoDispatch (ZkSm83_rule_exec_step_0 hooks c) (fun _ => KayoRule.propNone))

def ZkSm83_eval_label (hooks : __KayoHooks) (c : ZkSm83Cfg) : ZkSm83Label → KayoRule (ZkSm83Cfg × Option CpuEvent)
  | .auto => ZkSm83_step_fn hooks c

def ZkSm83AutoStep (hooks : __KayoHooks) (c : ZkSm83Cfg) (ev : Option CpuEvent) (c' : ZkSm83Cfg) : Prop :=
  ZkSm83Step hooks c .auto (.ok c' ev)

def ZkSm83HandledStep (hooks : __KayoHooks) (c : ZkSm83Cfg) (ev : Option CpuEvent) (c' : ZkSm83Cfg) : Prop :=
  ∃ lbl, ZkSm83Step hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : ZkSm83Cfg} {ev ev₁ ev₂ : Option CpuEvent} {code : String}

theorem ZkSm83_step_sound (h : ZkSm83_step_fn hooks c = .ok (c', ev)) : ZkSm83AutoStep hooks c ev c' := by
  unfold ZkSm83_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0 hit
  cases h

theorem ZkSm83_step_complete (h : ZkSm83AutoStep hooks c ev c') : ZkSm83_step_fn hooks c = .ok (c', ev) := by
  unfold ZkSm83_step_fn
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem ZkSm83_step_refused_sound (h : ZkSm83_step_fn hooks c = .refused code) : ZkSm83Step hooks c .auto (.refused code) := by
  unfold ZkSm83_step_fn at h
  rcases kayoDispatch_refused.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0_refused hit
  cases h

theorem ZkSm83_step_refused_complete (h : ZkSm83Step hooks c .auto (.refused code)) : ZkSm83_step_fn hooks c = .refused code := by
  unfold ZkSm83_step_fn
  cases h with
  | rule_exec_step_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))

theorem ZkSm83_step_timeout_sound (h : ZkSm83_step_fn hooks c = .timeout) : ZkSm83Step hooks c .auto .timeout := by
  unfold ZkSm83_step_fn at h
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0_timeout hit
  cases h

theorem ZkSm83_step_timeout_complete (h : ZkSm83Step hooks c .auto .timeout) : ZkSm83_step_fn hooks c = .timeout := by
  unfold ZkSm83_step_fn
  cases h with
  | rule_exec_step_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))

theorem ZkSm83_labeled_step_sound {lbl : ZkSm83Label} {out : KayoStepOut ZkSm83Cfg CpuEvent}
    (h : ZkSm83_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout) : ZkSm83Step hooks c lbl out := by
  cases lbl with
  | auto =>
    cases out with
    | ok c' ev => exact ZkSm83_step_sound h
    | refused code => exact ZkSm83_step_refused_sound h
    | timeout => exact ZkSm83_step_timeout_sound h

theorem ZkSm83_labeled_step_complete {lbl : ZkSm83Label} {out : KayoStepOut ZkSm83Cfg CpuEvent}
    (h : ZkSm83Step hooks c lbl out) :
    ZkSm83_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold ZkSm83_eval_label
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_exec_step_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_exec_step_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))

theorem ZkSm83_step_deterministic (a : ZkSm83AutoStep hooks c ev₁ c₁) (b : ZkSm83AutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((ZkSm83_step_complete a).symm.trans (ZkSm83_step_complete b)))

theorem ZkSm83_labeled_deterministic {lbl : ZkSm83Label} {out₁ out₂ : KayoStepOut ZkSm83Cfg CpuEvent}
    (a : ZkSm83Step hooks c lbl out₁) (b : ZkSm83Step hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (ZkSm83_labeled_step_complete a).symm.trans (ZkSm83_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all

def ZkSm83StepRel (hooks : __KayoHooks) (c c' : ZkSm83Cfg) : Prop := ∃ ev, ZkSm83AutoStep hooks c ev c'

def ZkSm83HandledStepRel (hooks : __KayoHooks) (c c' : ZkSm83Cfg) : Prop := ∃ ev, ZkSm83HandledStep hooks c ev c'

theorem ZkSm83_deterministic (hooks : __KayoHooks) : Deterministic (ZkSm83StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (ZkSm83_step_deterministic h k).1

abbrev ZkSm83Star (hooks : __KayoHooks) := Star (ZkSm83StepRel hooks)
abbrev ZkSm83Preserved (hooks : __KayoHooks) := Preserved (ZkSm83StepRel hooks)
abbrev ZkSm83Progress (hooks : __KayoHooks) := Progress (ZkSm83StepRel hooks)
abbrev ZkSm83HandledStar (hooks : __KayoHooks) := Star (ZkSm83HandledStepRel hooks)
abbrev ZkSm83HandledPreserved (hooks : __KayoHooks) := Preserved (ZkSm83HandledStepRel hooks)
end

def ZkSm83_init_trace (tapes : ZkSm83Tapes) : List ZkSm83StepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def ZkSm83_step_exec (hooks : __KayoHooks) (c : ZkSm83Cfg) : Outcome (Option (ZkSm83Cfg × Option CpuEvent)) :=
  match ZkSm83_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def ZkSm83_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List ZkSm83StepRec) (handler : ZkSm83Cfg → Outcome (Option (ZkSm83Cfg × Option CpuEvent))) : Outcome (List ZkSm83StepRec) :=
  kayoRunLoop (fun r => { tapes := r.tapes, state := r.state }) (fun c ev => { tapes := c.tapes, state := c.state, event := ev }) (ZkSm83_step_exec __kayo_hooks) handler n tr

def ZkSm83_run_with (__kayo_hooks : __KayoHooks) (tapes : ZkSm83Tapes) (handler : ZkSm83Cfg → Outcome (Option (ZkSm83Cfg × Option CpuEvent))) : Outcome (List ZkSm83StepRec) :=
  ZkSm83_run_loop __kayo_hooks 200000 (ZkSm83_init_trace tapes) handler

def ZkSm83_resume (__kayo_hooks : __KayoHooks) (tr : List ZkSm83StepRec) : Outcome (List ZkSm83StepRec) :=
  ZkSm83_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def ZkSm83Trace (hooks : __KayoHooks) : List ZkSm83StepRec → Prop :=
  KayoTrace (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (ZkSm83Step hooks)

def ZkSm83Run (hooks : __KayoHooks) : List ZkSm83StepRec → Prop :=
  KayoRun (fun r => r.state = () ∧ r.event = Option.none)
    (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (ZkSm83Step hooks)

theorem ZkSm83_step_exec_sound (hooks : __KayoHooks) (c nxt : ZkSm83Cfg) (ev : Option CpuEvent)
    (h : ZkSm83_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, ZkSm83Step hooks c lbl (.ok nxt ev) := by
  unfold ZkSm83_step_exec at h
  cases h_fn : ZkSm83_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, ZkSm83_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem ZkSm83_run_with_sound (hooks : __KayoHooks) (tapes : ZkSm83Tapes)
    (handler : ZkSm83Cfg → Outcome (Option (ZkSm83Cfg × Option CpuEvent)))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, ZkSm83Step hooks c lbl (.ok nxt ev))
    {tr : List ZkSm83StepRec}
    (h_run : ZkSm83_run_with hooks tapes handler = .ok tr) :
    ZkSm83Run hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    (ZkSm83_step_exec_sound hooks) h_handler
    200000 (ZkSm83_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run

abbrev ZkSm83_refines_Sm83 (hooks : __KayoHooks) (Rel : ZkSm83Cfg → Sm83Cfg → Prop) :=
  KayoRefinement (ZkSm83StepRel hooks) (Sm83StepRel hooks) Rel

def ZkSm83_into_base (tr : List ZkSm83StepRec) : List Sm83StepRec :=
  tr.map (fun s => { tapes := { a := s.tapes.a, b := s.tapes.b, pc := s.tapes.pc, rom := s.tapes.rom }, state := (), event := s.event })

def __kayo_query_total_cycles (__kayo_hooks : __KayoHooks) (trace : (List Sm83StepRec)) : Outcome UInt64 :=
  (do let __k_fl_0 ← (pure trace); let __k_fi_1 ← (pure (0 : UInt64)); __k_fl_0.foldlM (fun acc step => (do let __k_scrut_2 ← (pure (step).event); (match __k_scrut_2 with | (Option.some (CpuEvent.Tick (cycles := cycles) ..)) => (KayoLift.kLift (KayoInt.kAdd acc cycles)) | _ => (pure acc)))) __k_fi_1)

def __kayo_query_compare_refinement (__kayo_hooks : __KayoHooks) (base : (List Sm83StepRec)) (zk : (List ZkSm83StepRec)) : Outcome (Bool × (UInt64 × UInt64)) :=
  (do let __k_lv_20 ← (do let __k_sc_13 ← (do let __k_sc_6 ← (do let __k_cmp_2 ← (do let __k_fb_1 ← (do let __k_fb_0 ← (KayoLift.kLift (kayoListLast base)); pure (__k_fb_0).tapes); pure (__k_fb_1).a); let __k_cmp_5 ← (do let __k_fb_4 ← (do let __k_fb_3 ← (KayoLift.kLift (kayoListLast zk)); pure (__k_fb_3).tapes); pure (__k_fb_4).a); pure (__k_cmp_2 == __k_cmp_5)); if __k_sc_6 then (do let __k_cmp_9 ← (do let __k_fb_8 ← (do let __k_fb_7 ← (KayoLift.kLift (kayoListLast base)); pure (__k_fb_7).tapes); pure (__k_fb_8).b); let __k_cmp_12 ← (do let __k_fb_11 ← (do let __k_fb_10 ← (KayoLift.kLift (kayoListLast zk)); pure (__k_fb_10).tapes); pure (__k_fb_11).b); pure (__k_cmp_9 == __k_cmp_12)) else pure false); if __k_sc_13 then (do let __k_cmp_16 ← (do let __k_fb_15 ← (do let __k_fb_14 ← (KayoLift.kLift (kayoListLast base)); pure (__k_fb_14).tapes); pure (__k_fb_15).pc); let __k_cmp_19 ← (do let __k_fb_18 ← (do let __k_fb_17 ← (KayoLift.kLift (kayoListLast zk)); pure (__k_fb_17).tapes); pure (__k_fb_18).pc); pure (__k_cmp_16 == __k_cmp_19)) else pure false); (let same_regs := __k_lv_20; (do let __k_t2_23 ← (do let __k_t1_21 ← (__kayo_query_total_cycles __kayo_hooks base); let __k_t2_22 ← (__kayo_query_total_cycles __kayo_hooks (ZkSm83_into_base zk)); pure (__k_t1_21, __k_t2_22)); pure (same_regs, __k_t2_23))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_6 ← (do let __k_mt_0 ← (pure (1 : UInt8)); let __k_mt_1 ← (pure (10 : UInt8)); let __k_mt_2 ← (pure (0 : UInt16)); let __k_mt_3 ← (pure [(0 : UInt8), (65 : UInt8), (129 : UInt8)]); let __k_hk_4 ← (pure __kayo_hooks); let __k_tp_5 := ({ a := __k_mt_0, b := __k_mt_1, pc := __k_mt_2, rom := __k_mt_3 } : Sm83Tapes); (Sm83_run_with __k_hk_4 __k_tp_5 (fun _ => pure Option.none))); (let t_base := __k_lv_6; (do let __k_lv_13 ← (do let __k_mt_7 ← (pure (1 : UInt8)); let __k_mt_8 ← (pure (10 : UInt8)); let __k_mt_9 ← (pure (0 : UInt16)); let __k_mt_10 ← (pure [(0 : UInt8), (65 : UInt8), (129 : UInt8)]); let __k_hk_11 ← (pure __kayo_hooks); let __k_tp_12 := ({ a := __k_mt_7, b := __k_mt_8, pc := __k_mt_9, rom := __k_mt_10 } : ZkSm83Tapes); (ZkSm83_run_with __k_hk_11 __k_tp_12 (fun _ => pure Option.none))); (let t_zk := __k_lv_13; (__kayo_query_compare_refinement __kayo_hooks t_base t_zk)))))
  kayoFormatOutcome res


end KayoSpec.Sm83Spec
