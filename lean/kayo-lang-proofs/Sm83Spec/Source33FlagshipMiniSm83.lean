module
public import Sm83Spec.Types
meta import Lean.Elab.Command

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
def __kayo_fn_read_reg (r : UInt8) (a : UInt8) (b : UInt8) : UInt8 :=
  (if (r == 0) then a else b)
def __kayo_fn_sm83_op_decode (raw : UInt8) : (Option Op) :=
  Id.run ((match raw with | 0 => (do let __k_s_0 ← (pure Op.Nop); pure (Option.some __k_s_0)) | _ => (let __k_next_7 : Unit → Id _ := fun _ => (let __k_next_6 : Unit → Id _ := fun _ => (match raw with | _ => (pure Option.none)); (if (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 6) (2^2 - 1)) == 2 then (if (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 3) (2^3 - 1)) == 0 then (let src := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 0) (2^3 - 1))); (do let __k_s_4 ← (do let __k_cf_5 ← (pure src); pure (Op.Add __k_cf_5)); pure (Option.some __k_s_4))) else (__k_next_6 ())) else (__k_next_6 ()))); (if (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 6) (2^2 - 1)) == 1 then (let dst := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 3) (2^3 - 1))); (let src := (UInt8.ofNat (Nat.land (Nat.shiftRight (KayoInt.kToNat raw) 0) (2^3 - 1))); (do let __k_s_1 ← (do let __k_cf_2 ← (pure dst); let __k_cf_3 ← (pure src); pure (Op.Ld __k_cf_2 __k_cf_3)); pure (Option.some __k_s_1)))) else (__k_next_7 ())))) : Id (Option Op))
def __kayo_fn_sm83_op_encode (val : Op) : UInt8 :=
  Id.run ((match val with | (Op.Nop ) => (pure (0 : UInt8)) | (Op.Ld (dst := dst) (src := src) ..) => (do let __k_a_0 ← (do let __k_a_2 ← (do let __k_a_4 ← (do let __k_lv_6 : UInt8 ← (pure (1 : UInt8)); (let __bits := __k_lv_6; (pure __bits))); let __k_b_5 ← (do let __k_lv_7 : UInt8 ← (pure (3 : UInt8)); (let __bits := __k_lv_7; (pure __bits))); pure (KayoInt.kBitAnd __k_a_4 __k_b_5)); let __k_b_3 ← (do let __k_lv_8 : UInt8 ← (pure (6 : UInt8)); (let __bits := __k_lv_8; (pure __bits))); pure (KayoInt.kShl __k_a_2 (KayoInt.kToNat __k_b_3))); let __k_b_1 ← (do let __k_a_9 ← (do let __k_a_11 ← (do let __k_a_13 ← (pure dst); let __k_b_14 ← (do let __k_lv_15 : UInt8 ← (pure (7 : UInt8)); (let __bits := __k_lv_15; (pure __bits))); pure (KayoInt.kBitAnd __k_a_13 __k_b_14)); let __k_b_12 ← (do let __k_lv_16 : UInt8 ← (pure (3 : UInt8)); (let __bits := __k_lv_16; (pure __bits))); pure (KayoInt.kShl __k_a_11 (KayoInt.kToNat __k_b_12))); let __k_b_10 ← (do let __k_a_17 ← (do let __k_a_19 ← (do let __k_a_21 ← (pure src); let __k_b_22 ← (do let __k_lv_23 : UInt8 ← (pure (7 : UInt8)); (let __bits := __k_lv_23; (pure __bits))); pure (KayoInt.kBitAnd __k_a_21 __k_b_22)); let __k_b_20 ← (do let __k_lv_24 : UInt8 ← (pure (0 : UInt8)); (let __bits := __k_lv_24; (pure __bits))); pure (KayoInt.kShl __k_a_19 (KayoInt.kToNat __k_b_20))); let __k_b_18 ← (do let __k_lv_25 : UInt8 ← (pure (0 : UInt8)); (let __bits := __k_lv_25; (pure __bits))); pure (KayoInt.kBitOr __k_a_17 __k_b_18)); pure (KayoInt.kBitOr __k_a_9 __k_b_10)); pure (KayoInt.kBitOr __k_a_0 __k_b_1)) | (Op.Add (src := src) ..) => (do let __k_a_26 ← (do let __k_a_28 ← (do let __k_a_30 ← (do let __k_lv_32 : UInt8 ← (pure (2 : UInt8)); (let __bits := __k_lv_32; (pure __bits))); let __k_b_31 ← (do let __k_lv_33 : UInt8 ← (pure (3 : UInt8)); (let __bits := __k_lv_33; (pure __bits))); pure (KayoInt.kBitAnd __k_a_30 __k_b_31)); let __k_b_29 ← (do let __k_lv_34 : UInt8 ← (pure (6 : UInt8)); (let __bits := __k_lv_34; (pure __bits))); pure (KayoInt.kShl __k_a_28 (KayoInt.kToNat __k_b_29))); let __k_b_27 ← (do let __k_a_35 ← (do let __k_a_37 ← (do let __k_a_39 ← (do let __k_lv_41 : UInt8 ← (pure (0 : UInt8)); (let __bits := __k_lv_41; (pure __bits))); let __k_b_40 ← (do let __k_lv_42 : UInt8 ← (pure (7 : UInt8)); (let __bits := __k_lv_42; (pure __bits))); pure (KayoInt.kBitAnd __k_a_39 __k_b_40)); let __k_b_38 ← (do let __k_lv_43 : UInt8 ← (pure (3 : UInt8)); (let __bits := __k_lv_43; (pure __bits))); pure (KayoInt.kShl __k_a_37 (KayoInt.kToNat __k_b_38))); let __k_b_36 ← (do let __k_a_44 ← (do let __k_a_46 ← (do let __k_a_48 ← (pure src); let __k_b_49 ← (do let __k_lv_50 : UInt8 ← (pure (7 : UInt8)); (let __bits := __k_lv_50; (pure __bits))); pure (KayoInt.kBitAnd __k_a_48 __k_b_49)); let __k_b_47 ← (do let __k_lv_51 : UInt8 ← (pure (0 : UInt8)); (let __bits := __k_lv_51; (pure __bits))); pure (KayoInt.kShl __k_a_46 (KayoInt.kToNat __k_b_47))); let __k_b_45 ← (do let __k_lv_52 : UInt8 ← (pure (0 : UInt8)); (let __bits := __k_lv_52; (pure __bits))); pure (KayoInt.kBitOr __k_a_44 __k_b_45)); pure (KayoInt.kBitOr __k_a_35 __k_b_36)); pure (KayoInt.kBitOr __k_a_26 __k_b_27))) : Id UInt8)
structure Sm83Tapes where
  a : UInt8
  b : UInt8
  pc : UInt16
  rom : (List UInt8)
  deriving Repr, BEq

instance : KayoCanon Sm83Tapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"a: {KayoCanon.kCanon x.a}", s!"b: {KayoCanon.kCanon x.b}", s!"pc: {KayoCanon.kCanon x.pc}", s!"rom: {KayoCanon.kCanon x.rom}"]}})"

instance : HasSm83Regs Sm83Tapes where
  get s := { a := s.a, b := s.b, pc := s.pc }
  set s g := { s with a := g.a, b := g.b, pc := g.pc }

abbrev Sm83State := Unit

structure Sm83Cfg where
  tapes : Sm83Tapes
  state : Sm83State
  deriving Repr, BEq

structure Sm83StepRec where
  tapes : Sm83Tapes
  state : Sm83State
  event : Option CpuEvent
  deriving Repr, BEq

instance : KayoCanon Sm83StepRec where
  kCanon s := s!"step(Sm83, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

def Sm83_rule_exec_step_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83Cfg) : KayoRule (Sm83Cfg × Option CpuEvent) :=
  (let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; let pc := __kayo_cfg.tapes.pc; let rom := __kayo_cfg.tapes.rom; (match __kayo_cfg.tapes.rom with | __k_lh_28 :: __k_lt_29 => (let raw := __k_lh_28; (let rest := __k_lt_29; (let p := __kayo_cfg.tapes.pc; (let av := __kayo_cfg.tapes.a; (let bv := __kayo_cfg.tapes.b; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_1); (let op := __k_wl_0; (do let __k_wev_3 ← (do let __k_cf_4 ← (match op with | (Op.Nop ) => (pure (4 : UInt64)) | (Op.Ld ..) => (pure (4 : UInt64)) | (Op.Add ..) => (pure (8 : UInt64))); pure (CpuEvent.Tick __k_cf_4)); (do let __k_nt_5 ← (do let __k_scrut_8 ← (do let __k_tr_6 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_6); (match __k_scrut_8 with | (Op.Nop ) => (pure av) | (Op.Ld (dst := 0) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | (Op.Ld (dst := _) (src := _) ..) => (pure av) | (Op.Add (src := src) ..) => (do let __k_w0_12 ← (pure av); let __k_w1_13 ← (pure (__kayo_fn_read_reg src av bv)); pure (kayoWrapAddU8 __k_w0_12 __k_w1_13)))); let __k_nt_17 ← (do let __k_scrut_20 ← (do let __k_tr_18 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_18); (match __k_scrut_20 with | (Op.Ld (dst := 1) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | _ => (pure bv))); let __k_nt_24 ← (do let __k_a_25 ← (pure p); let __k_b_26 ← (pure (1 : UInt16)); KayoLift.kLift (KayoInt.kAdd __k_a_25 __k_b_26)); let __k_nt_27 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with a := __k_nt_5, b := __k_nt_17, pc := __k_nt_24, rom := __k_nt_27 }, state := __kayo_cfg.state }, (Option.some __k_wev_3))))))))))) | [] => KayoRule.propNone))

inductive Sm83Step (hooks : __KayoHooks) : Sm83Cfg → Option CpuEvent → Sm83Cfg → Prop where
  | rule_exec_step_0 {c c' : Sm83Cfg} {ev : Option CpuEvent} (hit : Sm83_rule_exec_step_0 hooks c = .ok (c', ev)) : Sm83Step hooks c ev c'

def Sm83_step_fn (hooks : __KayoHooks) (c : Sm83Cfg) : KayoRule (Sm83Cfg × Option CpuEvent) :=
  (kayoDispatch (Sm83_rule_exec_step_0 hooks c) (fun _ => KayoRule.propNone))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : Sm83Cfg} {ev ev₁ ev₂ : Option CpuEvent}

theorem Sm83_step_sound (h : Sm83_step_fn hooks c = .ok (c', ev)) : Sm83Step hooks c ev c' := by
  unfold Sm83_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0 hit
  cases h

theorem Sm83_step_complete (h : Sm83Step hooks c ev c') : Sm83_step_fn hooks c = .ok (c', ev) := by
  unfold Sm83_step_fn
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem Sm83_step_deterministic (a : Sm83Step hooks c ev₁ c₁) (b : Sm83Step hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((Sm83_step_complete a).symm.trans (Sm83_step_complete b)))

def Sm83StepRel (hooks : __KayoHooks) (c c' : Sm83Cfg) : Prop := ∃ ev, Sm83Step hooks c ev c'

theorem Sm83_deterministic (hooks : __KayoHooks) : Deterministic (Sm83StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (Sm83_step_deterministic h k).1

abbrev Sm83Star (hooks : __KayoHooks) := Star (Sm83StepRel hooks)
abbrev Sm83Preserved (hooks : __KayoHooks) := Preserved (Sm83StepRel hooks)
abbrev Sm83Progress (hooks : __KayoHooks) := Progress (Sm83StepRel hooks)
end

def Sm83_init_trace (tapes : Sm83Tapes) : List Sm83StepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def Sm83_step_exec (hooks : __KayoHooks) (c : Sm83Cfg) : Outcome (Option (Sm83Cfg × Option CpuEvent)) :=
  match Sm83_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def Sm83_run_loop (__kayo_hooks : __KayoHooks) : Nat → List Sm83StepRec → (Sm83Cfg → Outcome (Option (Sm83Cfg × Option CpuEvent))) → Outcome (List Sm83StepRec)
  | 0, tr, _ => .ok tr
  | n + 1, tr, handler => do
    let last ← KayoLift.kLift (kayoListLast tr)
    let cur : Sm83Cfg := { tapes := last.tapes, state := last.state }
    match (← Sm83_step_exec __kayo_hooks cur) with
    | Option.some (nxt, ev) => Sm83_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
    | Option.none =>
      match (← handler cur) with
      | Option.some (nxt, ev) => Sm83_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
      | Option.none => .ok tr

def Sm83_run_with (__kayo_hooks : __KayoHooks) (tapes : Sm83Tapes) (handler : Sm83Cfg → Outcome (Option (Sm83Cfg × Option CpuEvent))) : Outcome (List Sm83StepRec) :=
  Sm83_run_loop __kayo_hooks 200000 (Sm83_init_trace tapes) handler

def Sm83_resume (__kayo_hooks : __KayoHooks) (tr : List Sm83StepRec) : Outcome (List Sm83StepRec) :=
  Sm83_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

structure ZkSm83Tapes where
  a : UInt8
  b : UInt8
  pc : UInt16
  rom : (List UInt8)
  deriving Repr, BEq

instance : KayoCanon ZkSm83Tapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"a: {KayoCanon.kCanon x.a}", s!"b: {KayoCanon.kCanon x.b}", s!"pc: {KayoCanon.kCanon x.pc}", s!"rom: {KayoCanon.kCanon x.rom}"]}})"

instance : HasSm83Regs ZkSm83Tapes where
  get s := { a := s.a, b := s.b, pc := s.pc }
  set s g := { s with a := g.a, b := g.b, pc := g.pc }

abbrev ZkSm83State := Unit

structure ZkSm83Cfg where
  tapes : ZkSm83Tapes
  state : ZkSm83State
  deriving Repr, BEq

structure ZkSm83StepRec where
  tapes : ZkSm83Tapes
  state : ZkSm83State
  event : Option CpuEvent
  deriving Repr, BEq

instance : KayoCanon ZkSm83StepRec where
  kCanon s := s!"step(ZkSm83, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

def ZkSm83_rule_exec_step_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : ZkSm83Cfg) : KayoRule (ZkSm83Cfg × Option CpuEvent) :=
  (let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; let pc := __kayo_cfg.tapes.pc; let rom := __kayo_cfg.tapes.rom; (match __kayo_cfg.tapes.rom with | __k_lh_28 :: __k_lt_29 => (let raw := __k_lh_28; (let rest := __k_lt_29; (let p := __kayo_cfg.tapes.pc; (let av := __kayo_cfg.tapes.a; (let bv := __kayo_cfg.tapes.b; (do let __k_wl_0 ← (do let __k_tr_1 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_1); (let op := __k_wl_0; (do let __k_wev_3 ← (do let __k_cf_4 ← (match op with | (Op.Nop ) => (pure (1 : UInt64)) | (Op.Ld ..) => (pure (2 : UInt64)) | (Op.Add ..) => (pure (2 : UInt64))); pure (CpuEvent.Tick __k_cf_4)); (do let __k_nt_5 ← (do let __k_scrut_8 ← (do let __k_tr_6 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_6); (match __k_scrut_8 with | (Op.Nop ) => (pure av) | (Op.Ld (dst := 0) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | (Op.Ld (dst := _) (src := _) ..) => (pure av) | (Op.Add (src := src) ..) => (do let __k_w0_12 ← (pure av); let __k_w1_13 ← (pure (__kayo_fn_read_reg src av bv)); pure (kayoWrapAddU8 __k_w0_12 __k_w1_13)))); let __k_nt_17 ← (do let __k_scrut_20 ← (do let __k_tr_18 ← (pure (__kayo_fn_sm83_op_decode raw)); KayoRule.unwrap __k_tr_18); (match __k_scrut_20 with | (Op.Ld (dst := 1) (src := src) ..) => (pure (__kayo_fn_read_reg src av bv)) | _ => (pure bv))); let __k_nt_24 ← (do let __k_a_25 ← (pure p); let __k_b_26 ← (pure (1 : UInt16)); KayoLift.kLift (KayoInt.kAdd __k_a_25 __k_b_26)); let __k_nt_27 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with a := __k_nt_5, b := __k_nt_17, pc := __k_nt_24, rom := __k_nt_27 }, state := __kayo_cfg.state }, (Option.some __k_wev_3))))))))))) | [] => KayoRule.propNone))

inductive ZkSm83Step (hooks : __KayoHooks) : ZkSm83Cfg → Option CpuEvent → ZkSm83Cfg → Prop where
  | rule_exec_step_0 {c c' : ZkSm83Cfg} {ev : Option CpuEvent} (hit : ZkSm83_rule_exec_step_0 hooks c = .ok (c', ev)) : ZkSm83Step hooks c ev c'

def ZkSm83_step_fn (hooks : __KayoHooks) (c : ZkSm83Cfg) : KayoRule (ZkSm83Cfg × Option CpuEvent) :=
  (kayoDispatch (ZkSm83_rule_exec_step_0 hooks c) (fun _ => KayoRule.propNone))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : ZkSm83Cfg} {ev ev₁ ev₂ : Option CpuEvent}

theorem ZkSm83_step_sound (h : ZkSm83_step_fn hooks c = .ok (c', ev)) : ZkSm83Step hooks c ev c' := by
  unfold ZkSm83_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_step_0 hit
  cases h

theorem ZkSm83_step_complete (h : ZkSm83Step hooks c ev c') : ZkSm83_step_fn hooks c = .ok (c', ev) := by
  unfold ZkSm83_step_fn
  cases h with
  | rule_exec_step_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem ZkSm83_step_deterministic (a : ZkSm83Step hooks c ev₁ c₁) (b : ZkSm83Step hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((ZkSm83_step_complete a).symm.trans (ZkSm83_step_complete b)))

def ZkSm83StepRel (hooks : __KayoHooks) (c c' : ZkSm83Cfg) : Prop := ∃ ev, ZkSm83Step hooks c ev c'

theorem ZkSm83_deterministic (hooks : __KayoHooks) : Deterministic (ZkSm83StepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (ZkSm83_step_deterministic h k).1

abbrev ZkSm83Star (hooks : __KayoHooks) := Star (ZkSm83StepRel hooks)
abbrev ZkSm83Preserved (hooks : __KayoHooks) := Preserved (ZkSm83StepRel hooks)
abbrev ZkSm83Progress (hooks : __KayoHooks) := Progress (ZkSm83StepRel hooks)
end

def ZkSm83_init_trace (tapes : ZkSm83Tapes) : List ZkSm83StepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def ZkSm83_step_exec (hooks : __KayoHooks) (c : ZkSm83Cfg) : Outcome (Option (ZkSm83Cfg × Option CpuEvent)) :=
  match ZkSm83_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def ZkSm83_run_loop (__kayo_hooks : __KayoHooks) : Nat → List ZkSm83StepRec → (ZkSm83Cfg → Outcome (Option (ZkSm83Cfg × Option CpuEvent))) → Outcome (List ZkSm83StepRec)
  | 0, tr, _ => .ok tr
  | n + 1, tr, handler => do
    let last ← KayoLift.kLift (kayoListLast tr)
    let cur : ZkSm83Cfg := { tapes := last.tapes, state := last.state }
    match (← ZkSm83_step_exec __kayo_hooks cur) with
    | Option.some (nxt, ev) => ZkSm83_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
    | Option.none =>
      match (← handler cur) with
      | Option.some (nxt, ev) => ZkSm83_run_loop __kayo_hooks n (tr ++ [{ tapes := nxt.tapes, state := nxt.state, event := ev }]) handler
      | Option.none => .ok tr

def ZkSm83_run_with (__kayo_hooks : __KayoHooks) (tapes : ZkSm83Tapes) (handler : ZkSm83Cfg → Outcome (Option (ZkSm83Cfg × Option CpuEvent))) : Outcome (List ZkSm83StepRec) :=
  ZkSm83_run_loop __kayo_hooks 200000 (ZkSm83_init_trace tapes) handler

def ZkSm83_resume (__kayo_hooks : __KayoHooks) (tr : List ZkSm83StepRec) : Outcome (List ZkSm83StepRec) :=
  ZkSm83_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def ZkSm83_into_base (tr : List ZkSm83StepRec) : List Sm83StepRec :=
  tr.map (fun s => { tapes := { a := s.tapes.a, b := s.tapes.b, pc := s.tapes.pc, rom := s.tapes.rom }, state := (), event := s.event })

def __kayo_query_total_cycles (__kayo_hooks : __KayoHooks) (trace : (List Sm83StepRec)) : Outcome UInt64 :=
  (do let __k_fl_0 ← (pure trace); let __k_fi_1 ← (pure (0 : UInt64)); __k_fl_0.foldlM (fun acc step => (do let __k_scrut_3 ← (do let __k_fb_2 ← (pure step); pure (__k_fb_2).event); (match __k_scrut_3 with | (Option.some (CpuEvent.Tick (cycles := cycles) ..)) => (do let __k_a_4 ← (pure acc); let __k_b_5 ← (pure cycles); KayoLift.kLift (KayoInt.kAdd __k_a_4 __k_b_5)) | _ => (pure acc)))) __k_fi_1)

def __kayo_query_compare_refinement (__kayo_hooks : __KayoHooks) (base : (List Sm83StepRec)) (zk : (List ZkSm83StepRec)) : Outcome (Bool × (UInt64 × UInt64)) :=
  (do let __k_lv_26 ← (do let __k_sc_0 ← (do let __k_sc_1 ← (do let __k_l_2 ← (do let __k_fb_4 ← (do let __k_fb_5 ← (do let __k_fb_6 ← (pure base); KayoLift.kLift (kayoListLast __k_fb_6)); pure (__k_fb_5).tapes); pure (__k_fb_4).a); let __k_r_3 ← (do let __k_fb_7 ← (do let __k_fb_8 ← (do let __k_fb_9 ← (pure zk); KayoLift.kLift (kayoListLast __k_fb_9)); pure (__k_fb_8).tapes); pure (__k_fb_7).a); pure (__k_l_2 == __k_r_3)); if __k_sc_1 then (do let __k_l_10 ← (do let __k_fb_12 ← (do let __k_fb_13 ← (do let __k_fb_14 ← (pure base); KayoLift.kLift (kayoListLast __k_fb_14)); pure (__k_fb_13).tapes); pure (__k_fb_12).b); let __k_r_11 ← (do let __k_fb_15 ← (do let __k_fb_16 ← (do let __k_fb_17 ← (pure zk); KayoLift.kLift (kayoListLast __k_fb_17)); pure (__k_fb_16).tapes); pure (__k_fb_15).b); pure (__k_l_10 == __k_r_11)) else pure false); if __k_sc_0 then (do let __k_l_18 ← (do let __k_fb_20 ← (do let __k_fb_21 ← (do let __k_fb_22 ← (pure base); KayoLift.kLift (kayoListLast __k_fb_22)); pure (__k_fb_21).tapes); pure (__k_fb_20).pc); let __k_r_19 ← (do let __k_fb_23 ← (do let __k_fb_24 ← (do let __k_fb_25 ← (pure zk); KayoLift.kLift (kayoListLast __k_fb_25)); pure (__k_fb_24).tapes); pure (__k_fb_23).pc); pure (__k_l_18 == __k_r_19)) else pure false); (let same_regs := __k_lv_26; (do let __k_t1_27 ← (pure same_regs); let __k_t2_28 ← (do let __k_t1_29 ← (__kayo_query_total_cycles __kayo_hooks base); let __k_t2_30 ← (__kayo_query_total_cycles __kayo_hooks (ZkSm83_into_base zk)); pure (__k_t1_29, __k_t2_30)); pure (__k_t1_27, __k_t2_28))))

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (pure __kayo_hooks)
    (do let __k_lv_9 ← (do let __k_mt_0 ← (pure (1 : UInt8)); let __k_mt_1 ← (pure (10 : UInt8)); let __k_mt_2 ← (pure (0 : UInt16)); let __k_mt_3 ← (do let __k_el_4 ← (pure (0 : UInt8)); let __k_el_5 ← (pure (65 : UInt8)); let __k_el_6 ← (pure (129 : UInt8)); pure [__k_el_4, __k_el_5, __k_el_6]); let __k_hk_7 ← (pure __kayo_hooks); let __k_tp_8 := ({ a := __k_mt_0, b := __k_mt_1, pc := __k_mt_2, rom := __k_mt_3 } : Sm83Tapes); (Sm83_run_with __k_hk_7 __k_tp_8 (fun _ => pure Option.none))); (let t_base := __k_lv_9; (do let __k_lv_19 ← (do let __k_mt_10 ← (pure (1 : UInt8)); let __k_mt_11 ← (pure (10 : UInt8)); let __k_mt_12 ← (pure (0 : UInt16)); let __k_mt_13 ← (do let __k_el_14 ← (pure (0 : UInt8)); let __k_el_15 ← (pure (65 : UInt8)); let __k_el_16 ← (pure (129 : UInt8)); pure [__k_el_14, __k_el_15, __k_el_16]); let __k_hk_17 ← (pure __kayo_hooks); let __k_tp_18 := ({ a := __k_mt_10, b := __k_mt_11, pc := __k_mt_12, rom := __k_mt_13 } : ZkSm83Tapes); (ZkSm83_run_with __k_hk_17 __k_tp_18 (fun _ => pure Option.none))); (let t_zk := __k_lv_19; (__kayo_query_compare_refinement __kayo_hooks t_base t_zk)))))
  kayoFormatOutcome res


end KayoSpec.Sm83Spec
run_cmd if (← IO.getEnv "KAYO_HEARTBEATS").isSome then IO.println s!"heartbeats {(← IO.getNumHeartbeats) / 1000}"
