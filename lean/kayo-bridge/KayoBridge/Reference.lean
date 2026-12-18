import KayoBridge.Encode

set_option autoImplicit false
set_option linter.unusedVariables false

open KayoSpec
namespace KayoBridge.Reference

inductive KayoRule (α : Type) where
  | ok : α → KayoRule α
  | propNone : KayoRule α
  | refused : String → KayoRule α
  | timeout : KayoRule α

instance : Monad KayoRule where
  pure := .ok
  bind r k := match r with
    | .ok v => k v
    | .propNone => .propNone
    | .refused c => .refused c
    | .timeout => .timeout

instance : KayoLift KayoRule where
  kLift
    | .ok v => .ok v
    | .refused c => .refused c
  kRefuse := .refused

def KayoRule.lift {α : Type} : Outcome α → KayoRule α
  | .ok v => .ok v
  | .timeout => .timeout
  | .refused c => .refused c

def KayoRule.unwrap {α : Type} : Option α → KayoRule α
  | some v => .ok v
  | none => .propNone

def kayoDispatch {α : Type} (r : KayoRule α) (rest : Unit → KayoRule α) : KayoRule α :=
  match r with
  | .propNone => rest ()
  | other => other

theorem kayoDispatch_ok {α : Type} {r : KayoRule α} {rest : Unit → KayoRule α} {v : α} :
    kayoDispatch r rest = .ok v ↔ r = .ok v ∨ r = .propNone ∧ rest () = .ok v := by
  cases r <;> simp [kayoDispatch]
structure __KayoHooks where
  __dummy : Unit := ()
  deriving Repr

def __KayoHooks.empty : __KayoHooks := {}

inductive Reg where
  | A : Reg
  | B : Reg
def __kayo_canon_Reg (x : Reg) : String :=
  match x with
  | .A => "ctor(Reg::A" ++ String.intercalate ", " [] ++ ")"
  | .B => "ctor(Reg::B" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Reg := ⟨__kayo_canon_Reg⟩
instance : Repr Reg where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Reg (x y : Reg) : Bool :=
  match x, y with
  | .A, .A => true
  | .B, .B => true
  | _, _ => false
instance : BEq Reg := ⟨__kayo_eq_Reg⟩
inductive Op where
  | ReadJoy : Reg → Op
  | IncA : Op
  | Halt : Op
def __kayo_canon_Op (x : Op) : String :=
  match x with
  | .ReadJoy a0 => "ctor(Op::ReadJoy(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .IncA => "ctor(Op::IncA" ++ String.intercalate ", " [] ++ ")"
  | .Halt => "ctor(Op::Halt" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Op := ⟨__kayo_canon_Op⟩
instance : Repr Op where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Op (x y : Op) : Bool :=
  match x, y with
  | .ReadJoy a0, .ReadJoy b0 => (a0 == b0)
  | .IncA, .IncA => true
  | .Halt, .Halt => true
  | _, _ => false
instance : BEq Op := ⟨__kayo_eq_Op⟩
structure Sm83CoroutineTapes where
  ops : (List Op)
  a : UInt8
  b : UInt8
  deriving Repr, BEq

instance : KayoCanon Sm83CoroutineTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"a: {KayoCanon.kCanon x.a}", s!"b: {KayoCanon.kCanon x.b}", s!"ops: {KayoCanon.kCanon x.ops}"]}})"

inductive Sm83CoroutineState where
  | Running : Sm83CoroutineState
  | WaitingJoypad : (dst_reg : Reg) → Sm83CoroutineState
  | Halted : Sm83CoroutineState
  deriving Repr, BEq

instance : KayoCanon Sm83CoroutineState where
  kCanon
    | .Running => "ctor(Sm83Coroutine::Running)"
    | .WaitingJoypad v0 => s!"ctor_struct(Sm83Coroutine::WaitingJoypad\{{String.intercalate ", " [s!"dst_reg: {KayoCanon.kCanon v0}"]}})"
    | .Halted => "ctor(Sm83Coroutine::Halted)"

structure Sm83CoroutineCfg where
  tapes : Sm83CoroutineTapes
  state : Sm83CoroutineState
  deriving Repr, BEq

def Sm83Coroutine_rule_req_joypad_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83CoroutineCfg) : KayoRule (Sm83CoroutineCfg × Option Unit) :=
  (let ops := __kayo_cfg.tapes.ops; let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; (match __kayo_cfg.tapes.ops with | __k_lh_3 :: __k_lt_4 => (match __k_lh_3 with | Op.ReadJoy __k_cv_5 => (let r := __k_cv_5; (let rest := __k_lt_4; (match __kayo_cfg.state with | Sm83CoroutineState.Running => (do let __k_nst_0 ← (do let __k_st_1 ← (pure r); pure (Sm83CoroutineState.WaitingJoypad __k_st_1)); let __k_nt_2 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with ops := __k_nt_2 }, state := __k_nst_0 }, Option.none)) | _ => KayoRule.propNone))) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

def Sm83Coroutine_rule_recv_joypad_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83CoroutineCfg) (__kayo_arg_buttons : UInt8) : KayoRule (Sm83CoroutineCfg × Option Unit) :=
  (let ops := __kayo_cfg.tapes.ops; let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; (let av := __kayo_cfg.tapes.a; (let bv := __kayo_cfg.tapes.b; (match __kayo_cfg.state with | Sm83CoroutineState.WaitingJoypad __k_sv_9 => (let dst_reg := __k_sv_9; (let buttons := __kayo_arg_buttons; (do let __k_nst_0 ← (pure Sm83CoroutineState.Running); let __k_nt_1 ← (do let __k_if_2 ← (do let __k_l_3 ← (pure dst_reg); let __k_r_4 ← (pure Reg.A); pure (__k_l_3 == __k_r_4)); if __k_if_2 then (pure buttons) else (pure av)); let __k_nt_5 ← (do let __k_if_6 ← (do let __k_l_7 ← (pure dst_reg); let __k_r_8 ← (pure Reg.B); pure (__k_l_7 == __k_r_8)); if __k_if_6 then (pure buttons) else (pure bv)); pure ({ tapes := { __kayo_cfg.tapes with a := __k_nt_1, b := __k_nt_5 }, state := __k_nst_0 }, Option.none)))) | _ => KayoRule.propNone))))

def Sm83Coroutine_rule_inc_a_2 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83CoroutineCfg) : KayoRule (Sm83CoroutineCfg × Option Unit) :=
  (let ops := __kayo_cfg.tapes.ops; let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; (match __kayo_cfg.tapes.ops with | __k_lh_5 :: __k_lt_6 => (match __k_lh_5 with | Op.IncA => (let rest := __k_lt_6; (let av := __kayo_cfg.tapes.a; (match __kayo_cfg.state with | Sm83CoroutineState.Running => (do let __k_nst_0 ← (pure Sm83CoroutineState.Running); let __k_nt_1 ← (pure rest); let __k_nt_2 ← (do let __k_w0_3 ← (pure av); let __k_w1_4 ← (pure (1 : UInt8)); pure (kayoWrapAddU8 __k_w0_3 __k_w1_4)); pure ({ tapes := { __kayo_cfg.tapes with ops := __k_nt_1, a := __k_nt_2 }, state := __k_nst_0 }, Option.none)) | _ => KayoRule.propNone))) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

def Sm83Coroutine_rule_halt_cpu_3 (__kayo_hooks : __KayoHooks) (__kayo_cfg : Sm83CoroutineCfg) : KayoRule (Sm83CoroutineCfg × Option Unit) :=
  (let ops := __kayo_cfg.tapes.ops; let a := __kayo_cfg.tapes.a; let b := __kayo_cfg.tapes.b; (match __kayo_cfg.tapes.ops with | __k_lh_2 :: __k_lt_3 => (match __k_lh_2 with | Op.Halt => (let rest := __k_lt_3; (match __kayo_cfg.state with | Sm83CoroutineState.Running => (do let __k_nst_0 ← (pure Sm83CoroutineState.Halted); let __k_nt_1 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with ops := __k_nt_1 }, state := __k_nst_0 }, Option.none)) | _ => KayoRule.propNone)) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

inductive Sm83CoroutineStep (hooks : __KayoHooks) : Sm83CoroutineCfg → Option Unit → Sm83CoroutineCfg → Prop where
  | rule_req_joypad_0 {c c' : Sm83CoroutineCfg} {ev : Option Unit} (hit : Sm83Coroutine_rule_req_joypad_0 hooks c = .ok (c', ev)) : Sm83CoroutineStep hooks c ev c'
  | rule_inc_a_2 {c c' : Sm83CoroutineCfg} {ev : Option Unit} (skip0 : Sm83Coroutine_rule_req_joypad_0 hooks c = .propNone) (hit : Sm83Coroutine_rule_inc_a_2 hooks c = .ok (c', ev)) : Sm83CoroutineStep hooks c ev c'
  | rule_halt_cpu_3 {c c' : Sm83CoroutineCfg} {ev : Option Unit} (skip0 : Sm83Coroutine_rule_req_joypad_0 hooks c = .propNone) (skip1 : Sm83Coroutine_rule_inc_a_2 hooks c = .propNone) (hit : Sm83Coroutine_rule_halt_cpu_3 hooks c = .ok (c', ev)) : Sm83CoroutineStep hooks c ev c'

def Sm83Coroutine_step_fn (hooks : __KayoHooks) (c : Sm83CoroutineCfg) : KayoRule (Sm83CoroutineCfg × Option Unit) :=
  (kayoDispatch (Sm83Coroutine_rule_req_joypad_0 hooks c) (fun _ => (kayoDispatch (Sm83Coroutine_rule_inc_a_2 hooks c) (fun _ => (kayoDispatch (Sm83Coroutine_rule_halt_cpu_3 hooks c) (fun _ => KayoRule.propNone))))))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : Sm83CoroutineCfg} {ev ev₁ ev₂ : Option Unit}

theorem Sm83Coroutine_step_sound (h : Sm83Coroutine_step_fn hooks c = .ok (c', ev)) : Sm83CoroutineStep hooks c ev c' := by
  unfold Sm83Coroutine_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_req_joypad_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_inc_a_2 skip0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip2, h⟩
  · exact .rule_halt_cpu_3 skip0 skip1 hit
  cases h

theorem Sm83Coroutine_step_complete (h : Sm83CoroutineStep hooks c ev c') : Sm83Coroutine_step_fn hooks c = .ok (c', ev) := by
  unfold Sm83Coroutine_step_fn
  cases h with
  | rule_req_joypad_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_inc_a_2 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))
  | rule_halt_cpu_3 skip0 skip1 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inr ⟨skip1, (kayoDispatch_ok.mpr (.inl hit))⟩))⟩))

theorem Sm83Coroutine_step_deterministic (a : Sm83CoroutineStep hooks c ev₁ c₁) (b : Sm83CoroutineStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((Sm83Coroutine_step_complete a).symm.trans (Sm83Coroutine_step_complete b)))

def Sm83CoroutineStepRel (hooks : __KayoHooks) (c c' : Sm83CoroutineCfg) : Prop := ∃ ev, Sm83CoroutineStep hooks c ev c'

theorem Sm83Coroutine_deterministic (hooks : __KayoHooks) : Deterministic (Sm83CoroutineStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (Sm83Coroutine_step_deterministic h k).1

abbrev Sm83CoroutineStar (hooks : __KayoHooks) := Star (Sm83CoroutineStepRel hooks)
abbrev Sm83CoroutinePreserved (hooks : __KayoHooks) := Preserved (Sm83CoroutineStepRel hooks)
abbrev Sm83CoroutineProgress (hooks : __KayoHooks) := Progress (Sm83CoroutineStepRel hooks)
end


instance : ToKore Reg where
  toKore
    | .A => valCtor "Reg" "A" listNil
    | .B => valCtor "Reg" "B" listNil

instance : ToKore Op where
  toKore
    | .ReadJoy a0 => valCtor "Op" "ReadJoy" (listCons (toKore a0) listNil)
    | .IncA => valCtor "Op" "IncA" listNil
    | .Halt => valCtor "Op" "Halt" listNil

instance : ToKore Sm83CoroutineState where
  toKore
    | .Running => valCtor "Sm83Coroutine" "Running" listNil
    | .WaitingJoypad a0 => valCtorS "Sm83Coroutine" "WaitingJoypad" (fieldCons "dst_reg" (toKore a0) fieldNil)
    | .Halted => valCtor "Sm83Coroutine" "Halted" listNil

instance : ToKore Sm83CoroutineTapes where
  toKore x := (fieldCons "a" (toKore x.a) (fieldCons "b" (toKore x.b) (fieldCons "ops" ((valList ∘ encodeList toKore) x.ops) fieldNil)))

instance : ToKore Sm83CoroutineCfg where
  toKore c := cfg "Sm83Coroutine" (toKore c.tapes) (toKore c.state) hooksNil


structure TokenBankTapes where
  alice : UInt64
  bob : UInt64
  gas : UInt64
  deriving Repr, BEq

instance : KayoCanon TokenBankTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"alice: {KayoCanon.kCanon x.alice}", s!"bob: {KayoCanon.kCanon x.bob}", s!"gas: {KayoCanon.kCanon x.gas}"]}})"

abbrev TokenBankState := Unit

structure TokenBankCfg where
  tapes : TokenBankTapes
  state : TokenBankState
  deriving Repr, BEq

def TokenBank_rule_transfer_one_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : TokenBankCfg) : KayoRule (TokenBankCfg × Option Unit) :=
  (let alice := __kayo_cfg.tapes.alice; let bob := __kayo_cfg.tapes.bob; let gas := __kayo_cfg.tapes.gas; (let a := __kayo_cfg.tapes.alice; (let b := __kayo_cfg.tapes.bob; (let g := __kayo_cfg.tapes.gas; (do let __k_wr_0 ← (do let __k_l_1 ← (pure a); let __k_r_2 ← (pure (0 : UInt64)); pure (decide (__k_l_1 > __k_r_2))); if __k_wr_0 then (do let __k_wr_3 ← (do let __k_l_4 ← (pure g); let __k_r_5 ← (pure (2 : UInt64)); pure (decide (__k_l_4 >= __k_r_5))); if __k_wr_3 then (do let __k_nt_6 ← (do let __k_a_7 ← (pure a); let __k_b_8 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_7 __k_b_8)); let __k_nt_9 ← (do let __k_a_10 ← (pure b); let __k_b_11 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_10 __k_b_11)); let __k_nt_12 ← (do let __k_a_13 ← (pure g); let __k_b_14 ← (pure (2 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_13 __k_b_14)); pure ({ tapes := { __kayo_cfg.tapes with alice := __k_nt_6, bob := __k_nt_9, gas := __k_nt_12 }, state := __kayo_cfg.state }, Option.none)) else KayoRule.propNone) else KayoRule.propNone)))))

inductive TokenBankStep (hooks : __KayoHooks) : TokenBankCfg → Option Unit → TokenBankCfg → Prop where
  | rule_transfer_one_0 {c c' : TokenBankCfg} {ev : Option Unit} (hit : TokenBank_rule_transfer_one_0 hooks c = .ok (c', ev)) : TokenBankStep hooks c ev c'

def TokenBank_step_fn (hooks : __KayoHooks) (c : TokenBankCfg) : KayoRule (TokenBankCfg × Option Unit) :=
  (kayoDispatch (TokenBank_rule_transfer_one_0 hooks c) (fun _ => KayoRule.propNone))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : TokenBankCfg} {ev ev₁ ev₂ : Option Unit}

theorem TokenBank_step_sound (h : TokenBank_step_fn hooks c = .ok (c', ev)) : TokenBankStep hooks c ev c' := by
  unfold TokenBank_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_transfer_one_0 hit
  cases h

theorem TokenBank_step_complete (h : TokenBankStep hooks c ev c') : TokenBank_step_fn hooks c = .ok (c', ev) := by
  unfold TokenBank_step_fn
  cases h with
  | rule_transfer_one_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem TokenBank_step_deterministic (a : TokenBankStep hooks c ev₁ c₁) (b : TokenBankStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((TokenBank_step_complete a).symm.trans (TokenBank_step_complete b)))

def TokenBankStepRel (hooks : __KayoHooks) (c c' : TokenBankCfg) : Prop := ∃ ev, TokenBankStep hooks c ev c'

theorem TokenBank_deterministic (hooks : __KayoHooks) : Deterministic (TokenBankStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (TokenBank_step_deterministic h k).1

abbrev TokenBankStar (hooks : __KayoHooks) := Star (TokenBankStepRel hooks)
abbrev TokenBankPreserved (hooks : __KayoHooks) := Preserved (TokenBankStepRel hooks)
abbrev TokenBankProgress (hooks : __KayoHooks) := Progress (TokenBankStepRel hooks)
end


instance : ToKore TokenBankTapes where
  toKore x := (fieldCons "alice" (toKore x.alice) (fieldCons "bob" (toKore x.bob) (fieldCons "gas" (toKore x.gas) fieldNil)))

instance : ToKore TokenBankCfg where
  toKore c := cfg "TokenBank" (toKore c.tapes) (toKore c.state) hooksNil


structure DisjointStepperTapes where
  x : UInt64
  y : UInt64
  fuel : UInt64
  deriving Repr, BEq

instance : KayoCanon DisjointStepperTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"fuel: {KayoCanon.kCanon x.fuel}", s!"x: {KayoCanon.kCanon x.x}", s!"y: {KayoCanon.kCanon x.y}"]}})"

abbrev DisjointStepperState := Unit

structure DisjointStepperCfg where
  tapes : DisjointStepperTapes
  state : DisjointStepperState
  deriving Repr, BEq

def DisjointStepper_rule_transfer_left_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : DisjointStepperCfg) : KayoRule (DisjointStepperCfg × Option Unit) :=
  (let x := __kayo_cfg.tapes.x; let y := __kayo_cfg.tapes.y; let fuel := __kayo_cfg.tapes.fuel; (let a := __kayo_cfg.tapes.x; (let b := __kayo_cfg.tapes.y; (let f := __kayo_cfg.tapes.fuel; (do let __k_wr_0 ← (do let __k_l_1 ← (pure f); let __k_r_2 ← (pure (0 : UInt64)); pure (decide (__k_l_1 > __k_r_2))); if __k_wr_0 then (do let __k_wr_3 ← (do let __k_l_4 ← (pure a); let __k_r_5 ← (pure b); pure (decide (__k_l_4 > __k_r_5))); if __k_wr_3 then (do let __k_nt_6 ← (do let __k_a_7 ← (pure a); let __k_b_8 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_7 __k_b_8)); let __k_nt_9 ← (do let __k_a_10 ← (pure b); let __k_b_11 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_10 __k_b_11)); let __k_nt_12 ← (do let __k_a_13 ← (pure f); let __k_b_14 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_13 __k_b_14)); pure ({ tapes := { __kayo_cfg.tapes with x := __k_nt_6, y := __k_nt_9, fuel := __k_nt_12 }, state := __kayo_cfg.state }, Option.none)) else KayoRule.propNone) else KayoRule.propNone)))))

def DisjointStepper_rule_transfer_right_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : DisjointStepperCfg) : KayoRule (DisjointStepperCfg × Option Unit) :=
  (let x := __kayo_cfg.tapes.x; let y := __kayo_cfg.tapes.y; let fuel := __kayo_cfg.tapes.fuel; (let a := __kayo_cfg.tapes.x; (let b := __kayo_cfg.tapes.y; (let f := __kayo_cfg.tapes.fuel; (do let __k_wr_0 ← (do let __k_l_1 ← (pure f); let __k_r_2 ← (pure (0 : UInt64)); pure (decide (__k_l_1 > __k_r_2))); if __k_wr_0 then (do let __k_wr_3 ← (do let __k_l_4 ← (pure a); let __k_r_5 ← (pure b); pure (decide (__k_l_4 < __k_r_5))); if __k_wr_3 then (do let __k_nt_6 ← (do let __k_a_7 ← (pure a); let __k_b_8 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_7 __k_b_8)); let __k_nt_9 ← (do let __k_a_10 ← (pure b); let __k_b_11 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_10 __k_b_11)); let __k_nt_12 ← (do let __k_a_13 ← (pure f); let __k_b_14 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kSub __k_a_13 __k_b_14)); pure ({ tapes := { __kayo_cfg.tapes with x := __k_nt_6, y := __k_nt_9, fuel := __k_nt_12 }, state := __kayo_cfg.state }, Option.none)) else KayoRule.propNone) else KayoRule.propNone)))))

inductive DisjointStepperStep (hooks : __KayoHooks) : DisjointStepperCfg → Option Unit → DisjointStepperCfg → Prop where
  | rule_transfer_left_0 {c c' : DisjointStepperCfg} {ev : Option Unit} (hit : DisjointStepper_rule_transfer_left_0 hooks c = .ok (c', ev)) : DisjointStepperStep hooks c ev c'
  | rule_transfer_right_1 {c c' : DisjointStepperCfg} {ev : Option Unit} (skip0 : DisjointStepper_rule_transfer_left_0 hooks c = .propNone) (hit : DisjointStepper_rule_transfer_right_1 hooks c = .ok (c', ev)) : DisjointStepperStep hooks c ev c'

def DisjointStepper_step_fn (hooks : __KayoHooks) (c : DisjointStepperCfg) : KayoRule (DisjointStepperCfg × Option Unit) :=
  (kayoDispatch (DisjointStepper_rule_transfer_left_0 hooks c) (fun _ => (kayoDispatch (DisjointStepper_rule_transfer_right_1 hooks c) (fun _ => KayoRule.propNone))))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : DisjointStepperCfg} {ev ev₁ ev₂ : Option Unit}

theorem DisjointStepper_step_sound (h : DisjointStepper_step_fn hooks c = .ok (c', ev)) : DisjointStepperStep hooks c ev c' := by
  unfold DisjointStepper_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_transfer_left_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_transfer_right_1 skip0 hit
  cases h

theorem DisjointStepper_step_complete (h : DisjointStepperStep hooks c ev c') : DisjointStepper_step_fn hooks c = .ok (c', ev) := by
  unfold DisjointStepper_step_fn
  cases h with
  | rule_transfer_left_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_transfer_right_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))

theorem DisjointStepper_step_deterministic (a : DisjointStepperStep hooks c ev₁ c₁) (b : DisjointStepperStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((DisjointStepper_step_complete a).symm.trans (DisjointStepper_step_complete b)))

def DisjointStepperStepRel (hooks : __KayoHooks) (c c' : DisjointStepperCfg) : Prop := ∃ ev, DisjointStepperStep hooks c ev c'

theorem DisjointStepper_deterministic (hooks : __KayoHooks) : Deterministic (DisjointStepperStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (DisjointStepper_step_deterministic h k).1

abbrev DisjointStepperStar (hooks : __KayoHooks) := Star (DisjointStepperStepRel hooks)
abbrev DisjointStepperPreserved (hooks : __KayoHooks) := Preserved (DisjointStepperStepRel hooks)
abbrev DisjointStepperProgress (hooks : __KayoHooks) := Progress (DisjointStepperStepRel hooks)
end


instance : ToKore DisjointStepperTapes where
  toKore x := (fieldCons "fuel" (toKore x.fuel) (fieldCons "x" (toKore x.x) (fieldCons "y" (toKore x.y) fieldNil)))

instance : ToKore DisjointStepperCfg where
  toKore c := cfg "DisjointStepper" (toKore c.tapes) (toKore c.state) hooksNil


inductive Ev where
  | Leaked : Ev
  | Committed : Ev
def __kayo_canon_Ev (x : Ev) : String :=
  match x with
  | .Leaked => "ctor(Ev::Leaked" ++ String.intercalate ", " [] ++ ")"
  | .Committed => "ctor(Ev::Committed" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon Ev := ⟨__kayo_canon_Ev⟩
instance : Repr Ev where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_Ev (x y : Ev) : Bool :=
  match x, y with
  | .Leaked, .Leaked => true
  | .Committed, .Committed => true
  | _, _ => false
instance : BEq Ev := ⟨__kayo_eq_Ev⟩
structure GuardedTapes where
  x : UInt64
  done : Bool
  deriving Repr, BEq

instance : KayoCanon GuardedTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"done: {KayoCanon.kCanon x.done}", s!"x: {KayoCanon.kCanon x.x}"]}})"

abbrev GuardedState := Unit

structure GuardedCfg where
  tapes : GuardedTapes
  state : GuardedState
  deriving Repr, BEq

def Guarded_rule_bad_branch_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : GuardedCfg) : KayoRule (GuardedCfg × Option Ev) :=
  (let x := __kayo_cfg.tapes.x; let done := __kayo_cfg.tapes.done; (let v := __kayo_cfg.tapes.x; (if __kayo_cfg.tapes.done == false then (do let __k_wev_0 ← (pure Ev.Leaked); (do let __k_wr_1 ← (do let __k_l_2 ← (pure v); let __k_r_3 ← (pure (50 : UInt64)); pure (decide (__k_l_2 > __k_r_3))); if __k_wr_1 then (do let __k_nt_4 ← (do let __k_a_5 ← (pure v); let __k_b_6 ← (pure (100 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); let __k_nt_7 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with x := __k_nt_4, done := __k_nt_7 }, state := __kayo_cfg.state }, (Option.some __k_wev_0))) else KayoRule.propNone)) else KayoRule.propNone)))

def Guarded_rule_good_branch_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : GuardedCfg) : KayoRule (GuardedCfg × Option Ev) :=
  (let x := __kayo_cfg.tapes.x; let done := __kayo_cfg.tapes.done; (let v := __kayo_cfg.tapes.x; (if __kayo_cfg.tapes.done == false then (do let __k_wr_0 ← (do let __k_l_1 ← (pure v); let __k_r_2 ← (pure (50 : UInt64)); pure (decide (__k_l_1 <= __k_r_2))); if __k_wr_0 then (do let __k_wev_3 ← (pure Ev.Committed); (do let __k_nt_4 ← (do let __k_a_5 ← (pure v); let __k_b_6 ← (pure (1 : UInt64)); KayoLift.kLift (KayoInt.kAdd __k_a_5 __k_b_6)); let __k_nt_7 ← (pure true); pure ({ tapes := { __kayo_cfg.tapes with x := __k_nt_4, done := __k_nt_7 }, state := __kayo_cfg.state }, (Option.some __k_wev_3)))) else KayoRule.propNone) else KayoRule.propNone)))

inductive GuardedStep (hooks : __KayoHooks) : GuardedCfg → Option Ev → GuardedCfg → Prop where
  | rule_bad_branch_0 {c c' : GuardedCfg} {ev : Option Ev} (hit : Guarded_rule_bad_branch_0 hooks c = .ok (c', ev)) : GuardedStep hooks c ev c'
  | rule_good_branch_1 {c c' : GuardedCfg} {ev : Option Ev} (skip0 : Guarded_rule_bad_branch_0 hooks c = .propNone) (hit : Guarded_rule_good_branch_1 hooks c = .ok (c', ev)) : GuardedStep hooks c ev c'

def Guarded_step_fn (hooks : __KayoHooks) (c : GuardedCfg) : KayoRule (GuardedCfg × Option Ev) :=
  (kayoDispatch (Guarded_rule_bad_branch_0 hooks c) (fun _ => (kayoDispatch (Guarded_rule_good_branch_1 hooks c) (fun _ => KayoRule.propNone))))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : GuardedCfg} {ev ev₁ ev₂ : Option Ev}

theorem Guarded_step_sound (h : Guarded_step_fn hooks c = .ok (c', ev)) : GuardedStep hooks c ev c' := by
  unfold Guarded_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_bad_branch_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_good_branch_1 skip0 hit
  cases h

theorem Guarded_step_complete (h : GuardedStep hooks c ev c') : Guarded_step_fn hooks c = .ok (c', ev) := by
  unfold Guarded_step_fn
  cases h with
  | rule_bad_branch_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_good_branch_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))

theorem Guarded_step_deterministic (a : GuardedStep hooks c ev₁ c₁) (b : GuardedStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((Guarded_step_complete a).symm.trans (Guarded_step_complete b)))

def GuardedStepRel (hooks : __KayoHooks) (c c' : GuardedCfg) : Prop := ∃ ev, GuardedStep hooks c ev c'

theorem Guarded_deterministic (hooks : __KayoHooks) : Deterministic (GuardedStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (Guarded_step_deterministic h k).1

abbrev GuardedStar (hooks : __KayoHooks) := Star (GuardedStepRel hooks)
abbrev GuardedPreserved (hooks : __KayoHooks) := Preserved (GuardedStepRel hooks)
abbrev GuardedProgress (hooks : __KayoHooks) := Progress (GuardedStepRel hooks)
end


instance : ToKore Ev where
  toKore
    | .Leaked => valCtor "Ev" "Leaked" listNil
    | .Committed => valCtor "Ev" "Committed" listNil

instance : ToKore GuardedTapes where
  toKore x := (fieldCons "done" (toKore x.done) (fieldCons "x" (toKore x.x) fieldNil))

instance : ToKore GuardedCfg where
  toKore c := cfg "Guarded" (toKore c.tapes) (toKore c.state) hooksNil


structure UtxoTapes where
  unspent : UInt64
  paid : UInt64
  deriving Repr, BEq

instance : KayoCanon UtxoTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"paid: {KayoCanon.kCanon x.paid}", s!"unspent: {KayoCanon.kCanon x.unspent}"]}})"

inductive UtxoState where
  | Available : UtxoState
  | Spent : UtxoState
  deriving Repr, BEq

instance : KayoCanon UtxoState where
  kCanon
    | .Available => "ctor(Utxo::Available)"
    | .Spent => "ctor(Utxo::Spent)"

structure UtxoCfg where
  tapes : UtxoTapes
  state : UtxoState
  deriving Repr, BEq

def Utxo_rule_redeem_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : UtxoCfg) : KayoRule (UtxoCfg × Option Unit) :=
  (let unspent := __kayo_cfg.tapes.unspent; let paid := __kayo_cfg.tapes.paid; (let a := __kayo_cfg.tapes.unspent; (let b := __kayo_cfg.tapes.paid; (match __kayo_cfg.state with | UtxoState.Available => (do let __k_wr_0 ← (do let __k_l_1 ← (pure a); let __k_r_2 ← (pure (0 : UInt64)); pure (decide (__k_l_1 > __k_r_2))); if __k_wr_0 then (do let __k_wr_3 ← (do let __k_l_4 ← (pure b); let __k_r_5 ← (pure (0 : UInt64)); pure (__k_l_4 == __k_r_5)); if __k_wr_3 then (do let __k_nst_6 ← (pure UtxoState.Spent); let __k_nt_7 ← (pure (0 : UInt64)); let __k_nt_8 ← (do let __k_a_9 ← (pure b); let __k_b_10 ← (pure a); KayoLift.kLift (KayoInt.kAdd __k_a_9 __k_b_10)); pure ({ tapes := { __kayo_cfg.tapes with unspent := __k_nt_7, paid := __k_nt_8 }, state := __k_nst_6 }, Option.none)) else KayoRule.propNone) else KayoRule.propNone) | _ => KayoRule.propNone))))

inductive UtxoStep (hooks : __KayoHooks) : UtxoCfg → Option Unit → UtxoCfg → Prop where
  | rule_redeem_0 {c c' : UtxoCfg} {ev : Option Unit} (hit : Utxo_rule_redeem_0 hooks c = .ok (c', ev)) : UtxoStep hooks c ev c'

def Utxo_step_fn (hooks : __KayoHooks) (c : UtxoCfg) : KayoRule (UtxoCfg × Option Unit) :=
  (kayoDispatch (Utxo_rule_redeem_0 hooks c) (fun _ => KayoRule.propNone))

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : UtxoCfg} {ev ev₁ ev₂ : Option Unit}

theorem Utxo_step_sound (h : Utxo_step_fn hooks c = .ok (c', ev)) : UtxoStep hooks c ev c' := by
  unfold Utxo_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_redeem_0 hit
  cases h

theorem Utxo_step_complete (h : UtxoStep hooks c ev c') : Utxo_step_fn hooks c = .ok (c', ev) := by
  unfold Utxo_step_fn
  cases h with
  | rule_redeem_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))

theorem Utxo_step_deterministic (a : UtxoStep hooks c ev₁ c₁) (b : UtxoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((Utxo_step_complete a).symm.trans (Utxo_step_complete b)))

def UtxoStepRel (hooks : __KayoHooks) (c c' : UtxoCfg) : Prop := ∃ ev, UtxoStep hooks c ev c'

theorem Utxo_deterministic (hooks : __KayoHooks) : Deterministic (UtxoStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (Utxo_step_deterministic h k).1

abbrev UtxoStar (hooks : __KayoHooks) := Star (UtxoStepRel hooks)
abbrev UtxoPreserved (hooks : __KayoHooks) := Preserved (UtxoStepRel hooks)
abbrev UtxoProgress (hooks : __KayoHooks) := Progress (UtxoStepRel hooks)
end


instance : ToKore UtxoState where
  toKore
    | .Available => valCtor "Utxo" "Available" listNil
    | .Spent => valCtor "Utxo" "Spent" listNil

instance : ToKore UtxoTapes where
  toKore x := (fieldCons "paid" (toKore x.paid) (fieldCons "unspent" (toKore x.unspent) fieldNil))

instance : ToKore UtxoCfg where
  toKore c := cfg "Utxo" (toKore c.tapes) (toKore c.state) hooksNil

end KayoBridge.Reference
