module
public import EvmSpec.Types

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace KayoSpec.EvmSpec
inductive EvmEvent where
  | Op : (cost : UInt64) → EvmEvent
def __kayo_canon_EvmEvent (x : EvmEvent) : String :=
  match x with
  | .Op a0 => "ctor_struct(EvmEvent::Op{" ++ String.intercalate ", " [("cost: " ++ (KayoCanon.kCanon a0))] ++ "})"
instance : KayoCanon EvmEvent := ⟨__kayo_canon_EvmEvent⟩
instance : Repr EvmEvent where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvmEvent (x y : EvmEvent) : Bool :=
  match x, y with
  | .Op a0, .Op b0 => (a0 == b0)
instance : BEq EvmEvent := ⟨__kayo_eq_EvmEvent⟩
def __kayo_lt_EvmEvent (x y : EvmEvent) : Bool :=
  match x, y with
  | .Op a0, .Op b0 => (KayoKeyOrd.kLt a0 b0)
instance : KayoKeyOrd EvmEvent := ⟨__kayo_lt_EvmEvent⟩
inductive EvmOp where
  | Push : UInt64 → EvmOp
  | Add : EvmOp
  | Hash : EvmOp
def __kayo_canon_EvmOp (x : EvmOp) : String :=
  match x with
  | .Push a0 => "ctor(EvmOp::Push(" ++ String.intercalate ", " [(KayoCanon.kCanon a0)] ++ "))"
  | .Add => "ctor(EvmOp::Add" ++ String.intercalate ", " [] ++ ")"
  | .Hash => "ctor(EvmOp::Hash" ++ String.intercalate ", " [] ++ ")"
instance : KayoCanon EvmOp := ⟨__kayo_canon_EvmOp⟩
instance : Repr EvmOp where reprPrec v _ := Std.Format.text (KayoCanon.kCanon v)
def __kayo_eq_EvmOp (x y : EvmOp) : Bool :=
  match x, y with
  | .Push a0, .Push b0 => (a0 == b0)
  | .Add, .Add => true
  | .Hash, .Hash => true
  | _, _ => false
instance : BEq EvmOp := ⟨__kayo_eq_EvmOp⟩
def __kayo_tag_EvmOp : EvmOp → Nat
  | .Push _ => 0
  | .Add => 1
  | .Hash => 2
def __kayo_lt_EvmOp (x y : EvmOp) : Bool :=
  match x, y with
  | .Push a0, .Push b0 => (KayoKeyOrd.kLt a0 b0)
  | .Add, .Add => false
  | .Hash, .Hash => false
  | x', y' => __kayo_tag_EvmOp x' < __kayo_tag_EvmOp y'
instance : KayoKeyOrd EvmOp := ⟨__kayo_lt_EvmOp⟩
structure MiniEvmTapes where
  stack : (List UInt64)
  gas : UInt64
  g_base : UInt64 -- readonly
  g_hash : UInt64 -- readonly
  code : (List EvmOp)
  deriving Repr, BEq

instance : KayoCanon MiniEvmTapes where
  kCanon x := s!"struct(Tapes\{{String.intercalate ", " [s!"code: {KayoCanon.kCanon x.code}", s!"g_base: {KayoCanon.kCanon x.g_base}", s!"g_hash: {KayoCanon.kCanon x.g_hash}", s!"gas: {KayoCanon.kCanon x.gas}", s!"stack: {KayoCanon.kCanon x.stack}"]}})"

instance : KayoKeyOrd MiniEvmTapes where
  kLt a b := (if a.stack == b.stack then (if a.gas == b.gas then (if a.g_base == b.g_base then (if a.g_hash == b.g_hash then (KayoKeyOrd.kLt a.code b.code) else (KayoKeyOrd.kLt a.g_hash b.g_hash)) else (KayoKeyOrd.kLt a.g_base b.g_base)) else (KayoKeyOrd.kLt a.gas b.gas)) else (KayoKeyOrd.kLt a.stack b.stack))

instance : HasEvmGas MiniEvmTapes where
  get s := { gas := s.gas }
  set s g := { s with gas := g.gas }

instance : HasEvmStack MiniEvmTapes where
  get s := { stack := s.stack }
  set s g := { s with stack := g.stack }

abbrev MiniEvmState := Unit

structure MiniEvmCfg where
  tapes : MiniEvmTapes
  state : MiniEvmState
  deriving Repr, BEq

instance : KayoKeyOrd MiniEvmCfg where
  kLt a b := if a.tapes == b.tapes then KayoKeyOrd.kLt a.state b.state else KayoKeyOrd.kLt a.tapes b.tapes

structure MiniEvmStepRec where
  tapes : MiniEvmTapes
  state : MiniEvmState
  event : Option EvmEvent
  deriving Repr, BEq

instance : KayoCanon MiniEvmStepRec where
  kCanon s := s!"step(MiniEvm, {KayoCanon.kCanon s.tapes}, {KayoCanon.kCanon s.state}, {KayoCanon.kCanon s.event})"

instance : KayoKeyOrd MiniEvmStepRec where
  kLt a b := if a.tapes == b.tapes then (if a.state == b.state then KayoKeyOrd.kLt a.event b.event else KayoKeyOrd.kLt a.state b.state) else KayoKeyOrd.kLt a.tapes b.tapes

def MiniEvm_rule_exec_push_0 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniEvmCfg) : KayoRule (MiniEvmCfg × Option EvmEvent) :=
  (let stack := __kayo_cfg.tapes.stack; let gas := __kayo_cfg.tapes.gas; let g_base := __kayo_cfg.tapes.g_base; let g_hash := __kayo_cfg.tapes.g_hash; let code := __kayo_cfg.tapes.code; (match __kayo_cfg.tapes.code with | __k_lh_5 :: __k_lt_6 => (match __k_lh_5 with | EvmOp.Push __k_cv_7 => (let v := __k_cv_7; (let rest := __k_lt_6; (let st := __kayo_cfg.tapes.stack; (let g := __kayo_cfg.tapes.gas; (do let __k_wr_0 ← (pure (decide (g >= g_base))); if __k_wr_0 then (do let __k_wev_1 ← (pure (EvmEvent.Op g_base)); (do let __k_nt_2 ← (pure (v :: st)); let __k_nt_3 ← (KayoLift.kLift (KayoInt.kSub g g_base)); let __k_nt_4 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with stack := __k_nt_2, gas := __k_nt_3, code := __k_nt_4 }, state := __kayo_cfg.state }, (Option.some __k_wev_1)))) else KayoRule.propNone))))) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

def MiniEvm_rule_exec_add_1 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniEvmCfg) : KayoRule (MiniEvmCfg × Option EvmEvent) :=
  (let stack := __kayo_cfg.tapes.stack; let gas := __kayo_cfg.tapes.gas; let g_base := __kayo_cfg.tapes.g_base; let g_hash := __kayo_cfg.tapes.g_hash; let code := __kayo_cfg.tapes.code; (match __kayo_cfg.tapes.code with | __k_lh_11 :: __k_lt_12 => (match __k_lh_11 with | EvmOp.Add => (let rest := __k_lt_12; (match __kayo_cfg.tapes.stack with | __k_lh_9 :: __k_lt_10 => (let a := __k_lh_9; (let rest1 := __k_lt_10; (let g := __kayo_cfg.tapes.gas; (do let __k_wr_0 ← (pure (decide (g >= g_base))); if __k_wr_0 then (do let __k_wr_1 ← (do let __k_cmp_3 ← (do let __k_l_2 ← (pure rest1); pure (UInt64.ofNat __k_l_2.length)); pure (decide (__k_cmp_3 >= (1 : UInt64)))); if __k_wr_1 then (do let __k_wev_4 ← (pure (EvmEvent.Op g_base)); (do let __k_nt_5 ← (match rest1 with | (b :: tail) => (do let __k_hd_6 ← (KayoLift.kLift (KayoInt.kAdd a b)); pure (__k_hd_6 :: tail)) | _ => (pure rest1)); let __k_nt_7 ← (KayoLift.kLift (KayoInt.kSub g g_base)); let __k_nt_8 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with stack := __k_nt_5, gas := __k_nt_7, code := __k_nt_8 }, state := __kayo_cfg.state }, (Option.some __k_wev_4)))) else KayoRule.propNone) else KayoRule.propNone)))) | [] => KayoRule.propNone)) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

def MiniEvm_rule_exec_hash_2 (__kayo_hooks : __KayoHooks) (__kayo_cfg : MiniEvmCfg) : KayoRule (MiniEvmCfg × Option EvmEvent) :=
  (let stack := __kayo_cfg.tapes.stack; let gas := __kayo_cfg.tapes.gas; let g_base := __kayo_cfg.tapes.g_base; let g_hash := __kayo_cfg.tapes.g_hash; let code := __kayo_cfg.tapes.code; (match __kayo_cfg.tapes.code with | __k_lh_8 :: __k_lt_9 => (match __k_lh_8 with | EvmOp.Hash => (let rest := __k_lt_9; (match __kayo_cfg.tapes.stack with | __k_lh_6 :: __k_lt_7 => (let x := __k_lh_6; (let tail := __k_lt_7; (let g := __kayo_cfg.tapes.gas; (do let __k_wr_0 ← (pure (decide (g >= g_hash))); if __k_wr_0 then (do let __k_wev_1 ← (pure (EvmEvent.Op g_hash)); (do let __k_nt_2 ← (do let __k_hd_3 ← (KayoLift.kLift (__kayo_hook_evmcrypto_keccak __kayo_hooks x)); pure (__k_hd_3 :: tail)); let __k_nt_4 ← (KayoLift.kLift (KayoInt.kSub g g_hash)); let __k_nt_5 ← (pure rest); pure ({ tapes := { __kayo_cfg.tapes with stack := __k_nt_2, gas := __k_nt_4, code := __k_nt_5 }, state := __kayo_cfg.state }, (Option.some __k_wev_1)))) else KayoRule.propNone)))) | [] => KayoRule.propNone)) | _ => KayoRule.propNone) | [] => KayoRule.propNone))

inductive MiniEvmLabel where
  | auto

inductive MiniEvmStep (hooks : __KayoHooks) : MiniEvmCfg → MiniEvmLabel → KayoStepOut MiniEvmCfg EvmEvent → Prop where
  | rule_exec_push_0 {c c' : MiniEvmCfg} {ev : Option EvmEvent} (hit : MiniEvm_rule_exec_push_0 hooks c = .ok (c', ev)) : MiniEvmStep hooks c .auto (.ok c' ev)
  | rule_exec_push_0_refused {c : MiniEvmCfg} {code : String} (hit : MiniEvm_rule_exec_push_0 hooks c = .refused code) : MiniEvmStep hooks c .auto (.refused code)
  | rule_exec_push_0_timeout {c : MiniEvmCfg} (hit : MiniEvm_rule_exec_push_0 hooks c = .timeout) : MiniEvmStep hooks c .auto .timeout
  | rule_exec_add_1 {c c' : MiniEvmCfg} {ev : Option EvmEvent} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (hit : MiniEvm_rule_exec_add_1 hooks c = .ok (c', ev)) : MiniEvmStep hooks c .auto (.ok c' ev)
  | rule_exec_add_1_refused {c : MiniEvmCfg} {code : String} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (hit : MiniEvm_rule_exec_add_1 hooks c = .refused code) : MiniEvmStep hooks c .auto (.refused code)
  | rule_exec_add_1_timeout {c : MiniEvmCfg} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (hit : MiniEvm_rule_exec_add_1 hooks c = .timeout) : MiniEvmStep hooks c .auto .timeout
  | rule_exec_hash_2 {c c' : MiniEvmCfg} {ev : Option EvmEvent} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (skip1 : MiniEvm_rule_exec_add_1 hooks c = .propNone) (hit : MiniEvm_rule_exec_hash_2 hooks c = .ok (c', ev)) : MiniEvmStep hooks c .auto (.ok c' ev)
  | rule_exec_hash_2_refused {c : MiniEvmCfg} {code : String} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (skip1 : MiniEvm_rule_exec_add_1 hooks c = .propNone) (hit : MiniEvm_rule_exec_hash_2 hooks c = .refused code) : MiniEvmStep hooks c .auto (.refused code)
  | rule_exec_hash_2_timeout {c : MiniEvmCfg} (skip0 : MiniEvm_rule_exec_push_0 hooks c = .propNone) (skip1 : MiniEvm_rule_exec_add_1 hooks c = .propNone) (hit : MiniEvm_rule_exec_hash_2 hooks c = .timeout) : MiniEvmStep hooks c .auto .timeout

def MiniEvm_step_fn (hooks : __KayoHooks) (c : MiniEvmCfg) : KayoRule (MiniEvmCfg × Option EvmEvent) :=
  (kayoDispatch (MiniEvm_rule_exec_push_0 hooks c) (fun _ => (kayoDispatch (MiniEvm_rule_exec_add_1 hooks c) (fun _ => (kayoDispatch (MiniEvm_rule_exec_hash_2 hooks c) (fun _ => KayoRule.propNone))))))

def MiniEvm_eval_label (hooks : __KayoHooks) (c : MiniEvmCfg) : MiniEvmLabel → KayoRule (MiniEvmCfg × Option EvmEvent)
  | .auto => MiniEvm_step_fn hooks c

def MiniEvmAutoStep (hooks : __KayoHooks) (c : MiniEvmCfg) (ev : Option EvmEvent) (c' : MiniEvmCfg) : Prop :=
  MiniEvmStep hooks c .auto (.ok c' ev)

def MiniEvmHandledStep (hooks : __KayoHooks) (c : MiniEvmCfg) (ev : Option EvmEvent) (c' : MiniEvmCfg) : Prop :=
  ∃ lbl, MiniEvmStep hooks c lbl (.ok c' ev)

section
variable {hooks : __KayoHooks} {c c' c₁ c₂ : MiniEvmCfg} {ev ev₁ ev₂ : Option EvmEvent} {code : String}

theorem MiniEvm_step_sound (h : MiniEvm_step_fn hooks c = .ok (c', ev)) : MiniEvmAutoStep hooks c ev c' := by
  unfold MiniEvm_step_fn at h
  rcases kayoDispatch_ok.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_push_0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip1, h⟩
  · exact .rule_exec_add_1 skip0 hit
  rcases kayoDispatch_ok.mp h with hit | ⟨skip2, h⟩
  · exact .rule_exec_hash_2 skip0 skip1 hit
  cases h

theorem MiniEvm_step_complete (h : MiniEvmAutoStep hooks c ev c') : MiniEvm_step_fn hooks c = .ok (c', ev) := by
  unfold MiniEvm_step_fn
  cases h with
  | rule_exec_push_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_exec_add_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))
  | rule_exec_hash_2 skip0 skip1 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inr ⟨skip1, (kayoDispatch_ok.mpr (.inl hit))⟩))⟩))

theorem MiniEvm_step_refused_sound (h : MiniEvm_step_fn hooks c = .refused code) : MiniEvmStep hooks c .auto (.refused code) := by
  unfold MiniEvm_step_fn at h
  rcases kayoDispatch_refused.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_push_0_refused hit
  rcases kayoDispatch_refused.mp h with hit | ⟨skip1, h⟩
  · exact .rule_exec_add_1_refused skip0 hit
  rcases kayoDispatch_refused.mp h with hit | ⟨skip2, h⟩
  · exact .rule_exec_hash_2_refused skip0 skip1 hit
  cases h

theorem MiniEvm_step_refused_complete (h : MiniEvmStep hooks c .auto (.refused code)) : MiniEvm_step_fn hooks c = .refused code := by
  unfold MiniEvm_step_fn
  cases h with
  | rule_exec_push_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_exec_add_1_refused skip0 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inl hit))⟩))
  | rule_exec_hash_2_refused skip0 skip1 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inr ⟨skip1, (kayoDispatch_refused.mpr (.inl hit))⟩))⟩))

theorem MiniEvm_step_timeout_sound (h : MiniEvm_step_fn hooks c = .timeout) : MiniEvmStep hooks c .auto .timeout := by
  unfold MiniEvm_step_fn at h
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip0, h⟩
  · exact .rule_exec_push_0_timeout hit
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip1, h⟩
  · exact .rule_exec_add_1_timeout skip0 hit
  rcases kayoDispatch_timeout.mp h with hit | ⟨skip2, h⟩
  · exact .rule_exec_hash_2_timeout skip0 skip1 hit
  cases h

theorem MiniEvm_step_timeout_complete (h : MiniEvmStep hooks c .auto .timeout) : MiniEvm_step_fn hooks c = .timeout := by
  unfold MiniEvm_step_fn
  cases h with
  | rule_exec_push_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))
  | rule_exec_add_1_timeout skip0 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inl hit))⟩))
  | rule_exec_hash_2_timeout skip0 skip1 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inr ⟨skip1, (kayoDispatch_timeout.mpr (.inl hit))⟩))⟩))

theorem MiniEvm_labeled_step_sound {lbl : MiniEvmLabel} {out : KayoStepOut MiniEvmCfg EvmEvent}
    (h : MiniEvm_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout) : MiniEvmStep hooks c lbl out := by
  cases lbl with
  | auto =>
    cases out with
    | ok c' ev => exact MiniEvm_step_sound h
    | refused code => exact MiniEvm_step_refused_sound h
    | timeout => exact MiniEvm_step_timeout_sound h

theorem MiniEvm_labeled_step_complete {lbl : MiniEvmLabel} {out : KayoStepOut MiniEvmCfg EvmEvent}
    (h : MiniEvmStep hooks c lbl out) :
    MiniEvm_eval_label hooks c lbl = match out with
      | .ok c' ev => .ok (c', ev)
      | .refused code => .refused code
      | .timeout => .timeout := by
  unfold MiniEvm_eval_label
  cases h with
  | rule_exec_push_0 hit => exact (kayoDispatch_ok.mpr (.inl hit))
  | rule_exec_push_0_refused hit => exact (kayoDispatch_refused.mpr (.inl hit))
  | rule_exec_push_0_timeout hit => exact (kayoDispatch_timeout.mpr (.inl hit))
  | rule_exec_add_1 skip0 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inl hit))⟩))
  | rule_exec_add_1_refused skip0 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inl hit))⟩))
  | rule_exec_add_1_timeout skip0 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inl hit))⟩))
  | rule_exec_hash_2 skip0 skip1 hit => exact (kayoDispatch_ok.mpr (.inr ⟨skip0, (kayoDispatch_ok.mpr (.inr ⟨skip1, (kayoDispatch_ok.mpr (.inl hit))⟩))⟩))
  | rule_exec_hash_2_refused skip0 skip1 hit => exact (kayoDispatch_refused.mpr (.inr ⟨skip0, (kayoDispatch_refused.mpr (.inr ⟨skip1, (kayoDispatch_refused.mpr (.inl hit))⟩))⟩))
  | rule_exec_hash_2_timeout skip0 skip1 hit => exact (kayoDispatch_timeout.mpr (.inr ⟨skip0, (kayoDispatch_timeout.mpr (.inr ⟨skip1, (kayoDispatch_timeout.mpr (.inl hit))⟩))⟩))

theorem MiniEvm_step_deterministic (a : MiniEvmAutoStep hooks c ev₁ c₁) (b : MiniEvmAutoStep hooks c ev₂ c₂) :
    c₁ = c₂ ∧ ev₁ = ev₂ :=
  Prod.mk.inj (KayoRule.ok.inj ((MiniEvm_step_complete a).symm.trans (MiniEvm_step_complete b)))

theorem MiniEvm_labeled_deterministic {lbl : MiniEvmLabel} {out₁ out₂ : KayoStepOut MiniEvmCfg EvmEvent}
    (a : MiniEvmStep hooks c lbl out₁) (b : MiniEvmStep hooks c lbl out₂) : out₁ = out₂ := by
  have eq := (MiniEvm_labeled_step_complete a).symm.trans (MiniEvm_labeled_step_complete b)
  cases out₁ <;> cases out₂ <;> simp_all

def MiniEvmStepRel (hooks : __KayoHooks) (c c' : MiniEvmCfg) : Prop := ∃ ev, MiniEvmAutoStep hooks c ev c'

def MiniEvmHandledStepRel (hooks : __KayoHooks) (c c' : MiniEvmCfg) : Prop := ∃ ev, MiniEvmHandledStep hooks c ev c'

theorem MiniEvm_deterministic (hooks : __KayoHooks) : Deterministic (MiniEvmStepRel hooks) := by
  rintro a b d ⟨_, h⟩ ⟨_, k⟩
  exact (MiniEvm_step_deterministic h k).1

abbrev MiniEvmStar (hooks : __KayoHooks) := Star (MiniEvmStepRel hooks)
abbrev MiniEvmPreserved (hooks : __KayoHooks) := Preserved (MiniEvmStepRel hooks)
abbrev MiniEvmProgress (hooks : __KayoHooks) := Progress (MiniEvmStepRel hooks)
abbrev MiniEvmHandledStar (hooks : __KayoHooks) := Star (MiniEvmHandledStepRel hooks)
abbrev MiniEvmHandledPreserved (hooks : __KayoHooks) := Preserved (MiniEvmHandledStepRel hooks)
end


theorem MiniEvm_readonly_step (hooks : __KayoHooks) (a b : MiniEvmCfg) (h : MiniEvmStepRel hooks a b) :
    (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  obtain ⟨_, fired⟩ := h
  cases fired
  case rule_exec_push_0 hit =>
    dsimp only [MiniEvm_rule_exec_push_0, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl
  case rule_exec_add_1 _ hit =>
    dsimp only [MiniEvm_rule_exec_add_1, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl
  case rule_exec_hash_2 _ _ hit =>
    dsimp only [MiniEvm_rule_exec_hash_2, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl

theorem MiniEvm_readonly_labeled_step (hooks : __KayoHooks) (a b : MiniEvmCfg) (lbl : MiniEvmLabel) (ev)
    (fired : MiniEvmStep hooks a lbl (.ok b ev)) : (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  cases fired
  case rule_exec_push_0 hit =>
    dsimp only [MiniEvm_rule_exec_push_0, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl
  case rule_exec_add_1 _ hit =>
    dsimp only [MiniEvm_rule_exec_add_1, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl
  case rule_exec_hash_2 _ _ hit =>
    dsimp only [MiniEvm_rule_exec_hash_2, Bind.bind, pure] at hit
    repeat' split at hit
    all_goals cases hit <;> rfl

theorem MiniEvm_readonly_star (hooks : __KayoHooks) (a b : MiniEvmCfg) (h : MiniEvmStar hooks a b) :
    (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  exact h.preserved (I := fun c => (c.tapes.g_base, c.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash))
    (fun x y step same => (MiniEvm_readonly_step hooks x y step).trans same) rfl

theorem MiniEvm_readonly_handled_star (hooks : __KayoHooks) (a b : MiniEvmCfg) (h : MiniEvmHandledStar hooks a b) :
    (b.tapes.g_base, b.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash) := by
  exact h.preserved (I := fun c => (c.tapes.g_base, c.tapes.g_hash) = (a.tapes.g_base, a.tapes.g_hash))
    (fun x y ⟨ev, lbl, step⟩ same => (MiniEvm_readonly_labeled_step hooks x y lbl ev step).trans same) rfl

def MiniEvm_init_trace (tapes : MiniEvmTapes) : List MiniEvmStepRec :=
  [{ tapes := tapes, state := (), event := Option.none }]

def MiniEvm_step_exec (hooks : __KayoHooks) (c : MiniEvmCfg) : Outcome (Option (MiniEvmCfg × Option EvmEvent)) :=
  match MiniEvm_step_fn hooks c with
  | .ok r => .ok (some r)
  | .timeout => .timeout
  | .refused code => .refused code
  | .propNone => .ok none

def MiniEvm_run_loop (__kayo_hooks : __KayoHooks) (n : Nat) (tr : List MiniEvmStepRec) (handler : MiniEvmCfg → Outcome (Option (MiniEvmCfg × Option EvmEvent))) : Outcome (List MiniEvmStepRec) :=
  kayoRunLoop (fun r => { tapes := r.tapes, state := r.state }) (fun c ev => { tapes := c.tapes, state := c.state, event := ev }) (MiniEvm_step_exec __kayo_hooks) handler n tr

def MiniEvm_run_with (__kayo_hooks : __KayoHooks) (tapes : MiniEvmTapes) (handler : MiniEvmCfg → Outcome (Option (MiniEvmCfg × Option EvmEvent))) : Outcome (List MiniEvmStepRec) :=
  MiniEvm_run_loop __kayo_hooks 200000 (MiniEvm_init_trace tapes) handler

def MiniEvm_resume (__kayo_hooks : __KayoHooks) (tr : List MiniEvmStepRec) : Outcome (List MiniEvmStepRec) :=
  MiniEvm_run_loop __kayo_hooks 200000 tr (fun _ => .ok Option.none)

def MiniEvmTrace (hooks : __KayoHooks) : List MiniEvmStepRec → Prop :=
  KayoTrace (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniEvmStep hooks)

def MiniEvmRun (hooks : __KayoHooks) : List MiniEvmStepRec → Prop :=
  KayoRun (fun r => r.state = () ∧ r.event = Option.none)
    (fun r => { tapes := r.tapes, state := r.state }) (fun r => r.event) (MiniEvmStep hooks)

theorem MiniEvm_step_exec_sound (hooks : __KayoHooks) (c nxt : MiniEvmCfg) (ev : Option EvmEvent)
    (h : MiniEvm_step_exec hooks c = .ok (Option.some (nxt, ev))) :
    ∃ lbl, MiniEvmStep hooks c lbl (.ok nxt ev) := by
  unfold MiniEvm_step_exec at h
  cases h_fn : MiniEvm_step_fn hooks c with
  | ok pair =>
    rw [h_fn] at h
    have eq := Option.some.inj (Outcome.ok.inj h)
    subst eq
    exact ⟨.auto, MiniEvm_step_sound h_fn⟩
  | timeout => rw [h_fn] at h; cases h
  | refused _ => rw [h_fn] at h; cases h
  | propNone => rw [h_fn] at h; cases h

theorem MiniEvm_run_with_sound (hooks : __KayoHooks) (tapes : MiniEvmTapes)
    (handler : MiniEvmCfg → Outcome (Option (MiniEvmCfg × Option EvmEvent)))
    (h_handler : ∀ c nxt ev, handler c = .ok (Option.some (nxt, ev)) → ∃ lbl, MiniEvmStep hooks c lbl (.ok nxt ev))
    {tr : List MiniEvmStepRec}
    (h_run : MiniEvm_run_with hooks tapes handler = .ok tr) :
    MiniEvmRun hooks tr :=
  kayoRunLoop_sound
    (fun _ _ => rfl) (fun _ _ => rfl)
    (MiniEvm_step_exec_sound hooks) h_handler
    200000 (MiniEvm_init_trace tapes) tr (KayoRun.single ⟨rfl, rfl⟩) h_run

def __kayo_query_total_gas (__kayo_hooks : __KayoHooks) (trace : (List MiniEvmStepRec)) : Outcome UInt64 :=
  (do let __k_fl_0 ← (pure trace); let __k_fi_1 ← (pure (0 : UInt64)); __k_fl_0.foldlM (fun acc step => (do let __k_scrut_2 ← (pure (step).event); (match __k_scrut_2 with | (Option.some (EvmEvent.Op (cost := cost) ..)) => (KayoLift.kLift (KayoInt.kAdd acc cost)) | _ => (pure acc)))) __k_fi_1)

def __kayo_law_evm_gas_strictly_decreases (__kayo_hooks : __KayoHooks) (tr : List MiniEvmStepRec) : Outcome Bool :=
  let rec go : List MiniEvmStepRec → Outcome Bool
    | s1 :: s2 :: rest => do
      let ok ← (pure (decide (((s2).tapes).gas < ((s1).tapes).gas)))
      if ok then go (s2 :: rest) else pure false
    | _ => pure true
  go tr

def law_evm_gas_strictly_decreases : Prop :=
  ∀ (hooks : __KayoHooks) (c1 c2 : MiniEvmCfg) (ev0 ev : Option EvmEvent) (lbl : MiniEvmLabel), MiniEvmStep hooks c1 lbl (.ok c2 ev) → __kayo_law_evm_gas_strictly_decreases hooks [{ tapes := c1.tapes, state := c1.state, event := ev0 }, { tapes := c2.tapes, state := c2.state, event := ev }] = Outcome.ok true

def __kayo_test_main : String :=
  let res : Outcome _ := do
    let __kayo_hooks := __KayoHooks.empty
    let __kayo_hooks ← (do let __k_hba_0 ← (pure (42 : UInt64)); let __k_hbr_1 ← (pure (9001 : UInt64)); pure { __kayo_hooks with evmcrypto_keccak := [(__k_hba_0, __k_hbr_1)] ++ __kayo_hooks.evmcrypto_keccak })
    (do let __k_lv_9 ← (do let __k_mt_2 ← (pure ([] : List UInt64)); let __k_mt_3 ← (pure (100 : UInt64)); let __k_mt_4 ← (pure (3 : UInt64)); let __k_mt_5 ← (pure (30 : UInt64)); let __k_mt_6 ← (pure [(EvmOp.Push (10 : UInt64)), (EvmOp.Push (32 : UInt64)), EvmOp.Add, EvmOp.Hash]); let __k_hk_7 ← (pure __kayo_hooks); let __k_tp_8 := ({ stack := __k_mt_2, gas := __k_mt_3, g_base := __k_mt_4, g_hash := __k_mt_5, code := __k_mt_6 } : MiniEvmTapes); (MiniEvm_run_with __k_hk_7 __k_tp_8 (fun _ => pure Option.none))); (let t := __k_lv_9; (do let __k_as_10 ← (__kayo_law_evm_gas_strictly_decreases __kayo_hooks t); if __k_as_10 then (do let __k_t1_11 ← (__kayo_query_total_gas __kayo_hooks t); let __k_t2_14 ← (do let __k_fb_13 ← (do let __k_fb_12 ← (KayoLift.kLift (kayoListLast t)); pure (__k_fb_12).tapes); pure (__k_fb_13).stack); pure (__k_t1_11, __k_t2_14)) else KayoLift.kRefuse "assertion-failed")))
  kayoFormatOutcome res


end KayoSpec.EvmSpec
