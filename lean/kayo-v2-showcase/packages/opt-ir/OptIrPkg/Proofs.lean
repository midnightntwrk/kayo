module

public import CryptoSpec.Ct
public import OptIrPkg.Spec

namespace OptIrPkg

open KayoPrelude CryptoSpec

variable (H : Hash) (code0 : Prog)

abbrev Absorbed : Sem Iface.empty abi Ev := (machine H undefDiv code0).absorbUB allowUndef

def Rel (s1 : Cfg) (s2 : Option Cfg) : Prop :=
  s2 = none ∨ ∃ code, s1.code = opt code ∧ s2 = some ⟨code, s1.stk, s1.env⟩

def Covers (s2 : Option Cfg) : Res → Prop
  | .next s1' es => ∃ s2', (Absorbed H code0).Plus s2 es s2' ∧ Rel s1' s2'
  | .done o => ∀ q, ∃ s2', (Absorbed H code0).EndsWith s2 [] (.ret q o) s2'

variable {H code0}

theorem covers_none (r : Res) : Covers H code0 none r := by
  cases r with
  | next s1' es =>
    exact ⟨none, .single (S := Absorbed H code0) (s1 := none) (s2 := none) True.intro, .inl rfl⟩
  | done o =>
    exact fun q => ⟨none, .ofTerm (.ret (S := Absorbed H code0) (s := none) True.intro)⟩

theorem Covers.step {s2 s2m : Option Cfg} {r : Res} (hs : (Absorbed H code0).step s2 [] s2m)
    (h : Covers H code0 s2m r) : Covers H code0 s2 r := by
  cases r with
  | next s1' es =>
    obtain ⟨s2', hp, hR⟩ := h
    exact ⟨s2', .cons (S := Absorbed H code0) hs hp rfl, hR⟩
  | done o =>
    intro q
    obtain ⟨s2', he⟩ := h q
    exact ⟨s2', .prepend (.single (S := Absorbed H code0) hs) he⟩

theorem step_some {c c' : Cfg} {es : List Ev} (h : exec H undefDiv c = .next c' es) :
    (Absorbed H code0).step (some c) es (some c') := h

theorem step_undef {c : Cfg} (h : exec H undefDiv c = .done (.undef divZeroCode)) :
    (Absorbed H code0).step (some c) [] none := ⟨c.env, divZeroCode, rfl, rfl, h⟩

theorem instr_cases (q : Req) (i : Instr) (stk : List Nat) :
    stepInstr H undefDiv q i stk = .done (.undef divZeroCode) ∨
    stepInstr H zeroDiv q i stk = stepInstr H undefDiv q i stk := by
  unfold stepInstr
  split <;> first
    | exact .inr rfl
    | (split
       · exact .inl rfl
       · exact .inr rfl)

theorem covers_head (i : Instr) (rest : Prog) (stk : List Nat) (q : Req) :
    Covers H code0 (some ⟨i :: rest, stk, q⟩) (exec H zeroDiv ⟨i :: opt rest, stk, q⟩) := by
  rcases instr_cases (H := H) q i stk with h | h
  · exact Covers.step (step_undef (by simp [exec, h])) (covers_none _)
  · simp only [exec, h]
    cases hs : stepInstr H undefDiv q i stk with
    | next stk' es =>
      exact ⟨some ⟨rest, stk', q⟩,
        .single (S := Absorbed H code0) (step_some (by simp [exec, hs])), .inr ⟨rest, rfl, rfl⟩⟩
    | done o =>
      exact fun q' => ⟨_, .ofTerm (.ret (S := Absorbed H code0) (s := some ⟨i :: rest, stk, q⟩)
        ⟨rfl, by simp [exec, hs]⟩)⟩

theorem covers (code : Prog) (q : Req) :
    ∀ stk, Covers H code0 (some ⟨code, stk, q⟩) (exec H zeroDiv ⟨opt code, stk, q⟩) := by
  fun_induction opt code with
  | case1 a b rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.push b :: .add :: rest, a :: stk, q⟩) (step_some rfl) ?_
    refine Covers.step (s2m := some ⟨.add :: rest, b :: a :: stk, q⟩) (step_some rfl) ?_
    exact ⟨some ⟨rest, (a + b) :: stk, q⟩, .single (S := Absorbed H code0) (step_some rfl),
      .inr ⟨rest, rfl, rfl⟩⟩
  | case2 a b rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.push b :: .div :: rest, a :: stk, q⟩) (step_some rfl) ?_
    refine Covers.step (s2m := some ⟨.div :: rest, b :: a :: stk, q⟩) (step_some rfl) ?_
    by_cases hb : b = 0
    · exact Covers.step (step_undef (by simp [exec, stepInstr, undefDiv, hb])) (covers_none _)
    · exact ⟨some ⟨rest, (a / b) :: stk, q⟩,
        .single (S := Absorbed H code0) (step_some (by simp [exec, stepInstr, hb])),
        .inr ⟨rest, rfl, rfl⟩⟩
  | case3 n rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.pop :: rest, n :: stk, q⟩) (step_some rfl) ?_
    exact Covers.step (s2m := some ⟨rest, stk, q⟩) (step_some rfl) (ih stk)
  | case4 i rest _ _ _ ih => exact fun stk => covers_head i rest stk q
  | case5 =>
    intro stk
    exact fun q' => ⟨_, .ofTerm (.ret (S := Absorbed H code0) (s := some ⟨[], stk, q⟩) ⟨rfl, rfl⟩)⟩

variable (H) in
noncomputable def sim (code : Prog) :
    SimUp (machine H zeroDiv (opt code)) ((machine H undefDiv code).absorbUB allowUndef) where
  Idx := Unit
  ord := noOrd
  wf := noOrd.wf
  R _ := Rel
  Rc q _ _ := q.elim
  init_sim q s1 h := by
    subst h
    exact ⟨(), some ⟨code, [], q⟩, ⟨⟨code, [], q⟩, rfl, rfl⟩, .inr ⟨code, rfl, rfl⟩⟩
  step_sim _ s1 es s1' s2 hR hs := by
    rcases hR with rfl | ⟨c, hc, rfl⟩
    · exact .inl ⟨(), none, .single (S := Absorbed H code) (s1 := none) (s2 := none) True.intro,
        .inl rfl⟩
    · obtain ⟨c1, stk, q⟩ := s1
      subst hc
      have h := covers (H := H) (code0 := code) c q stk
      rw [show exec H zeroDiv ⟨opt c, stk, q⟩ = .next s1' es from hs] at h
      obtain ⟨s2', hp, hR'⟩ := h
      exact .inl ⟨(), s2', hp, hR'⟩
  ends_sim _ s1 es k s1' s2 hR ht := by
    cases ht with
    | call h => exact h.elim
    | abort h => exact h.elim
    | ret h =>
      obtain ⟨rfl, hd⟩ := h
      rename_i q o
      rcases hR with rfl | ⟨c, hc, rfl⟩
      · exact ⟨none, .ofTerm (.ret (S := Absorbed H code) (s := none) True.intro),
          fun _ hk => by cases hk⟩
      · obtain ⟨c1, stk, q1⟩ := s1
        subst hc
        have h := covers (H := H) (code0 := code) c q1 stk
        rw [show exec H zeroDiv ⟨opt c, stk, q1⟩ = .done o from hd] at h
        obtain ⟨s2', he⟩ := h q
        exact ⟨s2', he, fun _ hk => by cases hk⟩
  after_call_sim q := q.elim

public theorem refines_machine (H : Hash) (code : Prog) :
    Refines (machine H zeroDiv (opt code)) ((machine H undefDiv code).absorbUB (· = divZeroCode)) :=
  ⟨machine_total H zeroDiv (opt code), ⟨sim H code⟩⟩

public theorem refines_stage0 (H : Hash) :
    Refines (optIR H) ((stage0 H).absorbUB (· = divZeroCode)) :=
  refines_machine H macProg

public noncomputable def edge (H : Hash) :
    HEdge ((optIR H).onDomain UBFree) ((stage0 H).onDomain UBFree) (disclosed H) (disclosed H) :=
  (stage0_ubFree H).hedge (sim H macProg) (disclosed H) (disclosed H) id fun q s1 h => by
    cases h
    exact ⟨(), ⟨macProg, [], q⟩, rfl, .inr ⟨macProg, rfl, rfl⟩, rfl⟩

public theorem hedge_stage0 (H : Hash) :
    Nonempty (HEdge ((optIR H).onDomain UBFree) ((stage0 H).onDomain UBFree)
      (disclosed H) (disclosed H)) :=
  ⟨edge H⟩

public theorem ct_stage1 (H : Hash) :
    NonInterferent ((optIR H).onDomain UBFree) (disclosed H) traceLeak :=
  (edge H).transfer ((stage0_ct H).onDomain UBFree)

end OptIrPkg
