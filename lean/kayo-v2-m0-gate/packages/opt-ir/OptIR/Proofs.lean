module

public import SrcSpec
public import OptIR.Spec
import all OptIR.Pass

namespace OptIR

open KayoPrelude CommonAbi SrcSpec

abbrev Absorbed : Sem Iface.empty abi Ev := srcSpec.absorbUB allowUndef

def Rel (s1 : Cfg) (s2 : Option Cfg) : Prop :=
  s2 = none ∨ ∃ code, s1.code = opt code ∧ s2 = some ⟨code, s1.stk, s1.env⟩

def Covers (q : Prog) (s2 : Option Cfg) : Res → Prop
  | .next s1' es => ∃ s2', Absorbed.Plus s2 es s2' ∧ Rel s1' s2'
  | .done o => ∃ s2', Absorbed.EndsWith s2 [] (.ret q o) s2'

theorem covers_none (q : Prog) (r : Res) : Covers q none r := by
  cases r with
  | next s1' es => exact ⟨none, .single (S := Absorbed) (s1 := none) (s2 := none) True.intro, .inl rfl⟩
  | done o => exact ⟨none, .ofTerm (.ret (S := Absorbed) (s := none) True.intro)⟩

theorem Covers.step {q : Prog} {s2 s2m : Option Cfg} {r : Res} (hs : Absorbed.step s2 [] s2m)
    (h : Covers q s2m r) : Covers q s2 r := by
  cases r with
  | next s1' es =>
    obtain ⟨s2', hp, hR⟩ := h
    exact ⟨s2', .cons (S := Absorbed) hs hp rfl, hR⟩
  | done o =>
    obtain ⟨s2', he⟩ := h
    exact ⟨s2', .prepend (.single (S := Absorbed) hs) he⟩

theorem step_some {c c' : Cfg} {es : List Ev} (h : exec SrcSpec.onDivZero c = .next c' es) :
    Absorbed.step (some c) es (some c') := h

theorem step_undef {c : Cfg} (h : exec SrcSpec.onDivZero c = .done (.undef divZeroCode)) :
    Absorbed.step (some c) [] none := ⟨c.env, divZeroCode, rfl, rfl, rfl, h⟩

theorem instr_cases (i : Instr) (stk : List Nat) :
    stepInstr SrcSpec.onDivZero i stk = .done (.undef divZeroCode) ∨
    stepInstr OptIR.onDivZero i stk = stepInstr SrcSpec.onDivZero i stk := by
  unfold stepInstr
  split <;> first
    | exact .inr rfl
    | (split
       · exact .inl rfl
       · exact .inr rfl)

theorem covers_head (i : Instr) (rest : Prog) (stk : List Nat) (q : Prog) :
    Covers q (some ⟨i :: rest, stk, q⟩) (exec OptIR.onDivZero ⟨i :: opt rest, stk, q⟩) := by
  rcases instr_cases i stk with h | h
  · exact Covers.step (step_undef (by simp [exec, h])) (covers_none _ _)
  · simp only [exec, h]
    cases hs : stepInstr SrcSpec.onDivZero i stk with
    | next stk' es =>
      exact ⟨some ⟨rest, stk', q⟩, .single (S := Absorbed) (step_some (by simp [exec, hs])),
        .inr ⟨rest, rfl, rfl⟩⟩
    | done o =>
      exact ⟨_, .ofTerm (.ret (S := Absorbed) (s := some ⟨i :: rest, stk, q⟩)
        ⟨rfl, rfl, by simp [exec, hs]⟩)⟩

theorem covers (code : Prog) (q : Prog) :
    ∀ stk, Covers q (some ⟨code, stk, q⟩) (exec OptIR.onDivZero ⟨opt code, stk, q⟩) := by
  fun_induction opt code with
  | case1 a b rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.push b :: .add :: rest, a :: stk, q⟩) (step_some rfl) ?_
    refine Covers.step (s2m := some ⟨.add :: rest, b :: a :: stk, q⟩) (step_some rfl) ?_
    exact ⟨some ⟨rest, (a + b) :: stk, q⟩, .single (S := Absorbed) (step_some rfl),
      .inr ⟨rest, rfl, rfl⟩⟩
  | case2 a b rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.push b :: .div :: rest, a :: stk, q⟩) (step_some rfl) ?_
    refine Covers.step (s2m := some ⟨.div :: rest, b :: a :: stk, q⟩) (step_some rfl) ?_
    by_cases hb : b = 0
    · exact Covers.step (step_undef (by simp [exec, stepInstr, SrcSpec.onDivZero, hb]))
        (covers_none _ _)
    · exact ⟨some ⟨rest, (a / b) :: stk, q⟩,
        .single (S := Absorbed) (step_some (by simp [exec, stepInstr, hb])),
        .inr ⟨rest, rfl, rfl⟩⟩
  | case3 n rest ih =>
    intro stk
    refine Covers.step (s2m := some ⟨.pop :: rest, n :: stk, q⟩) (step_some rfl) ?_
    exact Covers.step (s2m := some ⟨rest, stk, q⟩) (step_some rfl) (ih stk)
  | case4 i rest _ _ _ ih => exact fun stk => covers_head i rest stk q
  | case5 =>
    intro stk
    exact ⟨_, .ofTerm (.ret (S := Absorbed) (s := some ⟨[], stk, q⟩) ⟨rfl, rfl, rfl⟩)⟩

noncomputable def sim : SimUp optIR Absorbed :=
  SimUp.ofClosed
    (R := Rel)
    (init_sim := by
      intro q s1 h
      subst h
      exact ⟨some ⟨q, [], q⟩, ⟨⟨q, [], q⟩, rfl, rfl⟩, .inr ⟨q, rfl, rfl⟩⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      rcases hR with rfl | ⟨code, hc, rfl⟩
      · exact ⟨none, .single (S := Absorbed) (s1 := none) (s2 := none) True.intro,
          .inl rfl⟩
      · obtain ⟨c1, stk, q⟩ := s1
        subst hc
        have h := covers code q stk
        rw [show exec OptIR.onDivZero ⟨opt code, stk, q⟩ = .next s1' es from hs] at h
        obtain ⟨s2', hp, hR'⟩ := h
        exact ⟨s2', hp, hR'⟩)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      cases ht with
      | call h => exact h.elim
      | abort h => exact h.elim
      | ret h =>
        rename_i q o
        obtain ⟨rfl, rfl, hd⟩ := h
        rcases hR with rfl | ⟨code, hc, rfl⟩
        · exact ⟨none, .ofTerm (.ret (S := Absorbed) (s := none) True.intro)⟩
        · obtain ⟨c1, stk, q1⟩ := s1
          subst hc
          have h := covers code q1 stk
          rw [show exec OptIR.onDivZero ⟨opt code, stk, q1⟩ = .done o from hd] at h
          exact h)

public theorem refines_srcSpec : Refines optIR (srcSpec.absorbUB (· = divZeroCode)) :=
  ⟨OptIR.total, fun _ h => h, ⟨sim⟩⟩

end OptIR
