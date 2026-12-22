module

public import OptIR.Spec
public import BatchedEmu.Impl
import all BatchedEmu.Impl

namespace BatchedEmu

open KayoPrelude CommonAbi OptIR

def flat : Option Nat → List Nat → List Nat
  | some r, mem => r :: mem
  | none, mem => mem

def Emu.abs (e : Emu) : Cfg := ⟨e.code, flat e.reg e.mem, e.env⟩

theorem reg_next {i : Instr} {reg r : Option Nat} {mem m : List Nat} {es : List Ev}
    (h : regInstr i reg mem = .next r m es) :
    stepInstr OptIR.onDivZero i (flat reg mem) = .next (flat r m) es := by
  unfold regInstr at h
  split at h <;> cases h <;> simp [stepInstr, flat, OptIR.onDivZero]
  all_goals (intro hb; subst hb; simp)

theorem reg_done {i : Instr} {reg : Option Nat} {mem : List Nat} {o : Out Nat}
    (h : regInstr i reg mem = .done o) :
    stepInstr OptIR.onDivZero i (flat reg mem) = .done o := by
  cases i <;> cases reg <;> rcases mem with _ | ⟨m1, _ | ⟨m2, mem⟩⟩ <;>
    simp_all [regInstr, stepInstr, flat]

theorem top_flat (reg : Option Nat) (mem : List Nat) : finish (flat reg mem) = top reg mem := by
  cases reg <;> cases mem <;> rfl

theorem abs_next {e e' : Emu} {es : List Ev} (h : cycle1 e = .next e' es) :
    exec OptIR.onDivZero e.abs = .next e'.abs es := by
  obtain ⟨code, reg, mem, q⟩ := e
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [cycle1] at h
    split at h
    · rename_i hr
      cases h
      simp [Emu.abs, exec, reg_next hr]
    · cases h

theorem abs_done {e : Emu} {o : Out Nat} {es : List Ev} (h : cycle1 e = .done o es) :
    exec OptIR.onDivZero e.abs = .done o := by
  obtain ⟨code, reg, mem, q⟩ := e
  cases code with
  | nil =>
    cases h
    simp [Emu.abs, exec, top_flat]
  | cons i rest =>
    simp only [cycle1] at h
    split at h
    · cases h
    · rename_i hr
      cases h
      simp [Emu.abs, exec, reg_done hr]

theorem cycle1_env {e e' : Emu} {es : List Ev} (h : cycle1 e = .next e' es) : e'.env = e.env := by
  obtain ⟨code, reg, mem, q⟩ := e
  cases code with
  | nil => cases h
  | cons i rest =>
    simp only [cycle1] at h
    split at h
    · cases h
      rfl
    · cases h

noncomputable def sim : SimUp emu optIR :=
  SimUp.ofClosed
    (R := fun s1 s2 => s2 = s1.abs)
    (init_sim := fun q s1 h => ⟨⟨opt q, [], q⟩, rfl, by rw [h]; rfl⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      subst hR
      refine ⟨s1'.abs, ?_, rfl⟩
      simp only [emu, cycle2] at hs
      split at hs
      · rename_i e1 es1 h1
        split at hs
        · rename_i e2 es2 h2
          cases hs
          exact .cons (S := optIR) (abs_next h1) (.single (S := optIR) (abs_next h2)) rfl
        · cases hs
      · cases hs)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      subst hR
      cases ht with
      | call h => exact h.elim
      | abort h => exact h.elim
      | ret h =>
        obtain ⟨rfl, h⟩ := h
        simp only [cycle2] at h
        split at h
        · rename_i e1 es1 h1
          split at h
          · cases h
          · rename_i h2
            cases h
            exact ⟨e1.abs, .intro (S := optIR) (sm := e1.abs) (es1 := [])
              (.single (S := optIR) (abs_next h1))
              (.ret ⟨(cycle1_env h1).symm, rfl, abs_done h2⟩)
              (List.append_nil _).symm⟩
        · rename_i h1
          cases h
          exact ⟨s1.abs, .ofTerm (.ret (S := optIR) ⟨rfl, rfl, abs_done h1⟩)⟩)

theorem total : emu.Total where
  init_total q _ := ⟨⟨opt q, none, [], q⟩, rfl⟩
  progress s _ := by
    cases h : cycle2 s with
    | next s' es => exact .inl ⟨es, s', h⟩
    | done o es => exact .inr ⟨es, .ret s.env o, s, .ret ⟨rfl, h⟩⟩
  receptive _ _ q := q.elim

public theorem refines_optIR : Refines emu optIR := ⟨total, fun _ h => h, ⟨sim⟩⟩

end BatchedEmu
