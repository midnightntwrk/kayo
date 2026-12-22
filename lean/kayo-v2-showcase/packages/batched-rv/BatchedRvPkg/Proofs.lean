module

public import OptIrPkg.Proofs
public import BatchedRvPkg.Impl

namespace BatchedRvPkg

open KayoPrelude CryptoSpec OptIrPkg

variable {H : Hash}

def flat : Option Nat → List Nat → List Nat
  | some r, mem => r :: mem
  | none, mem => mem

def Emu.abs (e : Emu) : Cfg := ⟨e.code, flat e.reg e.mem, e.env⟩

theorem reg_next {q : Req} {i : Instr} {reg r : Option Nat} {mem m : List Nat} {es : List Ev}
    (h : regInstr H q i reg mem = .next r m es) :
    stepInstr H zeroDiv q i (flat reg mem) = .next (flat r m) es := by
  cases i <;> cases reg <;> rcases mem with _ | ⟨m1, _ | ⟨m2, mem⟩⟩ <;>
    simp only [regInstr] at h <;> (try split at h) <;> cases h <;>
    simp_all [stepInstr, flat, zeroDiv]

theorem reg_done {q : Req} {i : Instr} {reg : Option Nat} {mem : List Nat} {o : Out UInt16}
    (h : regInstr H q i reg mem = .done o) :
    stepInstr H zeroDiv q i (flat reg mem) = .done o := by
  cases i <;> cases reg <;> rcases mem with _ | ⟨m1, _ | ⟨m2, mem⟩⟩ <;>
    simp only [regInstr] at h <;> (try split at h) <;> cases h <;>
    simp_all [stepInstr, flat]

theorem top_flat (reg : Option Nat) (mem : List Nat) : finish (flat reg mem) = top reg mem := by
  cases reg <;> cases mem <;> rfl

theorem abs_next {e e' : Emu} {es : List Ev} (h : cycle1 H e = .next e' es) :
    exec H zeroDiv e.abs = .next e'.abs es := by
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

theorem abs_done {e : Emu} {o : Out UInt16} {es : List Ev} (h : cycle1 H e = .done o es) :
    exec H zeroDiv e.abs = .done o := by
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

variable (H) in
noncomputable def sim (code : Prog) : SimUp (emu H code) (machine H zeroDiv code) :=
  SimUp.ofClosed
    (R := fun s1 s2 => s2 = s1.abs)
    (init_sim := fun q s1 h => ⟨⟨code, [], q⟩, rfl, by rw [h]; rfl⟩)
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
          exact .cons (S := machine H zeroDiv code) (abs_next h1)
            (.single (S := machine H zeroDiv code) (abs_next h2)) rfl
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
            exact ⟨e1.abs, .intro (S := machine H zeroDiv code) (sm := e1.abs) (es1 := [])
              (.single (S := machine H zeroDiv code) (abs_next h1))
              (.ret ⟨(cycle1_env h1).symm, rfl, abs_done h2⟩)
              (List.append_nil _).symm⟩
        · rename_i h1
          cases h
          exact ⟨s1.abs, .ofTerm (.ret (S := machine H zeroDiv code) ⟨rfl, rfl, abs_done h1⟩)⟩)

public theorem emu_total (H : Hash) (code : Prog) : (emu H code).Total where
  init_total q _ := ⟨⟨code, none, [], q⟩, rfl⟩
  progress s _ := by
    cases h : cycle2 H s with
    | next s' es => exact .inl ⟨es, s', h⟩
    | done o es => exact .inr ⟨es, .ret s.env o, s, .ret ⟨rfl, h⟩⟩
  receptive _ _ q := q.elim

public theorem total (H : Hash) : (batched H).Total := emu_total H (opt macProg)

public theorem refines_optIR (H : Hash) : Refines (batched H) (optIR H) :=
  ⟨total H, fun _ h => h, ⟨sim H (opt macProg)⟩⟩

public noncomputable def edge (H : Hash) :
    HEdge (batched H) (optIR H) (disclosed H) (CryptoSpec.disclosed H) where
  sim := sim H (opt macProg)
  up := id
  init_disclosed q s1 h := by
    cases h
    exact ⟨(), ⟨opt macProg, [], q⟩, rfl, rfl, rfl⟩

public theorem hedge_optIR (H : Hash) :
    Nonempty (HEdge (batched H) (optIR H) (disclosed H) (CryptoSpec.disclosed H)) :=
  ⟨edge H⟩

public theorem event_before_trap (H : Hash) :
    (∃ s s', (batched H).init trapReq s ∧
      (batched H).EndsWith s [.cycle, .out (commitDigest H 5)]
        (.ret trapReq (.fail msgZeroCode)) s') ∧
    (∃ t t', (stage0 H).init trapReq t ∧
      (stage0 H).EndsWith t [.cycle, .out (commitDigest H 5)]
        (.ret trapReq (.fail msgZeroCode)) t') := by
  refine ⟨⟨boot trapReq, ?_, rfl, ?_⟩, ?_⟩
  · exact ⟨opt (macProg.drop 4), some (commitDigest H 5), [0], trapReq⟩
  · refine .intro (S := batched H) (sm := ⟨opt (macProg.drop 4), some (commitDigest H 5), [0], trapReq⟩)
      (es0 := [.cycle]) (es1 := [.out (commitDigest H 5)]) ?_ (.ret ⟨rfl, rfl⟩) rfl
    exact .cons (S := batched H) (s2 := ⟨opt (macProg.drop 2), some 0, [], trapReq⟩)
      (es1 := [.cycle]) (es2 := []) rfl
      (.single (S := batched H) rfl) rfl
  · exact stage0_adequate H trapReq

end BatchedRvPkg
