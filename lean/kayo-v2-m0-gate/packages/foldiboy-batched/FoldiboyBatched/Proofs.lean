module

public import FoldiboySpec
public import FoldiboyBatched.Impl
import all FoldiboyBatched.Impl

namespace Foldiboy

open KayoPrelude Foldiboy.Spec Foldiboy.Impl

noncomputable def sim : SimUp batched hardware :=
  SimUp.ofClosed
    (R := fun s1 s2 => s1 = s2)
    (init_sim := fun q s1 h => ⟨s1, h, rfl⟩)
    (step_sim := by
      intro s1 es s1' s2 hR hs
      subst hR
      obtain ⟨rom, cpu⟩ := s1
      obtain ⟨rom', cpu'⟩ := s1'
      obtain ⟨hrom, hc⟩ := hs
      simp only at hrom hc
      subst hrom
      refine ⟨(rom', cpu'), ?_, rfl⟩
      simp only [cycle2] at hc
      split at hc
      · rename_i c1 e1 h1
        split at hc
        · rename_i c2 e2 h2
          cases hc
          exact .cons (S := hardware) (s2 := (rom', c1)) ⟨rfl, h1⟩
            (.single (S := hardware) ⟨rfl, h2⟩) rfl
        · cases hc
        · cases hc
      · cases hc
      · cases hc)
    (ends_sim := by
      intro s1 es k s1' s2 hR ht
      subst hR
      obtain ⟨rom, cpu⟩ := s1
      cases ht with
      | call h => exact h.elim
      | ret h =>
        obtain ⟨hq, cpuf, hc, ho⟩ := h
        simp only at hq hc
        obtain rfl := hq.symm
        subst ho
        refine ⟨(rom, cpuf), ?_⟩
        simp only [cycle2] at hc
        split at hc
        · rename_i c1 e1 h1
          split at hc
          · cases hc
          · rename_i h2
            cases hc
            exact .intro (S := hardware) (sm := (rom, cpuf)) (es1 := [])
              (.single (S := hardware) ⟨rfl, h1⟩) (.ret ⟨rfl, rfl, h2, rfl⟩)
              (List.append_nil _).symm
          · cases hc
        · rename_i h1
          cases hc
          exact .ofTerm (.ret (S := hardware) ⟨rfl, rfl, h1, rfl⟩)
        · cases hc
      | abort h =>
        simp only [batched, cycle2] at h
        split at h
        · rename_i c1 e1 h1
          split at h
          · cases h
          · cases h
          · rename_i c h2
            cases h
            exact ⟨(rom, c1), .intro (S := hardware) (sm := (rom, c1)) (es1 := [])
              (.single (S := hardware) ⟨rfl, h1⟩) (.abort ⟨rfl, h2⟩)
              (List.append_nil _).symm⟩
        · cases h
        · rename_i c h1
          cases h
          exact ⟨(rom, cpu), .ofTerm (.abort (S := hardware) ⟨rfl, h1⟩)⟩)

theorem total : batched.Total where
  init_total q _ := ⟨(q, Cpu.reset), rfl⟩
  progress s _ := by
    obtain ⟨rom, cpu⟩ := s
    cases h : cycle2 rom cpu with
    | next c es => exact .inl ⟨es, (rom, c), rfl, h⟩
    | halt c es => exact .inr ⟨es, .ret rom (.ok c), (rom, cpu), .ret ⟨rfl, c, h, rfl⟩⟩
    | trap c es => exact .inr ⟨es, .abort c, (rom, cpu), .abort h⟩
  receptive _ _ q := q.elim

public theorem batched_refines_hardware : Refines batched hardware := ⟨total, fun _ h => h, ⟨sim⟩⟩

theorem trap_batch : cycle2 trapRom Cpu.reset = .trap illegalOpcode [trapEvent] := by decide

public theorem event_before_trap :
    (∃ s s', batched.init trapRom s ∧ batched.EndsWith s [trapEvent] (.abort illegalOpcode) s') ∧
    (∃ t t', hardware.init trapRom t ∧ hardware.EndsWith t [trapEvent] (.abort illegalOpcode) t') :=
  have h : batched.EndsWith (trapRom, Cpu.reset) [trapEvent] (.abort illegalOpcode)
      (trapRom, Cpu.reset) := .ofTerm (.abort (S := batched) trap_batch)
  ⟨⟨_, _, rfl, h⟩, sim.behav (q := trapRom) rfl h⟩

public theorem loose_abort_sim_rejected : ¬ Nonempty (LooseAbortSim batched hardware) := by
  rintro ⟨loose⟩
  obtain ⟨s2, hi, hR⟩ := loose.init_sim trapRom (trapRom, Cpu.reset) rfl
  have h := (loose.abort_sim _ s2 [trapEvent] illegalOpcode hR trap_batch).1
  cases h

theorem run_endsWith (n : Nat) (rom : Rom) (cpu : Cpu) (obs : Obs) (h : Impl.run n rom cpu = obs) :
    (∀ c, obs.result = .done (.fail c) →
      ∃ s', batched.EndsWith (rom, cpu) obs.events (.abort c) s') ∧
    (∀ cpu', obs.result = .done (.ok cpu') →
      ∃ s', batched.EndsWith (rom, cpu) obs.events (.ret rom (.ok cpu')) s') := by
  induction n generalizing cpu obs with
  | zero => subst h; exact ⟨fun _ hc => (by cases hc), fun _ hc => (by cases hc)⟩
  | succ n ih =>
    simp only [Impl.run] at h
    split at h
    · rename_i c1 es hc
      subst h
      obtain ⟨ih1, ih2⟩ := ih c1 _ rfl
      have hs : batched.Steps (rom, cpu) es (rom, c1) := .single (S := batched) ⟨rfl, hc⟩
      exact ⟨fun c hr => (ih1 c hr).elim fun s' he => ⟨s', .prepend hs he⟩,
        fun c hr => (ih2 c hr).elim fun s' he => ⟨s', .prepend hs he⟩⟩
    · rename_i c1 es hc
      subst h
      refine ⟨fun _ hr => (by cases hr), fun cpu' hr => ?_⟩
      cases hr
      exact ⟨_, .ofTerm (.ret (S := batched) ⟨rfl, _, hc, rfl⟩)⟩
    · rename_i c es hc
      subst h
      refine ⟨fun c' hr => ?_, fun _ hr => by cases hr⟩
      cases hr
      exact ⟨_, .ofTerm (.abort (S := batched) hc)⟩

public theorem boot_trap_adequate (n : Nat) (rom : Rom) (c : UInt16)
    (h : (Impl.boot n rom).result = .done (.fail c)) :
    ∃ s s', batched.init rom s ∧ batched.EndsWith s (Impl.boot n rom).events (.abort c) s' :=
  ((run_endsWith n rom Cpu.reset _ rfl).1 c h).elim fun s' he => ⟨_, s', rfl, he⟩

public theorem boot_halt_adequate (n : Nat) (rom : Rom) (cpu : Cpu)
    (h : (Impl.boot n rom).result = .done (.ok cpu)) :
    ∃ s s', batched.init rom s ∧
      batched.EndsWith s (Impl.boot n rom).events (.ret rom (.ok cpu)) s' :=
  ((run_endsWith n rom Cpu.reset _ rfl).2 cpu h).elim fun s' he => ⟨_, s', rfl, he⟩

end Foldiboy
