module

public import CryptoSpec.Spec

namespace CryptoSpec

open KayoPrelude

public theorem stage0_run (H : Hash) (q : Req) :
    run H undefDiv macProg [] q = ⟨publicTrace (q.pubIo, commitDigest H q.key), macSpec q⟩ := by
  by_cases hm : q.pubIo.msg = 0
  · simp [run, macProg, stepInstr, Src.read, publicTrace, macSpec, hm]
  · by_cases hd : q.pubIo.modulus = 0
    · simp [run, macProg, stepInstr, Src.read, publicTrace, macSpec, undefDiv, hm, hd]
    · simp [run, macProg, stepInstr, Src.read, publicTrace, macSpec, macTag, finish, hm, hd]

public theorem stage0_adequate (H : Hash) (q : Req) :
    ∃ s s', (stage0 H).init q s ∧
      (stage0 H).EndsWith s (publicTrace (q.pubIo, commitDigest H q.key)) (.ret q (macSpec q)) s' := by
  obtain ⟨s', h⟩ := run_endsWith (H := H) (dz := undefDiv) (code := macProg) ⟨macProg, [], q⟩
  rw [show (Cfg.run H undefDiv ⟨macProg, [], q⟩) = run H undefDiv macProg [] q from rfl,
    stage0_run] at h
  exact ⟨_, s', rfl, h⟩

public theorem stage0_det (H : Hash) : (stage0 H).Det := machine_det H undefDiv macProg

public theorem stage0_layerCompat (H : Hash) {F : Iface} (hi : Sem abi F Ev) :
    Sem.LayerCompat hi (stage0 H) :=
  machine_layerCompat hi

theorem init_events (H : Hash) (q : Req) :
    (Cfg.run H undefDiv ⟨macProg, [], q⟩).events = publicTrace (disclosed H ⟨macProg, [], q⟩) := by
  rw [show (Cfg.run H undefDiv ⟨macProg, [], q⟩) = run H undefDiv macProg [] q from rfl, stage0_run]
  rfl

public theorem stage0_ct (H : Hash) : NonInterferent (stage0 H) (disclosed H) traceLeak :=
  NonInterferent.ofClosed
    (ends := by
      intro q1 q2 s1 s2 es1 es2 k1 k2 s1' s2' hi1 hi2 hd he1 he2
      cases hi1
      cases hi2
      refine ⟨?_, (endsWith_kind he1).trans (endsWith_kind he2).symm⟩
      rw [endsWith_events he1, endsWith_events he2, init_events, init_events, hd])
    (steps := by
      intro q1 q2 s1 s2 es1 es2 s1' s2' hi1 hi2 hd hs1 hs2
      cases hi1
      cases hi2
      have h1 : es1 <+: publicTrace (disclosed H ⟨macProg, [], q1⟩) := by
        rw [← init_events, steps_run hs1]
        exact List.prefix_append _ _
      have h2 : es2 <+: publicTrace (disclosed H ⟨macProg, [], q1⟩) := by
        rw [hd, ← init_events, steps_run hs2]
        exact List.prefix_append _ _
      simp only [leakTrace, traceLeak, List.filterMap_some]
      exact List.prefix_or_prefix_of_prefix h1 h2)
    (mixed := by
      intro q1 q2 s1 s2 es1 es2 k2 s1' s2' hi1 hi2 hd hs1 he2
      cases hi1
      cases hi2
      have h1 : es1 <+: publicTrace (disclosed H ⟨macProg, [], q1⟩) := by
        rw [← init_events, steps_run hs1]
        exact List.prefix_append _ _
      simp only [leakTrace, traceLeak, List.filterMap_some]
      rw [endsWith_events he2, init_events, ← hd]
      exact h1)

public theorem stage0_cycle_ct (H : Hash) : NonInterferent (stage0 H) (disclosed H) cycleLeak :=
  (stage0_ct H).postLeak cycleOnly

public def stage0_ubFree (H : Hash) : UBFreeOn UBFree allowUndef (stage0 H) where
  Inv s := ∀ l, (s.run H undefDiv).out ≠ .undef l
  init q s hD hi := by
    cases hi
    intro l
    rw [show (Cfg.run H undefDiv ⟨macProg, [], q⟩) = run H undefDiv macProg [] q from rfl,
      stage0_run]
    simp only [macSpec]
    split
    · simp
    · split
      · exact absurd ‹q.pubIo.modulus = 0› hD
      · simp
  step s es s' hI hs l := by
    have := hI l
    rw [run_next hs] at this
    exact this
  call _ _ q := q.elim
  noUB q s es l hI _ hr := by
    have := hI l
    rw [run_done hr.2.2] at this
    exact this rfl

end CryptoSpec
