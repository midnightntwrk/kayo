import KoreLean.Logic
import KayoPrelude
import KayoBridge.Encode

namespace KayoBridge
open KoreLean KoreLean.Bridge

variable {α S : Type} {R : S → S → Prop} {a b : S}
  {d : Bridge.Presentation α} {std : Standard} {x : Request} {i j : α}
  {I terminal : α → Prop} {w : Frame} {ρ : Valuation w.M}

theorem star_to_kore_path (run : KayoSpec.Star R a b) : Path R a b := by
  induction run with
  | refl => exact .refl _
  | step edge _ ih => exact .cons edge ih

theorem kore_path_to_star (run : Path R a b) : KayoSpec.Star R a b := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact .step edge ih

theorem transfer_safety (pres : KayoSpec.Preserved d.step I) (init : I i)
    (cov : Coverage d std x i) (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.Reachable d.ty (w.M.denotes ρ x.start)) (d.Image w ρ I) :=
  cov.reachable (fun _ _ h => pres h) init hw sorted

theorem transfer_safety_via_compiles {lower : S → α} {good : S → Prop}
    (compiler : Compiles R d lower) (sim : Simulation d std x (lower a))
    (seed : HasStart std x) (pres : KayoSpec.Preserved d.step I) (init : I (lower a))
    (read : ∀ (v : Frame), v.Realizes std x → ∀ η : Valuation v.M, η.Sorted v.sig KSort.var →
      ∀ t y, d.Represents v η (lower t) y → d.Image v η I y → good t)
    (run : KayoSpec.Star R a b) : good b := by
  obtain ⟨v, hv, η, sorted, live⟩ := seed
  exact compiler.safety sim hv sorted live (transfer_safety pres init sim.toCoverage hv sorted)
    (read v hv η sorted) (star_to_kore_path run)

theorem transfer_reachability_p4 (sim : Simulation d std x i) (run : KayoSpec.Star d.step i j) :
    P4 std x (d.encode j) :=
  sim.onePath (star_to_kore_path run)

theorem transfer_termination_duration (client : Client d std x i terminal)
    (seed : HasStart std x) (rank : α → Nat)
    (unit : ∀ a b, d.step a b → rank a = rank b + 1)
    (stop : ∀ a, terminal a → rank a = 0)
    (finish : ∃ b, KayoSpec.Star d.step i b ∧ terminal b) (n : Nat) :
    Duration std x n ↔ n = rank i := by
  obtain ⟨b, run, done⟩ := finish
  exact client.duration_rank seed rank unit stop ⟨b, star_to_kore_path run, done⟩ n

theorem finish_of_progress {rank : S → Nat} {inv final : S → Prop}
    (decr : KayoSpec.TerminatesBy R rank) (progress : KayoSpec.Progress R inv final)
    (pres : KayoSpec.Preserved R inv) (init : inv a) :
    ∃ b, KayoSpec.Star R a b ∧ final b := by
  induction a using decr.wellFounded.induction with
  | h a ih =>
    rcases progress init with done | ⟨c, edge⟩
    · exact ⟨a, .refl, done⟩
    obtain ⟨b, run, done⟩ := ih c edge (pres edge init)
    exact ⟨b, .step edge run, done⟩

theorem transfer_deterministic_finals (client : Client d std x i (KayoSpec.Terminal d.step))
    (det : KayoSpec.Deterministic d.step) (run : KayoSpec.Star d.step i j)
    (done : KayoSpec.Terminal d.step j) : P2 std x [d.encode j] := by
  apply client.finals (bs := [j])
  intro b
  rw [List.mem_singleton]
  exact ⟨by rintro rfl; exact ⟨star_to_kore_path run, done⟩,
    fun ⟨p, t⟩ => det.terminal_unique (kore_path_to_star p) run t done⟩

/-- Generic bounded run-trace replay used to certify every adjacent pair of a trace in `O(1)`
proof-term size without per-step `Fin.cases` expansion.
`stepOut c = some (some (nxt, ev))` encodes a rule step, `some none` encodes no rule enabled
(`.propNone`), and `none` stops replay. -/
def replayTrace {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev)) :
    Nat → StepRec → List StepRec
  | 0, cur => [cur]
  | n + 1, cur =>
    match stepOut (cfgOf cur) with
    | some (some (nxt, ev)) =>
      cur :: replayTrace cfgOf mkRec stepOut handleOut n (mkRec nxt ev)
    | some none =>
      match handleOut (cfgOf cur) with
      | some (nxt, ev) =>
        cur :: replayTrace cfgOf mkRec stepOut handleOut n (mkRec nxt ev)
      | none => [cur]
    | none => [cur]

theorem replayTrace_head {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev))
    (n : Nat) (cur : StepRec) :
    ∃ rest, replayTrace cfgOf mkRec stepOut handleOut n cur = cur :: rest := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ k =>
    unfold replayTrace
    cases stepOut (cfgOf cur) with
    | none => exact ⟨[], rfl⟩
    | some opt =>
      cases opt with
      | some pair => exact ⟨_, rfl⟩
      | none =>
        cases handleOut (cfgOf cur) with
        | none => exact ⟨[], rfl⟩
        | some pair => exact ⟨_, rfl⟩

theorem replayTrace_steps {Cfg Ev StepRec : Type}
    (cfgOf : StepRec → Cfg)
    (mkRec : Cfg → Option Ev → StepRec)
    (cfg_mkRec : ∀ c ev, cfgOf (mkRec c ev) = c)
    (stepOut : Cfg → Option (Option (Cfg × Option Ev)))
    (handleOut : Cfg → Option (Cfg × Option Ev))
    (rel : Cfg → Cfg → Prop)
    (stepSound : ∀ {a b ev}, stepOut a = some (some (b, ev)) → rel a b)
    (handleSound : ∀ {a b ev}, stepOut a = some none → handleOut a = some (b, ev) → rel a b) :
    ∀ {n : Nat} {cur : StepRec} {tr : List StepRec},
      replayTrace cfgOf mkRec stepOut handleOut n cur = tr →
      ∀ (i : Nat) (h : i + 1 < tr.length),
        rel (cfgOf (tr.get ⟨i, Nat.lt_of_succ_lt h⟩)) (cfgOf (tr.get ⟨i + 1, h⟩)) := by
  intro n
  induction n with
  | zero =>
    intro cur tr h i hi
    subst h
    simp [replayTrace] at hi
  | succ k ih =>
    intro cur tr h i hi
    dsimp only [replayTrace] at h
    cases hst : stepOut (cfgOf cur) with
    | none =>
      simp only [hst] at h
      subst h
      simp at hi
    | some opt =>
      cases opt with
      | some pair =>
        rcases pair with ⟨nxt, ev⟩
        simp only [hst] at h
        subst h
        cases i with
        | zero =>
          obtain ⟨rest, hrest⟩ := replayTrace_head cfgOf mkRec stepOut handleOut k (mkRec nxt ev)
          simp only [hrest, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
          simpa [cfg_mkRec] using stepSound hst
        | succ j =>
          exact ih rfl j (Nat.lt_of_succ_lt_succ hi)
      | none =>
        simp only [hst] at h
        cases hh : handleOut (cfgOf cur) with
        | none =>
          simp only [hh] at h
          subst h
          simp at hi
        | some pair =>
          rcases pair with ⟨nxt, ev⟩
          simp only [hh] at h
          subst h
          cases i with
          | zero =>
            obtain ⟨rest, hrest⟩ := replayTrace_head cfgOf mkRec stepOut handleOut k (mkRec nxt ev)
            simp only [hrest, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
            simpa [cfg_mkRec] using handleSound hst hh
          | succ j =>
            exact ih rfl j (Nat.lt_of_succ_lt_succ hi)

end KayoBridge
