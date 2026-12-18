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

end KayoBridge
