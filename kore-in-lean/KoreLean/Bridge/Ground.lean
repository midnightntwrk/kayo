import KoreLean.Bridge.Client
import KoreLean.Bridge.Finals
import KoreLean.Bridge.Execution
import KoreLean.Proofs.Ground.Reach

/-! A first reusable presentation built from a checked request. Clients
    reason about the declarative rules and states in the finite pool.
    The representation proof and all stepper premises are supplied here. -/

namespace KoreLean.Bridge.Ground

open Exec.Ground

abbrev State (x : Request) := { p : Pat // p ∈ pool x }

def initial (x : Request) : State x := ⟨x.start, .head _⟩

def view (x : Request) (s : KSort) : Presentation (State x) :=
  ⟨s, Subtype.val, fun a b => GroundRules.Edge x a.val b.val⟩

def terminal {x : Request} (a : State x) : Prop := GroundRules.Terminal x a.val

variable {x : Request} {s : KSort} {std : Standard} {w : Frame} {ρ : Valuation w.M}

theorem covers (h : Ready x s) (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    (view x s).Covers w ρ := by
  intro a z hz y stepY
  have image := h.target_step hw sorted (h.source a.property) hz y
  obtain ⟨p, hp, hy⟩ := image.mpr stepY
  exact ⟨⟨p, targets_closed x a.val p hp⟩, h.edge_iff.mp hp, hy⟩

theorem lifts (h : Ready x s) (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    (view x s).Lifts w ρ := by
  intro a b edge z hz
  obtain ⟨y, _, single⟩ := value (h.basis hw) _ _ (h.source b.property)
  have hy := (single KSort.var ρ y).mpr rfl
  have image := h.target_step hw sorted (h.source a.property) hz y
  exact ⟨y, image.mp ⟨b.val, h.edge_iff.mpr edge, hy⟩, hy⟩

theorem fills (h : Ready x s) (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    (view x s).Fills w ρ := by
  apply Presentation.Lifts.fills (lifts h hw sorted)
  · intro a
    obtain ⟨y, _, single⟩ := value (h.basis hw) _ _ (h.source a.property)
    exact ⟨y, (single KSort.var ρ y).mpr rfl⟩
  · intro a y z hy hz
    obtain ⟨_, _, single⟩ := value (h.basis hw) _ _ (h.source a.property)
    exact ((single KSort.var ρ y).mp hy).trans ((single KSort.var ρ z).mp hz).symm

theorem reflects (h : Ready x s) (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var) :
    (view x s).ReflectsFinal w ρ terminal := by
  intro a z hz
  exact terminal_iff.symm.trans (h.no_candidate hw sorted (h.source a.property) hz)

/-- Verified client adapter for ground-supported requests, discharging
    `Covers`, `Lifts`, `Fills`, and `ReflectsFinal`. -/
theorem client (ok : supports x s = true) :
    Client (view x s) std x (initial x) terminal :=
  let h := ready ok
  { start := rfl
    typed := h.sort
    covers := fun _ hw _ sorted => covers h hw sorted
    lifts := fun _ hw _ sorted => lifts h hw sorted
    fills := fun _ hw _ sorted => fills h hw sorted
    reflects := fun _ hw _ sorted => reflects h hw sorted }

/-- A handwritten invariant on the finite syntax transfers to every
    element of the printed answer in any realizing frame. -/
theorem safe_run {host : Exec.HostCompiler} {fs : List Pat} {I : State x → Prop}
    {safe : Region w.M.Val} (ok : supports x s = true)
    (run : Answers (Exec.evaluator host) x (.finals fs))
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    (pres : Preserved (view x s).step I) (init : I (initial x))
    (read : ∀ b y, (view x s).Represents w ρ b y → I b → safe y) :
    Included (w.M.unionOf ρ fs) safe :=
  Presentation.safe_run (d := view x s) (a := initial x) (prepared_sound std (host x) ok)
    run rfl (ready ok).sort hw sorted (covers (ready ok) hw sorted) pres init read

end KoreLean.Bridge.Ground
