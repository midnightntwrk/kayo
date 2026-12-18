import KayoBridge.Examples
import KoreLean.Bridge.Ground

namespace KayoBridge.Certificates
open KoreLean KoreLean.Bridge KoreLean.Exec

variable {std : Standard} {x : Request} {s : KSort} {rows : Certificate}
  {p q : Pat} {fs : List Pat} {host : Builtin.Host}

theorem safe_run {w : Frame} {ρ : Valuation w.M} {I : Bridge.Ground.State x → Prop}
    {safe : Region w.M.Val} (ok : Exec.Ground.supports x s = true)
    (run : Answers (evaluator host) x (.finals fs))
    (hw : w.Realizes std x) (sorted : ρ.Sorted w.sig KSort.var)
    (pres : KayoSpec.Preserved (Bridge.Ground.view x s).step I)
    (init : I (Bridge.Ground.initial x))
    (read : ∀ b y, (Bridge.Ground.view x s).Represents w ρ b y → I b → safe y) :
    Included (w.M.unionOf ρ fs) safe :=
  Bridge.Ground.safe_run ok run hw sorted (fun _ _ h => pres h) init read

theorem replay_p4 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true)
    (seen : records rows p = true) : P4 std x p :=
  (Exec.Ground.ready ok).reaches std replay seen

theorem replay_p2 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true) : P2 std x (outputs rows) :=
  check_sound replay fun w hw t ht ρ sorted _ hr =>
    (Exec.Ground.ready ok).step_sound std w hw t ht ρ sorted _ _ (replayRow_ok hr)

theorem verify_p2 (ok : Exec.Ground.supports x s = true)
    (verified : verify host x ⟨.finals fs, .graph rows⟩ = true) : P2 std x fs :=
  Exec.Ground.replay_sound std ok verified

theorem equivalent_p4 (eq : Equivalent std x x.start q) : P4 std x q :=
  eq.immediate.onePath

theorem replay_equivalent_p4 (ok : Exec.Ground.supports x s = true)
    (replay : check (Exec.Ground.step x) x.start rows = true)
    (seen : records rows p = true) (eq : Equivalent std x p q) : P4 std x q :=
  eq.reach (replay_p4 ok replay seen)

theorem equivalent_p2 (eq : Equivalent std x p q) (finals : P2 std x [p]) : P2 std x [q] :=
  eq.finals finals

open Exec.Ground

variable {α : Type} (m : Chart α)

theorem chart_tree (a : α) : tree m.request.signature Chart.ty (m.encode a) = true := by
  rw [Chart.encode, tree, m.profile]
  have decl : declared m.request.signature (m.head a) [] Chart.ty = true := by
    rw [declared, m.checked.symbols]
    exact List.any_eq_true.mpr ⟨m.symbol a, List.mem_map_of_mem (m.complete a),
      decide_eq_true ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  simp [decl, trees]

theorem chart_supports (live : m.rules ≠ []) : supports m.request Chart.ty = true := by
  apply decide_eq_true
  refine ⟨m.checked.typed, rfl, m.checked.rewrites ▸ live, m.checked.clear,
    .tail _ (.head _), chart_tree m m.start, List.all_eq_true.mpr ?_, (writable_iff _ _).mpr ?_⟩
  · intro r hr
    rw [m.checked.rewrites, Chart.mem_rules] at hr
    obtain ⟨a, b, _, rfl⟩ := hr
    exact decide_eq_true ⟨rfl, rfl, rfl, chart_tree m a, .inl (chart_tree m b)⟩
  · intro p hp
    obtain ⟨a, rfl⟩ : ∃ a, p = m.encode a := by
      rcases pool_iff.mp hp with rfl | ⟨r, hr, _, rfl⟩
      · exact ⟨m.start, rfl⟩
      · rw [m.checked.rewrites, Chart.mem_rules] at hr
        obtain ⟨_, b, _, rfl⟩ := hr
        exact ⟨b, rfl⟩
    have ty : m.request.signature.result? (m.encode a) = some Chart.ty := by
      rw [Chart.encode, Signature.result?, Chart.profile]
      rfl
    refine ⟨rfl, ?_, ty.trans m.checked.typed.symm⟩
    rw [P1.patternOK, ty]
    change (true && ((P1.nodeOK m.request.signature [] (.app (m.head a) [])) && true) && true) = true
    rw [P1.nodeOK, Chart.profile]
    rfl

namespace Ledger
open Examples.CounterLedger

def graph : Certificate :=
  [⟨chart.encode (2, 0), ⟨[], [chart.encode (1, 1)]⟩⟩,
   ⟨chart.encode (1, 1), ⟨[], [chart.encode (0, 2)]⟩⟩,
   ⟨chart.encode (0, 2), ⟨[chart.encode (0, 2)], []⟩⟩]

theorem supported : supports request Chart.ty = true :=
  chart_supports chart (by decide +kernel)

theorem replay : check (step request) request.start graph = true := by
  unfold step pool
  rw [chart.checked.rewrites]
  decide +kernel

theorem reach : P4 Model.standard request (chart.encode (0, 2)) :=
  replay_p4 supported replay (by decide +kernel)

theorem finals : P2 Model.standard request [chart.encode (0, 2)] :=
  replay_p2 supported replay

end Ledger
end KayoBridge.Certificates
