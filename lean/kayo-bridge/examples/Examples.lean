import KayoBridge.Machine
import KayoBridge.Model

namespace KayoBridge.Examples
open KoreLean KoreLean.Bridge KayoBridge.Model

namespace Sm83Coroutine

inductive Reg where | A | B
inductive Op where | readJoy (reg : Reg) | incA | halt
inductive Mode where | running | waitingJoypad (reg : Reg) | halted

structure Cpu where
  mode : Mode
  ops : List Op
  a : UInt8
  b : UInt8

def resume : Cpu → Option Cpu
  | ⟨.running, .readJoy r :: ops, a, b⟩ => some ⟨.waitingJoypad r, ops, a, b⟩
  | ⟨.waitingJoypad .A, ops, _, b⟩ => some ⟨.running, ops, 40, b⟩
  | ⟨.waitingJoypad .B, ops, a, _⟩ => some ⟨.running, ops, a, 99⟩
  | ⟨.running, .incA :: ops, a, b⟩ => some ⟨.running, ops, a + 1, b⟩
  | ⟨.running, .halt :: ops, a, b⟩ => some ⟨.halted, ops, a, b⟩
  | _ => none

inductive State where
  | boot | waitA | receivedA | incremented | waitB | receivedB | halted | overrun

open State

def cpu : State → Cpu
  | boot => ⟨.running, [.readJoy .A, .incA, .readJoy .B, .halt, .incA], 0, 0⟩
  | waitA => ⟨.waitingJoypad .A, [.incA, .readJoy .B, .halt, .incA], 0, 0⟩
  | receivedA => ⟨.running, [.incA, .readJoy .B, .halt, .incA], 40, 0⟩
  | incremented => ⟨.running, [.readJoy .B, .halt, .incA], 41, 0⟩
  | waitB => ⟨.waitingJoypad .B, [.halt, .incA], 41, 0⟩
  | receivedB => ⟨.running, [.halt, .incA], 41, 99⟩
  | halted => ⟨.halted, [.incA], 41, 99⟩
  | overrun => ⟨.halted, [], 42, 99⟩

def next : State → Option State
  | boot => some waitA
  | waitA => some receivedA
  | receivedA => some incremented
  | incremented => some waitB
  | waitB => some receivedB
  | receivedB => some halted
  | _ => none

theorem resume_eq (s : State) : resume (cpu s) = (next s).map cpu := by cases s <;> rfl

def label : State → String
  | boot => "LblBoot"
  | waitA => "LblWaitA"
  | receivedA => "LblReceivedA"
  | incremented => "LblIncremented"
  | waitB => "LblWaitB"
  | receivedB => "LblReceivedB"
  | halted => "LblHalted"
  | overrun => "LblOverrun"

def chart : Chart State where
  root := "SM83"
  states := [boot, waitA, receivedA, incremented, waitB, receivedB, halted, overrun]
  complete := by intro s; cases s <;> simp
  label := label
  distinct := by intro a b; cases a <;> cases b <;> simp [label]
  start := boot
  next := next

abbrev request := chart.request

theorem p3 : P3 standard request := chart.checked.p3
theorem hasStart : HasStart standard request := chart.checked.hasStart
theorem client : Client chart.view standard request boot (KayoSpec.Terminal chart.view.step) :=
  chart.checked.client
theorem simulation : Simulation chart.view standard request boot := client.toSimulation

def safe (s : State) : Prop := (cpu s).a ≤ 41 ∧ (cpu s).b ≤ 99 ∧ (cpu s).ops ≠ []

theorem preserved : KayoSpec.Preserved chart.view.step safe := by
  intro a b h _
  change next a = some b at h
  cases a <;> simp [next] at h <;> subst b <;> simp [safe, cpu] <;> decide

theorem safety {w : Frame} {ρ : Valuation w.M} (hw : w.Realizes standard request)
    (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.Reachable Chart.ty (w.M.denotes ρ request.start)) (chart.view.Image w ρ safe) :=
  transfer_safety preserved (by simp [safe, cpu] <;> decide) client.toCoverage hw sorted

theorem trace : KayoSpec.Star chart.view.step boot halted :=
  .step (b := waitA) rfl (.step (b := receivedA) rfl (.step (b := incremented) rfl
    (.step (b := waitB) rfl (.step (b := receivedB) rfl (.step (b := halted) rfl .refl)))))

theorem done : KayoSpec.Terminal chart.view.step halted := fun _ h => nomatch h

theorem finals : P2 standard request [chart.encode halted] :=
  transfer_deterministic_finals client chart.deterministic trace done

theorem result : cpu halted = ⟨.halted, [.incA], 41, 99⟩ := rfl

def rank : State → Nat
  | boot => 6
  | waitA => 5
  | receivedA => 4
  | incremented => 3
  | waitB => 2
  | receivedB => 1
  | _ => 0

theorem duration (n : Nat) : Duration standard request n ↔ n = 6 := by
  apply transfer_termination_duration client hasStart rank _ _ ⟨halted, trace, done⟩ n
  · intro a b h
    change next a = some b at h
    cases a <;> simp [next] at h <;> subst b <;> rfl
  · intro a h
    change ∀ ⦃b⦄, next a ≠ some b at h
    cases a <;> simp [next, rank] at *

end Sm83Coroutine

namespace CounterLedger

abbrev State := Fin 3 × Fin 3

def next (s : State) : Option State :=
  if h : 0 < s.1.val ∧ s.2.val < 2 then
    some (⟨s.1.val - 1, by omega⟩, ⟨s.2.val + 1, by omega⟩)
  else none

def label (s : State) := s!"LblDebit{s.1.val}Credit{s.2.val}"

def chart : Chart State where
  root := "LEDGER"
  states := (List.finRange 3).flatMap fun a => (List.finRange 3).map (a, ·)
  complete := by
    rintro ⟨a, b⟩
    exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩⟩
  label := label
  distinct := by
    have unique : ∀ a b c d : Fin 3, label (a, b) = label (c, d) → (a, b) = (c, d) := by
      decide +kernel
    exact fun {s t} => unique s.1 s.2 t.1 t.2
  start := (2, 0)
  next := next

abbrev request := chart.request

theorem p3 : P3 standard request := chart.checked.p3
theorem hasStart : HasStart standard request := chart.checked.hasStart
theorem client : Client chart.view standard request (2, 0) (KayoSpec.Terminal chart.view.step) :=
  chart.checked.client
theorem simulation : Simulation chart.view standard request (2, 0) := client.toSimulation

def conserved (s : State) : Prop := s.1.val + s.2.val = 2

theorem preserved : KayoSpec.Preserved chart.view.step conserved := by
  intro s t edge h
  change next s = some t at edge
  unfold next at edge
  split at edge
  · cases edge
    unfold conserved at *
    dsimp
    omega
  · contradiction

theorem safety {w : Frame} {ρ : Valuation w.M} (hw : w.Realizes standard request)
    (sorted : ρ.Sorted w.sig KSort.var) :
    Included (w.Reachable Chart.ty (w.M.denotes ρ request.start)) (chart.view.Image w ρ conserved) :=
  transfer_safety preserved (show conserved (2, 0) from rfl) client.toCoverage hw sorted

def rank (s : State) := min s.1.val (2 - s.2.val)

theorem unit (s t : State) (edge : chart.view.step s t) : rank s = rank t + 1 := by
  change next s = some t at edge
  unfold next at edge
  split at edge
  · cases edge
    unfold rank
    dsimp
    omega
  · contradiction

theorem terminates : KayoSpec.TerminatesBy chart.view.step rank := by
  intro s t h
  rw [unit s t h]
  exact Nat.lt_succ_self _

theorem progress : KayoSpec.Progress chart.view.step conserved (KayoSpec.Terminal chart.view.step) := by
  intro s _
  cases h : next s with
  | none =>
    left
    intro t edge
    change next s = some t at edge
    rw [h] at edge
    contradiction
  | some t => exact .inr ⟨t, h⟩

theorem stop (s : State) (done : KayoSpec.Terminal chart.view.step s) : rank s = 0 := by
  unfold rank
  by_cases h : 0 < s.1.val ∧ s.2.val < 2
  · exact False.elim (done (b := (⟨s.1.val - 1, by omega⟩, ⟨s.2.val + 1, by omega⟩))
      (show next s = _ from dite_eq_left h))
  · omega

theorem duration (n : Nat) : Duration standard request n ↔ n = 2 :=
  transfer_termination_duration client hasStart rank unit stop
    (finish_of_progress terminates progress preserved rfl) n

theorem trace : KayoSpec.Star chart.view.step (2, 0) (0, 2) :=
  .step (b := (1, 1)) rfl (.step (b := (0, 2)) rfl .refl)

theorem reach : P4 standard request (chart.encode (0, 2)) :=
  transfer_reachability_p4 simulation trace

theorem finals : P2 standard request [chart.encode (0, 2)] :=
  transfer_deterministic_finals client chart.deterministic trace (fun _ h => nomatch h)

def payment (s t : State) : Prop :=
  ∃ amount : Nat, s.1.val = t.1.val + amount ∧ t.2.val = s.2.val + amount

theorem compiles : Compiles payment chart.view id := by
  rintro s t ⟨amount, debit, credit⟩
  change Path chart.view.step s t
  induction amount generalizing s with
  | zero =>
    have eq : s = t := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact eq ▸ .refl _
  | succ n ih =>
    have guard : 0 < s.1.val ∧ s.2.val < 2 := by omega
    let u : State := (⟨s.1.val - 1, by omega⟩, ⟨s.2.val + 1, by omega⟩)
    have h : next s = some u := dite_eq_left guard
    exact .cons h (ih u (by dsimp [u]; omega) (by dsimp [u]; omega))

theorem payment_conserved {t : State} (run : KayoSpec.Star payment (2, 0) t) : conserved t := by
  refine transfer_safety_via_compiles compiles simulation hasStart preserved
    (show conserved (2, 0) from rfl) ?_ run
  rintro v hv η _ s y hs ⟨u, hu, inv⟩
  have same : s = u := chart.checked.decode hv hs hu
  exact same.symm ▸ inv

end CounterLedger
end KayoBridge.Examples
