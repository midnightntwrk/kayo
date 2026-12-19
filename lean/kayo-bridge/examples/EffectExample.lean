import KayoBridge.EffectSim

namespace KayoBridge
open KoreLean KayoSpec

namespace BusMemExample

abbrev Memory := UInt8 × UInt8
abbrev Cpu := List Bool × UInt8 × Nat

def read (mem : Memory) (addr : Bool) := if addr then mem.2 else mem.1

def BusMem : EffectSpec where
  Req := Bool
  Resp := UInt8
  View := Memory
  EffectLaw := fun mem addr byte next => byte = read mem addr ∧ next = mem

inductive load : Cpu → Bool → UInt8 → Cpu → Prop where
  | fetch {addr rest a pc byte} :
      load (addr :: rest, a, pc) addr byte (rest, byte, pc + 1)

def Sm83 : EffStep BusMem Cpu := load

def Bus : HandlerMachine BusMem Memory where
  observe := id
  step := fun mem addr byte next => next = mem ∧ byte = read mem addr
  lawful := fun _ _ _ _ h => ⟨h.2, h.1⟩

structure WasmState where
  high : UInt8
  low : UInt8
  calls : Nat

def memory (w : WasmState) : Memory := (w.low, w.high)

instance : ToKore WasmState := ⟨fun w => toKore (w.high, w.low, w.calls)⟩
instance : Faithful WasmState where
  injective := by
    rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
    change toKore (a,b,c) = toKore (x,y,z) at eq
    cases toKore_inj eq
    rfl

def fetch (w : WasmState) (addr : Bool) : UInt8 × WasmState :=
  (if addr then w.high else w.low, { w with calls := w.calls + 1 })

def WasmBusMem : EffectHandler BusMem WasmState :=
  .host memory fetch (fun _ _ => ⟨rfl, rfl⟩)

def paired (m : Memory) (w : WasmState) := m = memory w

theorem equivalent : HandlerEquiv Bus WasmBusMem paired where
  same := fun _ _ h => h
  forth := by
    rintro m w addr byte u rfl ⟨rfl, rfl⟩
    exact ⟨(fetch w addr).2, rfl, rfl⟩
  back := by
    rintro m w addr byte v rfl hit
    change fetch w addr = (byte, v) at hit
    cases hit
    exact ⟨memory w, ⟨rfl, rfl⟩, rfl⟩

def cpuSim : ComponentSim Sm83 :=
  component "Sm83" Sm83
    (fun addr byte s u => s.1 = addr :: u.1 ∧ u.2 = (byte, s.2.2 + 1)) (by
      rintro ⟨xs, a, pc⟩ addr byte ⟨ys, b, n⟩
      constructor
      · rintro ⟨rfl, eq⟩
        change (b, n) = (byte, pc + 1) at eq
        cases eq
        exact .fetch
      · intro e
        cases e
        exact ⟨rfl, rfl⟩)

def internal : HandledMachine Sm83 Bus :=
  ⟨cpuSim, component "Bus" Bus.step
    (fun addr byte s u => byte = read s addr ∧ u = s)
    (fun _ _ _ _ => and_comm)⟩

def external : HandledMachine Sm83 WasmBusMem :=
  ⟨cpuSim, component "WasmBusMem" WasmBusMem.step
    (fun addr byte s u => byte = read (memory s) addr ∧ u = {s with calls := s.calls + 1})
    (by
      intro w addr byte u
      change UInt8 at byte
      change _ ↔ fetch w addr = ((byte, u) : UInt8 × WasmState)
      simp only [fetch, read, memory, Prod.mk.injEq]
      exact and_congr eq_comm eq_comm)⟩

theorem deterministic {A : Type} (service : EffectHandler BusMem A)
    (unique : ∀ ⦃s q r u r' v⦄, service.step s q r u → service.step s q r' v →
      r = r' ∧ u = v) : Deterministic (HandledStep Sm83 service) := by
  rintro ⟨c,h⟩ ⟨d,u⟩ ⟨d',v⟩ ⟨q,r,a,b⟩ ⟨q',r',a',b'⟩
  change load c q r d at a
  change load c q' r' d' at a'
  cases a
  cases a'
  obtain ⟨rfl, rfl⟩ := unique b b'
  rfl

theorem bus_model : ModelRuleSound internal.rules := by
  apply internal.model
  · rintro _ _ _ _ ⟨_, _, a, _, eq, _⟩
    exact ⟨a, eq⟩
  · rintro _ _ _ _ ⟨_, _, a, _, eq, _⟩
    exact ⟨a, eq⟩
  · apply deterministic
    rintro _ _ _ _ _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

theorem wasm_model : ModelRuleSound external.rules := by
  apply external.model
  · rintro _ _ _ _ ⟨_, _, a, _, eq, _⟩
    exact ⟨a, eq⟩
  · rintro _ _ _ _ ⟨_, _, a, _, eq, _⟩
    exact ⟨a, eq⟩
  · exact deterministic _ (fun _ _ _ _ _ _ a b => Prod.mk.inj (Eq.trans (Eq.symm a) b))

theorem swap (c : Cpu) (w : WasmState) : SwapEquiv internal external paired c (memory w) w :=
  effect_swap_equiv internal external equivalent
    (internal.injective (component_injective "Sm83") (component_injective "Bus"))
    (external.injective (component_injective "Sm83") (component_injective "WasmBusMem")) c rfl

def budget (s : Cpu) := s.1.length + s.2.2

theorem loads_safe (c : Cpu) (mem : Memory) :
    Transferred internal (c, mem) (fun d m => budget d = budget c ∧ m = mem) := by
  intro p path
  refine handled_invariant_transfer internal (P := fun d => budget d = budget c)
    (Q := fun m => m = mem) ?_ ?_ ⟨rfl, rfl⟩ path
  · intro a q r d v v' e _ inv
    cases e
    change Bool at q
    simp only [budget, List.length_cons] at inv ⊢
    omega
  · rintro a q r d ⟨rfl, _⟩ eq
    exact eq

theorem wasm_safe (c : Cpu) (w : WasmState) :
    Transferred external (c, w) (fun d m => budget d = budget c ∧ m = memory w) :=
  ((swap c w).invariants _).mp (loads_safe c (memory w))

theorem read_two (a b : UInt8) :
    KoreSteps internal.rules 2 (internal.encode (([false, true], 0, 0), (a, b)))
      (internal.encode (([], b, 2), (a, b))) := by
  apply forward_sim_steps (handled_forward_sim internal)
  exact .succ (b := (([true], a, 1), (a, b))) ⟨false, a, load.fetch, rfl, rfl⟩
    (.succ (b := (([], b, 2), (a, b))) ⟨true, b, load.fetch, rfl, rfl⟩ .zero)

end BusMemExample
end KayoBridge
