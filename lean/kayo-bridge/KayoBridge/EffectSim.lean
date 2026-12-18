import KayoBridge.RuleSim

namespace KayoBridge
open KoreLean KayoSpec

structure EffectSpec where
  Req : Type
  Resp : Type
  View : Type
  EffectLaw : View → Req → Resp → View → Prop

abbrev EffStep (E : EffectSpec) (C : Type) := C → E.Req → E.Resp → C → Prop

structure EffectHandler (E : EffectSpec) (H : Type) where
  observe : H → E.View
  step : EffStep E H
  lawful : ∀ ⦃h q r h'⦄, step h q r h' → E.EffectLaw (observe h) q r (observe h')

abbrev HandlerMachine := EffectHandler

variable {E : EffectSpec} {C H W : Type}

def EffectHandler.host (view : H → E.View) (hook : H → E.Req → E.Resp × H)
    (law : ∀ h q, E.EffectLaw (view h) q (hook h q).1 (view (hook h q).2)) :
    EffectHandler E H where
  observe := view
  step := fun h q r u => hook h q = (r, u)
  lawful := by
    intro h q r u hit
    simpa only [hit] using law h q

def HandledStep (child : EffStep E C) (handler : EffectHandler E H) (s u : C × H) : Prop :=
  ∃ q r, child s.1 q r u.1 ∧ handler.step s.2 q r u.2

structure ComponentSim {A : Type} (action : EffStep E A) where
  encode : A → Pat
  rules : E.Req → E.Resp → KoreRuleSet
  forward : ∀ q r, ForwardSim (fun a b => action a q r b) encode (rules q r)
  backward : ∀ q r, BackwardSim (fun a b => action a q r b) encode (rules q r)

variable {child : EffStep E C} {handler : EffectHandler E H} {hook : EffectHandler E W}

structure HandledMachine (child : EffStep E C) (handler : EffectHandler E H) where
  cpu : ComponentSim child
  service : ComponentSim handler.step

namespace HandledMachine

variable (m : HandledMachine child handler)

def pair (c h : Pat) := cfg "Handled" c h hooksNil

def encode (s : C × H) := pair (m.cpu.encode s.1) (m.service.encode s.2)

def rules : KoreRuleSet :=
  ⟨"Handled", .rule 0 fun p z => ∃ c h c' h' q r,
    p = pair c h ∧ z = .ok (pair c' h') ∧
    KoreStep (m.cpu.rules q r) c c' ∧ KoreStep (m.service.rules q r) h h'⟩

theorem injective (c : Function.Injective m.cpu.encode) (h : Function.Injective m.service.encode) :
    Function.Injective m.encode := by
  intro a b eq
  obtain ⟨l, r, _⟩ := cfg_inj.mp eq
  exact Prod.ext (c l) (h r)

end HandledMachine

theorem handled_forward_sim (m : HandledMachine child handler) :
    ForwardSim (HandledStep child handler) m.encode m.rules := by
  rintro s u ⟨q, r, c, h⟩
  exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, _, _, _, _, q, r, rfl, rfl,
    m.cpu.forward q r c, m.service.forward q r h⟩

theorem handled_backward_sim (m : HandledMachine child handler) :
    BackwardSim (HandledStep child handler) m.encode m.rules := by
  rintro s p ⟨_, _, c, h, c', h', q, r, eq, out, ce, he⟩
  obtain ⟨rfl, rfl, _⟩ := cfg_inj.mp eq
  obtain ⟨x, rfl, cx⟩ := m.cpu.backward q r ce
  obtain ⟨y, rfl, hy⟩ := m.service.backward q r he
  exact ⟨(x, y), Except.ok.inj out, q, r, cx, hy⟩

def ComponentSim.Covers {A : Type} {action : EffStep E A} (m : ComponentSim action) : Prop :=
  ∀ ⦃p u q r⦄, KoreStep (m.rules q r) p u → ∃ a, p = m.encode a

theorem HandledMachine.model (m : HandledMachine child handler)
    (cc : m.cpu.Covers) (hc : m.service.Covers) (det : Deterministic (HandledStep child handler)) :
    ModelRuleSound m.rules := by
  apply model_rule_sound
  rintro p x y a b
  obtain ⟨c, h, c', h', q, r, rfl, rfl, ce, he⟩ := a
  obtain ⟨s, rfl⟩ := cc ce
  obtain ⟨u, rfl⟩ := hc he
  obtain ⟨v, eqv, ev⟩ := handled_backward_sim m (a := (s, u)) (q := pair c' h')
    ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, _, _, _, _, q, r, rfl, rfl, ce, he⟩
  obtain ⟨_, _, d, g, q', r', src, rfl, ce', he'⟩ := b
  obtain ⟨w, eq, ew⟩ := handled_backward_sim m (a := (s, u)) (q := pair d g)
    ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, _, _, _, _, q', r', src, rfl, ce', he'⟩
  rw [eqv, eq, det ev ew]

theorem handled_invariant_transfer (m : HandledMachine child handler)
    {P : C → Prop} {Q : H → Prop} {s : C × H} {p : Pat}
    (cpu : ∀ ⦃c q r d v v'⦄, child c q r d → E.EffectLaw v q r v' → P c → P d)
    (service : ∀ ⦃h q r u⦄, handler.step h q r u → Q h → Q u)
    (init : P s.1 ∧ Q s.2) (run : KoreStar m.rules (m.encode s) p) :
    ∃ u, p = m.encode u ∧ P u.1 ∧ Q u.2 := by
  refine kore_invariant_transfer (handled_backward_sim m) ?_ init run
  rintro a b ⟨_, _, c, h⟩ ⟨pc, qh⟩
  exact ⟨cpu c (handler.lawful h) pc, service h qh⟩

structure HandlerEquiv (handler : EffectHandler E H) (hook : EffectHandler E W)
    (rel : H → W → Prop) : Prop where
  same : ∀ ⦃h w⦄, rel h w → handler.observe h = hook.observe w
  forth : ∀ ⦃h w q r u⦄, rel h w → handler.step h q r u → ∃ v, hook.step w q r v ∧ rel u v
  back : ∀ ⦃h w q r v⦄, rel h w → hook.step w q r v → ∃ u, handler.step h q r u ∧ rel u v

variable {rel : H → W → Prop}

theorem HandlerEquiv.symm (eq : HandlerEquiv handler hook rel) :
    HandlerEquiv hook handler (fun w h => rel h w) :=
  ⟨fun _ _ h => (eq.same h).symm, fun _ _ _ _ _ i e => eq.back i e, fun _ _ _ _ _ i e => eq.forth i e⟩

inductive EffectTrace (child : EffStep E C) (handler : EffectHandler E H) :
    C × H → List (E.Req × E.Resp) → C × H → Prop where
  | nil {s} : EffectTrace child handler s [] s
  | cons {c h d u q r xs t} : child c q r d → handler.step h q r u →
      EffectTrace child handler (d, u) xs t → EffectTrace child handler (c, h) ((q, r) :: xs) t

theorem EffectTrace.steps {s u : C × H} {xs} (trace : EffectTrace child handler s xs u) :
    StepsN (HandledStep child handler) xs.length s u := by
  induction trace with
  | nil => exact .zero
  | cons c h _ ih => exact .succ ⟨_, _, c, h⟩ ih

theorem trace_of_star {s u : C × H} (run : Star (HandledStep child handler) s u) :
    ∃ xs, EffectTrace child handler s xs u := by
  induction run with
  | refl => exact ⟨[], .nil⟩
  | step e _ ih =>
    obtain ⟨q, r, c, h⟩ := e
    obtain ⟨xs, t⟩ := ih
    exact ⟨(q, r) :: xs, .cons c h t⟩

theorem HandlerEquiv.trace (eq : HandlerEquiv handler hook rel) {s u : C × H} {xs}
    (run : EffectTrace child handler s xs u) {w : W} (init : rel s.2 w) :
    ∃ v, EffectTrace child hook (s.1, w) xs (u.1, v) ∧ rel u.2 v := by
  induction run generalizing w with
  | nil => exact ⟨w, .nil, init⟩
  | cons c h _ ih =>
    obtain ⟨v, hv, rv⟩ := eq.forth init h
    obtain ⟨z, t, rz⟩ := ih rv
    exact ⟨z, .cons c hv t, rz⟩

def Transferred (m : HandledMachine child handler) (s : C × H) (P : C → E.View → Prop) :=
  ∀ p, KoreStar m.rules (m.encode s) p → ∃ u, p = m.encode u ∧ P u.1 (handler.observe u.2)

theorem HandlerEquiv.transfer (eq : HandlerEquiv handler hook rel)
    {m : HandledMachine child handler} {n : HandledMachine child hook}
    (inj : Function.Injective m.encode) {c : C} {h : H} {w : W} (init : rel h w)
    {P : C → E.View → Prop} (inv : Transferred m (c, h) P) : Transferred n (c, w) P := by
  intro p run
  obtain ⟨⟨d, v⟩, rfl, path⟩ := backward_sim_star (handled_backward_sim n) run
  obtain ⟨xs, trace⟩ := trace_of_star path
  obtain ⟨u, other, paired⟩ := eq.symm.trace trace init
  obtain ⟨z, same, ok⟩ := inv _ (forward_sim_star (handled_forward_sim m) other.steps.star)
  obtain rfl := inj same
  exact ⟨_, rfl, by simpa only [eq.same paired] using ok⟩

structure SwapEquiv (m : HandledMachine child handler) (n : HandledMachine child hook)
    (rel : H → W → Prop) (c : C) (h : H) (w : W) : Prop where
  forth : ∀ ⦃xs d u⦄, EffectTrace child handler (c, h) xs (d, u) →
    ∃ v, EffectTrace child hook (c, w) xs (d, v) ∧ rel u v ∧
      KoreSteps n.rules xs.length (n.encode (c, w)) (n.encode (d, v))
  back : ∀ ⦃xs d v⦄, EffectTrace child hook (c, w) xs (d, v) →
    ∃ u, EffectTrace child handler (c, h) xs (d, u) ∧ rel u v ∧
      KoreSteps m.rules xs.length (m.encode (c, h)) (m.encode (d, u))
  invariants : ∀ P, Transferred m (c, h) P ↔ Transferred n (c, w) P

theorem effect_swap_equiv (m : HandledMachine child handler) (n : HandledMachine child hook)
    (eq : HandlerEquiv handler hook rel) (left : Function.Injective m.encode)
    (right : Function.Injective n.encode) (c : C) {h : H} {w : W} (init : rel h w) :
    SwapEquiv m n rel c h w where
  forth := by
    intro xs d u run
    obtain ⟨v, t, paired⟩ := eq.trace run init
    exact ⟨v, t, paired, forward_sim_steps (handled_forward_sim n) t.steps⟩
  back := by
    intro xs d v run
    obtain ⟨u, t, paired⟩ := eq.symm.trace run init
    exact ⟨u, t, paired, forward_sim_steps (handled_forward_sim m) t.steps⟩
  invariants := fun _ => ⟨eq.transfer left init, eq.symm.transfer right init⟩

def component {A : Type} [ToKore A] [Faithful A] (name : String)
    (action : EffStep E A) (guard : E.Req → E.Resp → A → A → Prop)
    (correct : ∀ a q r b, guard q r a b ↔ action a q r b) : ComponentSim action where
  encode := fun a => cfg name (toKore a) valUnit hooksNil
  rules := fun q r => ⟨name, .rule 0 fun p z => ∃ a b,
    p = cfg name (toKore a) valUnit hooksNil ∧
    z = .ok (cfg name (toKore b) valUnit hooksNil) ∧ guard q r a b⟩
  forward := fun q r a b e =>
    ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, a, b, rfl, rfl, (correct a q r b).mpr e⟩
  backward := by
    rintro q r a p ⟨_, _, b, d, src, dst, g⟩
    obtain rfl := toKore_inj (cfg_inj.mp src).1
    exact ⟨d, Except.ok.inj dst, (correct _ _ _ _).mp g⟩

theorem component_injective {A : Type} [ToKore A] [Faithful A] (name : String) :
    Function.Injective (fun a : A => cfg name (toKore a) valUnit hooksNil) :=
  fun _ _ e => toKore_inj (cfg_inj.mp e).1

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
