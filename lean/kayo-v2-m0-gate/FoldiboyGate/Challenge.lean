module

public import KayoPrelude.V2
public import FoldiboySpec
public import FoldiboyBatched.Impl

namespace Foldiboy

open KayoPrelude Foldiboy.Spec Foldiboy.Impl

public theorem batched_refines_hardware : Refines batched hardware := sorry

public theorem event_before_trap :
    (∃ s s', batched.init trapRom s ∧ batched.EndsWith s [trapEvent] (.abort illegalOpcode) s') ∧
    (∃ t t', hardware.init trapRom t ∧ hardware.EndsWith t [trapEvent] (.abort illegalOpcode) t') :=
  sorry

public theorem loose_abort_sim_rejected : ¬ Nonempty (LooseAbortSim batched hardware) := sorry

public theorem boot_trap_adequate (n : Nat) (rom : Rom) (c : UInt16)
    (h : (Impl.boot n rom).result = .done (.fail c)) :
    ∃ s s', batched.init rom s ∧ batched.EndsWith s (Impl.boot n rom).events (.abort c) s' :=
  sorry

public theorem boot_halt_adequate (n : Nat) (rom : Rom) (cpu : Cpu)
    (h : (Impl.boot n rom).result = .done (.ok cpu)) :
    ∃ s s', batched.init rom s ∧
      batched.EndsWith s (Impl.boot n rom).events (.ret rom (.ok cpu)) s' :=
  sorry

end Foldiboy
