module

public import FoldiboySpec

public section
namespace Foldiboy.Impl

open KayoPrelude Foldiboy.Spec

inductive Batch where
  | next (cpu : Cpu) (evs : List IoWrite)
  | halt (cpu : Cpu) (evs : List IoWrite)
  | trap (code : UInt16) (evs : List IoWrite)
  deriving DecidableEq, Repr

def cycle2 (rom : Rom) (cpu : Cpu) : Batch :=
  match exec rom cpu with
  | .next c1 e1 =>
    match exec rom c1 with
    | .next c2 e2 => .next c2 (e1 ++ e2)
    | .halt => .halt c1 e1
    | .trap c => .trap c e1
  | .halt => .halt cpu []
  | .trap c => .trap c []

def batched : Sem Iface.empty gbAbi IoWrite where
  St := Rom × Cpu
  init q s := s = (q, Cpu.reset)
  step s es s' := s'.1 = s.1 ∧ cycle2 s.1 s.2 = .next s'.2 es
  ret q s es o := q = s.1 ∧ ∃ cpu, cycle2 s.1 s.2 = .halt cpu es ∧ o = .ok cpu
  abort s es c := cycle2 s.1 s.2 = .trap c es
  call _ _ _ _ := False
  afterCall _ _ _ _ := False

def run : Nat → Rom → Cpu → Obs
  | 0, _, _ => ⟨[], .exhausted .fuel⟩
  | n + 1, rom, cpu =>
    match cycle2 rom cpu with
    | .next cpu' es => let o := run n rom cpu'; ⟨es ++ o.events, o.result⟩
    | .halt cpu' es => ⟨es, .done (.ok cpu')⟩
    | .trap c es => ⟨es, .done (.fail c)⟩

def boot (batches : Nat) (rom : Rom) : Obs := run batches rom Cpu.reset

end Foldiboy.Impl
